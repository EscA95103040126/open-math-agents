import FormalConjectures.Wikipedia.SidorenkoConjecture

-- Reduction SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture.R4 of Tournament Anti-Sidorenko (TAS) Trees Conjecture.
-- Credit: @EscA95103040126
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# TAS trees: prune twin branches and mirror edges

Two folding operations keep the TAS property, proved here for finite tournaments.

* Twin branches (He-Mani-Nie-Tung-Wei, Lemma 2.9, for branches): `T = T'` plus two branches `S₁`, `S₂`
  at a vertex `c`, with a rooted isomorphism `φ : S₁ ≃ S₂`. Copy a TAS orientation of `S₁` to `S₂`
  through `φ`, and add `c → r₁` and `r₂ → c`. The extensions of `S₁` rooted in `N⁺(x)` and in `N⁻(x)`
  are disjoint, so AM-GM gives `4 hom(T) ≤ hom(T') hom(S₁)²`.
* Mirror edges: `T` is two copies `S₁`, `S₂` of one rooted tree, joined by the edge `r₁ r₂`. Copy a
  TAS orientation and add `r₁ → r₂`. The pairs `(g, h)` of homomorphisms of `S₁` with
  `g r₁ → h r₁` and their swaps are disjoint, so `2 hom(T) ≤ hom(S₁)²`.

Strong induction removes both shapes. Three known families become separate steps, so the open
core is what the literature does not cover:

* `H1`: caterpillars (He-Mani-Nie-Tung-Wei, Theorem 1.4; this includes all paths);
* `H2`: spiders with three legs (Chen-Clemen-Noel, Theorem 1.7);
* `H3`: trees with at most one vertex of even degree (Fox-Himwich-Mani-Zhou);
* `H4`: the remaining trees with no twin branches and no mirror edge (open). An exhaustive search
  finds none with at most 9 vertices; there is 1 with 10 vertices, 5 with 11, 14 with 12, 39 with 13,
  and 97 with 14.

This strengthens reductions R2 (sibling leaves only) and R3 (twin branches only).
-/

open scoped Classical
open Finset

namespace OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R4

/-- Caterpillars (He-Mani-Nie-Tung-Wei, Theorem 1.4): every vertex has at most two neighbours of
degree at least 2. Paths are caterpillars. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    (∀ v : V, (univ.filter (fun w => T.Adj v w ∧ 2 ≤ T.degree w)).card ≤ 2) → ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament → D.homDensity G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

/-- Spiders with three legs (Chen-Clemen-Noel, Theorem 1.7). -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    (∃ c : V, T.degree c = 3 ∧ ∀ v, v ≠ c → T.degree v ≤ 2) → ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament → D.homDensity G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

/-- Trees with at most one vertex of even degree (Fox-Himwich-Mani-Zhou). -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    (univ.filter (fun v => Even (T.degree v))).card ≤ 1 → ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament → D.homDensity G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

/-- The open core: no twin branches, no mirror edge, not a caterpillar, not a three-legged spider,
and at least two vertices of even degree. The smallest such tree has 10 vertices. -/
def H4 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj], T.IsTree →
    (¬ ∃ (c r₁ r₂ : V) (S₁ S₂ : Set V) (φ : S₁ ≃ S₂), r₁ ∈ S₁ ∧ r₂ ∈ S₂ ∧ c ∉ S₁ ∧ c ∉ S₂ ∧
      (∀ x, x ∈ S₁ → x ∉ S₂) ∧ T.Adj c r₁ ∧ T.Adj c r₂ ∧
      (∀ x y, T.Adj x y → x ∈ S₁ → y ∉ S₁ → x = r₁ ∧ y = c) ∧
      (∀ x y, T.Adj x y → x ∈ S₂ → y ∉ S₂ → x = r₂ ∧ y = c) ∧
      (∀ a b : S₁, T.Adj a b ↔ T.Adj (φ a) (φ b)) ∧ ∀ h : r₁ ∈ S₁, ((φ ⟨r₁, h⟩ : S₂) : V) = r₂) →
    (¬ ∃ (r₁ r₂ : V) (S₁ S₂ : Set V) (φ : S₁ ≃ S₂), r₁ ∈ S₁ ∧ r₂ ∈ S₂ ∧
      (∀ x, x ∈ S₁ → x ∉ S₂) ∧ (∀ x, x ∈ S₁ ∨ x ∈ S₂) ∧ T.Adj r₁ r₂ ∧
      (∀ x y, T.Adj x y → x ∈ S₁ → y ∉ S₁ → x = r₁ ∧ y = r₂) ∧
      (∀ a b : S₁, T.Adj a b ↔ T.Adj (φ a) (φ b)) ∧ ∀ h : r₁ ∈ S₁, ((φ ⟨r₁, h⟩ : S₂) : V) = r₂) →
    (∃ v : V, 3 ≤ (univ.filter (fun w => T.Adj v w ∧ 2 ≤ T.degree w)).card) →
    (¬ ∃ c : V, T.degree c = 3 ∧ ∀ v, v ≠ c → T.degree v ≤ 2) →
    2 ≤ (univ.filter (fun v => Even (T.degree v))).card → ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament → D.homDensity G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card

/-- If every edge that leaves `s` leaves through `z ∈ s`, the induced graph on `s` stays
preconnected: retract everything outside `s` onto `z`. -/
lemma induce_preconnected_of_gate {V : Type*} {T : SimpleGraph V} (hT : T.Preconnected)
    (s : Set V) (z : V) (hz : z ∈ s) (hgate : ∀ x y, T.Adj x y → x ∈ s → y ∉ s → x = z) :
    (T.induce s).Preconnected := by
  let ρ : V → s := fun x => if h : x ∈ s then ⟨x, h⟩ else ⟨z, hz⟩
  have step : ∀ u w, T.Adj u w → (T.induce s).Reachable (ρ u) (ρ w) := by
    intro u w h
    by_cases hu : u ∈ s <;> by_cases hw : w ∈ s
    · have hadj : (T.induce s).Adj ⟨u, hu⟩ ⟨w, hw⟩ := h
      simp only [ρ, dif_pos hu, dif_pos hw]
      exact hadj.reachable
    · have e := hgate u w h hu hw
      simp only [ρ, dif_pos hu, dif_neg hw]
      subst e
      exact SimpleGraph.Reachable.refl _
    · have e := hgate w u h.symm hw hu
      simp only [ρ, dif_neg hu, dif_pos hw]
      subst e
      exact SimpleGraph.Reachable.refl _
    · simp only [ρ, dif_neg hu, dif_neg hw]
      exact SimpleGraph.Reachable.refl _
  have walk : ∀ u v (p : T.Walk u v), (T.induce s).Reachable (ρ u) (ρ v) := by
    intro u v p
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons h _ ih => exact (step _ _ h).trans ih
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨p⟩ := hT a b
  have := walk a b p
  simpa only [ρ, dif_pos ha, dif_pos hb] using this

/-- An induced subtree with a single gate is a tree. -/
lemma induce_isTree_of_gate {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (s : Set V) (z : V) (hz : z ∈ s) (hgate : ∀ x y, T.Adj x y → x ∈ s → y ∉ s → x = z) :
    (T.induce s).IsTree := by
  refine ⟨?_, hT.isAcyclic.induce _⟩
  have : Nonempty s := ⟨⟨z, hz⟩⟩
  exact (SimpleGraph.connected_iff _).mpr
    ⟨induce_preconnected_of_gate hT.connected.preconnected s z hz hgate, inferInstance⟩

lemma hom_ext' {V W : Type*} {D : Digraph V} {G : Digraph W} {f g : D →g G}
    (h : f.toFun = g.toFun) : f = g := by
  cases f; cases g; cases h; rfl

/-- The twin count: `4 hom(D) ≤ hom(B) hom(B₁)²`. -/
lemma count_twin {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (K S₁ S₂ : Set V) (c r₁ r₂ : V) (hcK : c ∈ K) (hr₁ : r₁ ∈ S₁)
    (cover : ∀ x, x ∈ K ∨ x ∈ S₁ ∨ x ∈ S₂)
    (φ : S₁ ≃ S₂) (hφr : ((φ ⟨r₁, hr₁⟩ : S₂) : V) = r₂)
    (D : Digraph V) (B : Digraph K) (B₁ : Digraph S₁) (G : Digraph W)
    [DecidableRel D.Adj] [DecidableRel B.Adj] [DecidableRel B₁.Adj] [DecidableRel G.Adj]
    (hG : G.IsTournament) (h₁ : D.Adj c r₁) (h₂ : D.Adj r₂ c)
    (hK : ∀ i j : K, B.Adj i j → D.Adj i j) (hS₁ : ∀ a b : S₁, B₁.Adj a b → D.Adj a b)
    (hS₂ : ∀ a b : S₁, B₁.Adj a b → D.Adj (φ a) (φ b)) :
    4 * D.homCount G ≤ B.homCount G * B₁.homCount G ^ 2 := by
  classical
  let cK : K := ⟨c, hcK⟩
  let r : S₁ := ⟨r₁, hr₁⟩
  let resK (f : D →g G) : B →g G := ⟨fun i => f i.val, fun {i j} h => f.map_adj' (hK i j h)⟩
  let res₁ (f : D →g G) : B₁ →g G := ⟨fun a => f a.val, fun {a b} h => f.map_adj' (hS₁ a b h)⟩
  let res₂ (f : D →g G) : B₁ →g G :=
    ⟨fun a => f (φ a).val, fun {a b} h => f.map_adj' (hS₂ a b h)⟩
  let fiber (g : B →g G) :=
    {h : B₁ →g G // G.Adj (g cK) (h r)} × {h : B₁ →g G // G.Adj (h r) (g cK)}
  have hr2 : ∀ f : D →g G, G.Adj ((res₂ f) r) ((resK f) cK) := by
    intro f
    show G.Adj (f (φ r).val) (f c)
    have : (φ r).val = r₂ := hφr
    rw [this]
    exact f.map_adj' h₂
  let encode (f : D →g G) : Σ g : B →g G, fiber g :=
    ⟨resK f, ⟨res₁ f, f.map_adj' h₁⟩, ⟨res₂ f, hr2 f⟩⟩
  have inj : Function.Injective encode := by
    intro f g h
    have hK' : resK f = resK g := congrArg Sigma.fst h
    have h1' : res₁ f = res₁ g := congrArg (fun z : Σ k : B →g G, fiber k => z.2.1.val) h
    have h2' : res₂ f = res₂ g := congrArg (fun z : Σ k : B →g G, fiber k => z.2.2.val) h
    apply hom_ext'
    funext x
    rcases cover x with hx | hx | hx
    · exact congrArg (fun k : B →g G => k ⟨x, hx⟩) hK'
    · exact congrArg (fun k : B₁ →g G => k ⟨x, hx⟩) h1'
    · have e := congrArg (fun k : B₁ →g G => k (φ.symm ⟨x, hx⟩)) h2'
      simpa [res₂] using e
  have bound : ∀ g : B →g G, 4 * Fintype.card (fiber g) ≤ B₁.homCount G ^ 2 := by
    intro g
    let A := {h : B₁ →g G // G.Adj (g cK) (h r)}
    let Bt := {h : B₁ →g G // G.Adj (h r) (g cK)}
    have sumle : Fintype.card A + Fintype.card Bt ≤ B₁.homCount G := by
      rw [← Fintype.card_sum]
      refine Fintype.card_le_of_injective (Sum.elim Subtype.val Subtype.val) ?_
      rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
      · subst e; rfl
      · subst e
        exfalso
        by_cases hx : g cK = a r
        · rw [hx] at ha; exact hG.1 _ ha
        · exact ((hG.2 _ _ hx).mp ha) hb
      · subst e
        exfalso
        by_cases hx : g cK = a r
        · rw [hx] at hb; exact hG.1 _ hb
        · exact ((hG.2 _ _ hx).mp hb) ha
      · subst e; rfl
    have hcard : Fintype.card (fiber g) = Fintype.card A * Fintype.card Bt := Fintype.card_prod _ _
    rw [hcard]
    calc 4 * (Fintype.card A * Fintype.card Bt) ≤ (Fintype.card A + Fintype.card Bt) ^ 2 := by
          zify; nlinarith [sq_nonneg ((Fintype.card A : ℤ) - Fintype.card Bt)]
      _ ≤ _ := Nat.pow_le_pow_left sumle _
  calc 4 * D.homCount G ≤ 4 * Fintype.card (Σ g : B →g G, fiber g) :=
        Nat.mul_le_mul_left _ (Fintype.card_le_of_injective encode inj)
    _ = ∑ g : B →g G, 4 * Fintype.card (fiber g) := by rw [Fintype.card_sigma, Finset.mul_sum]
    _ ≤ ∑ _g : B →g G, B₁.homCount G ^ 2 := Finset.sum_le_sum fun g _ => bound g
    _ = _ := by simp [Digraph.homCount]

/-- Glue the orientation of `T'`, the orientation of `S₁`, its copy on `S₂`, and the arcs
`c → r₁`, `r₂ → c`. -/
lemma assemble {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    (S₁ S₂ : Set V) (c r₁ r₂ : V) (hr₁ : r₁ ∈ S₁) (hr₂ : r₂ ∈ S₂) (hc₁ : c ∉ S₁) (hc₂ : c ∉ S₂)
    (disj : ∀ x, x ∈ S₁ → x ∉ S₂) (a₁ : T.Adj c r₁) (a₂ : T.Adj c r₂)
    (cl₁ : ∀ x y, T.Adj x y → x ∈ S₁ → y ∉ S₁ → x = r₁ ∧ y = c)
    (cl₂ : ∀ x y, T.Adj x y → x ∈ S₂ → y ∉ S₂ → x = r₂ ∧ y = c)
    (φ : S₁ ≃ S₂) (hφ : ∀ a b : S₁, T.Adj a b ↔ T.Adj (φ a) (φ b))
    (B : Digraph ((S₁ ∪ S₂)ᶜ : Set V)) (hB : B.IsOrientation (T.induce (S₁ ∪ S₂)ᶜ))
    (B₁ : Digraph S₁) (hB₁ : B₁.IsOrientation (T.induce S₁)) :
    ∃ D : Digraph V, D.IsOrientation T ∧ D.Adj c r₁ ∧ D.Adj r₂ c ∧
      (∀ i j : ((S₁ ∪ S₂)ᶜ : Set V), B.Adj i j → D.Adj i j) ∧
      (∀ a b : S₁, B₁.Adj a b → D.Adj a b) ∧ (∀ a b : S₁, B₁.Adj a b → D.Adj (φ a) (φ b)) := by
  classical
  have r₁c : r₁ ≠ c := fun e => hc₁ (e ▸ hr₁)
  have r₂c : r₂ ≠ c := fun e => hc₂ (e ▸ hr₂)
  have r₁₂ : r₁ ≠ r₂ := fun e => disj r₁ hr₁ (e ▸ hr₂)
  have hφ' : ∀ x y : S₂, T.Adj x y ↔ T.Adj (φ.symm x) (φ.symm y) := by
    intro x y
    have := hφ (φ.symm x) (φ.symm y)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  let D : Digraph V := ⟨fun x y =>
    if hx : x ∉ S₁ ∪ S₂ ∧ y ∉ S₁ ∪ S₂ then B.Adj ⟨x, hx.1⟩ ⟨y, hx.2⟩
    else if h₁ : x ∈ S₁ ∧ y ∈ S₁ then B₁.Adj ⟨x, h₁.1⟩ ⟨y, h₁.2⟩
    else if h₂ : x ∈ S₂ ∧ y ∈ S₂ then B₁.Adj (φ.symm ⟨x, h₂.1⟩) (φ.symm ⟨y, h₂.2⟩)
    else (x = c ∧ y = r₁) ∨ (x = r₂ ∧ y = c)⟩
  -- values of `D` on the two gate arcs
  have gate₁ : D.Adj c r₁ := by
    have n1 : ¬ (c ∉ S₁ ∪ S₂ ∧ r₁ ∉ S₁ ∪ S₂) := fun h => h.2 (Or.inl hr₁)
    have n2 : ¬ (c ∈ S₁ ∧ r₁ ∈ S₁) := fun h => hc₁ h.1
    have n3 : ¬ (c ∈ S₂ ∧ r₁ ∈ S₂) := fun h => hc₂ h.1
    show (if hx : _ then _ else _)
    rw [dif_neg n1, dif_neg n2, dif_neg n3]
    exact Or.inl ⟨rfl, rfl⟩
  have gate₁' : ¬ D.Adj r₁ c := by
    have n1 : ¬ (r₁ ∉ S₁ ∪ S₂ ∧ c ∉ S₁ ∪ S₂) := fun h => h.1 (Or.inl hr₁)
    have n2 : ¬ (r₁ ∈ S₁ ∧ c ∈ S₁) := fun h => hc₁ h.2
    have n3 : ¬ (r₁ ∈ S₂ ∧ c ∈ S₂) := fun h => hc₂ h.2
    show ¬ (if hx : _ then _ else _)
    rw [dif_neg n1, dif_neg n2, dif_neg n3]
    rintro (⟨e, -⟩ | ⟨e, -⟩)
    · exact r₁c e
    · exact r₁₂ e
  have gate₂ : D.Adj r₂ c := by
    have n1 : ¬ (r₂ ∉ S₁ ∪ S₂ ∧ c ∉ S₁ ∪ S₂) := fun h => h.1 (Or.inr hr₂)
    have n2 : ¬ (r₂ ∈ S₁ ∧ c ∈ S₁) := fun h => hc₁ h.2
    have n3 : ¬ (r₂ ∈ S₂ ∧ c ∈ S₂) := fun h => hc₂ h.2
    show (if hx : _ then _ else _)
    rw [dif_neg n1, dif_neg n2, dif_neg n3]
    exact Or.inr ⟨rfl, rfl⟩
  have gate₂' : ¬ D.Adj c r₂ := by
    have n1 : ¬ (c ∉ S₁ ∪ S₂ ∧ r₂ ∉ S₁ ∪ S₂) := fun h => h.2 (Or.inr hr₂)
    have n2 : ¬ (c ∈ S₁ ∧ r₂ ∈ S₁) := fun h => hc₁ h.1
    have n3 : ¬ (c ∈ S₂ ∧ r₂ ∈ S₂) := fun h => hc₂ h.1
    show ¬ (if hx : _ then _ else _)
    rw [dif_neg n1, dif_neg n2, dif_neg n3]
    rintro (⟨-, e⟩ | ⟨e, -⟩)
    · exact r₁₂ e.symm
    · exact r₂c e.symm
  -- values of `D` inside the three parts
  have inK : ∀ x y (hx : x ∉ S₁ ∪ S₂) (hy : y ∉ S₁ ∪ S₂), D.Adj x y ↔ B.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy
    show (if h : _ then _ else _) ↔ _
    rw [dif_pos ⟨hx, hy⟩]
  have in₁ : ∀ x y (hx : x ∈ S₁) (hy : y ∈ S₁), D.Adj x y ↔ B₁.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy
    have n1 : ¬ (x ∉ S₁ ∪ S₂ ∧ y ∉ S₁ ∪ S₂) := fun h => h.1 (Or.inl hx)
    show (if h : _ then _ else _) ↔ _
    rw [dif_neg n1, dif_pos ⟨hx, hy⟩]
  have in₂ : ∀ x y (hx : x ∈ S₂) (hy : y ∈ S₂),
      D.Adj x y ↔ B₁.Adj (φ.symm ⟨x, hx⟩) (φ.symm ⟨y, hy⟩) := by
    intro x y hx hy
    have n1 : ¬ (x ∉ S₁ ∪ S₂ ∧ y ∉ S₁ ∪ S₂) := fun h => h.1 (Or.inr hx)
    have n2 : ¬ (x ∈ S₁ ∧ y ∈ S₁) := fun h => disj x h.1 hx
    show (if h : _ then _ else _) ↔ _
    rw [dif_neg n1, dif_neg n2, dif_pos ⟨hx, hy⟩]
  refine ⟨D, ⟨?_, ?_⟩, gate₁, gate₂, ?_, ?_, ?_⟩
  · -- every arc of `D` is an edge of `T`
    intro x y h
    by_cases hK : x ∉ S₁ ∪ S₂ ∧ y ∉ S₁ ∪ S₂
    · exact hB.1 _ _ ((inK x y hK.1 hK.2).mp h)
    by_cases h₁ : x ∈ S₁ ∧ y ∈ S₁
    · exact hB₁.1 _ _ ((in₁ x y h₁.1 h₁.2).mp h)
    by_cases h₂ : x ∈ S₂ ∧ y ∈ S₂
    · have := hB₁.1 _ _ ((in₂ x y h₂.1 h₂.2).mp h)
      exact (hφ' ⟨x, h₂.1⟩ ⟨y, h₂.2⟩).mpr this
    have hD : (x = c ∧ y = r₁) ∨ (x = r₂ ∧ y = c) := by
      have := h
      change (if h : _ then _ else _) at this
      rwa [dif_neg hK, dif_neg h₁, dif_neg h₂] at this
    rcases hD with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact a₁
    · exact a₂.symm
  · -- each edge of `T` gets exactly one direction
    intro x y hxy
    by_cases hx₁ : x ∈ S₁ <;> by_cases hy₁ : y ∈ S₁
    · have := hB₁.2 ⟨x, hx₁⟩ ⟨y, hy₁⟩ hxy
      rw [in₁ x y hx₁ hy₁, in₁ y x hy₁ hx₁]
      exact this
    · obtain ⟨rfl, rfl⟩ := cl₁ x y hxy hx₁ hy₁
      exact ⟨fun h => absurd h gate₁', fun h => absurd gate₁ h⟩
    · obtain ⟨rfl, rfl⟩ := cl₁ y x hxy.symm hy₁ hx₁
      exact ⟨fun _ => gate₁', fun _ => gate₁⟩
    · by_cases hx₂ : x ∈ S₂ <;> by_cases hy₂ : y ∈ S₂
      · have := hB₁.2 (φ.symm ⟨x, hx₂⟩) (φ.symm ⟨y, hy₂⟩) ((hφ' ⟨x, hx₂⟩ ⟨y, hy₂⟩).mp hxy)
        rw [in₂ x y hx₂ hy₂, in₂ y x hy₂ hx₂]
        exact this
      · obtain ⟨rfl, rfl⟩ := cl₂ x y hxy hx₂ hy₂
        exact ⟨fun _ => gate₂', fun _ => gate₂⟩
      · obtain ⟨rfl, rfl⟩ := cl₂ y x hxy.symm hy₂ hx₂
        exact ⟨fun h => absurd h gate₂', fun h => absurd gate₂ h⟩
      · have hx : x ∉ S₁ ∪ S₂ := by simp [hx₁, hx₂]
        have hy : y ∉ S₁ ∪ S₂ := by simp [hy₁, hy₂]
        rw [inK x y hx hy, inK y x hy hx]
        exact hB.2 ⟨x, hx⟩ ⟨y, hy⟩ hxy
  · intro i j h
    exact (inK i j i.2 j.2).mpr h
  · intro a b h
    exact (in₁ a b a.2 b.2).mpr (by simpa using h)
  · intro a b h
    refine (in₂ _ _ (φ a).2 (φ b).2).mpr ?_
    simpa using h


/-- The mirror count: `2 hom(D) ≤ hom(B₁)²`. -/
lemma count_mirror {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (S₁ S₂ : Set V) (r₁ r₂ : V) (hr₁ : r₁ ∈ S₁) (cover : ∀ x, x ∈ S₁ ∨ x ∈ S₂)
    (φ : S₁ ≃ S₂) (hφr : ((φ ⟨r₁, hr₁⟩ : S₂) : V) = r₂)
    (D : Digraph V) (B₁ : Digraph S₁) (G : Digraph W)
    [DecidableRel D.Adj] [DecidableRel B₁.Adj] [DecidableRel G.Adj]
    (hG : G.IsTournament) (h₁ : D.Adj r₁ r₂)
    (hS₁ : ∀ a b : S₁, B₁.Adj a b → D.Adj a b)
    (hS₂ : ∀ a b : S₁, B₁.Adj a b → D.Adj (φ a) (φ b)) :
    2 * D.homCount G ≤ B₁.homCount G ^ 2 := by
  classical
  let r : S₁ := ⟨r₁, hr₁⟩
  let res₁ (f : D →g G) : B₁ →g G := ⟨fun a => f a.val, fun {a b} h => f.map_adj' (hS₁ a b h)⟩
  let res₂ (f : D →g G) : B₁ →g G :=
    ⟨fun a => f (φ a).val, fun {a b} h => f.map_adj' (hS₂ a b h)⟩
  let P := {p : (B₁ →g G) × (B₁ →g G) // G.Adj (p.1 r) (p.2 r)}
  have hp : ∀ f : D →g G, G.Adj ((res₁ f) r) ((res₂ f) r) := by
    intro f
    show G.Adj (f r₁) (f (φ r).val)
    have : (φ r).val = r₂ := hφr
    rw [this]
    exact f.map_adj' h₁
  let encode (f : D →g G) : P := ⟨(res₁ f, res₂ f), hp f⟩
  have inj : Function.Injective encode := by
    intro f g h
    have h1' : res₁ f = res₁ g := congrArg (fun z : P => z.1.1) h
    have h2' : res₂ f = res₂ g := congrArg (fun z : P => z.1.2) h
    apply hom_ext'
    funext x
    rcases cover x with hx | hx
    · exact congrArg (fun k : B₁ →g G => k ⟨x, hx⟩) h1'
    · have e := congrArg (fun k : B₁ →g G => k (φ.symm ⟨x, hx⟩)) h2'
      simpa [res₂] using e
  have anti : ∀ x y : W, G.Adj x y → G.Adj y x → False := by
    intro x y hxy hyx
    by_cases e : x = y
    · subst e; exact hG.1 _ hxy
    · exact ((hG.2 _ _ e).mp hxy) hyx
  have two : 2 * Fintype.card P ≤ B₁.homCount G ^ 2 := by
    have hle : Fintype.card (P ⊕ P) ≤ Fintype.card ((B₁ →g G) × (B₁ →g G)) := by
      refine Fintype.card_le_of_injective (Sum.elim (fun p => p.1) (fun p => p.1.swap)) ?_
      rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) e <;>
        simp only [Sum.elim_inl, Sum.elim_inr] at e
      · subst e; rfl
      · subst e; exact (anti _ _ ha hb).elim
      · subst e; exact (anti _ _ ha hb).elim
      · have e' := congrArg Prod.swap e
        simp only [Prod.swap_swap] at e'
        subst e'; rfl
    rw [Fintype.card_sum, Fintype.card_prod] at hle
    have : Fintype.card (B₁ →g G) = B₁.homCount G := rfl
    rw [this] at hle
    nlinarith [hle]
  calc 2 * D.homCount G ≤ 2 * Fintype.card P :=
        Nat.mul_le_mul_left _ (Fintype.card_le_of_injective encode inj)
    _ ≤ _ := two

/-- Orient a mirror tree: `S₁` by `B₁`, `S₂` by its copy, and `r₁ → r₂`. -/
lemma assemble_mirror {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    (S₁ S₂ : Set V) (r₁ r₂ : V) (hr₁ : r₁ ∈ S₁) (hr₂ : r₂ ∈ S₂)
    (disj : ∀ x, x ∈ S₁ → x ∉ S₂) (cover : ∀ x, x ∈ S₁ ∨ x ∈ S₂) (a : T.Adj r₁ r₂)
    (cl : ∀ x y, T.Adj x y → x ∈ S₁ → y ∉ S₁ → x = r₁ ∧ y = r₂)
    (φ : S₁ ≃ S₂) (hφ : ∀ a b : S₁, T.Adj a b ↔ T.Adj (φ a) (φ b))
    (B₁ : Digraph S₁) (hB₁ : B₁.IsOrientation (T.induce S₁)) :
    ∃ D : Digraph V, D.IsOrientation T ∧ D.Adj r₁ r₂ ∧
      (∀ a b : S₁, B₁.Adj a b → D.Adj a b) ∧ (∀ a b : S₁, B₁.Adj a b → D.Adj (φ a) (φ b)) := by
  classical
  have r₁₂ : r₁ ≠ r₂ := fun e => disj r₁ hr₁ (e ▸ hr₂)
  have r₂₁ : r₂ ∉ S₁ := fun h => disj r₂ h hr₂
  have r₁₂' : r₁ ∉ S₂ := disj r₁ hr₁
  have hφ' : ∀ x y : S₂, T.Adj x y ↔ T.Adj (φ.symm x) (φ.symm y) := by
    intro x y
    have := hφ (φ.symm x) (φ.symm y)
    simp only [Equiv.apply_symm_apply] at this
    exact this.symm
  let D : Digraph V := ⟨fun x y =>
    if h₁ : x ∈ S₁ ∧ y ∈ S₁ then B₁.Adj ⟨x, h₁.1⟩ ⟨y, h₁.2⟩
    else if h₂ : x ∈ S₂ ∧ y ∈ S₂ then B₁.Adj (φ.symm ⟨x, h₂.1⟩) (φ.symm ⟨y, h₂.2⟩)
    else x = r₁ ∧ y = r₂⟩
  have gate : D.Adj r₁ r₂ := by
    have n1 : ¬ (r₁ ∈ S₁ ∧ r₂ ∈ S₁) := fun h => r₂₁ h.2
    have n2 : ¬ (r₁ ∈ S₂ ∧ r₂ ∈ S₂) := fun h => r₁₂' h.1
    show (if h : _ then _ else _)
    rw [dif_neg n1, dif_neg n2]
    exact ⟨rfl, rfl⟩
  have gate' : ¬ D.Adj r₂ r₁ := by
    have n1 : ¬ (r₂ ∈ S₁ ∧ r₁ ∈ S₁) := fun h => r₂₁ h.1
    have n2 : ¬ (r₂ ∈ S₂ ∧ r₁ ∈ S₂) := fun h => r₁₂' h.2
    show ¬ (if h : _ then _ else _)
    rw [dif_neg n1, dif_neg n2]
    exact fun h => r₁₂ h.1.symm
  have in₁ : ∀ x y (hx : x ∈ S₁) (hy : y ∈ S₁), D.Adj x y ↔ B₁.Adj ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hx hy
    show (if h : _ then _ else _) ↔ _
    rw [dif_pos ⟨hx, hy⟩]
  have in₂ : ∀ x y (hx : x ∈ S₂) (hy : y ∈ S₂),
      D.Adj x y ↔ B₁.Adj (φ.symm ⟨x, hx⟩) (φ.symm ⟨y, hy⟩) := by
    intro x y hx hy
    have n1 : ¬ (x ∈ S₁ ∧ y ∈ S₁) := fun h => disj x h.1 hx
    show (if h : _ then _ else _) ↔ _
    rw [dif_neg n1, dif_pos ⟨hx, hy⟩]
  refine ⟨D, ⟨?_, ?_⟩, gate, ?_, ?_⟩
  · intro x y h
    by_cases h₁ : x ∈ S₁ ∧ y ∈ S₁
    · exact hB₁.1 _ _ ((in₁ x y h₁.1 h₁.2).mp h)
    by_cases h₂ : x ∈ S₂ ∧ y ∈ S₂
    · exact (hφ' ⟨x, h₂.1⟩ ⟨y, h₂.2⟩).mpr (hB₁.1 _ _ ((in₂ x y h₂.1 h₂.2).mp h))
    have hD : x = r₁ ∧ y = r₂ := by
      have := h
      change (if h : _ then _ else _) at this
      rwa [dif_neg h₁, dif_neg h₂] at this
    obtain ⟨rfl, rfl⟩ := hD
    exact a
  · intro x y hxy
    by_cases hx₁ : x ∈ S₁ <;> by_cases hy₁ : y ∈ S₁
    · rw [in₁ x y hx₁ hy₁, in₁ y x hy₁ hx₁]
      exact hB₁.2 ⟨x, hx₁⟩ ⟨y, hy₁⟩ hxy
    · obtain ⟨rfl, rfl⟩ := cl x y hxy hx₁ hy₁
      exact ⟨fun _ => gate', fun _ => gate⟩
    · obtain ⟨rfl, rfl⟩ := cl y x hxy.symm hy₁ hx₁
      exact ⟨fun h => absurd h gate', fun h => absurd gate h⟩
    · have hx₂ := (cover x).resolve_left hx₁
      have hy₂ := (cover y).resolve_left hy₁
      rw [in₂ x y hx₂ hy₂, in₂ y x hy₂ hx₂]
      exact hB₁.2 _ _ ((hφ' ⟨x, hx₂⟩ ⟨y, hy₂⟩).mp hxy)
  · intro a b h
    exact (in₁ a b a.2 b.2).mpr (by simpa using h)
  · intro a b h
    refine (in₂ _ _ (φ a).2 (φ b).2).mpr ?_
    simpa using h

theorem prune_induction (caterpillars : H1) (spiders : H2) (oddTrees : H3) (core : H4) (n : ℕ) :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
    Fintype.card V = n → T.IsTree → ∃ D : Digraph V, D.IsOrientation T ∧
      ∀ {W : Type} [Fintype W] [DecidableEq W] [Nonempty W] (G : Digraph W)
        [DecidableRel G.Adj], G.IsTournament →
        D.homDensity G ≤ (1 / 2 : ℝ) ^ T.edgeFinset.card := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ _ T _ hn ht
    by_cases twin : ∃ (c r₁ r₂ : V) (S₁ S₂ : Set V) (φ : S₁ ≃ S₂), r₁ ∈ S₁ ∧ r₂ ∈ S₂ ∧
        c ∉ S₁ ∧ c ∉ S₂ ∧ (∀ x, x ∈ S₁ → x ∉ S₂) ∧ T.Adj c r₁ ∧ T.Adj c r₂ ∧
        (∀ x y, T.Adj x y → x ∈ S₁ → y ∉ S₁ → x = r₁ ∧ y = c) ∧
        (∀ x y, T.Adj x y → x ∈ S₂ → y ∉ S₂ → x = r₂ ∧ y = c) ∧
        (∀ a b : S₁, T.Adj a b ↔ T.Adj (φ a) (φ b)) ∧ ∀ h : r₁ ∈ S₁, ((φ ⟨r₁, h⟩ : S₂) : V) = r₂
    · obtain ⟨c, r₁, r₂, S₁, S₂, φ, hr₁, hr₂, hc₁, hc₂, disj, a₁, a₂, cl₁, cl₂, hφ, hφr⟩ := twin
      let K : Set V := (S₁ ∪ S₂)ᶜ
      have hcK : c ∈ K := by simp [K, hc₁, hc₂]
      -- the two pieces are trees
      have treeK : (T.induce K).IsTree := by
        refine induce_isTree_of_gate ht K c hcK ?_
        intro x y hxy hx hy
        simp only [K, Set.mem_compl_iff, Set.mem_union, not_or, not_and, not_not] at hx hy
        by_cases hy₁ : y ∈ S₁
        · exact (cl₁ y x hxy.symm hy₁ hx.1).2
        · exact (cl₂ y x hxy.symm (hy hy₁) hx.2).2
      have tree₁ : (T.induce S₁).IsTree :=
        induce_isTree_of_gate ht S₁ r₁ hr₁ fun x y hxy hx hy => (cl₁ x y hxy hx hy).1
      -- cardinalities
      have card₁₂ : Fintype.card S₁ = Fintype.card S₂ := Fintype.card_congr φ
      have cardV : Fintype.card V = Fintype.card K + Fintype.card S₁ + Fintype.card S₂ := by
        have e1 := Fintype.card_congr (Equiv.sumCompl (fun x : V => x ∈ S₁ ∪ S₂))
        have e2 := Fintype.card_congr (Equiv.Set.union (Set.disjoint_left.mpr disj))
        rw [Fintype.card_sum] at e1 e2
        have : Fintype.card {x // ¬ x ∈ S₁ ∪ S₂} = Fintype.card K := rfl
        have h' : Fintype.card {x // x ∈ S₁ ∪ S₂} = Fintype.card (S₁ ∪ S₂ : Set V) := rfl
        omega
      have pos₁ : 0 < Fintype.card S₁ := Fintype.card_pos_iff.mpr ⟨⟨r₁, hr₁⟩⟩
      have edgesT := ht.card_edgeFinset
      have edgesK := treeK.card_edgeFinset
      have edges₁ := tree₁.card_edgeFinset
      have hedges : T.edgeFinset.card =
          (T.induce K).edgeFinset.card + 2 * (T.induce S₁).edgeFinset.card + 2 := by omega
      obtain ⟨B, hB, boundB⟩ := ih (Fintype.card K) (by omega) (T.induce K) rfl treeK
      obtain ⟨B₁, hB₁, bound₁⟩ := ih (Fintype.card S₁) (by omega) (T.induce S₁) rfl tree₁
      obtain ⟨D, hD, g₁, g₂, sK, s₁, s₂⟩ :=
        assemble T S₁ S₂ c r₁ r₂ hr₁ hr₂ hc₁ hc₂ disj a₁ a₂ cl₁ cl₂ φ hφ B hB B₁ hB₁
      refine ⟨D, hD, ?_⟩
      intro W _ _ _ G _ hG
      have cover : ∀ x, x ∈ K ∨ x ∈ S₁ ∨ x ∈ S₂ := by
        intro x
        by_cases h₁ : x ∈ S₁
        · exact Or.inr (Or.inl h₁)
        by_cases h₂ : x ∈ S₂
        · exact Or.inr (Or.inr h₂)
        exact Or.inl (by simp [K, h₁, h₂])
      have hc := count_twin K S₁ S₂ c r₁ r₂ hcK hr₁ cover φ (hφr hr₁) D B B₁ G hG g₁ g₂
        sK s₁ s₂
      have hpK := boundB G hG
      have hp₁ := bound₁ G hG
      unfold Digraph.homDensity at hpK hp₁ ⊢
      have hpos : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
      set N : ℝ := (Fintype.card W : ℝ)
      set eK := (T.induce K).edgeFinset.card
      set e₁ := (T.induce S₁).edgeFinset.card
      have hBK : (B.homCount G : ℝ) ≤ (1 / 2 : ℝ) ^ eK * N ^ Fintype.card K :=
        (div_le_iff₀ (pow_pos hpos _)).mp hpK
      have hB1 : (B₁.homCount G : ℝ) ≤ (1 / 2 : ℝ) ^ e₁ * N ^ Fintype.card S₁ :=
        (div_le_iff₀ (pow_pos hpos _)).mp hp₁
      have hc0 : 4 * D.homCount G ≤ B.homCount G * B₁.homCount G ^ 2 := by
        convert hc using 3
      have hc' : 4 * (D.homCount G : ℝ) ≤ (B.homCount G : ℝ) * (B₁.homCount G : ℝ) ^ 2 := by
        exact_mod_cast hc0
      have hsq : (B₁.homCount G : ℝ) ^ 2 ≤ ((1 / 2 : ℝ) ^ e₁ * N ^ Fintype.card S₁) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hB1 2
      have hprod : (B.homCount G : ℝ) * (B₁.homCount G : ℝ) ^ 2 ≤
          ((1 / 2 : ℝ) ^ eK * N ^ Fintype.card K) * ((1 / 2 : ℝ) ^ e₁ * N ^ Fintype.card S₁) ^ 2 :=
        mul_le_mul hBK hsq (by positivity) (by positivity)
      apply (div_le_iff₀ (pow_pos hpos _)).mpr
      rw [hedges, cardV, ← card₁₂]
      have target : ((1 / 2 : ℝ) ^ eK * N ^ Fintype.card K) *
          ((1 / 2 : ℝ) ^ e₁ * N ^ Fintype.card S₁) ^ 2 / 4 =
          (1 / 2 : ℝ) ^ (eK + 2 * e₁ + 2) * N ^ (Fintype.card K + Fintype.card S₁ + Fintype.card S₁) := by
        ring
      rw [← target]
      linarith
    · by_cases mirror : ∃ (r₁ r₂ : V) (S₁ S₂ : Set V) (φ : S₁ ≃ S₂), r₁ ∈ S₁ ∧ r₂ ∈ S₂ ∧
          (∀ x, x ∈ S₁ → x ∉ S₂) ∧ (∀ x, x ∈ S₁ ∨ x ∈ S₂) ∧ T.Adj r₁ r₂ ∧
          (∀ x y, T.Adj x y → x ∈ S₁ → y ∉ S₁ → x = r₁ ∧ y = r₂) ∧
          (∀ a b : S₁, T.Adj a b ↔ T.Adj (φ a) (φ b)) ∧ ∀ h : r₁ ∈ S₁, ((φ ⟨r₁, h⟩ : S₂) : V) = r₂
      · obtain ⟨r₁, r₂, S₁, S₂, φ, hr₁, hr₂, disj, cover, a, cl, hφ, hφr⟩ := mirror
        have tree₁ : (T.induce S₁).IsTree :=
          induce_isTree_of_gate ht S₁ r₁ hr₁ fun x y hxy hx hy => (cl x y hxy hx hy).1
        have card₁₂ : Fintype.card S₁ = Fintype.card S₂ := Fintype.card_congr φ
        have cardV : Fintype.card V = Fintype.card S₁ + Fintype.card S₂ := by
          have e1 := Fintype.card_congr (Equiv.sumCompl (fun x : V => x ∈ S₁))
          rw [Fintype.card_sum] at e1
          have e2 : Fintype.card {x // ¬ x ∈ S₁} = Fintype.card S₂ :=
            Fintype.card_congr (Equiv.subtypeEquivRight fun x =>
              ⟨fun h => (cover x).resolve_left h, fun h h' => disj x h' h⟩)
          have h' : Fintype.card {x // x ∈ S₁} = Fintype.card S₁ := rfl
          omega
        have pos₁ : 0 < Fintype.card S₁ := Fintype.card_pos_iff.mpr ⟨⟨r₁, hr₁⟩⟩
        have edgesT := ht.card_edgeFinset
        have edges₁ := tree₁.card_edgeFinset
        have hedges : T.edgeFinset.card = 2 * (T.induce S₁).edgeFinset.card + 1 := by omega
        obtain ⟨B₁, hB₁, bound₁⟩ := ih (Fintype.card S₁) (by omega) (T.induce S₁) rfl tree₁
        obtain ⟨D, hD, g, s₁, s₂⟩ :=
          assemble_mirror T S₁ S₂ r₁ r₂ hr₁ hr₂ disj cover a cl φ hφ B₁ hB₁
        refine ⟨D, hD, ?_⟩
        intro W _ _ _ G _ hG
        have hc := count_mirror S₁ S₂ r₁ r₂ hr₁ cover φ (hφr hr₁) D B₁ G hG g s₁ s₂
        have hp₁ := bound₁ G hG
        unfold Digraph.homDensity at hp₁ ⊢
        have hpos : (0 : ℝ) < Fintype.card W := by exact_mod_cast Fintype.card_pos
        set N : ℝ := (Fintype.card W : ℝ)
        set e₁ := (T.induce S₁).edgeFinset.card
        have hB1 : (B₁.homCount G : ℝ) ≤ (1 / 2 : ℝ) ^ e₁ * N ^ Fintype.card S₁ :=
          (div_le_iff₀ (pow_pos hpos _)).mp hp₁
        have hc0 : 2 * D.homCount G ≤ B₁.homCount G ^ 2 := by convert hc using 3
        have hc' : 2 * (D.homCount G : ℝ) ≤ (B₁.homCount G : ℝ) ^ 2 := by exact_mod_cast hc0
        have hsq : (B₁.homCount G : ℝ) ^ 2 ≤ ((1 / 2 : ℝ) ^ e₁ * N ^ Fintype.card S₁) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hB1 2
        apply (div_le_iff₀ (pow_pos hpos _)).mpr
        rw [hedges, cardV, ← card₁₂]
        have target : ((1 / 2 : ℝ) ^ e₁ * N ^ Fintype.card S₁) ^ 2 / 2 =
            (1 / 2 : ℝ) ^ (2 * e₁ + 1) * N ^ (Fintype.card S₁ + Fintype.card S₁) := by
          ring
        rw [← target]
        linarith
      · by_cases cat : ∀ v : V, (univ.filter (fun w => T.Adj v w ∧ 2 ≤ T.degree w)).card ≤ 2
        · exact caterpillars T ht cat
        by_cases spi : ∃ c : V, T.degree c = 3 ∧ ∀ v, v ≠ c → T.degree v ≤ 2
        · exact spiders T ht spi
        by_cases odd : (univ.filter (fun v => Even (T.degree v))).card ≤ 1
        · exact oddTrees T ht odd
        push Not at cat odd
        exact core T ht twin mirror cat spi odd

theorem main : H1 → H2 → H3 → H4 → type_of% @SidorenkoConjecture.tournament_anti_sidorenko_trees_conjecture := by
  classical
  intro caterpillars spiders oddTrees core V _ _ T _ ht
  let e := Fintype.equivFin V
  let K := T.comap e.symm
  let iso : SimpleGraph.Iso T K := { toEquiv := e, map_rel_iff' := by intro x y; simp [K] }
  have kt := iso.isTree_iff.mp ht
  obtain ⟨B, hB, bound⟩ := prune_induction caterpillars spiders oddTrees core _ K rfl kt
  let D : Digraph V := ⟨fun x y => B.Adj (e x) (e y)⟩
  refine ⟨D, ⟨?_, ?_⟩, ?_⟩
  · intro x y h
    exact iso.map_rel_iff.mp (hB.1 _ _ h)
  · intro x y h
    exact hB.2 _ _ (iso.map_rel_iff.mpr h)
  · intro W _ _ _ G _ hG
    let q := Fintype.equivFin W
    let J : Digraph (Fin (Fintype.card W)) := ⟨fun i j => G.Adj (q.symm i) (q.symm j)⟩
    have jt : J.IsTournament := ⟨fun i => hG.1 _, fun i j hij =>
      hG.2 _ _ (fun h => hij (q.symm.injective h))⟩
    have : Nonempty (Fin (Fintype.card W)) := Nonempty.map q inferInstance
    have hj := bound J jt
    let encode (f : D →g G) : B →g J :=
      ⟨fun i => q (f (e.symm i)), fun {i j} hij => by
        change G.Adj (q.symm (q _)) (q.symm (q _))
        simp only [Equiv.symm_apply_apply]
        apply f.map_adj'
        simpa [D] using hij⟩
    have hinj : Function.Injective encode := by
      intro f g h
      have heq : f.toFun = g.toFun := by
        funext x
        have he := congrArg (fun k : B →g J => k (e x)) h
        apply q.injective
        simpa [encode] using he
      cases f
      cases g
      congr
    have hcount : D.homCount G ≤ B.homCount J := Fintype.card_le_of_injective encode hinj
    have edges := iso.card_edgeFinset_eq
    rw [Digraph.homDensity] at hj ⊢
    simp only [Fintype.card_fin] at hj
    rw [edges]
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hcount) (by positivity)).trans hj

end OMA.R_SidorenkoConjecture_tournament_anti_sidorenko_trees_conjecture_R4
