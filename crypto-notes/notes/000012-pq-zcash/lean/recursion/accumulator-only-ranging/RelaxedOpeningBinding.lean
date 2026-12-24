import Mathlib
/-! Binding of relaxed openings through one and two levels, the subtraction step, and two counts of bad
challenges, over any commutative ring. -/
namespace RelaxedBinding
variable {R S : Type*} [CommRing R] [CommRing S]

/-- a size function on an R-module; only the triangle inequality is used -/
structure Size (M : Type*) [AddCommGroup M] where
  nm : M → ℝ
  nonneg : ∀ x, 0 ≤ nm x
  sub_le : ∀ x y, nm (x - y) ≤ nm x + nm y

/-- operator bound of a ring element -/
def OpLe {M : Type*} [AddCommGroup M] [Module R M] (n : Size M) (c : R) (τ : ℝ) : Prop :=
  ∀ x, n.nm (c • x) ≤ τ * n.nm x

/-- challenges with op ≤ T have differences with op ≤ 2T -/
theorem opLe_sub {M : Type*} [AddCommGroup M] [Module R M] (n : Size M) {c c' : R} {T : ℝ}
    (h : OpLe n c T) (h' : OpLe n c' T) : OpLe n (c - c') (2 * T) := fun x => by
  rw [sub_smul]; have := n.sub_le (c • x) (c' • x); have := h x; have := h' x; linarith

/-- x is a solution of (Module-)SIS for A: nonzero over R, in the kernel, short. The theorems below name
the solution that they give. That some solution exists is true of any compressing A and says nothing. -/
def IsSol {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (A : M →ₗ[R] N) (n : Size M) (β : ℝ) (x : M) : Prop := x ≠ 0 ∧ A x = 0 ∧ n.nm x ≤ β

lemma cross {M : Type*} [AddCommGroup M] [Module R M] (n : Size M) {c c' : R} {τ b : ℝ}
    (hτ : 0 ≤ τ) (h : OpLe n c τ) (h' : OpLe n c' τ) {x x' : M} (hx : n.nm x ≤ b)
    (hx' : n.nm x' ≤ b) : n.nm (c' • x - c • x') ≤ 2 * τ * b := by
  have := n.sub_le (c' • x) (c • x'); have := h x'; have := h' x
  have := mul_le_mul_of_nonneg_left hx hτ; have := mul_le_mul_of_nonneg_left hx' hτ
  linarith

/-- v is the view ρ(zb)/ρ(cb) through ρ : R → S (for example S a quotient of R, or S = R_q) -/
def IsView {ι : Type*} (ρ : R →+* S) (zb : ι → R) (cb : R) (v : ι → S) : Prop :=
  ∀ k, ρ cb * v k = ρ (zb k)

theorem view_exists {ι : Type*} (ρ : R →+* S) (zb : ι → R) {cb : R} (hu : IsUnit (ρ cb)) :
    ∃! v, IsView ρ zb cb v := by
  obtain ⟨u, hu⟩ := hu
  refine ⟨fun k => ↑u⁻¹ * ρ (zb k), fun k => by rw [← hu]; simp, fun v hv => ?_⟩
  funext k; rw [← hv k, ← hu]; simp

lemma view_eq {ι : Type*} (ρ : R →+* S) {zb zb' : ι → R} {cb cb' : R} {v v' : ι → S}
    (hu : IsUnit (ρ cb)) (hu' : IsUnit (ρ cb')) (hv : IsView ρ zb cb v)
    (hv' : IsView ρ zb' cb' v') (h : cb' • zb - cb • zb' = 0) : v = v' := by
  funext k
  have hk := congrArg ρ (congrFun h k)
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul, Pi.zero_apply,
    map_zero, ← hv k, ← hv' k] at hk
  apply (hu.mul hu').mul_left_cancel
  linear_combination hk

section
variable {ι Mt N N' : Type*} [AddCommGroup Mt] [Module R Mt] [AddCommGroup N] [Module R N]
  [AddCommGroup N'] [Module R N']

/-- Lemma 8(b) over any ring.  N, N' are the mod-q, mod-q' targets seen as R-modules. -/
theorem two_level_bind (ρ : R →+* S) (A : (ι → R) →ₗ[R] N) (G : Mt →ₗ[R] N) (A' : Mt →ₗ[R] N')
    (n : Size (ι → R)) (n' : Size Mt) (T B B' : ℝ) (hT : 0 ≤ T) (C' : N')
    (tb tb' : Mt) (zb zb' : ι → R) (cb cb' : R) (v v' : ι → S)
    (o1 : A' tb = cb • C') (o2 : A zb = G tb) (o3 : n'.nm tb ≤ 2 * B') (o4 : n.nm zb ≤ 2 * B)
    (p1 : A' tb' = cb' • C') (p2 : A zb' = G tb') (p3 : n'.nm tb' ≤ 2 * B')
    (p4 : n.nm zb' ≤ 2 * B)
    (c1 : OpLe n cb (2 * T)) (c2 : OpLe n cb' (2 * T)) (c3 : OpLe n' cb (2 * T))
    (c4 : OpLe n' cb' (2 * T)) (hu : IsUnit (ρ cb)) (hu' : IsUnit (ρ cb'))
    (hv : IsView ρ zb cb v) (hv' : IsView ρ zb' cb' v') (hne : v ≠ v') :
    IsSol A' n' (8 * T * B') (cb' • tb - cb • tb') ∨ IsSol A n (8 * T * B) (cb' • zb - cb • zb') := by
  by_cases h : cb' • tb - cb • tb' = 0
  · right
    refine ⟨fun h0 => hne (view_eq ρ hu hu' hv hv' h0), ?_, ?_⟩
    · have := congrArg G h
      simpa [o2, p2] using this
    · have := cross n (by linarith) c1 c2 o4 p4; linarith
  · left
    refine ⟨h, ?_, ?_⟩
    · simp [o1, p1, smul_smul, mul_comm]
    · have := cross n' (by linarith) c3 c4 o3 p3; linarith

/-- relaxed opening (zb, cb) of C: cb in Δ (differences, or 1), |zb| ≤ β -/
def RelOpen (A : (ι → R) →ₗ[R] N) (n : Size (ι → R)) (Δ : Set R) (β : ℝ) (C : N)
    (zb : ι → R) (cb : R) : Prop := cb ∈ Δ ∧ A zb = cb • C ∧ n.nm zb ≤ β

/-- Lemma 6(b): two openings of one commitment have one view, or their cross product is a solution of size 2 τ β -/
theorem bind_single (ρ : R →+* S) (A : (ι → R) →ₗ[R] N) (n : Size (ι → R)) (Δ : Set R)
    (τ β : ℝ) (hτ : 0 ≤ τ) (hop : ∀ c ∈ Δ, OpLe n c τ) (hu : ∀ c ∈ Δ, IsUnit (ρ c)) {C : N}
    {zb zb' : ι → R} {cb cb' : R} {v v' : ι → S} (o : RelOpen A n Δ β C zb cb)
    (o' : RelOpen A n Δ β C zb' cb') (hv : IsView ρ zb cb v) (hv' : IsView ρ zb' cb' v') :
    v = v' ∨ IsSol A n (2 * τ * β) (cb' • zb - cb • zb') := by
  by_cases h : cb' • zb - cb • zb' = 0
  · exact Or.inl (view_eq ρ (hu _ o.1) (hu _ o'.1) hv hv' h)
  · exact Or.inr ⟨h, by simp [o.2.1, o'.2.1, smul_smul, mul_comm],
      cross n hτ (hop _ o.1) (hop _ o'.1) o.2.2 o'.2.2⟩

/-- Proposition 7, first step. A family of openings (zb j, cb j) of commitments C j, with views v j; exact
openings are those with cb j = 1. Either two members open the same commitment and their cross product is a
solution, or the view depends only on the commitment. -/
theorem one_view {J : Type*} (ρ : R →+* S) (A : (ι → R) →ₗ[R] N) (n : Size (ι → R)) (Δ : Set R)
    (τ β : ℝ) (hτ : 0 ≤ τ) (hop : ∀ c ∈ Δ, OpLe n c τ) (hu : ∀ c ∈ Δ, IsUnit (ρ c))
    (C : J → N) (zb : J → ι → R) (cb : J → R) (v : J → ι → S)
    (o : ∀ j, RelOpen A n Δ β (C j) (zb j) (cb j)) (hv : ∀ j, IsView ρ (zb j) (cb j) (v j)) :
    (∃ j j', C j = C j' ∧ IsSol A n (2 * τ * β) (cb j' • zb j - cb j • zb j')) ∨
      ∃ view : N → ι → S, ∀ j, view (C j) = v j := by
  classical
  by_cases hS : ∃ j j', C j = C j' ∧ IsSol A n (2 * τ * β) (cb j' • zb j - cb j • zb j')
  · exact Or.inl hS
  refine Or.inr ⟨fun D => if h : ∃ j, C j = D then v h.choose else 0, fun j => ?_⟩
  have ex : ∃ j', C j' = C j := ⟨j, rfl⟩
  simp only [dif_pos ex]
  have e := ex.choose_spec
  generalize ex.choose = j' at e ⊢
  exact (bind_single ρ A n Δ τ β hτ hop hu (e ▸ o j') (o j) (hv j') (hv j)).resolve_right
    fun h => hS ⟨_, _, e, h⟩

/-- Two runs open the same page commitments D j. They read the same value from the views of the pages, for
any reading val, or the two openings of some page give a solution. -/
theorem common_pages {π W : Type*} (ρ : R →+* S) (A : (ι → R) →ₗ[R] N) (n : Size (ι → R))
    (Δ : Set R) (τ β : ℝ) (hτ : 0 ≤ τ) (hop : ∀ c ∈ Δ, OpLe n c τ) (hu : ∀ c ∈ Δ, IsUnit (ρ c))
    (D : π → N) (val : (π → ι → S) → W) (zb zb' : π → ι → R) (cb cb' : π → R) (v v' : π → ι → S)
    (h : ∀ j, RelOpen A n Δ β (D j) (zb j) (cb j) ∧ IsView ρ (zb j) (cb j) (v j))
    (h' : ∀ j, RelOpen A n Δ β (D j) (zb' j) (cb' j) ∧ IsView ρ (zb' j) (cb' j) (v' j)) :
    val v = val v' ∨ ∃ j, IsSol A n (2 * τ * β) (cb' j • zb j - cb j • zb' j) := by
  by_cases hS : ∃ j, IsSol A n (2 * τ * β) (cb' j • zb j - cb j • zb' j)
  · exact Or.inr hS
  left; congr 1; funext j
  exact (bind_single ρ A n Δ τ β hτ hop hu (h j).1 (h' j).1 (h j).2 (h' j).2).resolve_right
    fun e => hS ⟨j, e⟩

lemma sum_diff {κ M : Type*} [Fintype κ] [DecidableEq κ] {P : Type*} [CommRing P]
    [AddCommGroup M] [Module P M] (c c' : κ → P) (i : κ) (h : ∀ j, j ≠ i → c j = c' j)
    (C : κ → M) : ∑ j, c j • C j - ∑ j, c' j • C j = (c i - c' i) • C i := by
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · rw [sub_smul]
  · intro j _ hj; rw [h j hj, sub_self]
  · simp

variable {κ V : Type*} [Fintype κ] [DecidableEq κ] [AddCommGroup V] [Module S V]

/-- an accepted run of one step: z in the tested range, the commitment equation, and a linear claim read
through ρ. C0, y0 collect the terms that take no challenge. -/
structure Run (ρ : R →+* S) (A : (ι → R) →ₗ[R] N) (L : (ι → S) →ₗ[S] V) (Range : Set (ι → R))
    (C0 : N) (y0 : V) (C : κ → N) (y : κ → V) where
  c : κ → R
  z : ι → R
  short : z ∈ Range
  com : A z = C0 + ∑ j, c j • C j
  claim : L (fun k => ρ (z k)) = y0 + ∑ j, ρ (c j) • y j

/-- the run of an honest prover, whose combination of the columns s j falls in the range -/
def honestRun (ρ : R →+* S) (A : (ι → R) →ₗ[R] N) (L : (ι → S) →ₗ[S] V) (Range : Set (ι → R))
    (s : κ → ι → R) (c : κ → R) (h : ∑ j, c j • s j ∈ Range) :
    Run ρ A L Range 0 0 (fun j => A (s j)) (fun j => L fun k => ρ (s j k)) where
  c := c
  z := ∑ j, c j • s j
  short := h
  com := by simp
  claim := by
    simp only [zero_add, ← map_smul, ← map_sum]; congr 1; funext k; simp

/-- Subtraction: two runs that differ only in challenge i give an opening of C_i, whatever C_i is, and its
view has the value y_i. β bounds the differences of two vectors in the range. -/
theorem subtract {ρ : R →+* S} {A : (ι → R) →ₗ[R] N} {L : (ι → S) →ₗ[S] V} {n : Size (ι → R)}
    {Range : Set (ι → R)} {Δ : Set R} {β : ℝ} {C0 : N} {y0 : V} {C : κ → N} {y : κ → V}
    (hβ : ∀ z ∈ Range, ∀ z' ∈ Range, n.nm (z - z') ≤ β) (hu : ∀ d ∈ Δ, IsUnit (ρ d))
    (r r' : Run ρ A L Range C0 y0 C y) (i : κ)
    (hd : r.c i - r'.c i ∈ Δ) (hj : ∀ j, j ≠ i → r.c j = r'.c j) :
    RelOpen A n Δ β (C i) (r.z - r'.z) (r.c i - r'.c i) ∧
    ∀ v, IsView ρ (r.z - r'.z) (r.c i - r'.c i) v → L v = y i := by
  refine ⟨⟨hd, ?_, hβ _ r.short _ r'.short⟩, fun v hv => ?_⟩
  · rw [map_sub, r.com, r'.com, add_sub_add_left_eq_sub, sum_diff _ _ i hj]
  · have e : ρ (r.c i - r'.c i) • v = (fun k => ρ (r.z k)) - (fun k => ρ (r'.z k)) := by
      funext k; simpa using hv k
    have e2 := congrArg L e
    rw [map_smul, map_sub L, r.claim, r'.claim, add_sub_add_left_eq_sub,
      sum_diff (fun j => ρ (r.c j)) (fun j => ρ (r'.c j)) i (fun j h => by simp [hj j h]),
      ← map_sub] at e2
    exact (hu _ hd).smul_left_cancel.mp e2

/-- Subtraction through two levels: two valid seals that differ only in challenge i give the opening of
two_level_bind, and its view has the value y_i. -/
theorem subtract_tower (ρ : R →+* S) (A : (ι → R) →ₗ[R] N) (G : Mt →ₗ[R] N) (A' : Mt →ₗ[R] N')
    (L : (ι → S) →ₗ[S] V) (n : Size (ι → R)) (n' : Size Mt) (B B' : ℝ) (C' : κ → N') (y : κ → V)
    (c c' : κ → R) (i : κ) (hj : ∀ j, j ≠ i → c j = c' j) (hu : IsUnit (ρ (c i - c' i)))
    (z z' : ι → R) (t t' : Mt)
    (h1 : A' t = ∑ j, c j • C' j) (h2 : A z = G t) (h3 : n'.nm t ≤ B') (h4 : n.nm z ≤ B)
    (h5 : L (fun k => ρ (z k)) = ∑ j, ρ (c j) • y j)
    (k1 : A' t' = ∑ j, c' j • C' j) (k2 : A z' = G t') (k3 : n'.nm t' ≤ B') (k4 : n.nm z' ≤ B)
    (k5 : L (fun k => ρ (z' k)) = ∑ j, ρ (c' j) • y j) :
    A' (t - t') = (c i - c' i) • C' i ∧ A (z - z') = G (t - t') ∧
      n'.nm (t - t') ≤ 2 * B' ∧ n.nm (z - z') ≤ 2 * B ∧
      ∀ v, IsView ρ (z - z') (c i - c' i) v → L v = y i := by
  refine ⟨by rw [map_sub, h1, k1, sum_diff _ _ i hj], by rw [map_sub, map_sub, h2, k2], ?_, ?_,
    fun v hv => ?_⟩
  · have := n'.sub_le t t'; linarith
  · have := n.sub_le z z'; linarith
  · have e : ρ (c i - c' i) • v = (fun k => ρ (z k)) - (fun k => ρ (z' k)) := by
      funext k; simpa using hv k
    have e2 := congrArg L e
    rw [map_smul, map_sub L, h5, k5,
      sum_diff (fun j => ρ (c j)) (fun j => ρ (c' j)) i (fun j h => by simp [hj j h]), ← map_sub] at e2
    exact hu.smul_left_cancel.mp e2
end

/-! ### Counting over the challenge cube -/
section Count
open Finset
variable {κ Ch : Type*} [Fintype κ] [DecidableEq κ] [Fintype Ch] [DecidableEq Ch]

omit [DecidableEq Ch] in
lemma one_per_line (B : Finset (κ → Ch)) (i : κ)
    (h : ∀ c ∈ B, ∀ c' ∈ B, (∀ j, j ≠ i → c j = c' j) → c i = c' i) :
    B.card * Fintype.card Ch ≤ Fintype.card (κ → Ch) := by
  rw [← card_univ (α := Ch), ← card_product, ← card_univ]
  refine card_le_card_of_injOn (fun p => Function.update p.1 i p.2) (fun _ _ => mem_univ _) ?_
  rintro ⟨c, a⟩ hc ⟨c', a'⟩ hc' e
  have e' : Function.update c i a = Function.update c' i a' := e
  have off : ∀ j, j ≠ i → c j = c' j := fun j hj => by
    simpa [Function.update_of_ne hj] using congrFun e' j
  have hi := h c (mem_product.mp hc).1 c' (mem_product.mp hc').1 off
  refine Prod.ext (funext fun j => ?_) (by simpa using congrFun e' i)
  by_cases hj : j = i
  · rw [hj]; exact hi
  · exact off j hj

/-- knowledge error k/|C|: accepted points without a full star are at most a k/|C| fraction -/
theorem star_count (U : Finset (κ → Ch)) :
    (U.filter fun c => ∃ i, ∀ a, a ≠ c i → Function.update c i a ∉ U).card * Fintype.card Ch
      ≤ Fintype.card κ * Fintype.card (κ → Ch) := by
  have sub : (U.filter fun c => ∃ i, ∀ a, a ≠ c i → Function.update c i a ∉ U) ⊆
      univ.biUnion fun i => U.filter fun c => ∀ a, a ≠ c i → Function.update c i a ∉ U := by
    intro c hc
    obtain ⟨hU, i, hi⟩ := mem_filter.mp hc
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hU, hi⟩⟩
  refine (Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)).trans ?_
  rw [sum_mul, ← card_univ (α := κ), ← smul_eq_mul, ← sum_const]
  refine sum_le_sum fun i _ => one_per_line _ i fun c hc c' hc' off => ?_
  by_contra hne
  apply (mem_filter.mp hc).2 (c' i) (Ne.symm hne)
  have : Function.update c i (c' i) = c' := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · rw [Function.update_of_ne hj, off j hj]
  rw [this]; exact (mem_filter.mp hc').1

omit [DecidableEq Ch] in
/-- δ = y - y0 fixed before c, some δ_i ≠ 0, differences units:
sum rd(c_j) δ_j = 0 for at most a 1/|C| fraction of c. -/
theorem diff_unit_count {V : Type*} [AddCommGroup V] [Module S V] (rd : Ch → S)
    (hu : ∀ a a', a ≠ a' → IsUnit (rd a - rd a')) (δ : κ → V) (i : κ) (hi : δ i ≠ 0)
    (B : Finset (κ → Ch)) (hB : ∀ c ∈ B, ∑ j, rd (c j) • δ j = 0) :
    B.card * Fintype.card Ch ≤ Fintype.card (κ → Ch) := by
  refine one_per_line B i fun c hc c' hc' off => ?_
  by_contra hne
  have := sum_diff (fun j => rd (c j)) (fun j => rd (c' j)) i (fun j hj => by simp [off j hj]) δ
  rw [hB c hc, hB c' hc', sub_self] at this
  exact hi ((hu _ _ hne).smul_eq_zero.mp this.symm)
end Count

end RelaxedBinding
#print axioms RelaxedBinding.two_level_bind
#print axioms RelaxedBinding.bind_single
#print axioms RelaxedBinding.one_view
#print axioms RelaxedBinding.common_pages
#print axioms RelaxedBinding.subtract
#print axioms RelaxedBinding.subtract_tower
#print axioms RelaxedBinding.star_count
#print axioms RelaxedBinding.diff_unit_count
