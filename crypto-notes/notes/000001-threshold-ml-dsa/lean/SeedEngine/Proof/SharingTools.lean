import SeedEngine.Statement.Points

/-! # Tools for sharings: interpolation over rings with unit differences, closure of sharings, and filling -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Polynomial

/-! ## Nodes with unit differences -/
namespace Interp
variable {ι R : Type*} [CommRing R]

/-- A polynomial of degree under the number of nodes that vanishes at all nodes is zero. -/
theorem eq_zero_of_degree_lt (x : ι → R) (s : Finset ι) (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j))
    (g : R[X]) (hd : g.degree < #s) (h0 : ∀ i ∈ s, g.eval (x i) = 0) : g = 0 := by
  induction s using Finset.induction_on generalizing g with
  | empty =>
    by_contra hg
    simp only [card_empty, CharP.cast_eq_zero] at hd
    exact absurd hd (not_lt.2 (zero_le_degree_iff.2 hg))
  | insert i s hi ih =>
    obtain ⟨h, rfl⟩ : X - C (x i) ∣ g := dvd_iff_isRoot.2 (h0 i (mem_insert_self _ _))
    have hh : h = 0 := by
      refine ih (fun a ha b hb => hx a (mem_insert_of_mem ha) b (mem_insert_of_mem hb)) h ?_ ?_
      · rcases subsingleton_or_nontrivial R with hR | hR
        · rw [Subsingleton.elim h 0, degree_zero]; exact WithBot.bot_lt_coe _
        · rw [mul_comm, (monic_X_sub_C (x i)).degree_mul, degree_X_sub_C, card_insert_of_notMem hi] at hd
          push_cast at hd
          exact WithBot.add_lt_add_iff_right (by simp) |>.1 hd
      · intro j hj
        have h1 := h0 j (mem_insert_of_mem hj)
        have hne : j ≠ i := fun e => hi (e ▸ hj)
        rw [eval_mul, eval_sub, eval_X, eval_C] at h1
        exact (hx j (mem_insert_of_mem hj) i (mem_insert_self _ _) hne).mul_right_eq_zero.1 h1
    rw [hh, mul_zero]

/-- The same with the natural degree. -/
theorem eq_zero (x : ι → R) (s : Finset ι) (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j))
    (g : R[X]) (hd : g.natDegree < #s) (h0 : ∀ i ∈ s, g.eval (x i) = 0) : g = 0 :=
  eq_zero_of_degree_lt x s hx g (lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast hd)) h0

/-- Two polynomials of degree under the number of nodes that agree at all nodes are equal. -/
theorem ext (x : ι → R) (s : Finset ι) (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j))
    (g g' : R[X]) (hd : g.natDegree < #s) (hd' : g'.natDegree < #s) (h : ∀ i ∈ s, g.eval (x i) = g'.eval (x i)) : g = g' :=
  sub_eq_zero.1 <| eq_zero x s hx _ (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hd hd'))
    fun i hi => by rw [eval_sub, h i hi, sub_self]

/-- The polynomial with zeros at the nodes of `s`, scaled to take the value 1 at `a`. -/
def zeros (x : ι → R) (a : R) (s : Finset ι) : R[X] := ∏ u ∈ s, (X - C (x u)) * C (Ring.inverse (a - x u))

theorem eval_zeros (x : ι → R) (a : R) (s : Finset ι) (z : R) :
    (zeros x a s).eval z = ∏ u ∈ s, (z - x u) * Ring.inverse (a - x u) := by
  simp [zeros, eval_prod]

theorem natDegree_zeros (x : ι → R) (a : R) (s : Finset ι) : (zeros x a s).natDegree ≤ #s := by
  refine (natDegree_prod_le _ _).trans ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun u _ => (natDegree_mul_C_le _ _).trans (natDegree_X_sub_C_le _)

theorem prod_self (x : ι → R) (a : R) (s : Finset ι) (h : ∀ u ∈ s, IsUnit (a - x u)) :
    ∏ u ∈ s, (a - x u) * Ring.inverse (a - x u) = 1 :=
  prod_eq_one fun u hu => Ring.mul_inverse_cancel _ (h u hu)

theorem prod_mem (x : ι → R) (a : R) (s : Finset ι) {i : ι} (hi : i ∈ s) :
    ∏ u ∈ s, (x i - x u) * Ring.inverse (a - x u) = 0 :=
  prod_eq_zero hi (by rw [sub_self, zero_mul])

variable [DecidableEq ι]

/-- The polynomial through the values `y` at the nodes of `s`. -/
def through (x : ι → R) (s : Finset ι) (y : ι → R) : R[X] := ∑ i ∈ s, zeros x (x i) (s.erase i) * C (y i)

theorem eval_through (x : ι → R) (s : Finset ι) (y : ι → R) (z : R) :
    (through x s y).eval z = ∑ i ∈ s, (∏ l ∈ s.erase i, (z - x l) * Ring.inverse (x i - x l)) * y i := by
  simp [through, eval_finsetSum, eval_zeros]

theorem natDegree_through (x : ι → R) (s : Finset ι) (y : ι → R) : (through x s y).natDegree ≤ #s - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun _ hi =>
    (natDegree_mul_C_le _ _).trans ((natDegree_zeros _ _ _).trans (card_erase_of_mem hi).le)

/-- The weight of node `i` at node `j` is 1 or 0. -/
theorem weight_node (x : ι → R) (s : Finset ι) (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) {i j : ι}
    (hi : i ∈ s) (hj : j ∈ s) :
    ∏ l ∈ s.erase i, (x j - x l) * Ring.inverse (x i - x l) = if i = j then 1 else 0 := by
  split_ifs with h
  · subst h
    exact prod_self x _ _ fun u hu => hx i hi u (mem_of_mem_erase hu) (ne_of_mem_erase hu).symm
  · exact prod_mem x _ _ (mem_erase.2 ⟨fun e => h e.symm, hj⟩)

theorem eval_through_node (x : ι → R) (s : Finset ι) (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j)) (y : ι → R)
    {j : ι} (hj : j ∈ s) : (through x s y).eval (x j) = y j := by
  rw [eval_through, sum_congr rfl fun i hi => by rw [weight_node x s hx hi hj]]
  simp [hj]

/-- A polynomial of degree under the number of nodes is the one through its values. -/
theorem eq_through (x : ι → R) (s : Finset ι) (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j))
    (g : R[X]) (hd : g.natDegree < #s) : g = through x s fun i => g.eval (x i) :=
  ext x s hx _ _ hd (lt_of_le_of_lt (natDegree_through _ _ _) (by omega))
    fun _ hi => (eval_through_node x s hx (fun i => g.eval (x i)) hi).symm

/-- **Interpolation.** -/
theorem eval_eq (x : ι → R) (s : Finset ι) (hx : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (x i - x j))
    (g : R[X]) (hd : g.natDegree < #s) (z : R) :
    g.eval z = ∑ i ∈ s, (∏ l ∈ s.erase i, (z - x l) * Ring.inverse (x i - x l)) * g.eval (x i) := by
  conv_lhs => rw [eq_through x s hx g hd]
  exact eval_through _ _ _ _

end Interp

namespace Points
variable {H R : Type} [CommRing R] {π : Points H R} {a : R} {S S' : Set H} {d d' f : ℕ} {y y' : H → R} {v v' : R}

theorem apart_on (π : Points H R) (s : Finset H) : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (π.x i - π.x j) :=
  fun i _ j _ h => π.apart i j h

theorem Slot.symm (h : π.Slot a) (j : H) : IsUnit (π.x j - a) := by
  simpa using (h j).neg

/-! ## The polynomials of sets -/

theorem phi_eq_eval (π : Points H R) (a : R) (U : Finset H) (z : R) : π.phi a U z = (Interp.zeros π.x a U).eval z :=
  (Interp.eval_zeros _ _ _ _).symm

theorem phi_slot (h : π.Slot a) (U : Finset H) : π.phi a U a = 1 := Interp.prod_self _ _ _ fun u _ => h u

theorem phi_mem (π : Points H R) (a : R) {U : Finset H} {j : H} (hj : j ∈ U) : π.phi a U (π.x j) = 0 :=
  Interp.prod_mem _ _ _ hj

theorem phi_self (π : Points H R) {U : Finset H} {j : H} (hj : j ∉ U) : π.phi (π.x j) U (π.x j) = 1 :=
  Interp.prod_self _ _ _ fun u hu => π.apart j u fun e => hj (e ▸ hu)

theorem weight_eq_phi (π : Points H R) (a : R) (P : Finset H) (j : H) :
    π.weight a P j = π.phi (π.x j) (P.erase j) a := rfl

/-- The weight at the point of a member is 1 or 0. -/
theorem weight_point (π : Points H R) {P : Finset H} {j l : H} (hj : j ∈ P) (hl : l ∈ P) :
    π.weight (π.x l) P j = if j = l then 1 else 0 := Interp.weight_node π.x P (π.apart_on P) hj hl

/-- The weight at a slot is a unit. -/
theorem isUnit_weight (h : π.Slot a) (P : Finset H) (j : H) : IsUnit (π.weight a P j) :=
  IsUnit.prod_iff.2 fun l hl => (h l).mul (π.apart j l (ne_of_mem_erase hl).symm).ringInverse

/-- Outside `U`, `φ_U` takes a unit at each point. -/
theorem isUnit_phi (h : π.Slot a) {U : Finset H} {j : H} (hj : j ∉ U) : IsUnit (π.phi a U (π.x j)) :=
  IsUnit.prod_iff.2 fun u hu => (π.apart j u fun e => hj (e ▸ hu)).mul (h u).ringInverse

/-- The point is the sum over all sets, since `φ_U` vanishes on `U`. -/
theorem point_eq_sum [Fintype H] (π : Points H R) (a : R) (p : Sets H f → R) (j : H) :
    π.point a p j = ∑ U, p U * π.phi a U.1 (π.x j) := by
  rw [point, sum_filter]
  refine sum_congr rfl fun U _ => ?_
  split_ifs with h
  · rw [π.phi_mem a h, mul_zero]
  · rfl

theorem point_congr [Fintype H] (π : Points H R) (a : R) {p p' : Sets H f → R} {j : H}
    (h : ∀ U : Sets H f, j ∉ U.1 → p U = p' U) : π.point a p j = π.point a p' j :=
  sum_congr rfl fun U hU => by rw [h U (mem_filter.1 hU).2]

/-! ## Closure -/
namespace Shares

theorem of_poly (π : Points H R) (a : R) (S : Set H) {g : R[X]} (hg : g.natDegree ≤ d) :
    π.Shares a S d (fun j => g.eval (π.x j)) (g.eval a) := ⟨g, hg, rfl, fun _ _ => rfl⟩

theorem congr (h : π.Shares a S d y v) (hy : ∀ j ∈ S, y j = y' j) (hv : v = v') : π.Shares a S d y' v' := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g, h1, h2.trans hv, fun j hj => (h3 j hj).trans (hy j hj)⟩

theorem mono (h : π.Shares a S d y v) (hd : d ≤ d') : π.Shares a S d' y v := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g, h1.trans hd, h2, h3⟩

theorem subset (h : π.Shares a S d y v) (hS : S' ⊆ S) : π.Shares a S' d y v := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨g, h1, h2, fun j hj => h3 j (hS hj)⟩

theorem of_univ (h : π.Shares a Set.univ d y v) (S : Set H) : π.Shares a S d y v := h.subset (Set.subset_univ _)

theorem const (π : Points H R) (a : R) (S : Set H) (d : ℕ) (c : R) : π.Shares a S d (fun _ => c) c :=
  ⟨C c, by simp, by simp, fun _ _ => by simp⟩

theorem zero (π : Points H R) (a : R) (S : Set H) (d : ℕ) : π.Shares a S d (fun _ => 0) 0 := const π a S d 0

theorem add (h : π.Shares a S d y v) (h' : π.Shares a S d y' v') : π.Shares a S d (fun j => y j + y' j) (v + v') := by
  obtain ⟨g, h1, h2, h3⟩ := h
  obtain ⟨g', h1', h2', h3'⟩ := h'
  exact ⟨g + g', natDegree_add_le_of_degree_le h1 h1', by rw [eval_add, h2, h2'],
    fun j hj => by rw [eval_add, h3 j hj, h3' j hj]⟩

theorem add_max (h : π.Shares a S d y v) (h' : π.Shares a S d' y' v') :
    π.Shares a S (max d d') (fun j => y j + y' j) (v + v') :=
  (h.mono (le_max_left _ _)).add (h'.mono (le_max_right _ _))

theorem neg (h : π.Shares a S d y v) : π.Shares a S d (fun j => -y j) (-v) := by
  obtain ⟨g, h1, h2, h3⟩ := h
  exact ⟨-g, by simpa using h1, by rw [eval_neg, h2], fun j hj => by rw [eval_neg, h3 j hj]⟩

theorem sub (h : π.Shares a S d y v) (h' : π.Shares a S d y' v') : π.Shares a S d (fun j => y j - y' j) (v - v') := by
  simpa only [sub_eq_add_neg] using h.add h'.neg

theorem mul (h : π.Shares a S d y v) (h' : π.Shares a S d' y' v') :
    π.Shares a S (d + d') (fun j => y j * y' j) (v * v') := by
  obtain ⟨g, h1, h2, h3⟩ := h
  obtain ⟨g', h1', h2', h3'⟩ := h'
  exact ⟨g * g', natDegree_mul_le.trans (add_le_add h1 h1'), by rw [eval_mul, h2, h2'],
    fun j hj => by rw [eval_mul, h3 j hj, h3' j hj]⟩

theorem mul_two (h : π.Shares a S f y v) (h' : π.Shares a S f y' v') :
    π.Shares a S (2 * f) (fun j => y j * y' j) (v * v') := (h.mul h').mono (by omega)

theorem const_mul (c : R) (h : π.Shares a S d y v) : π.Shares a S d (fun j => c * y j) (c * v) :=
  ((const π a S 0 c).mul h).mono (by omega)

theorem mul_const (h : π.Shares a S d y v) (c : R) : π.Shares a S d (fun j => y j * c) (v * c) :=
  (h.mul (const π a S 0 c)).mono (by omega)

theorem add_const (h : π.Shares a S d y v) (c : R) : π.Shares a S d (fun j => y j + c) (v + c) :=
  h.add (const π a S d c)

theorem sub_const (h : π.Shares a S d y v) (c : R) : π.Shares a S d (fun j => y j - c) (v - c) :=
  h.sub (const π a S d c)

theorem ite (p : Prop) [Decidable p] (h : π.Shares a S d y v) (h' : π.Shares a S d y' v') :
    π.Shares a S d (fun j => if p then y j else y' j) (if p then v else v') := by
  split_ifs <;> assumption

theorem sum {ι : Type*} (t : Finset ι) {y : ι → H → R} {v : ι → R} (h : ∀ i ∈ t, π.Shares a S d (y i) (v i)) :
    π.Shares a S d (fun j => ∑ i ∈ t, y i j) (∑ i ∈ t, v i) := by
  induction t using Finset.induction_on with
  | empty => simpa using zero π a S d
  | insert i t hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

theorem list_sum {ι : Type*} (t : List ι) {y : ι → H → R} {v : ι → R} (h : ∀ i ∈ t, π.Shares a S d (y i) (v i)) :
    π.Shares a S d (fun j => (t.map fun i => y i j).sum) (t.map v).sum := by
  induction t with
  | nil => simpa using zero π a S d
  | cons i t ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun i hi => h i (List.mem_cons_of_mem _ hi))

/-- The points of holders share the slot itself, with degree 1. -/
theorem points (π : Points H R) (a : R) (S : Set H) : π.Shares a S 1 π.x a :=
  ⟨X, natDegree_X_le, eval_X, fun _ _ => eval_X⟩

/-- `φ_U` shares its value with degree `#U`. -/
theorem phi (π : Points H R) (a b : R) (S : Set H) (U : Finset H) :
    π.Shares a S #U (fun j => π.phi b U (π.x j)) (π.phi b U a) := by
  simpa only [phi_eq_eval] using of_poly π a S (Interp.natDegree_zeros π.x b U)

/-- An additive map that commutes with the points and with the slot keeps a sharing. -/
theorem map_add {R' : Type} [CommRing R'] {π' : Points H R'} {a' : R'} (m : R →+ R')
    (hp : ∀ j z, m (π.x j * z) = π'.x j * m z) (hs : ∀ z, m (a * z) = a' * m z) (h : π.Shares a S d y v) :
    π'.Shares a' S d (fun j => m (y j)) (m v) := by
  obtain ⟨g, h1, h2, h3⟩ := h
  have key : ∀ (b : R) (b' : R'), (∀ z, m (b * z) = b' * m z) →
      (∑ i ∈ range (d + 1), monomial i (m (g.coeff i))).eval b' = m (g.eval b) := by
    intro b b' hb
    have hpow : ∀ (i : ℕ) (z : R), m (z * b ^ i) = m z * b' ^ i := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro z
        rw [show z * b ^ (i + 1) = b * (z * b ^ i) by ring, hb, ih]
        ring
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le h1), map_sum, eval_finsetSum]
    exact sum_congr rfl fun i _ => by rw [eval_monomial, hpow]
  refine ⟨∑ i ∈ range (d + 1), monomial i (m (g.coeff i)), ?_, by rw [key a a' hs, h2],
    fun j hj => by rw [key _ _ (hp j), h3 j hj]⟩
  exact natDegree_sum_le_of_forall_le _ _ fun i hi =>
    (natDegree_monomial_le _).trans (Nat.le_of_lt_succ (mem_range.1 hi))

/-- A public map between kinds keeps a sharing. -/
theorem map {σ : Type} {k k' : Kind H σ} (m : k.Map k') {s : σ} {y : H → k.P} {v : k.P}
    (h : k.pts.Shares (k.slot s) S d y v) : k'.pts.Shares (k'.slot s) S d (fun j => m.map (y j)) (m.map v) :=
  map_add m.map m.point (m.slot s) h

/-! ## Interpolation -/

/-- The weights interpolate over a panel that exceeds the degree. -/
theorem interpolate {P : Finset H} (h : π.Shares a S d y v) (hP : ↑P ⊆ S) (hd : d < #P) :
    ∑ j ∈ P, π.weight a P j * y j = v := by
  obtain ⟨g, h1, h2, h3⟩ := h
  rw [← h2, Interp.eval_eq π.x P (π.apart_on P) g (h1.trans_lt hd) a]
  exact sum_congr rfl fun j hj => by rw [h3 j (hP hj)]; rfl

/-- The points of a panel that exceeds the degree give the point of each holder. -/
theorem interpolate_point {P : Finset H} (h : π.Shares a S d y v) (hP : ↑P ⊆ S) (hd : d < #P) {l : H} (hl : l ∈ S) :
    ∑ j ∈ P, π.weight (π.x l) P j * y j = y l := by
  obtain ⟨g, h1, _, h3⟩ := h
  exact interpolate (S := S) ⟨g, h1, h3 l hl, h3⟩ hP hd

/-- More points than the degree fix the value. -/
theorem unique {P : Finset H} (h : π.Shares a S d y v) (h' : π.Shares a S' d y' v') (hP : ↑P ⊆ S) (hP' : ↑P ⊆ S')
    (hd : d < #P) (hy : ∀ j ∈ P, y j = y' j) : v = v' := by
  rw [← h.interpolate hP hd, ← h'.interpolate hP' hd]
  exact sum_congr rfl fun j hj => by rw [hy j hj]

/-- Any points of a panel share their weighted sum, with degree under the size of the panel. -/
theorem through (π : Points H R) (a : R) (P : Finset H) (y : H → R) :
    π.Shares a P (#P - 1) y (∑ j ∈ P, π.weight a P j * y j) :=
  ⟨Interp.through π.x P y, Interp.natDegree_through _ _ _, Interp.eval_through _ _ _ _,
    fun _ hj => Interp.eval_through_node π.x P (π.apart_on P) y hj⟩

end Shares

/-- The weights over a panel with a member sum to 1. -/
theorem sum_weight (π : Points H R) (a : R) {P : Finset H} (hP : P.Nonempty) : ∑ j ∈ P, π.weight a P j = 1 := by
  simpa using (Shares.const π a P 0 1).interpolate subset_rfl (card_pos.2 hP)

/-! ## Values from seeds -/

/-- The points of a value from seeds share the sum of its pieces. -/
theorem shares_point [Fintype H] (h : π.Slot a) (S : Set H) (p : Sets H f → R) :
    π.Shares a S f (π.point a p) (∑ U, p U) := by
  refine (Shares.sum (π := π) (a := a) (S := S) (d := f) univ (y := fun U j => p U * π.phi a U.1 (π.x j))
    (v := fun U => p U * π.phi a U.1 a) fun U _ => ?_).congr (fun j _ => (π.point_eq_sum a p j).symm)
    (sum_congr rfl fun U _ => by rw [phi_slot h, mul_one])
  exact ((Shares.phi π a a S U.1).mono U.2.le).const_mul _

/-! ## Filling -/

/-- Polynomials of degree at most `#B` that agree at a slot and at the points of `B` are equal. -/
theorem ext_slot (h : π.Slot a) (B : Finset H) {g g' : R[X]} (hd : g.natDegree ≤ #B) (hd' : g'.natDegree ≤ #B)
    (ha : g.eval a = g'.eval a) (hB : ∀ l ∈ B, g.eval (π.x l) = g'.eval (π.x l)) : g = g' := by
  refine Interp.ext (fun o : Option H => o.elim a π.x) (insertNone B) ?_ g g' (by rw [card_insertNone]; omega)
    (by rw [card_insertNone]; omega) ?_
  · rintro (_ | i) _ (_ | j) _ hne
    · exact absurd rfl hne
    · exact h j
    · exact h.symm i
    · exact π.apart i j fun e => hne (congrArg _ e)
  · rintro (_ | i) hi
    · exact ha
    · exact hB i (some_mem_insertNone.1 hi)

theorem shares_fill (h : π.Slot a) (S : Set H) (B : Finset H) (v : R) (y : H → R) :
    π.Shares a S #B (π.fill a B v y) v := by
  have h1 := (Shares.phi π a a S B).const_mul v
  have h2 := Shares.sum (π := π) (a := a) (S := S) (d := #B) B
    (y := fun l j => y l * ((π.x j - a) * Ring.inverse (π.x l - a) * π.phi (π.x l) (B.erase l) (π.x j)))
    (v := fun l => y l * ((a - a) * Ring.inverse (π.x l - a) * π.phi (π.x l) (B.erase l) a)) fun l hl =>
      (((((Shares.points π a S).sub_const a).mul_const _).mul (Shares.phi π a _ S _)).mono (by
        rw [card_erase_of_mem hl]; have := card_pos.2 ⟨l, hl⟩; omega)).const_mul _
  exact (h1.add h2).congr (fun _ _ => rfl) (by simp [phi_slot h])

theorem fill_mem (h : π.Slot a) {B : Finset H} (v : R) (y : H → R) {l : H} (hl : l ∈ B) : π.fill a B v y l = y l := by
  rw [fill, π.phi_mem a hl, mul_zero, zero_add, sum_eq_single_of_mem l hl]
  · rw [π.phi_self (notMem_erase l B), Ring.mul_inverse_cancel _ (h.symm l), mul_one, mul_one]
  · intro m _ hm
    rw [π.phi_mem _ (mem_erase.2 ⟨hm.symm, hl⟩), mul_zero, mul_zero]

theorem fill_congr (π : Points H R) (a : R) {B : Finset H} (v : R) (hy : ∀ l ∈ B, y l = y' l) :
    π.fill a B v y = π.fill a B v y' :=
  funext fun _ => congrArg _ (sum_congr rfl fun l hl => by rw [hy l hl])

/-- Two sharings of degree at most `#B` with one value and the same points on `B` have the same points. -/
theorem Shares.eq_of_agree (hs : π.Slot a) {B : Finset H} (h : π.Shares a S #B y v) (h' : π.Shares a S' #B y' v)
    (hB : ↑B ⊆ S) (hB' : ↑B ⊆ S') (hy : ∀ l ∈ B, y l = y' l) {j : H} (hj : j ∈ S) (hj' : j ∈ S') : y j = y' j := by
  obtain ⟨g, h1, h2, h3⟩ := h
  obtain ⟨g', h1', h2', h3'⟩ := h'
  rw [← h3 j hj, ← h3' j hj', ext_slot hs B h1 h1' (h2.trans h2'.symm)
    fun l hl => by rw [h3 l (hB hl), h3' l (hB' hl), hy l hl]]

/-- A value and the points of `B` fix all points of a sharing of degree at most `#B`. -/
theorem Shares.eq_fill (hs : π.Slot a) {B : Finset H} (h : π.Shares a S #B y v) (hB : ↑B ⊆ S) {j : H} (hj : j ∈ S) :
    y j = π.fill a B v y j :=
  h.eq_of_agree hs (shares_fill hs Set.univ B v y) hB (Set.subset_univ _) (fun _ hl => (fill_mem hs v y hl).symm) hj trivial

/-- The points of a value from seeds follow from the value and the points of any `f` holders. -/
theorem point_eq_fill [Fintype H] (hs : π.Slot a) (B : Sets H f) (p : Sets H f → R) (j : H) :
    π.point a p j = π.fill a B.1 (∑ U, p U) (π.point a p) j :=
  Shares.eq_fill hs ((shares_point hs Set.univ p).mono B.2.ge) (Set.subset_univ _) trivial

end Points
end SeedEngine
