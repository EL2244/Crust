import Seed.Statement.Values
/-! # Interpolation and polynomial families

Poly m g says that g is a polynomial function of degree below m, with coefficients in a module. through J y is the
polynomial of degree below the size of J through the values y on J, so it reproduces each such polynomial. The values
dealt and column have degree at most f in their last argument, and point has degree below the size of the base. -/
noncomputable section
namespace Seed.Uq
open Classical Finset
variable {F M N ι : Type} [Field F] [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]

/-- The function g is a polynomial of degree below m, with coefficients in M. -/
def Poly (m : ℕ) (g : F → M) : Prop := ∃ c : ℕ → M, ∀ x, g x = ∑ k ∈ range m, x ^ k • c k

/-- The weight of a node is the value of Mathlib's Lagrange basis polynomial. -/
theorem weight_eq (J : Finset F) (i x : F) :
    ∏ l ∈ J.erase i, (x - l) / (i - l) = (Lagrange.basis J id i).eval x := by
  rw [Lagrange.basis, Polynomial.eval_prod]
  refine prod_congr rfl fun l _ => ?_
  simp [Lagrange.basisDivisor, div_eq_inv_mul]
/-- The weights reproduce each power below the size of J. -/
theorem sum_weight_pow (J : Finset F) {k : ℕ} (hk : k < #J) (x : F) :
    ∑ i ∈ J, (∏ l ∈ J.erase i, (x - l) / (i - l)) * i ^ k = x ^ k := by
  have h := Lagrange.eq_interpolate (s := J) (v := id) (f := (Polynomial.X : Polynomial F) ^ k)
    (Set.injOn_id _) (by rw [Polynomial.degree_X_pow]; exact_mod_cast hk)
  have h' := congrArg (Polynomial.eval x) h
  rw [Lagrange.interpolate_apply, Polynomial.eval_finsetSum] at h'
  simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, id] at h'
  rw [h']
  exact sum_congr rfl fun i _ => by rw [weight_eq, mul_comm]
theorem through_congr {J : Finset F} {y y' : F → M} (h : ∀ i ∈ J, y i = y' i) (x : F) :
    through J y x = through J y' x :=
  sum_congr rfl fun i hi => by rw [h i hi]
theorem through_singleton (i : F) (y : F → M) (x : F) : through {i} y x = y i := by
  simp [through]
theorem through_node {J : Finset F} {i : F} (hi : i ∈ J) (y : F → M) : through J y i = y i := by
  unfold through
  rw [sum_eq_single_of_mem i hi]
  · rw [prod_eq_one fun l hl => div_self (sub_ne_zero.2 (ne_of_mem_erase hl).symm), one_smul]
  · intro b _ hb
    rw [prod_eq_zero (i := i) (mem_erase.2 ⟨hb.symm, hi⟩) (by simp), zero_smul]
theorem through_add (J : Finset F) (y y' : F → M) (x : F) :
    through J (fun i => y i + y' i) x = through J y x + through J y' x := by
  simp only [through, smul_add, sum_add_distrib]
theorem through_sub (J : Finset F) (y y' : F → M) (x : F) :
    through J (fun i => y i - y' i) x = through J y x - through J y' x := by
  simp only [through, smul_sub, sum_sub_distrib]
theorem through_smul (J : Finset F) (c : F) (y : F → M) (x : F) :
    through J (fun i => c • y i) x = c • through J y x := by
  simp only [through, smul_sum, smul_comm c]
theorem through_map (J : Finset F) (g : M →ₗ[F] N) (y : F → M) (x : F) :
    through J (fun i => g (y i)) x = g (through J y x) := by
  simp only [through, map_sum, map_smul]
theorem through_zero (J : Finset F) (x : F) : through J (fun _ => (0 : M)) x = 0 := by
  simp only [through, smul_zero, sum_const_zero]
theorem through_sum (J : Finset F) (s : Finset ι) (y : ι → F → M) (x : F) :
    through J (fun i => ∑ k ∈ s, y k i) x = ∑ k ∈ s, through J (y k) x := by
  simp only [through, smul_sum]
  exact sum_comm
theorem through_comm (J J' : Finset F) (y : F → F → M) (x z : F) :
    through J (fun i => through J' (y i) x) z = through J' (fun h => through J (fun i => y i h) z) x := by
  simp only [through, smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => smul_comm _ _ _
theorem poly_through (J : Finset F) (y : F → M) : Poly #J (through J y) := by
  refine ⟨fun k => ∑ i ∈ J, (Lagrange.basis J id i).coeff k • y i, fun x => ?_⟩
  simp only [through, smul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  have hd : (Lagrange.basis J id i).natDegree < #J := by
    rw [Lagrange.natDegree_basis (Set.injOn_id _) hi]
    exact Nat.sub_lt (card_pos.2 ⟨i, hi⟩) one_pos
  rw [weight_eq, Polynomial.eval_eq_sum_range' hd, sum_smul]
  exact sum_congr rfl fun k _ => by rw [smul_smul, mul_comm]
/-- through reproduces a polynomial of degree below the size of J. -/
theorem through_poly {m : ℕ} {g : F → M} (hg : Poly m g) {J : Finset F} (hJ : m ≤ #J) (x : F) :
    through J g x = g x := by
  obtain ⟨c, hc⟩ := hg
  have e : g = fun x => ∑ k ∈ range m, x ^ k • c k := funext hc
  subst e
  rw [through_sum]
  refine sum_congr rfl fun k hk => ?_
  simp only [through, smul_smul]
  rw [← sum_smul, sum_weight_pow J (lt_of_lt_of_le (mem_range.1 hk) hJ)]
theorem Poly.mono {m m' : ℕ} {g : F → M} (hg : Poly m g) (h : m ≤ m') : Poly m' g := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨fun k => if k < m then c k else 0, fun x => ?_⟩
  rw [hc, ← sum_subset (range_mono h) fun k _ hk => by simp only [if_neg (mem_range.not.1 hk), smul_zero]]
  exact sum_congr rfl fun k hk => by simp only [if_pos (mem_range.1 hk)]
theorem Poly.add {m : ℕ} {g g' : F → M} (hg : Poly m g) (hg' : Poly m g') : Poly m fun x => g x + g' x := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨c', hc'⟩ := hg'
  exact ⟨fun k => c k + c' k, fun x => by simp only [hc, hc', smul_add, sum_add_distrib]⟩
theorem Poly.sub {m : ℕ} {g g' : F → M} (hg : Poly m g) (hg' : Poly m g') : Poly m fun x => g x - g' x := by
  obtain ⟨c, hc⟩ := hg
  obtain ⟨c', hc'⟩ := hg'
  exact ⟨fun k => c k - c' k, fun x => by simp only [hc, hc', smul_sub, sum_sub_distrib]⟩
theorem Poly.smul {m : ℕ} {g : F → M} (c : F) (hg : Poly m g) : Poly m fun x => c • g x := by
  obtain ⟨d, hd⟩ := hg
  exact ⟨fun k => c • d k, fun x => by simp only [hd, smul_sum, smul_comm c]⟩
theorem Poly.map {m : ℕ} {g : F → M} (φ : M →ₗ[F] N) (hg : Poly m g) : Poly m fun x => φ (g x) := by
  obtain ⟨d, hd⟩ := hg
  exact ⟨fun k => φ (d k), fun x => by simp only [hd, map_sum, map_smul]⟩
theorem Poly.sum {m : ℕ} (s : Finset ι) {g : ι → F → M} (hg : ∀ k ∈ s, Poly m (g k)) :
    Poly m fun x => ∑ k ∈ s, g k x := by
  choose! c hc using hg
  refine ⟨fun n => ∑ k ∈ s, c k n, fun x => ?_⟩
  simp only [smul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun k hk => hc k hk x
/-- A family of polynomials of degree below m, read through J at a fixed point z, has degree below m. -/
theorem poly_through_of (J : Finset F) {m : ℕ} {y : F → F → M} (h : ∀ i, Poly m (y i)) (z : F) :
    Poly m fun x => through J (fun i => y i x) z := by
  exact Poly.sum J fun i _ => (h i).smul _
/-- The polynomial of degree at most the size of Z that is d at 0 and 0 on Z. -/
theorem through_spike {Z : Finset F} (h0 : (0 : F) ∉ Z) (d : M) :
    through (insert 0 Z) (fun x => if x = 0 then d else 0) 0 = d ∧
      (∀ z ∈ Z, through (insert 0 Z) (fun x => if x = 0 then d else 0) z = 0) ∧
      Poly (#Z + 1) (through (insert 0 Z) fun x => if x = 0 then d else 0) := by
  refine ⟨by rw [through_node (mem_insert_self _ _), if_pos rfl], fun z hz => ?_, ?_⟩
  · rw [through_node (mem_insert_of_mem hz), if_neg fun e : z = 0 => h0 (e ▸ hz)]
  · exact card_insert_of_notMem h0 ▸ poly_through _ _
/-- A polynomial of degree at most n is its value at 0 plus n higher terms. -/
theorem Poly.tail {n : ℕ} {g : F → M} (hg : Poly (n + 1) g) :
    ∃ c : Fin n → M, ∀ x, g x = g 0 + ∑ k : Fin n, x ^ (k.val + 1) • c k := by
  obtain ⟨c, hc⟩ := hg
  refine ⟨fun k => c (k + 1), fun x => ?_⟩
  have h0 : g 0 = c 0 := by rw [hc, sum_range_succ']; simp
  rw [h0, hc, sum_range_succ', add_comm, pow_zero, one_smul, Finset.sum_range fun k => x ^ (k + 1) • c (k + 1)]
theorem poly_of_tail {n : ℕ} (y : M) (c : Fin n → M) : Poly (n + 1) fun x : F => y + ∑ k : Fin n, x ^ (k.val + 1) • c k := by
  refine ⟨fun k => match k with | 0 => y | k + 1 => if h : k < n then c ⟨k, h⟩ else 0, fun x => ?_⟩
  rw [sum_range_succ', add_comm, pow_zero, one_smul, Finset.sum_range]
  simp

open Setup
variable {S U V P K Y : Type} {p : Setup F S U V P} (ω : p.Draws K Y) (s : S) (D : p.Deal) (v : V)

theorem check_add (y y' : p.Pair v) : check ω s D v (y + y') = check ω s D v y + check ω s D v y' := by
  simp only [check, Prod.fst_add, Prod.snd_add, map_add]; abel
theorem check_sub (y y' : p.Pair v) : check ω s D v (y - y') = check ω s D v y - check ω s D v y' := by
  simp only [check, Prod.fst_sub, Prod.snd_sub, map_sub]; abel
theorem honest_zero (i : F) : honest ω s i 0 = (fun v => truePad ω s v i 0, ω.part s i) := by simp [honest]
theorem poly_dealt (i : F) : Poly (p.f s + 1) (dealt ω s D i) := by
  unfold dealt
  split_ifs
  · exact ⟨D.poly i, fun _ => rfl⟩
  · exact poly_of_tail _ _
theorem poly_column (j : F) : Poly (p.f s + 1) (column ω s D v j) := by
  refine poly_through_of (y := fun i x => (dealt ω s D i x).1 v) D.base (fun i => ?_) j
  obtain ⟨c, hc⟩ := poly_dealt ω s D i
  exact ⟨fun k => (c k).1 v, fun x => by simp [hc, Prod.fst_sum]⟩
theorem poly_point : Poly #D.base (point ω s D v) :=
  (poly_through D.base fun i => (dealt ω s D i 0).1 v).map (LinearMap.fst F _ _)

variable {ω s D v} {X : p.Fix K} {j : F}
/-- A field on f + 1 places or more, or on the place 0 alone, whose keys give true points reads P_v(j). -/
theorem read_true {J : Finset F} {ks : F → K} (hJ : J = {0} ∨ p.f s + 1 ≤ #J)
    (ht : ∀ h ∈ J, gives ω s D X v j h (ks h) = (column ω s D v j h).1) :
    Setup.read ω s D X v j J ks = point ω s D v j := by
  rw [Setup.read, through_congr ht]
  rcases hJ with rfl | hJ
  · exact through_singleton ..
  · exact through_poly ((poly_column ω s D v j).map (LinearMap.fst F _ _)) hJ 0
end Seed.Uq
