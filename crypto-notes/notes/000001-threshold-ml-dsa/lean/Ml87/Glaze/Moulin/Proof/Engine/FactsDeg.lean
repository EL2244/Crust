import Ml87.Glaze.Moulin.Engine.Ring
-- A copy of `Moulin.Proof.Engine.FactsDeg`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine
open Classical Finset

def Cong (N : ℕ) (x y : O) : Prop := (N : O) ∣ x - y
def len1 (x : O) : ℕ := ∑ i ∈ range 16384, (co x i).natAbs
def lenSq (x : O) : ℤ := ∑ i ∈ range 16384, co x i ^ 2
def rootC (n k : ℕ) : ℂ := Complex.exp ((Real.pi : ℂ) * Complex.I * (2 * (k : ℂ) + 1) / (n : ℂ))
def embed (x : O) (k : ℕ) : ℂ := ∑ i ∈ range 16384, (co x i : ℂ) * rootC 16384 k ^ i
def embed4 (x : O) (j k : ℕ) : ℂ := ∑ e ∈ range 16384, (co x (1 * e + j) : ℂ) * rootC 16384 k ^ e
def digit55 (d : ℕ) (c : ℤ) : ℤ := (c + 8407562695312) / 45 ^ d % 45 - 22

namespace Facts
abbrev R (n : ℕ) := AdjoinRoot (cyc n)
variable {n m d i k : ℕ} [NeZero n]
def rt (n : ℕ) : R n := AdjoinRoot.root _
def c (x : R n) (i : ℕ) : ℤ := (AdjoinRoot.modByMonicHom (cyc_monic (NeZero.ne n)) x).coeff i
def ofCo (n : ℕ) (f : ℕ → ℤ) : R n := ∑ i ∈ range n, f i • rt n ^ i
def sizeN (x : R n) : ℕ := (range n).sup fun i => (c x i).natAbs
def len1N (x : R n) : ℕ := ∑ i ∈ range n, (c x i).natAbs
def lenSqN (x : R n) : ℤ := ∑ i ∈ range n, c x i ^ 2
theorem co_eq (x : O) (i : ℕ) : co x i = c x i := rfl

theorem degree_cyc : (cyc n).degree = n := Polynomial.degree_X_pow_add_C (NeZero.pos n) 1
theorem c_eq_zero (x : R n) (h : n ≤ i) : c x i = 0 := by
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    refine Polynomial.coeff_eq_zero_of_degree_lt ?_
    rw [AdjoinRoot.modByMonicHom_mk]
    exact ((Polynomial.degree_modByMonic_lt p (cyc_monic (NeZero.ne n))).trans_eq degree_cyc).trans_le (by exact_mod_cast h)
theorem ext {x y : R n} (h : ∀ i < n, c x i = c y i) : x = y :=
  (AdjoinRoot.mk_leftInverse (cyc_monic (NeZero.ne n))).injective <| Polynomial.ext fun i =>
    (lt_or_ge i n).elim (h i) fun hi => (c_eq_zero x hi).trans (c_eq_zero y hi).symm
theorem c_zero (i : ℕ) : c (0 : R n) i = 0 := by simp [c]
theorem c_add (x y : R n) (i : ℕ) : c (x + y) i = c x i + c y i := by simp [c]
theorem c_neg (x : R n) (i : ℕ) : c (-x) i = -c x i := by simp [c]
theorem c_sub (x y : R n) (i : ℕ) : c (x - y) i = c x i - c y i := by simp [c]
theorem c_smul (a : ℤ) (x : R n) (i : ℕ) : c (a • x) i = a * c x i := by
  rw [c, map_smul, Polynomial.coeff_smul, smul_eq_mul, c]
theorem c_sum {ι : Type} (s : Finset ι) (f : ι → R n) (i : ℕ) : c (∑ j ∈ s, f j) i = ∑ j ∈ s, c (f j) i := by
  simp only [c, map_sum, Polynomial.finsetSum_coeff]
theorem c_rt_pow (hk : k < n) (i : ℕ) : c (rt n ^ k) i = if i = k then 1 else 0 := by
  have h : rt n ^ k = AdjoinRoot.mk (cyc n) (Polynomial.X ^ k) := by rw [map_pow, AdjoinRoot.mk_X, rt]
  rw [c, h, AdjoinRoot.modByMonicHom_mk, (Polynomial.modByMonic_eq_self_iff (cyc_monic (NeZero.ne n))).2,
    Polynomial.coeff_X_pow]
  rw [degree_cyc, Polynomial.degree_X_pow]; exact_mod_cast hk
theorem c_ofCo (f : ℕ → ℤ) (i : ℕ) : c (ofCo n f) i = if i < n then f i else 0 := by
  rw [ofCo, c_sum, sum_congr rfl fun j hj => by rw [c_smul, c_rt_pow (mem_range.1 hj)]]
  simp
theorem ofCo_c (x : R n) : ofCo n (c x) = x := ext fun i hi => by rw [c_ofCo, if_pos hi]
omit [NeZero n] in
theorem rt_pow_n : rt n ^ n = -1 := by
  have h : AdjoinRoot.mk (cyc n) (Polynomial.X ^ n + Polynomial.C 1) = 0 := AdjoinRoot.mk_self
  rw [map_add, map_pow, AdjoinRoot.mk_X, map_one, map_one] at h
  exact eq_neg_of_add_eq_zero_left h
theorem c_one (i : ℕ) : c (1 : R n) i = if i = 0 then 1 else 0 := by rw [← c_rt_pow (NeZero.pos n), pow_zero]
theorem c_intCast (a : ℤ) (i : ℕ) : c (a : R n) i = if i = 0 then a else 0 := by
  rw [← mul_one (a : R n), ← zsmul_eq_mul, c_smul, c_one]; simp
theorem c_rt_pow_two (hk : k < 2 * n) (hi : i < n) :
    c (rt n ^ k) i = (if k = i then 1 else 0) - if k = i + n then 1 else 0 := by
  rcases lt_or_ge k n with h | h
  · rw [c_rt_pow h]; split_ifs <;> omega
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add, rt_pow_n, neg_one_mul, c_neg, c_rt_pow (by omega : j < n)]; split_ifs <;> omega
theorem c_mul_left (x y : R n) (i : ℕ) : c (x * y) i = ∑ a ∈ range n, c x a * c (rt n ^ a * y) i := by
  conv_lhs => rw [← ofCo_c x, ofCo, sum_mul, c_sum]
  exact sum_congr rfl fun a _ => by rw [smul_mul_assoc, c_smul]
theorem c_mul (x y : R n) (hi : i < n) : c (x * y) i =
    ∑ a ∈ range n, ∑ b ∈ range n, c x a * c y b * ((if a + b = i then 1 else 0) - if a + b = i + n then 1 else 0) := by
  rw [c_mul_left]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_comm _ y, c_mul_left, mul_sum]
  refine sum_congr rfl fun b hb => ?_
  have := mem_range.1 ha; have := mem_range.1 hb
  rw [← pow_add, c_rt_pow_two (by omega) hi, add_comm b a, mul_assoc]
theorem c_rt_pow_mul (hk : k ≤ n) (x : R n) (hi : i < n) :
    c (rt n ^ k * x) i = if k ≤ i then c x (i - k) else -c x (i + n - k) := by
  rw [mul_comm, c_mul_left, sum_eq_single (if k ≤ i then i - k else i + n - k)]
  · rw [← pow_add, c_rt_pow_two (by split_ifs <;> omega) hi]
    split_ifs <;> omega
  · intro b hb hne
    have := mem_range.1 hb
    rw [← pow_add, c_rt_pow_two (by omega) hi, if_neg, if_neg, sub_zero, mul_zero] <;> split_ifs at hne <;> omega
  · intro h; exact absurd (mem_range.2 (by split_ifs <;> omega)) h
theorem natAbs_le_sizeN (x : R n) (i : ℕ) : (c x i).natAbs ≤ sizeN x := by
  rcases lt_or_ge i n with h | h
  · exact le_sup (f := fun i => (c x i).natAbs) (mem_range.2 h)
  · simp [c_eq_zero x h]
theorem sizeN_le_iff {x : R n} {b : ℕ} : sizeN x ≤ b ↔ ∀ i, (c x i).natAbs ≤ b :=
  ⟨fun h i => (natAbs_le_sizeN x i).trans h, fun h => Finset.sup_le fun i _ => h i⟩
theorem sizeN_add_le (x y : R n) : sizeN (x + y) ≤ sizeN x + sizeN y := sizeN_le_iff.2 fun i => by
  rw [c_add]; exact (Int.natAbs_add_le _ _).trans (add_le_add (natAbs_le_sizeN x i) (natAbs_le_sizeN y i))
theorem sizeN_neg (x : R n) : sizeN (-x) = sizeN x := by simp only [sizeN, c_neg, Int.natAbs_neg]
theorem sizeN_sub_le (x y : R n) : sizeN (x - y) ≤ sizeN x + sizeN y := by
  rw [sub_eq_add_neg, ← sizeN_neg y]; exact sizeN_add_le _ _
theorem lenSqN_nonneg (x : R n) : 0 ≤ lenSqN x := sum_nonneg fun _ _ => sq_nonneg _
theorem sizeN_rt_pow_mul_le (k : ℕ) (x : R n) : sizeN (rt n ^ k * x) ≤ sizeN x := by
  induction k with
  | zero => rw [pow_zero, one_mul]
  | succ k ih =>
    refine Finset.sup_le fun i hi => le_trans ?_ ih
    rw [add_comm, pow_add, mul_assoc, c_rt_pow_mul (NeZero.pos n) _ (mem_range.1 hi)]
    split_ifs <;> simpa using natAbs_le_sizeN _ _
theorem sizeN_rt_pow_mul (k : ℕ) (x : R n) : sizeN (rt n ^ k * x) = sizeN x := by
  refine le_antisymm (sizeN_rt_pow_mul_le k x) ?_
  have h : rt n ^ ((2 * n - 1) * k) * (rt n ^ k * x) = x := by
    have := NeZero.pos n
    rw [← mul_assoc, ← pow_add, ← Nat.succ_mul, show (2 * n - 1).succ = n * 2 by omega, pow_mul, pow_mul, rt_pow_n]
    simp
  exact (congrArg sizeN h).ge.trans (sizeN_rt_pow_mul_le _ _)
theorem sizeN_mul_le (x y : R n) : sizeN (x * y) ≤ len1N x * sizeN y := sizeN_le_iff.2 fun i => by
  rw [c_mul_left, len1N, sum_mul]
  refine (Int.natAbs_sum_le _ _).trans (sum_le_sum fun a _ => ?_)
  rw [Int.natAbs_mul, ← sizeN_rt_pow_mul a y]
  exact Nat.mul_le_mul_left _ (natAbs_le_sizeN _ _)
theorem c_mul_sq_le (x y : R n) (i : ℕ) : c (x * y) i ^ 2 ≤ lenSqN x * lenSqN y := by
  rcases le_or_gt n i with hi | hi
  · simpa [c_eq_zero _ hi] using mul_nonneg (lenSqN_nonneg x) (lenSqN_nonneg y)
  rw [c_mul_left]
  refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq (congrArg (_ * ·) ?_)
  let σ (a : ℕ) := if a ≤ i then i - a else i + n - a
  refine sum_nbij' σ σ ?_ ?_ ?_ ?_ fun a ha => ?_
  iterate 2 (intro a ha; simp only [σ, mem_range] at ha ⊢; split_ifs <;> omega)
  iterate 2 (intro a ha; simp only [σ, mem_range] at ha ⊢; split_ifs <;> omega)
  rw [c_rt_pow_mul (mem_range.1 ha).le y hi]; simp only [σ]; split_ifs <;> simp
theorem sizeN_mul_sq_le (x y : R n) : (sizeN (x * y) : ℤ) ^ 2 ≤ lenSqN x * lenSqN y := by
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup (range n) ⟨0, mem_range.2 (NeZero.pos n)⟩ fun i => (c (x * y) i).natAbs
  rw [sizeN, hi, Int.natCast_natAbs, sq_abs]; exact c_mul_sq_le x y i
def up [NeZero m] (h : m * d = n) : R m →+* R n := AdjoinRoot.lift (Int.castRingHom _) (rt n ^ d) <| by
  simp [cyc, ← pow_mul, mul_comm d, h, rt_pow_n]
omit [NeZero n] in
theorem up_rt [NeZero m] (h : m * d = n) : up h (rt m) = rt n ^ d := AdjoinRoot.lift_root _
theorem c_up [NeZero m] (h : m * d = n) (y : R m) (i : ℕ) : c (up h y) i = if d ∣ i then c y (i / d) else 0 := by
  have hd : 0 < d := Nat.pos_of_ne_zero fun h0 => NeZero.ne n (by rw [← h, h0, mul_zero])
  conv_lhs => rw [← ofCo_c y, ofCo, map_sum, c_sum]
  rw [sum_congr rfl fun e he => by
    rw [map_zsmul, map_pow, up_rt, ← pow_mul, c_smul,
      c_rt_pow (h ▸ mul_comm m d ▸ Nat.mul_lt_mul_of_pos_left (mem_range.1 he) hd)]]
  split_ifs with hi
  · obtain ⟨j, rfl⟩ := hi
    simp only [Nat.mul_div_cancel_left j hd, Nat.mul_right_inj hd.ne', mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
    split_ifs with hj
    · rfl
    · exact (c_eq_zero y (not_lt.1 hj)).symm
  · exact sum_eq_zero fun e _ => by rw [if_neg fun he => hi ⟨e, he⟩, mul_zero]
end Facts
end Moulin.Engine
