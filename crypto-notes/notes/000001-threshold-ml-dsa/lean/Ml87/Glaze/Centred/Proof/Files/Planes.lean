import Ml87.Glaze.Centred.Proof.Files.Centre
-- A copy of `Glaze.Centred.Proof.Files.Planes` at the constants of ML-DSA-87.
/-! # Nearest plane on a true file, and a true file in bytes -/
noncomputable section
namespace Glaze.Game.Named
open Common hiding Vec
open Common.KeyOnly Function Classical JointTest InnerProductSpace
open Finset hiding image
variable {F : File} {U : ℕ → Fin 256 → ℤ}

/-- Step 3 at each row reads the final values of the later rows. -/
theorem swept (F : File) (n : ℕ) (s : ℕ → ℤ) : let g := (List.range n).reverse.foldl F.plane s
    (∀ i, n ≤ i → g i = s i) ∧ ∀ j < n, g j = sgn 16 (s j - 16 * (sgn 32 (512 * s j + ∑ i ∈ Ioo j 512, F.mu j i * g i + 4096) / 2 ^ 13)) := by
  induction n generalizing s with
  | zero => exact ⟨fun _ _ => rfl, fun _ h => nomatch h⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih (F.plane s n)
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.foldl_cons]
    have up (i) (h : n + 1 ≤ i) := (a i (by omega)).trans (update_of_ne (show i ≠ n by omega) ..)
    refine ⟨up, fun j hj => ?_⟩
    obtain rfl | h := eq_or_lt_of_le (Nat.le_of_lt_succ hj)
    · rw [sum_congr rfl fun i hi => by rw [up i (mem_Ioo.1 hi).1]]
      exact (a j le_rfl).trans (update_self ..)
    · rw [b j h, File.plane, update_of_ne h.ne]
theorem along_self (j) (h : gramSchmidt ℝ (basisRow F U) j ≠ 0) : along F U j (basisRow F U j) = 1 := by
  rw [along, div_eq_one_iff_eq (pow_ne_zero _ (norm_ne_zero_iff.2 h))]
  rw [← real_inner_self_eq_norm_sq, gramSchmidt_def'' ℝ (basisRow F U) j, inner_add_right, inner_sum, sum_eq_zero fun i hi => by rw [inner_smul_right, gramSchmidt_orthogonal ℝ _ (mem_Iio.1 hi).ne', mul_zero], add_zero]

theorem planes : Planes := by
  intro A F U h w g j hj small
  have k : g j = sgn 16 (_ - 16 * (sgn 32 (_ + ∑ i ∈ Ioo j 512, F.mu j i * g i + _) / _)) := (swept F 192 (F.start w)).2 j hj
  clear_value g
  have pos : (0 : ℝ) ≤ ∑ i ∈ range 512, |(g i : ℝ)| / 2 ^ 14 := by positivity
  by_cases z : gramSchmidt ℝ (basisRow F U) j = 0
  · simp only [along, z, inner_zero_left, zero_div, abs_zero]; linarith
  have e : along F U j (∑ i ∈ range 512, (g i / 16 : ℝ) • basisRow F U i) = (g j + ∑ i ∈ Ioo j 512, along F U j (basisRow F U i) * g i) / 16 := by
    have : range 512 = range j ∪ insert j (Ioo j 512) := by ext; simp; omega
    have lin : along F U j (∑ i ∈ range 512, (g i / 16 : ℝ) • basisRow F U i) = ∑ i ∈ range 512, g i / 16 * along F U j (basisRow F U i) := by
      simp only [along, inner_sum, inner_smul_right, sum_div, mul_div_assoc]
    rw [lin, this, sum_union (by simp [disjoint_left]; omega), sum_insert (by simp), along_self j z, sum_eq_zero fun i hi => by
      rw [along, gramSchmidt_inv_triangular ℝ _ (mem_range.1 hi), zero_div, mul_zero], add_div, sum_div, zero_add, mul_one]
    exact congrArg _ (sum_congr rfl fun _ _ => by ring)
  have s : -8 ≤ F.start w j ∧ F.start w j < 8 := by rw [File.start]; omega
  have err : |∑ i ∈ Ioo j 512, (F.mu j i - 512 * along F U j (basisRow F U i)) * g i| ≤ 2 ^ 13 * ∑ i ∈ range 512, |(g i : ℝ)| / 2 ^ 14 := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset_of_nonneg
      (fun i hi => mem_range.2 (mem_Ioo.1 hi).2) fun _ _ _ => mul_nonneg (by norm_num) (div_nonneg (abs_nonneg _) (by norm_num))))
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (h.mu j hj i hi) (abs_nonneg _)).trans_eq (by ring)
  simp only [sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum] at err
  have near : |512 * g j + ∑ i ∈ Ioo j 512, F.mu j i * g i| ≤ 4096 := by
    rw [k, sgn, sgn]
    rw [abs_lt] at small
    rw [abs_le]
    omega
  have near : |512 * (g j : ℝ) + ∑ i ∈ Ioo j 512, F.mu j i * (g i : ℝ)| ≤ 4096 := by exact_mod_cast near
  rw [e]
  rw [abs_le] at near err ⊢
  constructor <;> linarith [near.1, near.2, err.1, err.2]

/-- The place of an entry of Mu. -/
def spot (x : ℕ × ℕ) : ℕ := ∑ r ∈ range x.1, (511 - r) + (x.2 - x.1 - 1)
theorem spot_lt {j i n : ℕ} (h : j < i) (hi : i < 512) (hn : j < n) : spot (j, i) < ∑ r ∈ range n, (511 - r) := by
  have := sum_le_sum_of_subset (f := fun r => 511 - r) (range_mono (Nat.succ_le_of_lt hn))
  rw [sum_range_succ] at this
  simp only [spot]; omega
theorem spot_inj : Set.InjOn spot {x | x.1 < x.2 ∧ x.2 < 512} := by
  rintro ⟨j, i⟩ ⟨a, b⟩ ⟨j', i'⟩ ⟨c, d⟩ e
  obtain h | rfl | h := lt_trichotomy j j'
  · exact absurd (e ▸ spot_lt a b h) (Nat.le_add_right ..).not_gt
  · simp only [spot] at a c e; rw [show i = i' by omega]
  · exact absurd (e ▸ spot_lt c d h) (Nat.le_add_right ..).not_gt
/-- The first halves of the plain basis. -/
def first (A : Mat) (j : ℕ) (p : Fin 256) : ℤ :=
  if j < 256 then (if j = p then q else 0) else (16 * corner A (fun e => if j = 256 + e then 1 else 0) p).val
def rounded (A : Mat) (x : ℕ × ℕ) : ℤ := round (512 * (first A x.2 (.ofNat _ x.1) / q : ℝ))
/-- The bytes of the plain basis. -/
def plain (A : Mat) (i : ℕ) : Fin 256 :=
  if i < 65536 then (if i / 128 / 2 = i % 128 then (if i / 128 % 2 = 0 then 1 else 16) else 0)
  else if i < 225088 then .ofNat _ (rounded A (invFunOn spot {x | x.1 < x.2 ∧ x.2 < 512} ((i - 65536) / 2)) / 256 ^ ((i - 65536) % 2)).toNat
  else if (i - 225088) % 768 % 3 = 0 ∧ (i - 225088) / 768 = 256 + (i - 225088) % 768 / 3 then 1 else 0
theorem rounded_le (A : Mat) (x) : 0 ≤ rounded A x ∧ rounded A x ≤ 512 := by
  have : 0 ≤ first A x.2 (.ofNat _ x.1) ∧ first A x.2 (.ofNat _ x.1) ≤ q := by
    rw [first]
    split_ifs
    exacts [by simp, by simp, ⟨by positivity, Int.ofNat_le.2 (ZMod.val_le _)⟩]
  have a : (0 : ℝ) ≤ first A x.2 (.ofNat _ x.1) / q := div_nonneg (by exact_mod_cast this.1) (by positivity)
  have b : (first A x.2 (.ofNat _ x.1) / q : ℝ) ≤ 1 := (div_le_one (by norm_num [q])).2 (by exact_mod_cast this.2)
  rw [rounded, round_eq, Int.floor_nonneg, ← Int.lt_add_one_iff, Int.floor_lt]
  push_cast
  constructor <;> linarith

theorem trueExists : TrueExists := by
  intro A
  obtain ⟨n, hn⟩ : ∃ n, n = 619072 := ⟨_, rfl⟩
  have get {i} (h : i < n) : ((List.range n).map (plain A)).getD i 0 = plain A i := by simp [List.getD, h]
  refine ⟨(List.range n).map (plain A), by simpa using hn, first A, ?_⟩
  have d (j) (hj : j < 512) (i : Fin 256) : (File.read ((List.range n).map (plain A))).dual j i = if j = i then 1 else 0 := by
    simp only [File.read]
    rw [get (by omega), plain, if_pos (by omega), show (128 * j + i / 2) / 128 = j by omega, show (128 * j + i / 2) % 128 = i / 2 by omega]
    rcases Nat.mod_two_eq_zero_or_one i with e | e <;> rw [e] <;> split_ifs <;> first | rfl | omega
  have y (j) (hj : j < 512) (p : Fin 256) : (File.read ((List.range n).map (plain A))).y j p = if j = 256 + p then 1 else 0 := by
    have z (i) (hi : i < 3) : ((List.range n).map (plain A)).getD (225088 + 768 * j + 3 * p + i) 0 = if i = 0 ∧ j = 256 + p then 1 else 0 := by
      rw [get (by omega), plain, if_neg (by omega), if_neg (by omega), show (225088 + 768 * j + 3 * p + i - 225088) / 768 = j by omega,
        show (225088 + 768 * j + 3 * p + i - 225088) % 768 = 3 * p + i by omega, show (3 * p + i) % 3 = i by omega, show (3 * p + i) / 3 = p by omega]
    simp only [File.read, sum_range_succ, sum_range_zero, z 0 (by norm_num), z 1 (by norm_num), z 2 (by norm_num)]
    by_cases c : j = 256 + p <;> simp [c, sgn]
  have m (j) (hj : j < 192) (i) (hi : i ∈ Ioo j 512) : (File.read ((List.range n).map (plain A))).mu j i = rounded A (j, i) := by
    obtain ⟨a, b⟩ := mem_Ioo.1 hi
    have l := (spot_lt a b hj).trans_eq (show _ = 79776 by decide +kernel)
    obtain ⟨c, e⟩ := rounded_le A (j, i)
    have z (k) (hk : k < 2) : ((((List.range n).map (plain A)).getD (65536 + 2 * spot (j, i) + k) 0).val : ℤ) = rounded A (j, i) / 256 ^ k % 256 := by
      rw [get (by omega), plain, if_neg (by omega), if_pos (by omega), show (65536 + 2 * spot (j, i) + k - 65536) / 2 = spot (j, i) by omega,
        show (65536 + 2 * spot (j, i) + k - 65536) % 2 = k by omega, spot_inj.leftInvOn_invFunOn (show (j, i) ∈ _ from ⟨a, b⟩), Fin.val_ofNat,
        Int.natCast_mod, Int.toNat_of_nonneg (Int.ediv_nonneg c (by positivity))]; rfl
    change sgn _ (∑ k ∈ range 2, (((List.range n).map (plain A)).getD (65536 + 2 * spot (j, i) + k) 0).val * 256 ^ k) = _
    simp only [sum_range_succ, sum_range_zero, z 0 (by norm_num), z 1 (by norm_num), sgn]
    omega
  generalize File.read _ = F at d y m
  have row (j) (hj : j < 256) (v) : Inner.inner ℝ (basisRow F (first A) j) v = q * v (.inl (.ofNat _ j)) := by
    have (p : Fin 256) : j = p ↔ p = .ofNat _ j := by rw [Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt hj, eq_comm]
    have ne (p : Fin 256) : j ≠ 256 + p := by omega
    simp [PiLp.inner_apply, basisRow, first, hj, y j (by omega), ne, this, mul_comm]
  have entry (j p) : basisRow F (first A) j (.inl p) = first A j p := rfl
  have star (j) (hj : j < 256) : gramSchmidt ℝ (basisRow F (first A)) j = basisRow F (first A) j := by
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rw [gramSchmidt_def'' ℝ (basisRow F (first A)) j, sum_eq_zero fun i hi => ?_, add_zero]
      have := mem_Iio.1 hi
      rw [ih i this (by omega), row i (by omega), entry, first, if_pos hj, if_neg (by rw [Fin.val_ofNat]; omega)]
      simp
  refine ⟨fun j hj p => ?_, fun v => ⟨fun j => v (.ofNat _ j), fun p => ?_⟩, ⟨fun j i => if j = i then 1 else 0, fun j hj i => ?_, fun i p => ?_⟩,
    fun j hj i hi => ?_⟩
  · simp only [y j hj, first]
    split_ifs with c e
    all_goals try simp [corner_eq, show ∀ e : Fin 256, j ≠ 256 + e by omega, show (8380417 : Fq) = 0 from rfl]
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  · rw [sum_congr rfl fun j hj => by rw [y j (mem_range.1 hj)]]
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', if_pos (mem_range.2 (show 256 + p.val < 512 by omega))]
    exact congrArg v (Fin.ext (by rw [Fin.val_ofNat]; omega))
  · rw [d j hj]; beta_reduce; split <;> rfl
  · simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', if_pos (mem_range.2 (show i.val < 512 by omega)), first, if_pos i.isLt, y i (by omega),
      if_neg (show i.val ≠ 256 + p by omega), Fin.val_inj, eq_comm (a := p), and_true]
    split <;> rfl
  · rw [m j hj i hi, along, star j (by omega), ← real_inner_self_eq_norm_sq, row j (by omega), row j (by omega), abs_sub_comm,
      mul_div_mul_left _ _ (by norm_num [q]), entry, entry,
      show first A j (.ofNat _ j) = q by rw [first, if_pos (by omega), if_pos (by rw [Fin.val_ofNat]; omega)]]
    exact abs_sub_round _

end Glaze.Game.Named
