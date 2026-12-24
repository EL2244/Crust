import Aggregate.Inner.Proof.Machine.Base
import Aggregate.Inner.Proof.Machine.R3A

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.R3

open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum

theorem mono_sum {E : Type} [Field E] (η : ℕ → E) {α : Type} (s : Finset α) (f : α → ℕ → ℕ) :
    mono η (fun t => ∑ j ∈ s, f j t) = ∏ j ∈ s, mono η (f j) := by
  unfold mono
  rw [prod_comm]
  exact prod_congr rfl fun t _ => by rw [prod_pow_eq_pow_sum]

theorem mono_mul {E : Type} [Field E] (η : ℕ → E) (c : ℕ) (x : ℕ → ℕ) :
    mono η (fun t => c * x t) = mono η x ^ c := by
  unfold mono
  rw [← prod_pow]
  exact prod_congr rfl fun t _ => by rw [← pow_mul, mul_comm]

theorem mono_zero {E : Type} [Field E] (η : ℕ → E) : mono η (fun _ => 0) = 1 := by simp [mono]

theorem pow_bits {E : Type} [CommMonoid E] (V : E) : ∀ (n L : ℕ), L < 2 ^ n →
    ∏ k ∈ range n, (if L.testBit k then V ^ 2 ^ k else 1) = V ^ L
  | 0, L, h => by simp at h; simp [h]
  | n + 1, L, h => by
    rw [prod_range_succ]
    have e : L = L % 2 ^ n + 2 ^ n * (L / 2 ^ n) := (Nat.mod_add_div L (2 ^ n)).symm
    have hq : L / 2 ^ n < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity)]; rw [pow_succ] at h; omega
    have hb : ∀ k < n, L.testBit k = (L % 2 ^ n).testBit k := fun k hk => by
      rw [Nat.testBit_mod_two_pow]; simp [hk]
    rw [prod_congr rfl fun k hk => by rw [hb k (mem_range.1 hk)],
      pow_bits V n (L % 2 ^ n) (Nat.mod_lt _ (by positivity))]
    have ht : L.testBit n = decide (L / 2 ^ n = 1) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.mod_eq_of_lt hq]
    conv_rhs => rw [e, pow_add, pow_mul]
    rw [ht]
    generalize L / 2 ^ n = w at hq
    interval_cases w <;> simp

variable {K : Type} [Field K] [Algebra (ZMod 2) K] (M : Rm K) {E : Type} [Field E] [CharP E 2]
  (η : ℕ → E) (b : Tab K)

def nr : ℕ := M.lc + 1

def hf (y : ℕ) : Fin 2 := half M.lc y
def cl (y : ℕ) : ℕ := y % 2 ^ M.lc

noncomputable def U (x : ℕ) : E := M.slotBase η b (hf M (x % 2 ^ nr M)) (cl M (x % 2 ^ nr M)) (x / 2 ^ nr M)

noncomputable def Bk (k x : ℕ) : E :=
  match M.alpha (16 * cl M (x % 2 ^ nr M) + x / 2 ^ nr M) with
  | some a => if (M.limbAt b (hf M (x % 2 ^ nr M)) a).testBit k then 1 else 0
  | none => 0

noncomputable def Lf (z : ℕ) : E :=
  1 + Bk M b (z / 2 ^ (nr M + 4)) (z % 2 ^ (nr M + 4)) * U M η b (z % 2 ^ (nr M + 4)) ^ 2 ^ (z / 2 ^ (nr M + 4))

theorem slot_prod (y : ℕ) (hy : y < 2 ^ nr M) (j : ℕ) :
    ∏ k ∈ range 32, (1 + Bk M b k (2 ^ nr M * j + y) * U M η b (2 ^ nr M * j + y) ^ 2 ^ k) =
      match M.beta (16 * cl M y + j), M.alpha (16 * cl M y + j) with
      | some x, some a => M.V1 η b (hf M y) x ^ M.limbAt b (hf M y) a
      | _, _ => 1 := by
  have hm : (2 ^ nr M * j + y) % 2 ^ nr M = y := by rw [Nat.mul_add_mod]; exact Nat.mod_eq_of_lt hy
  have hd : (2 ^ nr M * j + y) / 2 ^ nr M = j := by
    rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hy, add_zero]
  simp only [Bk, U, hm, hd, Rm.slotBase]
  rcases hb : M.beta (16 * cl M y + j) with _ | x <;> rcases ha : M.alpha (16 * cl M y + j) with _ | a
  · simp
  · simp
  · simp
  · dsimp only
    rw [← pow_bits (M.V1 η b (hf M y) x) 32 (M.limbAt b (hf M y) a)
      ((limb_lt M.β _ _).trans (by norm_num))]
    refine prod_congr rfl fun k _ => ?_
    split
    · rw [one_mul, add_frob, one_pow, ← add_assoc, add_right_comm, CharTwo.add_self_eq_zero, zero_add]
    · rw [zero_mul, add_zero]

theorem cell_eq (y : ℕ) (hy : y < 2 ^ nr M) :
    lift (nr M) 9 (Lf M η b) y = M.Cc η b (hf M y) (cl M y) := by
  unfold lift Rm.Cc Rm.cellVec
  rw [mono_sum, show 2 ^ 9 = 16 * 32 by norm_num, prod_mul_range, prod_comm]
  refine prod_congr rfl fun j hj => ?_
  have hj := mem_range.1 hj
  have hx : 2 ^ nr M * j + y < 2 ^ (nr M + 4) := by
    rw [pow_add]; nlinarith
  have h1 : ∏ k ∈ range 32, Lf M η b (2 ^ nr M * (16 * k + j) + y) =
      ∏ k ∈ range 32, (1 + Bk M b k (2 ^ nr M * j + y) * U M η b (2 ^ nr M * j + y) ^ 2 ^ k) := by
    refine prod_congr rfl fun k _ => ?_
    have e : 2 ^ nr M * (16 * k + j) + y = 2 ^ (nr M + 4) * k + (2 ^ nr M * j + y) := by
      rw [pow_add]; ring
    unfold Lf
    rw [e, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hx, add_zero, Nat.mul_add_mod,
      Nat.mod_eq_of_lt hx]
  rw [h1, slot_prod M η b y hy j]
  rcases M.beta (16 * cl M y + j) with _ | x <;> rcases M.alpha (16 * cl M y + j) with _ | a
  · exact (mono_zero η).symm
  · exact (mono_zero η).symm
  · exact (mono_zero η).symm
  · exact (mono_mul η _ _).symm

omit [CharP E 2] in
theorem lifts :
    lift (nr M) 1 (lift (nr M + 1) 2 (lift (nr M + 3) 2 (lift (nr M + 5) 2
      (lift (nr M + 7) 2 (Lf M η b))))) = lift (nr M) 9 (Lf M η b) := by
  rw [lift_lift (nr M + 5) 2 2, lift_lift (nr M + 3) 2 4, lift_lift (nr M + 1) 2 6,
    lift_lift (nr M) 1 8]

theorem cells_in (pc : ℕ → E) :
    extHalves M.lc pc (pc M.lc) (M.Cc η b) = ext (nr M) (lift (nr M) 9 (Lf M η b)) pc := by
  rw [extHalves_flat]
  exact ext_congr (fun _ _ => rfl) fun y hy => (cell_eq M η b y hy).symm

theorem leaves_split (P : ℕ → E) :
    ext (nr M + 9) (Lf M η b) P + 1 = ∑ k ∈ range 32, eqv 5 (drop (nr M + 4) P) k *
      ext (nr M + 4) (fun x => Bk M b k x * U M η b x ^ 2 ^ k) P := by
  have h1 : ext (nr M + 9) (Lf M η b) P + 1 =
      ext (nr M + 9) (fun z => Lf M η b z + 1) P := by
    unfold ext
    simp only [mul_add, mul_one, sum_add_distrib, sum_eqv_one]
  rw [h1, show nr M + 9 = nr M + 4 + 5 by ring, ext_add]
  refine sum_congr rfl fun k hk => ?_
  congr 1
  refine ext_congr (fun _ _ => rfl) fun x hx => ?_
  unfold Lf
  rw [Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hx, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hx, add_right_comm, CharTwo.add_self_eq_zero, zero_add]

omit [CharP E 2] in
theorem vtrue_iff (c : CellOut E) : M.VTrue η b c ↔ c.v = ext (nr M + 4) (U M η b) c.xp := by
  unfold Rm.VTrue
  rw [ext_add]
  refine Iff.of_eq (congrArg _ (sum_congr rfl fun j _ => ?_))
  congr 1
  rw [extHalves_flat]
  refine ext_congr (fun _ _ => rfl) fun y hy => ?_
  replace hy : y < 2 ^ nr M := hy
  unfold U
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hy, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hy,
    add_zero]
  rfl

omit [CharP E 2] in
theorem bk_high (k x : ℕ) (hk : 23 ≤ k) : (Bk M b k x : E) = 0 := by
  unfold Bk
  split
  · next a _ =>
    have : (M.limbAt b (hf M (x % 2 ^ nr M)) a).testBit k = false :=
      Nat.testBit_lt_two_pow ((limb_lt M.β _ _).trans_le (Nat.pow_le_pow_right (by norm_num) hk))
    simp [this]
  · rfl

end Aggregate.Iop.Inner.R3
