import Aggregate.Inner.Proof.Machine.R3B
import Aggregate.Unregistered.Proof.Inner.MachineBase

open Finset Polynomial Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot
open scoped Classical

namespace Aggregate.Iop.Inner.Any.R3

export Aggregate.Iop.Inner.R3 (all_bind all_draw nd_all_draw ext aff_ext' ext_congr ext_add half extHalves_flat prod_mul_range lift lift_lift ext_bits add_eq_zero' add_frob sum_frob eqv_frob ext_frob hor_range root2_sq root2_iter small lt_one chance_monomials layer_start layer_deg layer_end layer_sound layer_live testBit_sum wordNat_testBit limb_lt limb_testBit mono_sum mono_mul mono_zero pow_bits)

open Aggregate.Iop.Front Aggregate.Iop.Complete Aggregate.Iop.Inner.Trees Aggregate.Iop.Inner.Sum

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

end Aggregate.Iop.Inner.Any.R3
