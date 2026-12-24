import WordProgramProof.Hiding
import WordProgramProof.RoundBounds
import WordProgramProof.PadValues
/-! The built instance: tower bits are trace bits, the codecs, completeness and hiding of the row's proof. -/
open Finset Classical Polynomial
namespace TowerProofs.SlotPrograms
open PT ReferenceVerifier GeneratorTree
attribute [local irreducible] instFintypeQ
section
variable {K : Type} [Field K] [CharP K 2]
theorem fix_up {y : K} {i} (h : y ^ 2 ^ 2 ^ i = y) : ∀ n, y ^ 2 ^ 2 ^ (i + n) = y
  | 0 => h
  | n + 1 => by rw [← add_assoc, pow_succ 2 (i + n), mul_two, pow_add, pow_mul, fix_up h n, fix_up h n]
/-- the trace of a product along the tower -/
theorem tr_prod (f : ℕ → K) (δ : ℕ → Bool) : ∀ n, (∀ i < n, f i ^ 2 ^ 2 ^ i = f i + bK (δ i)) → ∑ k ∈ range (2 ^ n), (∏ i ∈ range n, f i) ^ 2 ^ k = bK (∀ i < n, δ i)
  | 0, _ => by simp [bK]
  | n + 1, h => by
    have y : (∏ i ∈ range n, f i) ^ 2 ^ 2 ^ n = ∏ i ∈ range n, f i := by
      rw [← prod_pow]; refine prod_congr rfl fun i m => ?_
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (mem_range.1 m)
      rw [add_right_comm]; refine fix_up ?_ j
      rw [pow_succ 2 i, mul_two, pow_add, pow_mul, h i (by omega), add_pow_char_pow, h i (by omega)]; cases δ i <;> simp [bK, add_assoc, CharTwo.add_self_eq_zero]
    rw [pow_succ, mul_two, sum_range_add, ← sum_add_distrib, prod_range_succ]
    simp only [pow_add, pow_mul, ← add_pow_char_pow, mul_pow _ _ (2 ^ 2 ^ n), y, h n n.lt_succ_self, ← mul_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add, Nat.forall_lt_succ_right]
    have := tr_prod f δ n fun i l => h i (by omega)
    cases δ n <;> simp [bK] at this ⊢; exact this
end
theorem tQ_ok : ∀ i < 7, tQ i ^ 2 ^ 2 ^ i = tQ i + 1 := by simp only [← ReferenceVerifier.sq_eq]; decide +kernel
abbrev τ0 : List Q := [4, 5, 6, 0, 1, 2, 3].map tQ
def val (y : Q) : Q := Q.apl (t2p.getD · 0) y 128
theorem dual {b I} (hb : b < 128) (hI : I < 128) : bitT τ0 (t2p.getD b 0) I = bK (I = b) := by
  have e : ten τ0 I * t2p.getD b 0 = ∏ i ∈ range 7, (if I.testBit ((i + 3) % 7) then 1 else tQ i + 1) * if b.testBit ((i + 3) % 7) then tQ i else 1 := by
    rw [prod_mul_distrib, show t2p.getD b 0 = NL.qp ((List.range 7).map fun i => if b.testBit ((i + 3) % 7) then tQ i else 1) by simp [t2p, mat, hb], qp_eq, ← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
    simp only [ten, List.map, prod_range_succ, prod_range_zero, Nat.reduceAdd, Nat.reduceMod, Nat.testBit_succ, Nat.testBit_zero, decide_eq_true_eq, ← Nat.mod_two_not_eq_zero, ite_not, mul_one, one_mul]; ac_rfl
  have := tr_prod (fun i => (if I.testBit ((i + 3) % 7) then 1 else tQ i + 1) * if b.testBit ((i + 3) % 7) then tQ i else 1) (fun i => I.testBit ((i + 3) % 7) == b.testBit ((i + 3) % 7)) 7 fun i l => by
    cases I.testBit _ <;> cases b.testBit _ <;> simp [bK, mul_pow, add_pow_char_pow, tQ_ok i l, add_assoc, CharTwo.add_self_eq_zero, mul_comm]
  refine .trans ?_ (this.trans (congrArg bK (decide_eq_decide.2 ⟨fun x => Nat.eq_of_testBit_eq fun j => ?_, fun e => by simp [e]⟩)))
  · rw [bitT, e, ← sum_range_reflect, sum_range_succ, show 2 ^ 7 = 127 + 1 from rfl, sum_range_succ' _ 127]
    refine congrArg₂ (· + ·) (sum_congr rfl fun k m => ?_) ((fq _).trans (pow_one _).symm)
    have := mem_range.1 m; rw [fi, show 128 - (128 - 1 - k) = k + 1 by omega]
  · by_cases l : j < 7
    · simpa [show ((j + 4) % 7 + 3) % 7 = j by omega] using x ((j + 4) % 7) (by omega)
    · have := Nat.pow_le_pow_right two_pos (not_lt.1 l); rw [Nat.testBit_lt_two_pow (by omega), Nat.testBit_lt_two_pow (by omega)]
/-- TOWER BITS ARE TRACE BITS -/
theorem bit_val (y : Q) {I} (hI : I < 128) : bitT τ0 (val y) I = bK (y.bit I) := by
  have : bitT τ0 (val y) I = ∑ b ∈ range 128, bitT τ0 (t2p.getD b 0) I * toK (y.bit b) := by
    simp only [bitT, val, KL.apl_eq, fi, mul_sum, sum_mul, sum_pow_char_pow, ← mul_assoc, mul_pow _ (toK _)]; rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun k _ => by cases y.bit b <;> simp [toK]
  rw [this, sum_eq_single_of_mem I (mem_range.2 hI) fun b m n => by rw [dual (mem_range.1 m) hI, decide_eq_false n.symm]; exact zero_mul _, dual hI hI, decide_eq_true rfl]; exact one_mul _
/-- the symbols of the words x -/
def sym (x : ℕ → W) (j : ℕ) : Q := val (SlotProgramsModel.q2 (x (2 * j)) (x (2 * j + 1)))
theorem wds_sym (x) : (wds fun j => bitT τ0 (sym x j)) = x := funext fun i => BitVec.eq_of_getLsbD_eq fun l m => bK_inj (K := Q) (by
  rw [wds_bit (fun _ => bit_bit fq _ _) _ m, sym, bit_val _ (by omega), KL.q2_bit]
  rcases Nat.mod_two_eq_zero_or_one i with e | e <;> rw [e]
  · rw [if_pos (by omega), show 2 * (i / 2) = i by omega, Nat.mul_zero, Nat.zero_add]
  · rw [if_neg (by omega), show 2 * (i / 2) + 1 = i by omega, Nat.add_sub_cancel_left])
def ofB (f : ℕ → Bool) : Q := Q.of (Nat.ofBits fun i : Fin 128 => f i)
theorem ofB_bit (f) {i} (h : i < 128) : (ofB f).bit i = f i := (BitVec.getLsbD_ofNat ..).trans (by rw [decide_eq_true h, Bool.true_and, Nat.testBit_ofBits_lt _ _ h])
/-- the inverse of val -/
noncomputable def unval (z : Q) : Q := ofB fun I => bitT τ0 z I = 1
theorem val_unval (z) : val (unval z) = z := by
  have l : ∀ y, unval (val y) = y := fun y => BitVec.eq_of_getLsbD_eq fun i m => (ofB_bit _ m).trans (by rw [bit_val _ m]; show _ = y.bit i; cases y.bit i <;> simp [bK])
  obtain ⟨y, rfl⟩ := Finite.surjective_of_injective (Function.LeftInverse.injective l) z
  rw [l]
/-- a message as lanes -/
def enc (m : List Q) : List Q := m.flatMap fun y => [KeccakPrograms.e (KeccakPrograms.lo y), KeccakPrograms.e (KeccakPrograms.hi y)]
theorem dK_enc : ∀ m i, dK (enc m) i = gd m i
  | [], _ => by simp [dK, enc, gd]
  | y :: _, 0 => by show KeccakPrograms.e _ + _ * KeccakPrograms.e _ = y; rw [sh64]; exact BitVec.eq_of_getLsbD_eq fun i l => (Q.bit_add ..).trans (by
      have : ∀ o, ∀ j < 64, (BitVec.extractLsb' o 64 (show BitVec 128 from y)).getLsbD j = (show BitVec 128 from y).getLsbD (o + j) := fun o j u => by rw [BitVec.getLsbD_extractLsb', decide_eq_true u, Bool.true_and]
      rw [KeccakPrograms.e, KL.q2_bit, KL.q2_bit]; split
      · simpa [KeccakPrograms.lo] using this 0 i ‹_›
      · simpa [KeccakPrograms.hi, show 64 + (i - 64) = i by omega] using this 64 (i - 64) (by omega))
  | _ :: m, i + 1 => dK_enc m i
/-- the 16 data lanes of a column: two byte-sliced blocks of four symbols -/
noncomputable def encC (l : List Q) (n : ℕ) : W := let y := ofB fun i => (unval (l.getD (n / 8 * 4 + i / 8 % 4) 0)).bit (n / 2 % 4 * 32 + i / 32 * 8 + i % 8); if n % 2 = 0 then KeccakPrograms.lo y else KeccakPrograms.hi y
noncomputable def colB (x : ℕ → W) (l : List Q) : List W := (List.range 4).map x ++ (List.range 16).map (encC l)
variable {π : FamilyFormats.Par} {s : Sh} {P : Prog}
theorem dU_col (x y z) {i} (l : i < 8) : (C0 π s y).dU (colB x z) i = z.getD i 0 := by
  have e : ∀ k < 8, dK (((colB x z).take 20).map KeccakPrograms.e) (2 + k) = ofB fun i => (unval (z.getD (k / 4 * 4 + i / 8 % 4) 0)).bit (k % 4 * 32 + i / 32 * 8 + i % 8) := fun k u => by
    have g : ∀ n < 16, (((colB x z).take 20).map KeccakPrograms.e).getD (4 + n) 0 = KeccakPrograms.e (encC z n) := fun n h => by simp [colB, List.getElem?_append_right, h, show 4 + n < 20 by omega]
    have j : ∀ y, KeccakPrograms.e (KeccakPrograms.lo y) + Q.of (2 ^ 64) * KeccakPrograms.e (KeccakPrograms.hi y) = y := fun y => dK_enc [y] 0
    rw [dK, show 2 * (2 + k) = 4 + 2 * k by omega, add_assoc 4, g _ (by omega), g _ (by omega), encC, encC, if_pos (by omega), if_neg (by omega),
      show (2 * k + 1) / 8 = k / 4 by omega, show 2 * k / 8 = k / 4 by omega, show (2 * k + 1) / 2 = k by omega, show 2 * k / 2 = k by omega, j]
  simp only [C0]
  rw [← val_unval (z.getD i 0), val, KL.apl_eq (t2p.getD · 0), sum_grid 4 32]
  refine sum_congr rfl fun k m => ?_
  have m := mem_range.1 m
  rw [add_assoc, e _ (by omega), KL.apl_eq, sum_grid 4 32, sum_grid 4 8]
  refine sum_congr rfl fun a u => ?_
  have u := mem_range.1 u
  have g : ∀ j < 128, (SM.getD (4 * k + i % 4) #[]).getD j 0 = if j / 8 % 4 = i % 4 then t2p.getD (k * 32 + j / 32 * 8 + j % 8) 0 else 0 := fun j o => by
    simp [SM, mat, o, show 4 * k + i % 4 < 16 by omega, show (4 * k + i % 4) / 4 = k by omega]
  rw [sum_grid 4 8, sum_eq_single_of_mem (i % 4) (mem_range.2 (by omega)) fun b v n => sum_eq_zero fun c w => by
    have := mem_range.1 v; have := mem_range.1 w; rw [g _ (by omega), if_neg (by omega), zero_mul]]
  refine sum_congr rfl fun c w => ?_
  have := mem_range.1 w
  rw [g _ (by omega), if_pos (by omega), ofB_bit _ (by omega), show (i / 4 * 4 + k) % 4 = k by omega, show k * 32 + (a * 32 + (i % 4 * 8 + c)) / 32 * 8 + (a * 32 + (i % 4 * 8 + c)) % 8 = k * 32 + (a * 8 + c) by omega,
    show (i / 4 * 4 + k) / 4 * 4 + (a * 32 + (i % 4 * 8 + c)) / 8 % 4 = i by omega]
/-- size conditions on the extra symbol -/
def Sh.hz (s : Sh) (P : Prog) : Bool := P.NW / 2 < s.w * s.m ∧ P.NW / 2 + 63 + 2 * s.LR ≤ s.NS
variable (p : P.ok = true) (o : s.ok P = true) (z : s.hz P = true) (x : ℕ → W)
include p o z
theorem ho : (F0 π s P x).HO (C0 π s x) := by
  have := (Sh.el o).1; have z := of_decide_eq_true z; have f := F0_ok (π := π) p o x
  exact ⟨fq, p, ⟨rfl, f.num.2.1, f.num.2.2.1, z.1, by show P.NW / 2 + (1 + 2 * s.LR) + 62 ≤ s.NS; omega⟩, ⟨rfl, rfl, rfl⟩, fun a b e => Fin.ext (om_inj cantorQ 16 (by omega) _ (a.2.trans_le (by tauto)) _ (b.2.trans_le (by tauto)) e),
    fun q a b e => congrArg Prod.fst (finProdFinEquiv.injective e), XP_mon⟩
variable {y : ℕ → W} (r : P.Holds y fun n => x (4 + n))
include r
/-- the verifier of wp_safe accepts every released run on the words y, for all masks -/
theorem row_complete (ω) : let F := F0 π s P x; let C := C0 π s x; let d := F.mask (C := C) (sym y) ω
    Acc enc (fun n => some (colB x (F.colH C d (om cbQ n)))) (F.gp (F.hon C d)) (.coin 0 fun c => C.V F.front (C.seed c)) :=
  have w := (Sh.el o).1.2.2.1
  Fr.complete (ho p o z x) (Fr.val (ho p o z x) ((wds_sym y).symm ▸ r) ω) (fun m => ⟨funext (dK_enc m), funext (dK_enc m)⟩) fun _ => ⟨_, rfl, fun i l => by interval_cases i <;> rfl,
    fun i (l : i ≤ s.w + 2) => (dU_col _ _ _ (by omega)).trans (gd_vec _ (Nat.lt_succ_of_le l))⟩
/-- the two hiding conditions at the built tables: the right side does not read y -/
theorem row_hide (St v q) {x0} (hx : ∀ j, (C0 π s x).ps q j ≠ x0) (Z : (Fin (s.w + 1) → Q) → Prop) : let F := F0 π s P x; let C := C0 π s x
    pr (fun ω : F.Om C => play St (F.gp (F.hon C (F.mask (sym y) ω))) [] = some (v, q) ∧ Z fun i => (cmb XP s.K0 (F.tb (F.mask (sym y) ω) i)).eval (om cbQ x0)) =
      pr (fun τ : F.Tp C => play St (F.gp (F.sim τ)) [] = some (v, q)) * pr Z := Fr.hide (ho p o z x) ((wds_sym y).symm ▸ r) St v q hx Z
#print axioms row_complete
#print axioms row_hide
end TowerProofs.SlotPrograms
