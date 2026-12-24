import Block.Controls.Proof.Keying
import Common.Tools.Norm
/-! # Sharings among two parties, and the lists of share conversion -/
noncomputable section
namespace Block.Controls
open Common Common.Threshold Common.Channels Moulin MoulinUnaided Finset Classical Function Middle
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open IdealSigner (Oracle)

variable {i : ℕ} (K : Type) [_root_.Field K]
theorem rank_fst (i : ℕ) : rank {i, i + 1} i = 1 := by
  rw [rank, show ({i, i + 1} : Finset ℕ).filter (· ≤ i) = {i} by ext; simp; omega]; rfl
theorem rank_snd (i : ℕ) : rank {i, i + 1} (i + 1) = 2 := by
  rw [rank, filter_true_of_mem (by simp), card_pair (by omega)]
theorem Good.filter (h : Good i) : (com i).parties.filter bad = {i + 1} := by
  ext; unfold Good at h; simp [com, bad]; omega
theorem Good.fit (h : Good i) : Fit bad (com i) := by
  have : #(com i).parties = 2 := card_pair (Nat.ne_add_one i)
  exact ⟨le_rfl, this.ge, this.le.trans (by decide), by rw [h.filter, card_singleton]; exact one_lt_two⟩
theorem Good.sharing (h : Good i) {V : Type} [AddCommGroup V] [Module K V] (k : V) (ψ j) :
    sharing K (com i) bad k ψ j = vanish K (com i) bad j • k := by
  rw [Block.sharing, h.filter, filter_false_of_mem fun e _ => by simp [com], sum_empty, add_zero]
theorem Good.vanish (h : Good i) : vanish K (com i) bad i = 1 - 1 / 2 := by
  rw [Block.vanish, h.filter, prod_singleton]; simp only [com, rank_fst, rank_snd]; norm_num
theorem lagrange_two : lagrange K {i, i + 1} {i, i + 1} i = 2 := by
  rw [lagrange, show ({i, i + 1} : Finset ℕ).erase i = {i + 1} by ext; simp, prod_singleton, rank_fst, rank_snd]
  norm_num
variable {K}
theorem two_half {V : Type} [AddCommGroup V] [Module K V] (h : (2 : K) ≠ 0) (a b : V) : (2 : K) • ((1 - 1 / 2 : K) • a + b) = a + b + b := by
  rw [smul_add, smul_smul, show (2 : K) * (1 - 1 / 2) = 1 by field_simp; ring, one_smul, two_smul, add_assoc]
theorem two_p : (2 : Fp) ≠ 0 := by decide +kernel
theorem two_q : (2 : Fq) ≠ 0 := by decide +kernel
/-- The points of the honest receiver. -/
def dealt (x : Keying) : Dealt := ((1 - 1 / 2 : Fp) • x.M, (1 - 1 / 2 : Fq) • ((modq x.wide.1, fun l => (x.wide.2 l : Fq)) : Wide Fq))
theorem pads_zero (h : Good i) {t : Task} (e : t.S = {i, i + 1}) (f : ℕ → Pads) :
    (∑ j ∈ t.S.erase i, if bad j then (0 : Pads) else f j) = 0 :=
  sum_eq_zero fun j hj => if_pos (by unfold Good at h; simp [e] at hj; unfold bad; omega)
/-- What the honest party of `S` gets if all named values are 0. -/
theorem deliver_lead (h : Good i) {t : Task} (e : t.S = {i, i + 1}) (x : Totals) (u) : deliver bad t named0 x u i =
    ⟨x.keying, x.batch, x.wide, 0, x.dithers, (deliver bad t named0 x u i).dealt, 0⟩ := by
  simp only [deliver, h.lead e, if_true, Pi.zero_apply, sum_const_zero, sub_zero, pads_zero h e]
theorem deliver_dealt (h : Good i) {t : Task} (e : t.receivers = some (com i)) (s) (x : Keying) (u j) :
    (deliver bad t named0 ⟨x.total s, 0, x.wide, 0⟩ u j).dealt =
      (vanish Fp (com i) bad j • x.M, vanish Fq (com i) bad j • (modq x.wide.1, fun l => (x.wide.2 l : Fq))) := by
  simp only [deliver, e, Option.elim, h.sharing Fp, h.sharing Fq, Pi.zero_apply, zero_add]; split_ifs <;> rfl
theorem listing_smul (W : Weights) (c : Fq) (y : Wide Fq) (l) : listing W (c • y) l = c * listing W y l := by
  simp only [listing, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_add, mul_sum, mul_left_comm c]
theorem valMinAbs_mid {x : ℤ} (h : |x| ≤ 2 ^ 42 + 2 ^ 20) : (x : Fp).valMinAbs = x := by
  refine (ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩
  rw [abs_le] at h
  rw [Set.mem_Ioc, show ((Moulin.P : ℕ) : ℤ) = 16476570255361 from rfl]
  omega
variable {g : Table} {sid : ℕ} {s : Pair} {x : Keying} {D : Auth} (hs : size s.1 ≤ 4) (hD : x.M.1 + D.1 = keyVec s) (hx : Short x)
include hs hD hx
theorem dq_eq : dqOf D (conv x).1 = s.1 - x.wide.1 := funext fun k => by
  have e : (conv x).1 k + D.1.s1 k = ((s.1 k - x.wide.1 k : ℤ) : Fp) := by
    have := congrFun ((KeyVec.s1_add ..).symm.trans ((congrArg KeyVec.s1 hD).trans (s1_keyVec s))) k
    simp only [Pi.add_apply, modP] at this
    simp only [conv]; push_cast; rw [← this]; ring
  have := size_le_iff_abs.1 hs k; have := hx.1 k
  rw [dqOf, e, valMinAbs_mid ((abs_sub _ _).trans (by push_cast at *; omega))]; rfl
theorem conforms (h : Good i) : Conforms (com i) (W0 g sid x) (Xi g sid x D) (dqOf D (conv x).1)
    fun j => if j = 0 then listing (W0 g sid x) (dealt x).2 else 0 := fun l => by
  set W := W0 g sid x
  set v := listing W (modq x.wide.1, fun l => (x.wide.2 l : Fq)) l with hv
  have e : Xi g sid x D l = ((weigh W s.1 l + x.wide.2 l : ℤ) : Fp) := by
    have := (KeyVec.s1_add ..).symm.trans ((congrArg KeyVec.s1 hD).trans (s1_keyVec s))
    simp only [Xi, Pi.add_apply, Keying.X, Block.shift, conv, Int.cast_add, weigh_cast, ← this, mul_add, sum_add_distrib]; ring
  have b : |weigh W s.1 l| ≤ 2 ^ 20 := by
    refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ (128 * 4) fun k _ => ?_).trans (by simp))
    have := (W l k).2
    rw [abs_mul]; exact mul_le_mul (by rw [abs_le]; omega) (size_le_iff_abs.1 hs k) (abs_nonneg _) (by norm_num)
  refine ⟨.C v - .C (v / 2) * .X, ?_, ?_, fun j hj => ?_⟩
  · exact lt_of_le_of_lt (show _ ≤ (1 : WithBot ℕ) by compute_degree) (show (1 : WithBot ℕ) < (2 : ℕ) by decide)
  · have := hx.2 l
    rw [e, valMinAbs_mid ((abs_add_le _ _).trans (by omega)), dq_eq hs hD hx, hv, listing_wide W s.1]
    simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X, mul_zero, sub_zero, weigh, cw, Pi.add_apply]
    push_cast; rfl
  · have hl : listing W (dealt x).2 l = (1 - 1 / 2) * v := by
      rw [hv]; exact listing_smul ..
    have hj : j = i ∨ j = i + 1 := by simpa [com] using hj
    clear_value v W
    rcases hj with hj | hj
    · simp only [hj, com, rank_fst]; rw [if_pos (by decide), hl]; simp; ring
    · simp only [hj, com, rank_snd]; rw [if_neg (by decide)]; simp [two_q]
end Block.Controls
