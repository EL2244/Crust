import Refine.Aggregate.Proof.Messages.MathRow
import Refine.Aggregate.Proof.Messages.MathWord
import Refine.Aggregate.Proof.Messages.MathWords
open Aggregate.Iop.MessageClaim

open Finset Aggregate.Iop Aggregate.Iop.MessageClaim

namespace Refine.Aggregate.Codes

variable {E : Type} [Field E]

theorem eqN_succ_lo (k : ℕ) (x : ℕ → E) (j : ℕ) (hj : j < 2 ^ k) :
    eqN (k + 1) x j = eqN k x j * (1 - x k) := by
  have := eqN_add k 1 x j 0 hj
  simpa [eqN] using this

theorem eqN_succ_hi (k : ℕ) (x : ℕ → E) (j : ℕ) (hj : j < 2 ^ k) :
    eqN (k + 1) x (2 ^ k + j) = eqN k x j * x k := by
  have := eqN_add k 1 x j 1 hj
  rw [mul_one, add_comm j] at this
  rw [this]
  simp [eqN]

theorem sum_eqN_hi (k : ℕ) (x : ℕ → E) (u : ℕ) (hu : u ≤ 2 ^ k) :
    ∑ j ∈ range (2 ^ k + u), eqN (k + 1) x j =
      (∑ j ∈ range (2 ^ k), eqN k x j) * (1 - x k) + (∑ j ∈ range u, eqN k x j) * x k := by
  rw [sum_range_add, sum_mul, sum_mul]
  congr 1
  · exact sum_congr rfl fun j hj => eqN_succ_lo k x j (mem_range.1 hj)
  · exact sum_congr rfl fun j hj => eqN_succ_hi k x j (lt_of_lt_of_le (mem_range.1 hj) hu)

theorem sum_eqN (n : ℕ) (x : ℕ → E) : ∑ j ∈ range (2 ^ n), eqN n x j = 1 := by
  induction n with
  | zero => simp [eqN]
  | succ n ih => rw [pow_succ, mul_two, sum_eqN_hi n x _ le_rfl, ih]; ring

def belowGo (slot : ℕ → E) (t : ℕ) : ℕ → E → E → E
  | 0, s, _ => s
  | k + 1, s, p =>
    if t.testBit k then belowGo slot t k (s + p * (1 + slot k)) (p + p * (1 + slot k))
    else belowGo slot t k s (p * (1 + slot k))

def below (slot : ℕ → E) (n t : ℕ) : E := if t / 2 ^ n ≠ 0 then 1 else belowGo slot t n 0 1

theorem belowGo_eq [CharP E 2] (slot : ℕ → E) (t k : ℕ) (s p : E) :
    belowGo slot t k s p = s + p * ∑ j ∈ range (t % 2 ^ k), eqN k slot j := by
  induction k generalizing s p with
  | zero => simp [belowGo, Nat.mod_one]
  | succ k ih =>
    have hu : t % 2 ^ k < 2 ^ k := Nat.mod_lt _ (Nat.two_pow_pos k)
    rw [belowGo, Nat.mod_pow_succ, ih, ih]
    split_ifs with h
    · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at h
      rw [h, mul_one, add_comm (t % 2 ^ k), sum_eqN_hi k slot _ hu.le, sum_eqN, CharTwo.sub_eq_add]
      have : p + p * (1 + slot k) = p * slot k := by
        rw [mul_add, mul_one, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
      rw [this]; ring
    · rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_iff] at h
      rw [show t / 2 ^ k % 2 = 0 by omega, mul_zero, add_zero,
        sum_congr rfl fun j hj => eqN_succ_lo k slot j (lt_trans (mem_range.1 hj) hu), ← sum_mul,
        CharTwo.sub_eq_add]
      ring

theorem below_eq [CharP E 2] (slot : ℕ → E) (n t : ℕ) :
    below slot n t = ∑ j ∈ range (min t (2 ^ n)), eqN n slot j := by
  unfold below
  split_ifs with h
  · have : 2 ^ n ≤ t := by
      by_contra hl
      exact h (Nat.div_eq_of_lt (not_le.1 hl))
    rw [min_eq_right this, sum_eqN]
  · have : t < 2 ^ n := by
      rw [ne_eq, not_not, Nat.div_eq_zero_iff] at h
      exact h.resolve_left (Nat.two_pow_pos n).ne'
    rw [belowGo_eq, Nat.mod_eq_of_lt this, min_eq_left this.le, zero_add, one_mul]

def blkFrom (sp b : ℕ) : ℕ := sp - 64 * b
def blkStart (sp b : ℕ) : ℕ := 64 * b + blkFrom sp b - sp
def blkLen (sp n b : ℕ) : ℕ := min (64 - blkFrom sp b) (n - blkStart sp b)

def blkCount (sp n : ℕ) : ℕ := (sp + n + 63) / 64

theorem blkCount_le (sp ln n : ℕ) (h6 : 6 ≤ ln) (hn : n + sp ≤ 2 ^ ln) : blkCount sp n ≤ 2 ^ (ln - 6) := by
  have e : 2 ^ ln = 64 * 2 ^ (ln - 6) := by
    rw [show (64 : ℕ) = 2 ^ 6 from rfl, ← pow_add, Nat.add_sub_cancel' h6]
  have := Nat.two_pow_pos (ln - 6)
  unfold blkCount; omega

theorem blkLen_below (sp n b : ℕ) (h : b < sp / 64) : blkLen sp n b = 0 := by
  unfold blkLen blkStart blkFrom; omega

theorem blk_bounds (sp n b : ℕ) (hsp : sp ≤ 64) :
    blkFrom sp b + blkLen sp n b ≤ 64 ∧ (b < blkCount sp n → blkStart sp b + blkLen sp n b ≤ n) := by
  unfold blkCount blkLen blkStart blkFrom; omega

def blkTerm (sp : ℕ) (high low col : ℕ → E) (n b : ℕ) : E :=
  high b * ∑ l ∈ range (blkLen sp n b), col (blkStart sp b + l) * low (blkFrom sp b + l)

def blocksSum (sp : ℕ) (high low col : ℕ → E) (n : ℕ) : E := ∑ b ∈ range (blkCount sp n), blkTerm sp high low col n b

theorem sum_below (sp : ℕ) (high low col : ℕ → E) (n : ℕ) : ∑ b ∈ range (sp / 64), blkTerm sp high low col n b = 0 :=
  sum_eq_zero fun b hb => by simp [blkTerm, blkLen_below sp n b (mem_range.1 hb)]

theorem sum_window (f : ℕ → E) (a m N : ℕ) (h : a + m ≤ N) :
    ∑ l ∈ range N, (if a ≤ l ∧ l < a + m then f (l - a) else 0) = ∑ l ∈ range m, f l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add, sum_range_add, sum_eq_zero fun l hl => if_neg (by have := mem_range.1 hl; omega),
    sum_eq_zero (s := range d) fun l _ => if_neg (by omega), zero_add, add_zero]
  exact sum_congr rfl fun l hl => by
    rw [if_pos (by have := mem_range.1 hl; omega), Nat.add_sub_cancel_left]

def highTab (ln : ℕ) (slot : ℕ → E) (weight : E) (b : ℕ) : E := weight * eqN (ln - 6) (fun i => slot (6 + i)) b
def lowTab (slot : ℕ → E) (l : ℕ) : E := eqN 6 slot l

theorem blocksSum_eq (sp ln : ℕ) (hsp : sp ≤ 64) (h6 : 6 ≤ ln) (slot col : ℕ → E) (weight : E) (n : ℕ) :
    blocksSum sp (highTab ln slot weight) (lowTab slot) col n =
      weight * ∑ r ∈ range n, eqN ln slot (sp + r) * col r := by
  have hB : sp + n ≤ 64 * blkCount sp n := by unfold blkCount; omega
  rw [← sum_window (fun r => eqN ln slot (sp + r) * col r) sp n _ hB, sum_range_mul', mul_sum, blocksSum]
  refine sum_congr rfl fun b hb => ?_
  rw [blkTerm, ← sum_window (fun l => col (blkStart sp b + l) * lowTab slot (blkFrom sp b + l)) (blkFrom sp b) _ 64
    (blk_bounds sp n b hsp).1, mul_sum, mul_sum]
  refine sum_congr rfl fun l hl => ?_
  have hl := mem_range.1 hl
  have hc : (blkFrom sp b ≤ l ∧ l < blkFrom sp b + blkLen sp n b) ↔ (sp ≤ 64 * b + l ∧ 64 * b + l < sp + n) := by
    unfold blkLen blkStart blkFrom; omega
  by_cases h : blkFrom sp b ≤ l ∧ l < blkFrom sp b + blkLen sp n b
  · have h' := hc.1 h
    have e := eqN_add 6 (ln - 6) slot l b hl
    rw [Nat.add_sub_cancel' h6] at e
    have e1 : blkStart sp b + (l - blkFrom sp b) = 64 * b + l - sp := by
      have := h.1
      unfold blkStart blkFrom at *; omega
    rw [if_pos h, if_pos h', e1, show blkFrom sp b + (l - blkFrom sp b) = l by omega,
      show sp + (64 * b + l - sp) = l + 2 ^ 6 * b by omega, e, highTab, lowTab]
    ring
  · rw [if_neg h, if_neg (fun h' => h (hc.2 h')), mul_zero, mul_zero]

def padAt (words bits : ℕ → E) (len : ℕ) : E := rowAt words bits (padW len)

def padCol (words bits : ℕ → E) (R : MsgList) (r : ℕ) : E :=
  padAt words bits (R.getD r []).length + padAt words bits (R.getD 0 []).length

def restTerm (words bits : ℕ → E) (R : MsgList) (r i : ℕ) : E :=
  words i * setSum bits (bodyW (R.getD r []) i ^^^ bodyW (R.getD 0 []) i)

def restCol (words bits : ℕ → E) (most : ℕ) (R : MsgList) (r : ℕ) : E := ∑ i ∈ range most, restTerm words bits R r i

theorem restTerm_skip (words bits : ℕ → E) (R : MsgList) (r i : ℕ)
    (h : bodyW (R.getD r []) i = bodyW (R.getD 0 []) i) : restTerm words bits R r i = 0 := by
  rw [restTerm, h]; simp

structure LeafM (E : Type) where
  weight : E
  pick : MsgList
  most : ℕ
  (varied mixed : Bool)

structure LeafM.Ok (sp ln : ℕ) (l : LeafM E) : Prop where
  spare : sp ≤ 64
  pos : 0 < l.pick.length
  fits : l.pick.length + sp ≤ 2 ^ ln
  short : ∀ m ∈ l.pick, m.length ≤ 207
  most_le : l.most ≤ 26
  le_most : ∀ m ∈ l.pick, nw m.length ≤ l.most
  same : l.varied = false → ∀ m ∈ l.pick, m = l.pick.getD 0 []
  even : l.mixed = false → ∀ m ∈ l.pick, m.length = (l.pick.getD 0 []).length

namespace LeafM
variable (sp ln : ℕ) (slot row : ℕ → E) (l : LeafM E)

def first : E :=
  l.weight * below slot ln (l.pick.length + sp) * rowAt (rowWords row) (rowBits row) (sw (l.pick.getD 0 []))
def pads : E :=
  blocksSum sp (highTab ln slot l.weight) (lowTab slot) (padCol (rowWords row) (rowBits row) l.pick) l.pick.length
def rest : E :=
  blocksSum sp (highTab ln slot l.weight) (lowTab slot) (restCol (rowWords row) (rowBits row) l.most l.pick) l.pick.length

end LeafM

variable [CharP E 2]

theorem getD_mem (R : MsgList) (r : ℕ) (h : r < R.length) : R.getD r [] ∈ R := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem column_eq {sp ln : ℕ} {l : LeafM E} (h : l.Ok sp ln) (words bits : ℕ → E) (r : ℕ) (hr : r < l.pick.length) :
    rowAt words bits (sw (l.pick.getD r [])) = rowAt words bits (sw (l.pick.getD 0 [])) +
      (padCol words bits l.pick r + restCol words bits l.most l.pick r) := by
  have mr := getD_mem _ r hr
  have m0 := getD_mem _ 0 h.pos
  have e (m : List MessageClaim.Octet) (hm : m ∈ l.pick) :
      rowAt words bits (sw m) = rowAt words bits (bodyW m) + padAt words bits m.length := by
    rw [padAt, ← rowAt_xor]
    exact rowAt_congr (fun _ _ => rfl) (fun _ _ => rfl) fun i hi => sw_eq m (h.short m hm) i hi
  have e2 : restCol words bits l.most l.pick r =
      rowAt words bits (bodyW (l.pick.getD r [])) + rowAt words bits (bodyW (l.pick.getD 0 [])) := by
    rw [← rowAt_xor, rowAt, restCol]
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show l.most ≤ 27 from le_trans h.most_le (by omega))
    rw [hd, sum_range_add, sum_eq_zero (s := range d) fun i _ => by
      rw [bodyW_of_le _ _ (le_trans (h.le_most _ mr) (by omega)),
        bodyW_of_le _ _ (le_trans (h.le_most _ m0) (by omega))]; simp, add_zero]
    rfl
  rw [e _ mr, e _ m0, e2, padCol]
  have two : (2 : E) = 0 := CharTwo.two_eq_zero
  linear_combination (-(rowAt words bits (bodyW (l.pick.getD 0 [])) + padAt words bits (l.pick.getD 0 []).length)) * two

theorem leaf_all {sp ln : ℕ} (h6 : 6 ≤ ln) (slot row : ℕ → E) {l : LeafM E} (h : l.Ok sp ln) :
    l.first sp ln slot row + l.pads sp ln slot row + l.rest sp ln slot row =
      l.weight * MM ln (wordAt sp l.pick) slot row := by
  have hf := h.fits
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (show sp + l.pick.length ≤ 2 ^ ln by omega)
  have e : MM ln (wordAt sp l.pick) slot row =
      (∑ j ∈ range sp, eqN ln slot j) * rowAt (rowWords row) (rowBits row) (sw (l.pick.getD 0 [])) +
      ∑ r ∈ range l.pick.length, eqN ln slot (sp + r) *
        rowAt (rowWords row) (rowBits row) (sw (l.pick.getD r [])) := by
    rw [MM, MessageClaim.ext, hd, sum_range_add, sum_range_add, sum_mul,
      sum_eq_zero (s := range d) fun j _ => by
        rw [msgAt_eq, rowAt_zero _ _ _ fun i _ => by rw [wordAt, if_neg (by omega)], mul_zero], add_zero]
    congr 1
    · refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      rw [msgAt_eq]
      congr 2
      funext i
      rw [wordAt, if_pos (by omega), show j - sp = 0 by omega]
    · refine sum_congr rfl fun j hj => ?_
      have hj := mem_range.1 hj
      rw [msgAt_eq]
      congr 2
      funext i
      rw [wordAt, if_pos (by omega), Nat.add_sub_cancel_left]
  rw [e, sum_congr (s₁ := range l.pick.length) rfl fun r hr => by rw [column_eq h _ _ r (mem_range.1 hr)]]
  rw [LeafM.first, LeafM.pads, LeafM.rest, blocksSum_eq sp ln h.spare h6, blocksSum_eq sp ln h.spare h6, below_eq,
    min_eq_left hf, add_comm l.pick.length sp, sum_range_add]
  simp only [mul_add, sum_add_distrib, ← sum_mul]
  ring

theorem pads_even {sp ln : ℕ} (h6 : 6 ≤ ln) (slot row : ℕ → E) {l : LeafM E} (h : l.Ok sp ln)
    (hm : l.mixed = false ∨ l.varied = false) : l.pads sp ln slot row = 0 := by
  rw [LeafM.pads, blocksSum_eq sp ln h.spare h6, sum_eq_zero fun r hr => ?_, mul_zero]
  have mr := getD_mem _ r (mem_range.1 hr)
  have : (l.pick.getD r []).length = (l.pick.getD 0 []).length := by
    rcases hm with hm | hm
    · exact h.even hm _ mr
    · rw [h.same hm _ mr]
  rw [padCol, this, CharTwo.add_self_eq_zero, mul_zero]

omit [CharP E 2] in
theorem rest_same {sp ln : ℕ} (h6 : 6 ≤ ln) (slot row : ℕ → E) {l : LeafM E} (h : l.Ok sp ln)
    (hm : l.varied = false) : l.rest sp ln slot row = 0 := by
  rw [LeafM.rest, blocksSum_eq sp ln h.spare h6, sum_eq_zero fun r hr => ?_, mul_zero]
  have mr := getD_mem _ r (mem_range.1 hr)
  rw [restCol, sum_eq_zero fun i _ => restTerm_skip _ _ _ _ _ (by rw [h.same hm _ mr]), mul_zero]

theorem leaf_eq {sp ln : ℕ} (h6 : 6 ≤ ln) (slot row : ℕ → E) {l : LeafM E} (h : l.Ok sp ln) :
    l.first sp ln slot row + (if l.varied && l.mixed then l.pads sp ln slot row else 0) +
      (if l.varied then l.rest sp ln slot row else 0) = l.weight * MM ln (wordAt sp l.pick) slot row := by
  rw [← leaf_all h6 slot row h]
  cases hv : l.varied
  · simp [pads_even h6 slot row h (.inr hv), rest_same h6 slot row h hv]
  · cases hm : l.mixed
    · simp [pads_even h6 slot row h (.inl hm)]
    · simp

section Point
variable (MU M ln : ℕ) (P : ℕ → E)

def scaleM : E :=
  eqN 4 (fun i => P (MU + M + 2 + i)) 14 * (∏ i ∈ range (MU - (ln + 2)), (1 + P (ln + 2 + i))) *
    ∏ i ∈ range (M - 18), (1 + P (MU + 18 + i))
def slotM (i : ℕ) : E := P (2 + i)
def rowM (i : ℕ) : E := if i < 4 then P (MU + i) else if i < 6 then P (MU + M + (i - 4)) else P (MU + (i - 2))

def weightM (of : ℕ → ℕ) (k q : ℕ) : E :=
  ∑ c ∈ range k, if of c = q then scaleM MU M ln P * eqN 2 P c else 0

end Point

theorem table_eq (MU M ln k nq : ℕ) (P : ℕ → E) (of : ℕ → ℕ) (tab : ℕ → ℕ → ℕ → W) (hk : k ≤ 4)
    (hMU : ln + 2 ≤ MU) (hM : 18 ≤ M) (hof : ∀ c < k, of c < nq) :
    ∑ q ∈ range nq, weightM MU M ln P of k q * MM ln (tab q) (slotM P) (rowM MU M P) =
      ClaimFold.entrySum MU M (mtEntries ln k fun c => tab (of c)) fun x => P x.val := by
  have hp : (fun x : Fin (MU + M + 6) => P x.val) =
      point MU M P (fun i => P (MU + i)) (fun i => P (MU + M + i)) fun i => P (MU + M + 2 + i) := by
    funext x
    unfold point
    split_ifs <;> congr 1 <;> omega
  rw [hp, message_closed E MU M ln k _ _ _ _ _ hk hMU hM, prod_Ico_eq_prod_range, prod_Ico_eq_prod_range, mul_sum]
  simp only [weightM, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun c hc => ?_
  rw [sum_eq_single (of c) (fun q _ hq => by rw [if_neg (Ne.symm hq), zero_mul])
    (fun hq => absurd (mem_range.2 (hof c (mem_range.1 hc))) hq), if_pos rfl, scaleM, mul_assoc]
  simp only [add_assoc]
  rfl

end Refine.Aggregate.Codes
