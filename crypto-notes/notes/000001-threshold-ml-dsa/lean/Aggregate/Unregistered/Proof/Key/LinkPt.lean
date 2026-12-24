import Aggregate.Unregistered.Proof.Key.LinkSound

open Aggregate.Circuit.Compact Finset

namespace Aggregate.Circuit.Unregistered.Link

open Aggregate.Circuit.Rounds.Circ.Slot.Each (el eqN Point Entry weigh mstarAt Apart eqN_add eqN_pad eqN_zero eqN_bits eqN_congr lt_of_bit)

variable {E : Type} [CommRing E]

theorem weigh_at (MU M n : ℕ) (Q : Point E) (c j a : ℕ) (hMU : n + 2 ≤ MU) (hM : 13 ≤ M) (hc : c < 4)
    (hj : j < 2 ^ n) (ha : a < 2 ^ 13) :
    weigh MU M Q 14 0 a (c + 4 * j) =
      eqN 4 Q.ty 14 * eqN 2 Q.sel 0 * (∏ i ∈ Ico (n + 2) MU, (1 - Q.col i)) * (∏ i ∈ Ico 13 M, (1 - Q.row i)) *
        (eqN 2 Q.col c * (eqN n (fun i => Q.col (2 + i)) j * eqN 13 Q.row a)) := by
  have hcol : eqN MU Q.col (c + 4 * j) =
      eqN 2 Q.col c * eqN n (fun i => Q.col (2 + i)) j * ∏ i ∈ Ico (n + 2) MU, (1 - Q.col i) := by
    rw [eqN_pad (n + 2) MU _ _ (by rw [pow_add]; omega) hMU, add_comm n 2]
    exact congrArg (· * _) (eqN_add 2 n Q.col c j hc)
  rw [weigh, hcol, eqN_pad 13 M _ _ ha hM]
  ring

theorem closed_sub (X : E) (MU M n k : ℕ) (L : ℕ → List Row) (hk : k ≤ 4) (hMU : n + 2 ≤ MU) (hM : 13 ≤ M)
    (Q : Point E) : ptAt X MU M n k L Q =
      eqN 4 Q.ty 14 * eqN 2 Q.sel 0 * (∏ i ∈ Ico (n + 2) MU, (1 - Q.col i)) * (∏ i ∈ Ico 13 M, (1 - Q.row i)) *
        ∑ c ∈ range k, eqN 2 Q.col c * pt X n (L c) (fun i => Q.col (2 + i)) Q.row := by
  simp only [ptAt, pt, mul_sum, ← List.sum_map_mul_left]
  refine sum_congr rfl fun c hc => sum_congr rfl fun j hj => congrArg List.sum (List.map_congr_left fun a ha => ?_)
  rw [weigh_at MU M n Q c j a hMU hM (lt_of_lt_of_le (mem_range.1 hc) hk) (mem_range.1 hj) (pub_lt a ha)]
  ring

theorem mstar_claim (MU M n c : ℕ) (T : List (Entry E)) (h : Apart MU n T) (cs cw : ℕ → E) :
    mstarAt MU M T (claimAt n c cs cw) = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hx
  obtain ⟨h16, h14⟩ := h e he
  by_cases ht : e.ty = 14
  · obtain ⟨i, hi, hb⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow (h14 ht).1
    have z : eqN MU (claimAt n c cs cw).col e.col = 0 := eqN_zero _ _ _ i (lt_of_bit (h14 ht).2 hb) hb (by
      simp only [claimAt, show ¬ i < 2 by omega, show ¬ i < n + 2 by omega, if_false])
    rw [weigh, z, mul_zero, zero_mul]
  · have z : eqN 4 (claimAt n c cs cw).ty e.ty = 0 := (eqN_bits 4 14 e.ty (by norm_num) h16).trans (if_neg ht)
    rw [weigh, z, zero_mul, zero_mul, zero_mul, zero_mul]

theorem pt_congr (X : E) (n : ℕ) (rows : List Row) {cs cs' cw cw' : ℕ → E} (hs : ∀ i < n, cs i = cs' i)
    (hw : ∀ i < 13, cw i = cw' i) : pt X n rows cs cw = pt X n rows cs' cw' := by
  simp only [pt, eqN_congr hs, eqN_congr hw]

theorem selects (X : E) (MU M n k : ℕ) (L : ℕ → List Row) (hk : k ≤ 4) (hMU : n + 2 ≤ MU) (hM : 13 ≤ M) (c : ℕ)
    (hc : c < k) (cs cw : ℕ → E) : ptAt X MU M n k L (claimAt n c cs cw) = pt X n (L c) cs cw := by
  have hty : eqN 4 (claimAt n c cs cw).ty 14 = 1 := (eqN_bits 4 14 14 (by norm_num) (by norm_num)).trans (if_pos rfl)
  have hsel : eqN 2 (claimAt n c cs cw).sel 0 = 1 := by simp [eqN, claimAt]
  have hcol : ∏ i ∈ Ico (n + 2) MU, (1 - (claimAt n c cs cw).col i) = 1 := prod_eq_one fun i hi => by
    have := (mem_Ico.1 hi).1
    simp only [claimAt, show ¬ i < 2 by omega, show ¬ i < n + 2 by omega, if_false, sub_zero]
  have hrow : ∏ i ∈ Ico 13 M, (1 - (claimAt n c cs cw).row i) = 1 := prod_eq_one fun i hi => by
    have := (mem_Ico.1 hi).1
    simp only [claimAt, show ¬ i < 13 by omega, if_false, sub_zero]
  have hleaf : ∀ d < k, eqN 2 (claimAt n c cs cw).col d = if d = c then 1 else 0 := fun d hd =>
    (eqN_congr (fun i hi => by simp only [claimAt, hi, if_true]) d).trans (eqN_bits 2 c d (by omega) (by omega))
  rw [closed_sub X MU M n k L hk hMU hM, hty, hsel, hcol, hrow, one_mul, one_mul, one_mul, one_mul,
    sum_eq_single c (fun d hd hne => by rw [hleaf d (mem_range.1 hd), if_neg hne, zero_mul])
      (fun h => absurd (mem_range.2 hc) h), hleaf c hc, if_pos rfl, one_mul]
  refine pt_congr X n _ (fun i hi => ?_) fun i hi => ?_
  · simp only [claimAt, show ¬ 2 + i < 2 by omega, show 2 + i < n + 2 by omega, if_false, if_true,
      Nat.add_sub_cancel_left]
  · simp only [claimAt, hi, if_true]

theorem code_zero (ty : ℕ → E) (t : ℕ) (h8 : 8 ≤ t) (h13 : t ≤ 13) (hP : ∀ i, 1 ≤ i → i < 4 → ty i = el (t.testBit i)) :
    eqN 4 ty 14 = 0 := by
  by_cases h : t.testBit 1 = true
  · refine eqN_zero 4 _ 14 2 (by norm_num) (by decide) ?_
    rw [hP 2 (by norm_num) (by norm_num)]
    interval_cases t <;> first | rfl | exact absurd h (by decide)
  · exact eqN_zero 4 _ 14 1 (by norm_num) (by decide) (by rw [hP 1 le_rfl (by norm_num)]; simp [el, h])

theorem find_at {β : Type} : ∀ (l : List (ℕ × β)), (l.map (·.1)).Nodup → ∀ p ∈ l,
    (l.find? fun q => q.1 = p.1) = some p
  | [], _, _, hp => by simp at hp
  | q :: t, h, p, hp => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.1 hp with rfl | hp
    · simp
    · have hne : ¬ q.1 = p.1 := fun e => h.1 (e ▸ List.mem_map_of_mem hp)
      rw [List.find?_cons_of_neg (by simpa using hne), find_at t h.2 p hp]

theorem pubWord_at (row : Row) (p : ℕ × W) (hp : p ∈ spreadRow row) : pubWord row p.1 = p.2 := by
  rw [pubWord, find_at _ (spread_fst row ▸ written_nodup) p hp]; rfl

theorem pubWord_off (row : Row) (a : ℕ) (ha : a ∉ written) : pubWord row a = 0 := by
  rw [pubWord, List.find?_eq_none.2]
  · rfl
  · intro p hp e
    exact ha (spread_fst row ▸ (of_decide_eq_true e) ▸ List.mem_map_of_mem hp)

theorem pub_sum (X : E) (row : Row) (w : ℕ → E) : (pubAt.map fun a => w a * wordEl X (pubWord row a)).sum =
    ((spreadRow row).map fun p => w p.1 * wordEl X p.2).sum := by
  have h1 : ((spreadRow row).map fun p => w p.1 * wordEl X p.2) =
      written.map fun a => w a * wordEl X (pubWord row a) := by
    rw [← spread_fst row, List.map_map]
    exact List.map_congr_left fun p hp => by simp only [Function.comp, pubWord_at row p hp]
  rw [h1, ← sum_mem _ pub_nodup _ pub_lt, ← sum_mem _ written_nodup _ fun a ha => pub_lt a (written_pub a ha)]
  refine sum_congr rfl fun a _ => ?_
  by_cases hw : a ∈ written
  · rw [if_pos hw, if_pos (written_pub a hw)]
  · rw [if_neg hw, pubWord_off row a hw, wordEl_zero, mul_zero, ite_self]

theorem sum_map_range (f : ℕ → E) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_map_range f n, sum_range_succ]; simp

theorem sum_flat {α β : Type} (f : α → List β) (g : β → E) : ∀ l : List α,
    ((l.flatMap f).map g).sum = (l.map fun x => ((f x).map g).sum).sum
  | [] => by simp
  | x :: t => by rw [List.flatMap_cons, List.map_append, List.sum_append, sum_flat f g t]; simp

theorem eqN_addr (cw : ℕ → E) (t β l : ℕ) (ht : t < 128) (hβ : β < 32) :
    eqN 13 cw (t + 128 * (β + 32 * l)) =
      eqN 7 cw t * eqN 5 (fun i => cw (7 + i)) β * if l.testBit 0 then cw 12 else 1 - cw 12 := by
  have e1 := eqN_add 7 6 cw t (β + 32 * l) ht
  have e2 := eqN_add 5 1 (fun i => cw (7 + i)) β l hβ
  have e3 : eqN 1 (fun i => cw (7 + (5 + i))) l = if l.testBit 0 then cw 12 else 1 - cw 12 := by simp [eqN]
  exact e1.trans (by rw [mul_assoc, ← e3]; exact congrArg _ e2)

theorem eqN_low [CharP E 2] (cw : ℕ → E) (t β : ℕ) (ht : t < 128) (hβ : β < 32) :
    eqN 13 cw (128 * β + t) = (1 + cw 12) * eqN 5 (fun i => cw (7 + i)) β * eqN 7 cw t := by
  have e := eqN_addr cw t β 0 ht hβ
  rw [show t + 128 * (β + 32 * 0) = 128 * β + t by ring, if_neg (by decide), CharTwo.sub_eq_add] at e
  rw [e]; ring

theorem eqN_high (cw : ℕ → E) (k y t : ℕ) (ht : t < 128) (hβ : k + 8 * y < 32) :
    eqN 13 cw (lane31 k y t) = cw 12 * eqN 5 (fun i => cw (7 + i)) (k + 8 * y) * eqN 7 cw t := by
  have e := eqN_addr cw t (k + 8 * y) 1 ht hβ
  rw [show t + 128 * (k + 8 * y + 32 * 1) = lane31 k y t by unfold lane31; ring, if_pos (by decide)] at e
  rw [e]; ring

theorem holders_sum [CharP E 2] (cw : ℕ → E) (x : ℕ) (hx : x < 252) :
    ((holders x).map (eqN 13 cw)).sum = rowWeight cw x := by
  unfold holders rowWeight
  split_ifs with h4 h244 he
  · rw [List.map_map, sum_map_range, sum_mul]
    refine sum_congr rfl fun b hb => ?_
    have := mem_range.1 hb
    rw [Function.comp, add_assoc, eqN_low cw _ _ (by omega) (by omega)]
  · rw [List.map_singleton, List.sum_singleton, t1At, if_pos he, eqN_high cw _ _ _ (by omega) (by omega),
      show (x - 4) / 40 = (x - 4) / 10 / 4 by omega, show (x - 4) % 40 / 10 = (x - 4) / 10 % 4 by omega]
  · rw [List.map_singleton, List.sum_singleton, t1At, if_neg he, eqN_high cw _ _ _ (by omega) (by omega),
      show (x - 4) / 40 = (x - 4) / 10 / 4 by omega, show (x - 4) % 40 / 10 = (x - 4) / 10 % 4 by omega]
  · rw [List.map_singleton, List.sum_singleton, muAt, eqN_high cw _ _ _ (by omega) (by omega)]

theorem entry_sum [CharP E 2] (X : E) (row : Row) (cw : ℕ → E) :
    (pubAt.map fun a => eqN 13 cw a * wordEl X (pubWord row a)).sum =
      ∑ x ∈ range 252, rowWeight cw x * wordEl X (row x) + alike X cw := by
  rw [pub_sum, spreadRow, List.map_append, List.sum_append, sum_flat, sum_map_range, List.map_map, sum_map_range]
  refine congrArg₂ (· + ·) ?_ ?_
  · refine sum_congr rfl fun x hx => ?_
    rw [← holders_sum cw x (mem_range.1 hx), ← List.sum_map_mul_right, List.map_map]
    rfl
  · rw [alike, sum_mul]
    refine sum_congr rfl fun b hb => ?_
    have := mem_range.1 hb
    simp only [Function.comp]
    rw [eqN_low cw _ _ (by omega) (by omega)]
    ring

theorem check_sum [CharP E 2] (X : E) (n : ℕ) (rows : List Row) (cs cw : ℕ → E) (h : 16 + rows.length ≤ 2 ^ n) :
    pt X n rows cs cw = ∑ i ∈ range rows.length, eqN n cs (16 + i) *
      (∑ x ∈ range 252, rowWeight cw x * wordEl X (rows.getD i (fun _ => 0) x) + alike X cw) := by
  have off : ∀ j, j < 16 ∨ 16 + rows.length ≤ j →
      eqN n cs j * (pubAt.map fun a => eqN 13 cw a * wordEl X (slotWord rows j a)).sum = 0 := fun j hj => by
    rw [List.sum_eq_zero, mul_zero]
    intro y hy
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hy
    rw [slotWord_off rows j a hj, wordEl_zero, mul_zero]
  rw [pt, ← sum_subset (range_subset_range.2 h) fun j _ hj => off j (Or.inr (by simpa using hj)), sum_range_add,
    sum_eq_zero fun j hj => off j (Or.inl (mem_range.1 hj)), zero_add]
  refine sum_congr rfl fun i hi => congrArg _ ?_
  have hi' := mem_range.1 hi
  rw [← entry_sum, List.getD_eq_getElem _ _ hi']
  simp only [slotWord_entry rows i hi']

end Aggregate.Circuit.Unregistered.Link

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Unregistered.Link

theorem pt_forms : PtForms := by
  intro E _ _ X MU M n k L hk hMU hM
  refine ⟨fun T hT c hc cs cw => ?_, fun Q t h8 h13 hQ => ?_, fun Q => ?_, fun rows cs cw h => check_sum X n rows cs cw h⟩
  · rw [mstar_claim MU M n c T hT, zero_add, selects X MU M n k L hk hMU hM c hc]
  · rw [closed_sub X MU M n k L hk hMU hM, code_zero Q.ty t h8 h13 hQ, zero_mul, zero_mul, zero_mul, zero_mul]
  · rw [closed_sub X MU M n k L hk hMU hM]
    simp only [CharTwo.sub_eq_add]

end Aggregate.Circuit.Unregistered
