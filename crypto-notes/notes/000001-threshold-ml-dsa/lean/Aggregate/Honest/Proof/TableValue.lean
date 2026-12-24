import Aggregate.Circuit.Proof.Fidelity.Tie
import Aggregate.Honest.Proof.TableValueSteps
import Aggregate.Outer.Statement.ClaimFold
/-! # The value by terms is the value of the matrices -/
open Aggregate.Iop Aggregate.Iop.ClaimFold Aggregate.Iop.Fidelity Aggregate.Iop.Fidelity.Tie

open Finset

namespace Aggregate.Honest.Value

open Aggregate.Iop.Fields Aggregate.Iop.Fidelity.Tie

theorem size_eqTable {C : Type} [Add C] [Mul C] [One C] (p : ℕ → C) (n : ℕ) :
    (eqTable p n).size = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [eqTable, ih, pow_succ, mul_two]

theorem eqv_split {E : Type} [Field E] (a b : ℕ) (p : ℕ → E) (h : ℕ) {l : ℕ} (hl : l < 2 ^ a) :
    eqv (a + b) p (2 ^ a * h + l) = eqv a p l * eqv b (drop a p) h := by
  unfold eqv
  rw [prod_range_add]
  congr 1
  · exact prod_congr rfl fun k hk => by rw [Nat.testBit_two_pow_mul_add _ hl, if_pos (mem_range.1 hk)]
  · exact prod_congr rfl fun k _ => by
      rw [Nat.testBit_two_pow_mul_add _ hl, if_neg (show ¬ a + k < a by omega), Nat.add_sub_cancel_left]; rfl

section Hom
variable {C : Type} [Add C] [Mul C] [Zero C] [One C] {φ : C → E4}
  (hadd : ∀ a b, φ (a + b) = φ a + φ b) (hmul : ∀ a b, φ (a * b) = φ a * φ b) (h0 : φ 0 = 0)
  (h1 : φ 1 = 1)

include hadd hmul h0 h1 in
theorem get_eqTable (p : ℕ → C) (n i : ℕ) :
    φ ((eqTable p n).getD i 0) = if i < 2 ^ n then eqv n (fun k => φ (p k)) i else 0 := by
  induction n generalizing i with
  | zero => cases i <;> simp [eqTable, eqv, h0, h1]
  | succ n ih =>
    have hs := size_eqTable p n
    have one : ∀ b : Bool, eqv 1 (drop n fun k => φ (p k)) b.toNat = if b then φ (p n) else 1 + φ (p n) := by
      intro b; cases b <;> simp [eqv, drop]
    rw [eqTable, Array.getD_eq_getD_getElem?]
    by_cases a : i < 2 ^ n
    · have e := eqv_split n 1 (fun k => φ (p k)) 0 a
      have t := ih i
      rw [if_pos a, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hs ▸ a)] at t
      rw [Array.getElem?_append_left (by simpa [hs] using a), Array.getElem?_map,
        Array.getElem?_eq_getElem (hs ▸ a), if_pos (by rw [pow_succ]; omega)]
      simp only [Option.map_some, Option.getD_some, mul_zero, zero_add] at t e ⊢
      rw [hmul, hadd, h1, t, e]
      exact congrArg _ (one false).symm
    · rw [Array.getElem?_append_right (by simpa [hs] using a), Array.getElem?_map, Array.size_map, hs]
      by_cases b : i < 2 ^ (n + 1)
      · have c : i - 2 ^ n < 2 ^ n := by rw [pow_succ] at b; omega
        have e := eqv_split n 1 (fun k => φ (p k)) 1 c
        have t := ih (i - 2 ^ n)
        rw [if_pos c, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hs ▸ c)] at t
        rw [Array.getElem?_eq_getElem (hs ▸ c), if_pos b]
        simp only [Option.map_some, Option.getD_some] at t ⊢
        rw [mul_one, show 2 ^ n + (i - 2 ^ n) = i by omega] at e
        rw [hmul, t, e]
        exact congrArg _ (one true).symm
      · rw [Array.getElem?_eq_none (by rw [hs]; rw [pow_succ] at b; omega), if_neg b]
        simpa using h0

include hadd h0 in
theorem map_listSum {α : Type} (l : List α) (f : α → C) :
    φ (l.map f).sum = (l.map fun a => φ (f a)).sum := by
  induction l with
  | nil => simpa using h0
  | cons a l ih => simp [hadd, ih]

end Hom

noncomputable def wt (MU M : ℕ) (P : ℕ → E4) (j x y : ℕ) : E4 :=
  eqv 2 (drop (MU + M) P) j * eqv M (drop MU P) x * eqv MU P y

theorem sum_places (MU M : ℕ) (P : ℕ → E4) (l : List (Tie.Entry E4))
    (h : ∀ e ∈ l, e.sel < 4 ∧ e.row < 2 ^ M ∧ e.col < 2 ^ MU) :
    ∑ j : Fin 4, ∑ x ∈ range (2 ^ M), ∑ y ∈ range (2 ^ MU), wt MU M P j x y *
      ((l.filter fun e => e.sel = j.val ∧ e.row = x ∧ e.col = y).map Tie.Entry.e).sum =
    (l.map fun e => wt MU M P e.sel e.row e.col * e.e).sum := by
  simp only [Tie.sum_filter]
  induction l with
  | nil => simp
  | cons e l ih =>
    obtain ⟨a, b, c⟩ := h e (by simp)
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib]
    rw [ih fun e he => h e (by simp [he])]
    congr 1
    rw [sum_eq_single (⟨e.sel, a⟩ : Fin 4), sum_eq_single e.row, sum_eq_single e.col]
    · simp
    · intro y _ hy; simp [hy.symm]
    · intro hy; exact absurd (mem_range.2 c) hy
    · intro x _ hx; simp [hx.symm]
    · intro hx; exact absurd (mem_range.2 b) hx
    · intro j _ hj
      have : e.sel ≠ j.val := fun q => hj (Fin.ext q.symm)
      simp [this]
    · simp

theorem mstar_entries {S : Sys K E2 E4} {bytes : List UInt8} {L : Terms} (h : Lists S bytes L)
    (P : ℕ → E4) : S.tab P = ∑ t ∈ range (2 ^ S.lty), eqv S.lty (drop (S.MU + S.M + 2) P) t *
      ((L.entries val4 t).map fun e => wt S.MU S.M P e.sel e.row e.col * e.e).sum := by
  obtain ⟨hr, hM, hs⟩ := h
  refine sum_congr rfl fun t _ => ?_
  rw [← sum_places S.MU S.M P _ fun e he => ?_]
  · simp only [mul_sum, hM, mats, wt, mul_assoc]
  · obtain ⟨d, _, a, b, c, d1, d2⟩ := inside bytes L t hr e he
    rw [hs] at d1 d2
    exact ⟨a, b.trans_le (Nat.pow_le_pow_right two_pos d1), c.trans_le (Nat.pow_le_pow_right two_pos d2)⟩

theorem sum_types (n : ℕ) (f : ℕ → E4) (l : List Term) (g : Term → E4) :
    ∑ t ∈ range n, f t * ((l.filter fun a => a.ty = t).map g).sum =
      (l.map fun a => (if a.ty < n then f a.ty else 0) * g a).sum := by
  simp only [Tie.sum_filter]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, mul_add, sum_add_distrib, ih]
    congr 1
    simp [sum_ite_eq]

theorem sum_flat {α β : Type} (l : List α) (f : α → List β) (g : β → E4) :
    ((l.flatMap f).map g).sum = (l.map fun a => ((f a).map g).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem sum_cross {α β : Type} (l : List α) (m : List β) (f : α → E4) (g : β → E4) (c : E4) :
    (l.map fun a => (m.map fun b => g b * f a * c).sum).sum = (m.map g).sum * (l.map f).sum * c := by
  simp only [List.sum_map_mul_right, List.sum_map_mul_left]

theorem term_inside {bytes : List UInt8} {L : Terms} (h : Tie.read bytes = some L) {t : Term}
    (ht : t ∈ L.terms) : L.tpls[t.tpl]? = some (L.template t) ∧ 6 ≤ L.stack.1 ∧
      (L.template t).1 ≤ L.stack.2.1 ∧
      (∀ x ∈ (L.template t).2, x.1 / 4096 < 2 ^ 2 ∧ x.1 / 64 % 64 < 2 ^ (L.template t).1) ∧
      ∀ i < t.len, t.r0 + t.sr * i < 2 ^ (L.stack.2.1 - (L.template t).1) ∧
        t.c0 + t.sc * i < 2 ^ (L.stack.1 - 6) := by
  have hf := read_formed h
  simp only [Terms.formed, Bool.and_eq_true, List.all_eq_true, Array.all_eq_true_iff_forall_mem,
    decide_eq_true_eq] at hf
  obtain ⟨⟨⟨_, hd⟩, hp⟩, hterms⟩ := hf
  have h1 := hterms t ht
  split at h1
  · rename_i d p ed ep
    have e : L.template t = p := by simp [Terms.template, Array.getD_eq_getD_getElem?, ep]
    have h3 := hd d (Array.mem_of_getElem? ed)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨rb, _⟩, hr⟩, hc⟩ := h1
    rw [e]
    refine ⟨ep, by omega, by omega, fun x hx => ?_, fun i hi => ⟨?_, ?_⟩⟩
    · have := hp p (Array.mem_of_getElem? ep) x hx
      exact ⟨by omega, this.1.2⟩
    · exact ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans_lt hr).trans_le
        (Nat.pow_le_pow_right two_pos (by omega))
    · exact ((Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _).trans_lt hc).trans_le
        (Nat.pow_le_pow_right two_pos (by omega))
  · cases h1

theorem eval_table : EvalStmt := by
  intro C _ _ _ _ val φ S bytes L P hadd hmul h0 h1 hval h
  have get := get_eqTable hadd hmul h0 h1
  have hv : ∀ i, φ (L.value val i) = L.value val4 i := fun i => hval _
  rw [mstar_entries h]
  obtain ⟨hr, -, hs⟩ := h
  simp only [Terms.entries, sum_flat, sum_types]
  rw [eval, map_listSum hadd h0]
  refine congrArg _ (List.map_congr_left fun t ht => ?_)
  obtain ⟨ep, h6, hrb, hx, hi⟩ := term_inside hr ht
  rw [hs] at h6 hrb hi
  dsimp only at h6 hrb hi
  have low : ∀ rb x, x < 2 ^ 14 → ((tabs L.stack P).low rb).getD x 0 =
      (eqTable (from' (S.MU + S.M) P) 2).getD (x / 4096) 0 *
        (eqTable (from' S.MU P) rb).getD (x / 64 % 64) 0 * (eqTable P 6).getD (x % 64) 0 := fun rb x hx => by
    simp only [tabs, hs]
    split_ifs with a b <;> simp only [Array.getD_eq_getD_getElem? (i := x), List.getElem?_toArray,
      List.getElem?_map, List.getElem?_range hx, Option.map_some, Option.getD_some, *]
  have rowHi : ∀ rb, (tabs L.stack P).rowHi rb = eqTable (from' rb (from' S.MU P)) (S.M - rb) :=
    fun rb => by
      simp only [tabs, hs]; split_ifs with a b
      · rw [a]
      · rw [b]
      · rfl
  have tv : (L.tpls.map (tplValue val L (tabs L.stack P))).getD t.tpl 0 =
      tplValue val L (tabs L.stack P) (L.template t) := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_map, ep]; rfl
  rw [hmul, hmul, hmul, tv, hv, tplValue, runValue, map_listSum hadd h0, map_listSum hadd h0,
    ← sum_cross]
  congr 1
  · simp only [tabs, hs]; rw [get]; rfl
  refine congrArg _ (List.map_congr_left fun i hi' => ?_)
  obtain ⟨ir, ic⟩ := hi i (List.mem_range.1 hi')
  rw [Terms.block, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun x hx' => ?_)
  obtain ⟨xs, xr⟩ := hx x hx'
  have xc : x.1 % 64 < 2 ^ 6 := Nat.mod_lt _ (by norm_num)
  have er := eqv_split (L.template t).1 (S.M - (L.template t).1) (drop S.MU fun k => φ (P k))
    (t.r0 + t.sr * i) xr
  have ec := eqv_split 6 (S.MU - 6) (fun k => φ (P k)) (t.c0 + t.sc * i) xc
  rw [Nat.add_sub_cancel' hrb] at er
  rw [Nat.add_sub_cancel' h6] at ec
  rw [hmul, hmul, low _ _ (by omega), hmul, hmul, rowHi, hv]
  simp only [tabs, hs]
  rw [get, get, get, get, get, if_pos xs, if_pos xr, if_pos xc, if_pos ir, if_pos ic]
  simp only [Function.comp, Terms.moved, wt]
  rw [er, show (64 : ℕ) * (t.c0 + t.sc * i) = 2 ^ 6 * (t.c0 + t.sc * i) from rfl, ec]
  unfold from' drop
  ring

theorem emb_valQ (v : Limbs) : emb (valQ v) = val4 v := emb_of4 _ _ _ _

theorem emb_word (w : ℕ) : emb (Q.of4 w 0 0 0) = algebraMap K E4 (word w) := by
  have : word 0 = 0 := by simp [word]
  rw [emb_of4, of4, this]; simp

theorem eqOn_place (MU M : ℕ) (P : ℕ → E4) (a : ClaimFold.Entry E4) :
    eqOn univ (fun k : Fin (MU + M + 6) => P k) (fun k => ClaimFold.bit (place MU M a k)) =
      eqv 4 (drop (MU + M + 2) P) a.ty * wt MU M P a.sel a.x a.y := by
  let f : ℕ → Bool := fun k => if k < MU then a.y.testBit k else if k < MU + M then a.x.testBit (k - MU)
    else if k < MU + M + 2 then a.sel.testBit (k - (MU + M)) else a.ty.testBit (k - (MU + M + 2))
  have one : ∀ (z : E4) (b : Bool), 1 + z + ClaimFold.bit b = if b then z else 1 + z := fun z b => by
    cases b
    · simp [ClaimFold.bit]
    · have : (2 : E4) = 0 := CharTwo.two_eq_zero
      simp only [ClaimFold.bit, if_true]; linear_combination this
  have e : eqOn univ (fun k : Fin (MU + M + 6) => P k) (fun k => ClaimFold.bit (place MU M a k)) =
      ∏ k ∈ range (MU + M + 2 + 4), if f k then P k else 1 + P k := by
    rw [← Fin.prod_univ_eq_prod_range (fun k => if f k then P k else 1 + P k)]
    exact prod_congr rfl fun k _ => one _ _
  rw [e, prod_range_add, prod_range_add, prod_range_add, wt]
  have c : ∏ k ∈ range MU, (if f k then P k else 1 + P k) = eqv MU P a.y :=
    prod_congr rfl fun k hk => by simp only [f, if_pos (mem_range.1 hk)]
  have r : ∏ k ∈ range M, (if f (MU + k) then P (MU + k) else 1 + P (MU + k)) = eqv M (drop MU P) a.x :=
    prod_congr rfl fun k hk => by
      have := mem_range.1 hk
      simp only [f, if_neg (show ¬ MU + k < MU by omega), if_pos (show MU + k < MU + M by omega),
        Nat.add_sub_cancel_left]; rfl
  have s : ∏ k ∈ range 2, (if f (MU + M + k) then P (MU + M + k) else 1 + P (MU + M + k)) =
      eqv 2 (drop (MU + M) P) a.sel :=
    prod_congr rfl fun k hk => by
      have := mem_range.1 hk
      simp only [f, if_neg (show ¬ MU + M + k < MU by omega), if_neg (show ¬ MU + M + k < MU + M by omega),
        if_pos (show MU + M + k < MU + M + 2 by omega), Nat.add_sub_cancel_left]; rfl
  have t : ∏ k ∈ range 4, (if f (MU + M + 2 + k) then P (MU + M + 2 + k) else 1 + P (MU + M + 2 + k)) =
      eqv 4 (drop (MU + M + 2) P) a.ty :=
    prod_congr rfl fun k _ => by
      simp only [f, if_neg (show ¬ MU + M + 2 + k < MU by omega),
        if_neg (show ¬ MU + M + 2 + k < MU + M by omega),
        if_neg (show ¬ MU + M + 2 + k < MU + M + 2 by omega), Nat.add_sub_cancel_left]; rfl
  rw [c, r, s, t]; ring

theorem sum_range_list (n : ℕ) (f : ℕ → E4) : ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, sum_range_succ, ih]

end Aggregate.Honest.Value
