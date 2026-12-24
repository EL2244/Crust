import Aggregate.Circuit.Proof.Slot.CountList
import Aggregate.Circuit.Proof.Slot.Decode
import Aggregate.Circuit.Proof.Slot.Helpers

open Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Slot

open Aggregate.Circuit.Rounds.Circ

section Count
variable (z : ℕ → W)

def Good (l : List AndW) : Prop := ∀ x ∈ l, x.Ok z

theorem good_append (a b : List AndW) : Good z (a ++ b) ↔ Good z a ∧ Good z b := by
  simp only [Good, List.mem_append, or_imp, forall_and]

theorem bit_rotP (e : WordExpr) (k : ℕ) (hk : k < 64) (i : ℕ) (hi : i < 64) :
    ((e.rot (k : ℤ)).eval z).getLsbD i = (e.eval z).getLsbD ((i + 64 - k) % 64) := by
  rw [eval_rot, show ((k : ℤ) % 64).toNat = k by omega, getLsbD_rotl _ _ _ hi]
  congr 1; omega

theorem bit_rotN (e : WordExpr) (k : ℕ) (hk : k < 64) (i : ℕ) (hi : i < 64) :
    ((e.rot (-(k : ℤ))).eval z).getLsbD i = (e.eval z).getLsbD ((i + k) % 64) := by
  rw [eval_rot, show ((-(k : ℤ)) % 64).toNat = (64 - k) % 64 by omega, getLsbD_rotl _ _ _ hi]
  congr 1; omega

theorem low_bit (n i : ℕ) (hn : n ≤ 64) : (low n).getLsbD i = decide (i < n) := getLsbD_low n i hn

theorem field_bit (p : Piece) (h1 : p.rot < 64) (h2 : p.rot + p.n ≤ 64) (q : ℕ) (hq : q < 64) :
    p.field.getLsbD q = decide (p.rot ≤ q ∧ q < p.rot + p.n) := by
  unfold Piece.field
  rw [BitVec.getLsbD_shiftLeft, low_bit _ _ (by omega)]
  by_cases h : p.rot ≤ q
  · simp [h, hq, show ¬ q < p.rot by omega]; omega
  · simp [h, show q < p.rot by omega]

theorem put_bit (p : Piece) (h1 : p.rot < 64) (h2 : p.rot + p.n ≤ 64) (e : WordExpr) (q : ℕ) (hq : q < 64) :
    (((e.mask (low p.n)).rot p.rot).eval z).getLsbD q = (p.field.getLsbD q && (e.eval z).getLsbD (q - p.rot)) := by
  rw [bit_rotP z _ _ h1 q hq, bit_mask, low_bit _ _ (by omega), field_bit p h1 h2 q hq]
  by_cases h : p.rot ≤ q
  · rw [show (q + 64 - p.rot) % 64 = q - p.rot by omega]
    by_cases h' : q < p.rot + p.n
    · simp [h, h', show q - p.rot < p.n by omega]
    · simp [h, h', show ¬ q - p.rot < p.n by omega]
  · have : ¬ (q + 64 - p.rot) % 64 < p.n := by omega
    simp [h, this]

theorem view_bit (p : Piece) (h1 : p.rot < 64) (h2 : p.rot + p.n ≤ 64) (i : ℕ) (hi : i < 64) :
    ((p.view).eval z).getLsbD i = (decide (i < p.n) && (z p.j).getLsbD (i + p.rot)) := by
  unfold Piece.view view
  rw [bit_rotN z _ _ h1 i hi, bit_mask, bit_wd]
  by_cases h : i < p.n
  · rw [show (i + p.rot) % 64 = i + p.rot by omega, field_bit p h1 h2 _ (by omega)]
    have hr : p.rot ≤ i + p.rot ∧ i + p.rot < p.rot + p.n := ⟨by omega, by omega⟩
    simp [h, hr]
  · by_cases h3 : i + p.rot < 64
    · rw [show (i + p.rot) % 64 = i + p.rot by omega, field_bit p h1 h2 _ h3]; simp [h]; omega
    · rw [field_bit p h1 h2 _ (Nat.mod_lt _ (by norm_num))]; simp [h]; omega

def Piece.Ok (p : Piece) : Prop :=
  ∀ i < p.n, (p.view.eval z).getLsbD i = (((p.a.eval z).getLsbD i && (p.b.eval z).getLsbD i) ^^ (p.r.eval z).getLsbD i)

def PB (q : Pend) : Prop :=
  ∀ i < 64, q.2.2.2.2.getLsbD i = true → ((q.2.1.eval z).getLsbD i && (q.2.2.1.eval z).getLsbD i) = (q.2.2.2.1.eval z).getLsbD i
def Van (q : Pend) : Prop :=
  ∀ i < 64, q.2.2.2.2.getLsbD i = false →
    (q.2.1.eval z).getLsbD i = false ∧ (q.2.2.1.eval z).getLsbD i = false ∧ (q.2.2.2.1.eval z).getLsbD i = false

theorem flushP_ok (q : Pend) (h : (flushP q).Ok z) : PB z q := by
  intro i hi hm
  have := congrArg (fun v => BitVec.getLsbD v i) h
  simp only [flushP, pushW, AndW.Ok, eval_mask, BitVec.getLsbD_and, hm, Bool.and_true] at this
  exact this

theorem badW_not (h : badW.Ok z) : False := by
  have := congrArg (fun v => BitVec.getLsbD v 0) h
  simp [badW, AndW.Ok, eval_mask] at this

theorem zeroP_van : Van z zeroP := by intro i _ _; simp [zeroP]

theorem fits_spec {q : Pend} {p : Piece} (h : fits q p = true) :
    p.rot < 64 ∧ p.rot + p.n ≤ 64 ∧ ∀ i, (q.2.2.2.2.getLsbD i && p.field.getLsbD i) = false := by
  simp only [fits, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq] at h
  refine ⟨h.1.1, h.1.2, fun i => ?_⟩
  have h0 : q.2.2.2.2 &&& p.field = 0#64 := BitVec.eq_of_toNat_eq (by simpa using h.2)
  have := congrArg (fun v => BitVec.getLsbD v i) h0
  simpa [BitVec.getLsbD_and] using this

theorem addP_sem (q : Pend) (p : Piece) (hf : fits q p = true) (hv : Van z q) :
    Van z (addP q p) ∧ (PB z (addP q p) → PB z q ∧ p.Ok z) := by
  obtain ⟨h1, h2, hd⟩ := fits_spec hf
  have pa := fun e q' hq' => put_bit z p h1 h2 e q' hq'
  have cb : ∀ i < 64, (((wd p.j).mask p.field).eval z).getLsbD i = (p.field.getLsbD i && (z p.j).getLsbD i) := by
    intro i _; rw [bit_mask, bit_wd, Bool.and_comm]
  refine ⟨fun i hi hm => ?_, fun hpb => ⟨fun i hi hm => ?_, fun i hi => ?_⟩⟩
  · simp only [addP, BitVec.getLsbD_or, Bool.or_eq_false_iff] at hm
    obtain ⟨v1, v2, v3⟩ := hv i hi hm.1
    simp only [addP, bit_xor, pa _ i hi, cb i hi, hm.2, v1, v2, v3, Bool.false_and, Bool.false_xor]
    simp
  · have hF : p.field.getLsbD i = false := by have := hd i; rw [hm] at this; simpa using this
    have := hpb i hi (by simp [addP, hm])
    simp only [addP, bit_xor, pa _ i hi, cb i hi, hF, Bool.false_and, Bool.xor_false] at this
    exact this
  · have hq : p.rot + i < 64 := by omega
    have hF : p.field.getLsbD (p.rot + i) = true := by rw [field_bit p h1 h2 _ hq]; simp; omega
    have hM : q.2.2.2.2.getLsbD (p.rot + i) = false := by have := hd (p.rot + i); rw [hF] at this; simpa using this
    obtain ⟨v1, v2, v3⟩ := hv _ hq hM
    have := hpb _ hq (by simp [addP, hF])
    simp only [addP, bit_xor, pa _ _ hq, cb _ hq, hF, v1, v2, v3, Bool.true_and, Bool.false_xor,
      show p.rot + i - p.rot = i by omega] at this
    rw [view_bit z p h1 h2 i (by omega), decide_eq_true hi, Bool.true_and, show i + p.rot = p.rot + i by ring]
    revert this
    cases (p.a.eval z).getLsbD i <;> cases (p.b.eval z).getLsbD i <;> cases (z p.j).getLsbD (p.rot + i) <;>
      cases (p.r.eval z).getLsbD i <;> simp

theorem pack1_sem : ∀ (ps : List Piece) (q : Pend), Van z q → Good z (pack1 q ps) → PB z q ∧ ∀ p ∈ ps, p.Ok z
  | [], q, _, h => ⟨flushP_ok z q (h _ (by simp [pack1])), by simp⟩
  | p :: ps, q, hv, h => by
      unfold pack1 at h
      split_ifs at h with hj hfit hfit2
      · obtain ⟨hv', himp⟩ := addP_sem z q p hfit hv
        obtain ⟨hpb, hps⟩ := pack1_sem ps _ hv' h
        obtain ⟨hq, hp⟩ := himp hpb
        exact ⟨hq, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact hp; exact hps x hx⟩
      · exact (badW_not z (h _ (by simp))).elim
      · have hq := flushP_ok z q (h _ (by simp))
        obtain ⟨hv', himp⟩ := addP_sem z zeroP p hfit2 (zeroP_van z)
        obtain ⟨hpb, hps⟩ := pack1_sem ps _ hv' (fun x hx => h x (by simp [hx]))
        exact ⟨hq, fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact (himp hpb).2; exact hps x hx⟩
      · exact (badW_not z (h _ (by simp))).elim

theorem pack_sem (ps : List Piece) (h : Good z (pack ps)) : ∀ p ∈ ps, p.Ok z := by
  cases ps with
  | nil => simp
  | cons p ps =>
    simp only [pack] at h
    split_ifs at h with hfit
    · obtain ⟨hv', himp⟩ := addP_sem z zeroP p hfit (zeroP_van z)
      obtain ⟨hpb, hps⟩ := pack1_sem z ps _ hv' h
      exact fun x hx => by rcases List.mem_cons.1 hx with rfl | hx; exact (himp hpb).2; exact hps x hx
    · exact (badW_not z (h _ (by simp))).elim

def val (i : ℕ) : List WordExpr → ℕ
  | [] => 0
  | x :: xs => ((x.eval z).getLsbD i).toNat + 2 * val i xs

def cyB (i : ℕ) (cy : Option WordExpr) : ℕ := (((cy.getD (kc 0)).eval z).getLsbD i).toNat

theorem loH_bit (hf : ℕ) (h : hf ≤ 64) (x : WordExpr) (i : ℕ) (hi : i < hf) :
    ((loH hf x).eval z).getLsbD i = (x.eval z).getLsbD i := by
  unfold loH; rw [bit_mask, low_bit _ _ h]; simp [hi]

theorem hiH_bit (hf : ℕ) (h : 2 * hf ≤ 64) (x : WordExpr) (i : ℕ) (hi : i < hf) :
    ((hiH hf x).eval z).getLsbD i = (x.eval z).getLsbD (i + hf) := by
  unfold hiH
  rw [bit_rotN z _ _ (by omega) i (by omega), show (i + hf) % 64 = i + hf by omega, bit_mask,
    BitVec.getLsbD_shiftLeft, low_bit _ _ (by omega)]
  simp [show i + hf < 64 by omega, show ¬ i + hf < hf by omega, show i + hf - hf < hf by omega, hi]

theorem ripple_sem (hf : ℕ) (h64 : 2 * hf ≤ 64) : ∀ (num : List WordExpr) (c : Cx) (cy : Option WordExpr),
    (∀ p ∈ (ripple hf c num cy).2.1, p.Ok z) →
    ∀ i < hf, val z i (ripple hf c num cy).2.2 = val z i num + val z (i + hf) num + cyB z i cy
  | [], c, cy, _, i, _ => by simp [ripple, val, cyB]
  | x :: xs, c, cy, hp, i, hi => by
      simp only [ripple] at hp ⊢
      have hp1 := hp _ (List.mem_cons_self ..)
      have hp2 := hp _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
      have ih := ripple_sem hf h64 xs _ _ (fun p hpm => hp p (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpm))) i hi
      simp only [val]
      rw [ih]
      have e2 := hp2 i (by simp [mkP]; exact hi)
      have e1 := hp1 i (by cases cy <;> simp [carryP, mkP] <;> exact hi)
      simp only [mkP] at e2 ⊢
      simp only [cyB, Option.getD_some]
      rw [e2]
      have lo := loH_bit z hf (by omega) x i hi
      have hh := hiH_bit z hf h64 x i hi
      cases cy with
      | none =>
        simp only [carryP, mkP] at e1 ⊢
        rw [e1]
        simp only [sumE, bit_xor, bit_kc, lo, hh, zero_bit, cyB, Option.getD_none, Bool.and_false, Bool.false_and,
          Bool.xor_false]
        cases (x.eval z).getLsbD i <;> cases (x.eval z).getLsbD (i + hf) <;> simp <;> omega
      | some cc =>
        simp only [carryP, mkP] at e1 ⊢
        rw [e1]
        simp only [sumE, bit_xor, lo, hh, cyB, Option.getD_some]
        cases (x.eval z).getLsbD i <;> cases (x.eval z).getLsbD (i + hf) <;> cases (cc.eval z).getLsbD i <;> simp <;> omega

theorem halve_sem : ∀ (k : ℕ), k ≤ 6 → ∀ (c : Cx) (num : List WordExpr), (∀ p ∈ (halve k c num).2.1, p.Ok z) →
    val z 0 (halve k c num).2.2 = ∑ i ∈ Finset.range (2 ^ k), val z i num
  | 0, _, c, num, _ => by simp [halve]
  | k + 1, hk, c, num, hp => by
      simp only [halve] at hp ⊢
      rw [halve_sem k (by omega) _ _ (fun p hpm => hp p (List.mem_append_right _ hpm))]
      have hr := ripple_sem z (2 ^ k) (by
        have : 2 ^ k ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega) num c none (fun p hpm => hp p (List.mem_append_left _ hpm))
      rw [Finset.sum_congr rfl fun i hi => hr i (Finset.mem_range.1 hi), show 2 ^ (k + 1) = 2 ^ k + 2 ^ k by ring,
        Finset.sum_range_add]
      simp only [cyB, Option.getD_none, eval_kc, zero_bit, Bool.toNat_false, add_zero, Finset.sum_add_distrib]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

def bB : Option WordExpr → ℕ
  | none => 0
  | some e => ((e.eval z).getLsbD 0).toNat

theorem borrow_sem : ∀ (xs : List WordExpr) (c : Cx) (om : ℕ) (b : Option WordExpr),
    (∀ p ∈ (borrowP c xs om b).1, p.Ok z) → (((borrowP c xs om b).2.getD (kc 0)).eval z).getLsbD 0 = false →
    val z 0 xs + bB z b ≤ om
  | [], c, om, b, _, hb => by
      cases b with
      | none => simp [val, bB]
      | some e =>
        simp only [borrowP, Option.getD_some] at hb
        simp only [val, bB, hb, Bool.toNat_false]; omega
  | x :: xs, c, om, none, hp, hb => by
      simp only [borrowP] at hp hb
      have ih := borrow_sem xs c (om / 2) _ hp hb
      simp only [val, bB, add_zero]
      have hx := Bool.toNat_le ((x.eval z).getLsbD 0)
      split_ifs at ih with ho
      · simp only [bB, add_zero] at ih; omega
      · simp only [bB] at ih; omega
  | x :: xs, c, om, some e, hp, hb => by
      simp only [borrowP] at hp hb
      have ih := borrow_sem xs _ (om / 2) _ (fun p hpm => hp p (List.mem_cons_of_mem _ hpm)) hb
      have h1 := hp _ (List.mem_cons_self ..) 0 (by unfold borrowOne; split_ifs <;> simp [mkP])
      simp only [val, bB] at ih ⊢
      have hx := Bool.toNat_le ((x.eval z).getLsbD 0)
      unfold borrowOne at h1 ih
      split_ifs at h1 ih with ho
      · simp only [mkP] at h1 ih
        rw [h1] at ih
        simp only [bit_kc, zero_bit, Bool.xor_false] at ih
        rcases Bool.eq_false_or_eq_true ((x.eval z).getLsbD 0) with hx0 | hx0 <;>
        rcases Bool.eq_false_or_eq_true ((e.eval z).getLsbD 0) with he | he <;>
        · simp only [hx0, he, Bool.and_true, Bool.and_false, Bool.toNat_true, Bool.toNat_false] at ih ⊢
          omega
      · simp only [mkP] at h1 ih
        rw [h1] at ih
        simp only [bit_xor, bit_kc] at ih
        have o1 : (1 : W).getLsbD 0 = true := by decide
        rw [o1] at ih
        rcases Bool.eq_false_or_eq_true ((x.eval z).getLsbD 0) with hx0 | hx0 <;>
        rcases Bool.eq_false_or_eq_true ((e.eval z).getLsbD 0) with he | he <;>
        · simp only [hx0, he, Bool.and_true, Bool.and_false, Bool.true_xor, Bool.false_xor, Bool.not_true, Bool.not_false,
            Bool.toNat_true, Bool.toNat_false] at ih ⊢
          omega

def F (p : ℕ) (l : List WordExpr) : ℕ := (l.map fun e => ((e.eval z).getLsbD p).toNat).sum

def wsum (p : ℕ) : List (List WordExpr) → ℕ
  | [] => 0
  | l :: col => F z p l + 2 * wsum p col

theorem F_append (p : ℕ) (l : List WordExpr) (e : WordExpr) : F z p (l ++ [e]) = F z p l + ((e.eval z).getLsbD p).toNat := by
  simp [F]

theorem wsum_nil_end (p : ℕ) : ∀ col : List (List WordExpr), wsum z p (col ++ [[]]) = wsum z p col
  | [] => by simp [wsum, F]
  | l :: col => by simp only [List.cons_append, wsum, wsum_nil_end p col]

theorem wsum_step (p : ℕ) (X : List WordExpr) (cy : WordExpr) : ∀ (wt : ℕ) (col : List (List WordExpr)),
    wt + 1 < col.length → F z p X + 2 * ((cy.eval z).getLsbD p).toNat = F z p (col.getD wt []) →
    wsum z p ((col.modify (wt + 1) (· ++ [cy])).set wt X) = wsum z p col
  | 0, l0 :: l1 :: rest, _, h => by
      simp only [List.modify_succ_cons, List.modify_zero_cons, List.set_cons_zero, wsum, F_append]
      simp only [List.getD_cons_zero] at h
      omega
  | wt + 1, l0 :: rest, hl, h => by
      simp only [List.modify_succ_cons, List.set_cons_succ, wsum]
      simp only [List.length_cons] at hl
      simp only [List.getD_cons_succ] at h
      rw [wsum_step p X cy wt rest (by omega) h]
  | 0, [], hl, _ => by simp at hl
  | 0, [_], hl, _ => by simp at hl
  | _ + 1, [], hl, _ => by simp at hl

theorem fullDef (c : Cx) (a b r : WordExpr) (h : Good z ((c.full ones).2.dfn (c.full ones).1 a b r).2.ands) :
    Good z c.ands ∧ ∀ i < 64, ((((c.full ones).2.dfn (c.full ones).1 a b r).1).eval z).getLsbD i =
      (((a.eval z).getLsbD i && (b.eval z).getLsbD i) ^^ (r.eval z).getLsbD i) := by
  simp only [Cx.full, Cx.word, Cx.dfn] at h ⊢
  unfold Good at h ⊢
  rw [push_ok] at h
  refine ⟨h.1, fun i hi => ?_⟩
  have := congrArg (fun v => BitVec.getLsbD v i) h.2
  have hm : (ones.rotateRight 0).getLsbD i = true := by
    have : ∀ i < 64, (ones.rotateRight 0).getLsbD i = true := by decide +kernel
    exact this i hi
  simp only [BitVec.getLsbD_and, hm, Bool.and_true, bit_xor] at this
  rw [bit_view0, ones_bit i hi, Bool.and_true]
  rw [bit_view0, ones_bit i hi, Bool.and_true] at this
  rw [this]; cases (z (fw c.nx)).getLsbD i <;> cases (r.eval z).getLsbD i <;> rfl

theorem commit_sem (c : Cx) (e : WordExpr) (h : Good z (commit c e).2.ands) :
    Good z c.ands ∧ ∀ i < 64, (((commit c e).1).eval z).getLsbD i = (e.eval z).getLsbD i := by
  unfold commit at h ⊢
  split_ifs at h ⊢
  · exact ⟨h, fun _ _ => rfl⟩
  · obtain ⟨h1, h2⟩ := fullDef z c (kc 0) (kc 0) e h
    refine ⟨h1, fun i hi => ?_⟩
    rw [h2 i hi, bit_kc, zero_bit]; simp

theorem csaStep_sem (c : Cx) (col : List (List WordExpr)) (wt : ℕ) (h2 : 2 ≤ (col.getD wt []).length)
    (h : Good z (csaStep c col wt).1.ands) : Good z c.ands ∧ ∀ p < 64, wsum z p (csaStep c col wt).2 = wsum z p col := by
  have hwt : wt < col.length := by
    by_contra hc
    rw [List.getD_eq_default _ _ (by omega)] at h2
    simp at h2
  set colE := if col.length = wt + 1 then col ++ [[]] else col with hcolE
  have hE : ∀ p, wsum z p colE = wsum z p col := by
    intro p; rw [hcolE]; split_ifs
    · exact wsum_nil_end z p col
    · rfl
  have hEl : wt + 1 < colE.length := by
    rw [hcolE]; split_ifs with hh
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · omega
  have hEg : colE.getD wt [] = col.getD wt [] := by
    rw [hcolE]; split_ifs
    · rw [List.getD_append _ _ _ _ hwt]
    · rfl
  obtain ⟨cur, hcur⟩ : ∃ cur, col.getD wt [] = cur := ⟨_, rfl⟩
  unfold csaStep at h ⊢
  rw [hcur] at h ⊢
  rcases cur with _ | ⟨a, _ | ⟨b, _ | ⟨cc, rest⟩⟩⟩
  · rw [hcur] at h2; simp at h2
  · rw [hcur] at h2; simp at h2
  · obtain ⟨g2, hsm⟩ := commit_sem z _ (a ^^^ b) h
    obtain ⟨g1, hcy⟩ := fullDef z c a b (kc 0) g2
    refine ⟨g1, fun p hp => ?_⟩
    rw [← hcolE, wsum_step z p _ _ wt colE hEl ?_, hE]
    rw [hEg, hcur]
    simp only [F, List.map, List.sum_cons, List.sum_nil, hsm p hp, hcy p hp, bit_xor, bit_kc, zero_bit, Bool.xor_false]
    cases (a.eval z).getLsbD p <;> cases (b.eval z).getLsbD p <;> rfl
  · obtain ⟨g2, hsm⟩ := commit_sem z _ (a ^^^ b ^^^ cc) h
    obtain ⟨g1, hcy⟩ := fullDef z c (a ^^^ cc) (b ^^^ cc) cc g2
    refine ⟨g1, fun p hp => ?_⟩
    rw [← hcolE, wsum_step z p _ _ wt colE hEl ?_, hE]
    rw [hEg, hcur]
    simp only [F, List.map_append, List.map_cons, List.map_nil, List.sum_append, List.sum_cons, List.sum_nil,
      hsm p hp, hcy p hp, bit_xor]
    cases (a.eval z).getLsbD p <;> cases (b.eval z).getLsbD p <;> cases (cc.eval z).getLsbD p <;> simp <;> omega

theorem csaCol_sem (wt : ℕ) (c : Cx) (col : List (List WordExpr)) (h : Good z (csaCol c col wt).1.ands) :
    Good z c.ands ∧ ∀ p < 64, wsum z p (csaCol c col wt).2 = wsum z p col := by
  fun_induction csaCol c col wt with
  | case1 c col h2 ih =>
    obtain ⟨g, hw⟩ := ih h
    obtain ⟨g', hw'⟩ := csaStep_sem z c col wt h2 g
    exact ⟨g', fun p hp => by rw [hw p hp, hw' p hp]⟩
  | case2 => exact ⟨h, fun _ _ => rfl⟩

theorem csaAll_sem (wt : ℕ) (c : Cx) (col : List (List WordExpr)) (h : Good z (csaAll c col wt).1.ands) :
    Good z c.ands ∧ ∀ p < 64, wsum z p (csaAll c col wt).2 = wsum z p col := by
  fun_induction csaAll c col wt with
  | case1 c col wt h2 ih =>
    obtain ⟨g, hw⟩ := ih h
    obtain ⟨g', hw'⟩ := csaCol_sem z wt c col g
    exact ⟨g', fun p hp => by rw [hw p hp, hw' p hp]⟩
  | case2 => exact ⟨h, fun _ _ => rfl⟩

theorem wsum_heads (p : ℕ) : ∀ col : List (List WordExpr), col.all (fun l => decide (l.length ≤ 1)) = true →
    wsum z p col = val z p (col.map fun l => l.headD (kc 0))
  | [], _ => rfl
  | l :: col, h => by
      simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
      simp only [wsum, List.map_cons, val, wsum_heads p col h.2]
      congr 1
      rcases l with _ | ⟨e, _ | ⟨e2, l⟩⟩
      · simp [F]
      · simp [F]
      · simp at h

theorem N4_bits (q : ℕ) : N4.getLsbD q = decide (q < 64 ∧ q % 4 = 2) := by
  by_cases hq : q < 64
  · have : ∀ q < 64, N4.getLsbD q = decide (q % 4 = 2) := by decide +kernel
    rw [this q hq]; simp [hq]
  · rw [BitVec.getLsbD_of_ge _ _ (by omega)]; simp [hq]

theorem lane_sum (w0 w1 w2 w3 : W) :
    ∑ p ∈ Finset.range 64, (((w0.getLsbD p && N4.getLsbD p) ^^ (w1.getLsbD ((p + 63) % 64) && N4.getLsbD ((p + 63) % 64)) ^^
      (w2.getLsbD ((p + 62) % 64) && N4.getLsbD ((p + 62) % 64)) ^^
      (w3.getLsbD ((p + 61) % 64) && N4.getLsbD ((p + 61) % 64))).toNat) =
    ∑ e ∈ Finset.range 16, ((w0.getLsbD (4 * e + 2)).toNat + (w1.getLsbD (4 * e + 2)).toNat +
      (w2.getLsbD (4 * e + 2)).toNat + (w3.getLsbD (4 * e + 2)).toNat) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, N4_bits]
  simp (config := {decide := true}) only [Nat.reduceAdd, Nat.reduceMod, Nat.reduceMul, Bool.and_true, Bool.and_false,
    Bool.xor_false, Bool.false_xor, decide_true, decide_false, zero_add]
  omega

theorem sum_list_range (f : ℕ → ℕ) : ∀ n, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, sum_list_range f n, Finset.sum_range_succ]; simp

theorem sum_four (G : ℕ → ℕ) : ∀ n, ∑ g ∈ Finset.range (4 * n), G g =
    ∑ k ∈ Finset.range n, (G (4 * k) + G (4 * k + 1) + G (4 * k + 2) + G (4 * k + 3))
  | 0 => by simp
  | n + 1 => by
      rw [show 4 * (n + 1) = 4 * n + 1 + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, sum_four G n, Finset.sum_range_succ]
      ring

theorem lane_bit (k p : ℕ) (hp : p < 64) :
    ((((List.range 4).foldl (fun e r => if r = 0 then (wd (mw (4 * k))).mask N4
      else e ^^^ ((wd (mw (4 * k + r))).mask N4).rot r) (kc 0)).eval z).getLsbD p) =
    (((z (mw (4 * k))).getLsbD p && N4.getLsbD p) ^^
      ((z (mw (4 * k + 1))).getLsbD ((p + 63) % 64) && N4.getLsbD ((p + 63) % 64)) ^^
      ((z (mw (4 * k + 2))).getLsbD ((p + 62) % 64) && N4.getLsbD ((p + 62) % 64)) ^^
      ((z (mw (4 * k + 3))).getLsbD ((p + 61) % 64) && N4.getLsbD ((p + 61) % 64))) := by
  simp only [List.range, List.range.loop, List.foldl, if_true, show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega,
    show (3 : ℕ) ≠ 0 by omega, if_false]
  rw [bit_xor, bit_xor, bit_xor, bit_mask, bit_wd]
  rw [show ((1 : ℕ) : ℤ) = (1 : ℕ) from rfl, bit_rotP z _ 1 (by norm_num) p hp, bit_rotP z _ 2 (by norm_num) p hp,
    bit_rotP z _ 3 (by norm_num) p hp, bit_mask, bit_mask, bit_mask, bit_wd, bit_wd, bit_wd]
  rw [show (p + 64 - 1) % 64 = (p + 63) % 64 by omega, show (p + 64 - 2) % 64 = (p + 62) % 64 by omega,
    show (p + 64 - 3) % 64 = (p + 61) % 64 by omega]

theorem hint_total : ∑ p ∈ Finset.range 64, F z p hintLanes = hintCount z := by
  unfold F hintLanes hintCount
  simp only [List.map_map, Function.comp_def]
  simp only [sum_list_range]
  rw [Finset.sum_comm]
  rw [show (96 : ℕ) = 4 * 24 by norm_num, sum_four]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.sum_congr rfl fun p hp => by rw [lane_bit z k p (Finset.mem_range.1 hp)], lane_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]

theorem count_ok (h : ∀ x ∈ countAnds, x.Ok z) : hintCount z ≤ 55 := by
  rw [countAnds_eq] at h
  have hG : Good z countList := h
  unfold countList at hG
  rw [good_append, good_append] at hG
  obtain ⟨⟨hcsa, hpk⟩, hfin⟩ := hG
  have hp := pack_sem z _ hpk
  obtain ⟨-, hw⟩ := csaAll_sem z 0 _ _ hcsa
  have hb : ((chain.2.getD (kc 0)).eval z).getLsbD 0 = false := by
    have := congrArg (fun v => BitVec.getLsbD v 0) (hfin _ (List.mem_singleton_self _))
    simp [pushW, AndW.Ok, eval_mask] at this
    simpa using this.symm
  have hbor := borrow_sem z halved.2.2 halved.1 55 none (fun p hpm => hp p (List.mem_append_right _ hpm)) hb
  have hhv := halve_sem z 6 (le_refl _) csaRun.1 num0 (fun p hpm => hp p (List.mem_append_left _ hpm))
  have hheads : ∀ p, wsum z p csaRun.2 = val z p num0 := fun p => wsum_heads z p _ csa_heads
  rw [← hint_total]
  have e1 : ∑ p ∈ Finset.range 64, F z p hintLanes = ∑ p ∈ Finset.range 64, val z p num0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← hheads]
    unfold csaRun
    rw [hw p (Finset.mem_range.1 hp)]
    simp [wsum]
  rw [e1, show (64 : ℕ) = 2 ^ 6 by norm_num, ← hhv]
  simp only [bB, add_zero] at hbor
  exact hbor

end Count

end Aggregate.Circuit.Rounds.Circ.Slot
