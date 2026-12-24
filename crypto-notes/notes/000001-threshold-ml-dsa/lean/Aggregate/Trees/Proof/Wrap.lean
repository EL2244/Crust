import Aggregate.Trees.Proof.Join
open Aggregate.Circuit Aggregate.Iop.Fidelity.Paths Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fields

/-! # The rules of the wrap -/

noncomputable section
namespace Aggregate.Tree
open Classical Finset Aggregate.Iop Aggregate.Iop.Fidelity Aggregate.Tree.Rec
open Aggregate.Iop.Fields (K)

theorem number_bit (n : ℕ) (f : ℕ → Bool) (e : ℕ) : (number n f).testBit e = (decide (e < n) && f e) := by
  induction n generalizing f e with
  | zero => simp [number]
  | succ n ih =>
    rw [number_succ]
    cases e with
    | zero => cases f 0 <;> simp [Nat.testBit_zero, Nat.add_mod]
    | succ e =>
      rw [Nat.testBit_succ, show ((f 0).toNat + 2 * number n fun e => f (e + 1)) / 2 = number n fun e => f (e + 1) by
        have := Bool.toNat_le (f 0); omega, ih]
      simp
theorem number_lt (n : ℕ) (f : ℕ → Bool) : number n f < 2 ^ n :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by simp [number_bit, show ¬ i < n by omega]
theorem number_self {n k : ℕ} (h : k < 2 ^ n) : number n k.testBit = k :=
  Nat.eq_of_testBit_eq fun i => by
    rw [number_bit]
    by_cases hi : i < n
    · simp [hi]
    · simp [hi, Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))]

theorem sel_eq (u : ℕ) (ds : List K) (l : ℕ) (h : ∀ d ∈ ds, d = 0 ∨ d = 1) :
    sel u ds l = if ∀ e < ds.length, u.testBit (l + e) = decide (ds.getD e 0 = 1) then 1 else 0 := by
  induction ds generalizing l with
  | nil => simp [sel]
  | cons d ds ih =>
    have two : (1 : K) + 1 = 0 := CharTwo.add_self_eq_zero 1
    rw [sel, ih _ fun d hd => h d (List.mem_cons_of_mem _ hd)]
    simp only [List.length_cons, Nat.forall_lt_succ_left, add_zero, List.getD_cons_zero, List.getD_cons_succ,
      ← Nat.add_assoc l _ 1, Nat.add_right_comm l _ 1]
    rcases h d List.mem_cons_self with rfl | rfl <;> cases u.testBit l <;> simp [two]

theorem top_double {n : ℕ} (h : n < 2 ^ 63) : Fields.word (2 ^ 63 ^^^ n) * Fields.word 2 = Fields.word (0x1b ^^^ 2 * n) := by
  have e : Fields.word 2 = xK := by simpa using word_two_pow (i := 1) (by norm_num)
  have r : xK ^ 64 = Fields.word 0x1b := by
    have z : Polynomial.aeval xK fK = 0 := by simp [xK]
    rw [show 0x1b = 2 ^ 4 ^^^ 2 ^ 3 ^^^ 2 ^ 1 ^^^ 2 ^ 0 by decide, word_xor, word_xor, word_xor,
      word_two_pow (by norm_num), word_two_pow (by norm_num), word_two_pow (by norm_num),
      word_two_pow (by norm_num)]
    simp only [fK, map_add, map_pow, Polynomial.aeval_X, map_one] at z
    linear_combination z - (xK ^ 4 + xK ^ 3 + xK + 1) * (CharTwo.two_eq_zero (R := K))
  rw [word_xor, word_xor, add_mul, word_double h, word_two_pow (by norm_num), e, ← pow_succ, r]

theorem shift_back : ∀ d ∈ [1, 2, 3], Fields.word (2 ^ d) *
    Fields.word ([1, 0x800000000000000d, 0xc00000000000000b, 0xe000000000000008].getD d 0) = 1 := by
  have p (d : ℕ) (h : d < 63) : Fields.word (2 ^ (d + 1)) = Fields.word (2 ^ d) * Fields.word 2 := by
    rw [word_double (Nat.pow_lt_pow_right (by norm_num) h), pow_succ']
  have o : Fields.word (2 ^ 0) = 1 := pinned.one
  have a : Fields.word 0x800000000000000d * Fields.word 2 = 1 := (top_double (n := 0xd) (by norm_num)).trans o
  have b : Fields.word 0xc00000000000000b * Fields.word 2 = Fields.word 0x800000000000000d :=
    top_double (n := 0x400000000000000b) (by norm_num)
  have c : Fields.word 0xe000000000000008 * Fields.word 2 = Fields.word 0xc00000000000000b :=
    top_double (n := 0x6000000000000008) (by norm_num)
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.getD_cons_succ,
    List.getD_cons_zero, p 0 (by norm_num), p 1 (by norm_num), p 2 (by norm_num), o, one_mul]
  exact ⟨by rw [mul_comm, a], by rw [mul_assoc, mul_comm _ (Fields.word 0xc00000000000000b), b, mul_comm, a],
    by rw [mul_assoc, mul_comm _ (Fields.word 0xe000000000000008), c, mul_assoc, mul_comm _ (Fields.word 0xc00000000000000b), b,
      mul_comm, a]⟩

theorem mask_bit {p : ℕ} (hp : p < 4) (i : ℕ) :
    (0x1111111111111111 * 2 ^ p).testBit i = decide (i < 64 ∧ i % 4 = p) := by
  by_cases hi : i < 64
  · revert i p; decide
  · rw [Nat.testBit_lt_two_pow, decide_eq_false (by omega)]
    refine lt_of_lt_of_le (b := 2 ^ 64) ?_ (Nat.pow_le_pow_right (by norm_num) (by omega))
    interval_cases p <;> norm_num

theorem lane_term (w : ℕ) (t : ℕ) (l : ℕ) : ∀ (n k : ℕ) (B : List ℕ), B.length = n →
    (∀ e < n, B.getD e 0 = if w.testBit (k + e) then t else 0) →
    lane B l = (number n fun e => w.testBit (k + e)) * (t.testBit l).toNat
  | 0, _, [], _, _ => by simp [lane, number]
  | n + 1, k, b :: B, h, hb => by
    have h0 := hb 0 (by omega)
    rw [lane, number_succ, lane_term w t l n (k + 1) B (by simpa using h) fun e he => by
      simpa [add_assoc, add_comm 1 e] using hb (e + 1) (by omega)]
    simp only [List.getD_cons_zero, add_zero] at h0
    simp only [h0, add_zero, add_assoc, add_comm 1]
    cases w.testBit k <;> simp <;> ring

variable {R : Type} [Field R] [Algebra K R] {X : Model K R} {lb : R → ℕ → R} {σ : ℕ → K}

theorem spec_and' {α : Type} {p : M R α} {Φ Ψ : α → Prop} (h : Spec X σ p Φ) (h' : Spec X σ p Ψ) :
    Spec X σ p fun a => Φ a ∧ Ψ a := fun s g => ⟨(h s g).1, (h s g).2, (h' s g).2⟩
theorem placed_length (ds bits : List (Lc R)) (u : ℕ) : Spec X σ (placed X.O ds bits u) fun p => p.length = bits.length := by
  cases ds with
  | nil => exact .pure fun _ => rfl
  | cons d r =>
    exact (spec_own u r 1 _).bind fun s => (spec_seq _ _ _ fun x _ => spec_mulKK s x).mono
      fun _ _ hp _ => hp.length_eq.symm

variable (L : Laws X lb) (hw : ∀ n < 2 ^ 64, X.wd n = Fields.word n)
include L hw

omit L in
theorem holds_part {a : Lc R} {m p q : ℕ} (hp : p < 4) (hq : q < 4) (h : Holds X σ a (m &&& 0x1111111111111111 * 2 ^ p)) :
    ∃ n, Holds X σ (scale X.O a (X.O.ck (shiftBy q p))) n ∧
      ∀ l < 64, n.testBit l = (decide (l % 4 = q) && m.testBit (4 * (l / 4) + p)) := by
  unfold shiftBy
  split_ifs with hpq
  · refine ⟨_, holds_scale hw h (Nat.lt_pow_two_of_testBit _ fun i hi => ?_) (by omega), fun l hl => ?_⟩
    · simp only [Nat.testBit_mul_two_pow, Nat.testBit_and, mask_bit hp, Bool.and_eq_false_imp, decide_eq_false_iff_not]
      omega
    · simp only [Nat.testBit_mul_two_pow, Nat.testBit_and, mask_bit hp]
      by_cases e : l % 4 = q
      · rw [show l - (q - p) = 4 * (l / 4) + p by omega]
        simp [e, show q - p ≤ l by omega, show 4 * (l / 4) + p < 64 by omega, Nat.mod_eq_of_lt hp]
      · by_cases e' : q - p ≤ l
        · simp [e, show ¬ (l - (q - p)) % 4 = p by omega]
        · simp [e, e']
  · generalize hk : m &&& 0x1111111111111111 * 2 ^ p = k at h
    have bit : ∀ i, k.testBit i = (m.testBit i && decide (i < 64 ∧ i % 4 = p)) := fun i => by
      rw [← hk, Nat.testBit_and, mask_bit hp]
    have e : k / 2 ^ (p - q) * 2 ^ (p - q) = k := Nat.eq_of_testBit_eq fun i => by
      rw [Nat.testBit_mul_two_pow, Nat.testBit_div_two_pow]
      by_cases hi : p - q ≤ i
      · simp [hi]
      · simp [hi, bit, show ¬ i % 4 = p by omega]
    have lt : k / 2 ^ (p - q) < 2 ^ 64 := (Nat.div_le_self _ _).trans_lt h.1
    refine ⟨k / 2 ^ (p - q), ⟨lt, ?_⟩, fun l hl => ?_⟩
    · have m3 : p - q ∈ [1, 2, 3] := by simp; omega
      rw [ev_scale, h.2, X.ck, ← map_mul, hw _ h.1, hw _ lt, hw _ (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at m3
        rcases m3 with e | e | e <;> rw [e] <;> norm_num)]
      conv_lhs => rw [← e, ← word_shift _ (e.symm ▸ h.1), mul_assoc, shift_back _ m3, mul_one]
    · rw [Nat.testBit_div_two_pow, bit]
      by_cases e : l % 4 = q
      · rw [show l + (p - q) = 4 * (l / 4) + p by omega]
        simp [e, show 4 * (l / 4) + p < 64 by omega, Nat.mod_eq_of_lt hp]
      · simp [e, show ¬ (l + (p - q)) % 4 = p by omega]

theorem spec_plane (clear : List (Lc R)) (start col e : ℕ) : Spec X σ (plane X.O clear start col e) fun v =>
    ∃ n, Holds X σ v n ∧ ∀ l < 64,
      n.testBit l = (held σ clear (start + 16 * (e / 4) + 4 * col + l % 4)).testBit (4 * (l / 4) + e % 4) := by
  refine (spec_seq _ (fun q v => ∃ n, Holds X σ v n ∧ ∀ l < 64, n.testBit l = (decide (l % 4 = q) &&
    (held σ clear (start + 16 * (e / 4) + 4 * col + q)).testBit (4 * (l / 4) + e % 4))) _ fun q hq =>
      (Fidelity.spec_and L _ _).bind fun _ => .pure fun h1 h => ?a).bind fun parts => .pure fun _ h => ?b
  case a =>
    obtain ⟨m, n, hm, hn, h⟩ := h
    have lt : 0x1111111111111111 * 2 ^ (e % 4) < 2 ^ 64 := by
      have := Nat.mod_lt e (show 0 < 4 by norm_num)
      interval_cases e % 4 <;> norm_num
    rw [holds_eq L hn (holds_const h1 lt) rfl] at h
    rw [held_of hw hm rfl]
    exact holds_part hw (Nat.mod_lt _ (by norm_num)) (List.mem_range.1 hq) h
  case b =>
    rw [show List.range 4 = [0, 1, 2, 3] from rfl] at h
    obtain _ | ⟨⟨a, ha, a'⟩, _ | ⟨⟨b, hb, b'⟩, _ | ⟨⟨c, hc, c'⟩, _ | ⟨⟨d, hd, d'⟩, _ | _⟩⟩⟩⟩ := h
    have := holds_add L (holds_add L ha hb) (holds_add L hc hd)
    refine ⟨_, ⟨this.1, by rw [← this.2, ev_sum]; simp [ev_add, add_assoc]⟩, fun l hl => ?_⟩
    simp only [Nat.testBit_xor, a' l hl, b' l hl, c' l hl, d' l hl]
    have := Nat.mod_lt l (show 0 < 4 by norm_num)
    interval_cases l % 4 <;> simp

theorem spec_weighted (low : List (Lc R)) (top : Lc R) (w : ℕ) : Spec X σ (weighted X.O low top w) fun out =>
    w < 2 ^ low.length → ∀ t, Holds X σ top t → ∃ S : List ℕ, (∀ e, Holds X σ (out.getD e []) (S.getD e 0)) ∧
      ∀ n l, low.length < n → (number n fun e => (S.getD e 0).testBit l) =
        (number low.length fun e => (held σ low e).testBit l) + w * (t.testBit l).toNat := by
  refine (spec_ripple L hw _ _).mono fun out _ h hlt t ht => ?_
  obtain ⟨A, B, S, hA, hB, hS, hl, hsum⟩ := h 0 (holds_nil L)
  refine ⟨S, getD_rel hS (holds_nil L), fun n l hn => ?_⟩
  have lA : A.length = low.length := by simpa using hA.length_eq.symm
  have lB : B.length = low.length := by simpa using hB.length_eq.symm
  simp only [List.length_map, List.length_zipIdx] at hl
  rw [number_more (n := S.length) (by omega) fun e he _ => by rw [List.getD_eq_default _ _ he]; simp, ← lane_eq, hsum,
    Nat.zero_testBit, Bool.toNat_false, add_zero, lane_eq A, lA, lane_term w t l low.length 0 B lB fun e he => ?_]
  · simp only [zero_add, number_self hlt]
    refine congrArg (· + _) (number_congr fun e he => congrArg (Nat.testBit · l) ?_)
    have := (List.forall₂_iff_get.1 hA).2 e (by simpa using he) (lA ▸ he)
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx] at this
    rw [held_of hw this (by rw [List.getD_eq_getElem _ _ he]), List.getD_eq_getElem _ _ (lA ▸ he)]
  · have := (List.forall₂_iff_get.1 hB).2 e (by simpa using he) (lB ▸ he)
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_zipIdx] at this
    rw [List.getD_eq_getElem _ _ (lB ▸ he)]
    split_ifs at this ⊢
    · exact holds_eq L this ht rfl
    · exact holds_eq L this (holds_nil L) rfl

/-- Planes number k to k + n, with the last one weighted. -/
theorem weighted_planes {clear x out : List (Lc R)} {start col m k n w : ℕ} (hm : k + n < m)
    (hx : List.Forall₂ (fun e v => ∃ n, Holds X σ v n ∧ ∀ l < 64,
      n.testBit l = (held σ clear (start + 16 * (e / 4) + 4 * col + l % 4)).testBit (4 * (l / 4) + e % 4)) (List.range m) x)
    (hlt : w < 2 ^ n) (h : w < 2 ^ ((x.drop k).take n).length → ∀ t, Holds X σ (x.getD (k + n) []) t →
      ∃ S : List ℕ, (∀ e, Holds X σ (out.getD e []) (S.getD e 0)) ∧ ∀ n' l, ((x.drop k).take n).length < n' →
        (number n' fun e => (S.getD e 0).testBit l) = (number ((x.drop k).take n).length fun e =>
          (held σ ((x.drop k).take n) e).testBit l) + w * (t.testBit l).toNat) :
    ∃ S : List ℕ, (∀ e, Holds X σ (out.getD e []) (S.getD e 0)) ∧ ∀ n' l, n < n' → l < 64 →
      let plane e := (held σ clear (start + 16 * (e / 4) + 4 * col + l % 4)).testBit (4 * (l / 4) + e % 4)
      (number n' fun e => (S.getD e 0).testBit l) = (number n fun e => plane (k + e)) + w * (plane (k + n)).toNat := by
  have lx : x.length = m := by simpa using hx.length_eq.symm
  have ll : ((x.drop k).take n).length = n := by simp; omega
  have at' : ∀ e < m, ∃ n, Holds X σ (x.getD e []) n ∧ ∀ l < 64, n.testBit l =
      (held σ clear (start + 16 * (e / 4) + 4 * col + l % 4)).testBit (4 * (l / 4) + e % 4) := fun e he => by
    have := (List.forall₂_iff_get.1 hx).2 e (by simpa using he) (lx ▸ he)
    simpa only [List.get_eq_getElem, List.getElem_range, List.getD_eq_getElem _ _ (lx ▸ he)] using this
  rw [ll] at h
  obtain ⟨t, ht, bt⟩ := at' (k + n) hm
  obtain ⟨S, hS, hs⟩ := h hlt t ht
  refine ⟨S, hS, fun n' l hn hl => ?_⟩
  rw [hs n' l hn, bt l hl]
  refine congrArg (· + _) (number_congr fun e he => ?_)
  obtain ⟨v, hv, bv⟩ := at' (k + e) (by omega)
  rw [held_of hw hv (by simp [List.getD_eq_getElem?_getD, he]), bv l hl]

theorem spec_columns (clear : List (Lc R)) : Spec X σ (columns X.O clear) fun cols => ∀ j : Fin 172, ∃ y, (j.val, y) ∈ cols ∧
    ∃ S : List ℕ, (∀ e, Holds X σ (y.getD e []) (S.getD e 0)) ∧
      ∀ l : Fin 64, (number (height j) fun e => (S.getD e 0).testBit l) = sumOf (held σ clear) j l := by
  let P (j : ℕ) (y : List (Lc R)) : Prop := ∀ h : j < 172, ∃ S : List ℕ, (∀ e, Holds X σ (y.getD e []) (S.getD e 0)) ∧
    ∀ l : Fin 64, (number (height j) fun e => (S.getD e 0).testBit l) = sumOf (held σ clear) ⟨j, h⟩ l
  refine (spec_each _ (fun j s => ∃ y₁ y₂, s = [(j, y₁), (64 + j, y₂)] ∧ P j y₁ ∧ P (64 + j) y₂) _ fun j hj =>
    (spec_seq _ _ _ fun e _ => spec_plane L hw _ _ _ e).bind fun x => (spec_weighted L hw _ _ _).bind fun y₁ =>
      (spec_weighted L hw _ _ _).bind fun y₂ => .pure fun _ h2 h1 hx => ⟨y₁, y₂, rfl, fun _ => ?_, fun _ => ?_⟩).bind fun a =>
    (spec_each _ (fun j s => s.1 = 128 + j ∧ P (128 + j) s.2) _ fun j hj =>
      (spec_seq _ _ _ fun e _ => spec_plane L hw _ _ _ e).bind fun x => (spec_weighted L hw _ _ _).bind fun y =>
        .pure fun _ h1 hx => ⟨rfl, fun _ => ?_⟩).bind fun b => .pure fun _ hb ha j => ?_
  · have hj := List.mem_range.1 hj
    obtain ⟨S, hS, h⟩ := weighted_planes L hw (k := 0) (n := 11) (by norm_num) hx (by norm_num) h1
    exact ⟨S, hS, fun l => by
      simpa only [sumOf, height, hj, if_true, zero_add] using h 18 l (by norm_num) l.2⟩
  · have hj := List.mem_range.1 hj
    obtain ⟨S, hS, h⟩ := weighted_planes L hw (k := 12) (n := 19) (by norm_num) hx (by norm_num) h2
    exact ⟨S, hS, fun l => by
      simpa only [sumOf, height, show ¬ 64 + j < 64 by omega, show 64 + j < 128 by omega, if_true, if_false,
        show (64 + j) / 4 - 16 = j / 4 by omega, show (64 + j) % 4 = j % 4 by omega] using h 26 l (by norm_num) l.2⟩
  · have hj := List.mem_range.1 hj
    obtain ⟨S, hS, h⟩ := weighted_planes L hw (k := 0) (n := 19) (by norm_num) hx (by norm_num) h1
    exact ⟨S, hS, fun l => by
      simpa only [sumOf, height, show ¬ 128 + j < 64 by omega, show ¬ 128 + j < 128 by omega, if_false, zero_add,
        show (128 + j) / 4 - 32 = j / 4 by omega, show (128 + j) % 4 = j % 4 by omega] using h 26 l (by norm_num) l.2⟩
  · obtain ⟨j, hj⟩ := j
    by_cases h1 : j < 64
    · obtain ⟨s, hs, y, y', rfl, p, -⟩ := mem_left ha (List.mem_range.2 h1)
      exact ⟨y, List.mem_append_left _ (List.mem_flatten.2 ⟨_, hs, by simp⟩), p hj⟩
    by_cases h2 : j < 128
    · obtain ⟨i, rfl⟩ : ∃ i, j = 64 + i := ⟨j - 64, by omega⟩
      obtain ⟨s, hs, y', y, rfl, -, p⟩ := mem_left ha (List.mem_range.2 (show i < 64 by omega))
      exact ⟨y, List.mem_append_left _ (List.mem_flatten.2 ⟨_, hs, by simp⟩), p hj⟩
    · obtain ⟨i, rfl⟩ : ∃ i, j = 128 + i := ⟨j - 128, by omega⟩
      obtain ⟨⟨_, y⟩, hs, rfl, p⟩ := mem_left hb (List.mem_range.2 (show i < 44 by omega))
      exact ⟨y, List.mem_append_right _ hs, p hj⟩

theorem spot_lt {j e : ℕ} (hj : j < 172) (he : e < height j) : spot j e < 3960 := by
  unfold height at he; unfold spot; split_ifs at he ⊢ <;> omega

theorem wrap_rules (c : Size) (hc : c ∈ classes) (digits bits clear : List (Lc R)) (count : Lc R) :
    Spec X σ (wrapRules X.O c digits bits clear count) fun _ =>
      (∀ d ∈ digits ++ bits, ∃ v, d = var X.O v) → (∀ d ∈ digits, Fidelity.ev σ d * Fidelity.ev σ d = Fidelity.ev σ d) →
      digits.length = c.height → bits.length = 2 ^ c.ln / 64 →
      Wraps c (stated σ) (number c.height fun e => held σ digits e = 1) (held σ bits) (held σ clear) (held σ [count] 0) := by
  refine (spec_each _ (fun u _ => (∀ d ∈ digits, ∃ v, d = var X.O v) → ∀ i < bits.length,
      Fidelity.ev σ (mine X.O (c.bitmap false + u * bits.length + i)) =
                 algebraMap K R (sel u (digits.map (vk σ)) 0) * Fidelity.ev σ (bits.getD i [])) _ fun u _ =>
      (spec_and' (spec_placed digits bits u) (placed_length digits bits u)).bind fun v =>
        (spec_seq _ _ _ fun x _ => spec_eqK _ _).mono fun _ _ h hvl hd i hi => ?a).bind fun _ =>
    (spec_columns L hw _).bind fun cols =>
    (spec_each _ (fun x _ => ∀ e < height x.1, ∀ n, Holds X σ (x.2.getD e []) n → stated σ (c.sum false + spot x.1 e) = n) _
      fun x _ => (spec_seq _ _ _ fun e _ => spec_claim L hw _ _).mono fun _ _ h e he =>
        forall_of h e (List.mem_range.2 he)).bind fun _ =>
    (spec_claim L hw _ _).bind fun _ => (spec_plus L hw _ _).bind fun _ => (spec_eqK _ _).bind fun _ =>
    (spec_atMost L hw _ _).bind fun _ =>
    (spec_each _ (fun l _ => ∀ i ∈ l, stated σ i = 0) _ fun l _ => (spec_seq _ _ _ fun i _ => spec_claim L hw i []).mono
      fun _ _ h i hi => forall_of h i hi 0 (holds_nil L)).bind fun _ =>
    .pure fun h1 hz hpos hcount hplus hone hout hcols hmap hvar hbit ld lb' => ?b
  case a =>
    obtain ⟨hv, hl⟩ := hvl
    rw [← hv hd i, forall_of h (v[i], i) (List.mem_zipIdx_iff_getElem?.2 (by simp)), List.getD_eq_getElem _ _ (hl ▸ hi)]
  obtain ⟨m, n, hm, hn, hall⟩ := hplus
  have one : Holds X σ (one X.O) 1 := holds_const h1 (by norm_num)
  have cnt : held σ [count] 0 = stated σ (c.signers false) + 16 := by
    rw [held_of hw hall (l := [count]) (i := 0) hcount, holds_eq L hm (holds_own hw _) rfl, holds_eq L hn (holds_const h1 (by norm_num)) rfl]
  have pos := hpos _ _ one (holds_own hw _)
  have zero : ∀ i < c.words + 3962, stated σ (c.bitmap true + i) = 0 := fun i hi => by
    have hm : c.bitmap true + i ∈ (chunks 4 (c.words + 3962) (List.range' (c.bitmap true) (c.words + 3962))).flatten := by
      obtain ⟨e1, e2⟩ := chunks_spec (n := 4) (by norm_num) (c.words + 3962) (List.range' (c.bitmap true) (c.words + 3962))
        (by simp)
      have lt : i / 4 < (chunks 4 (c.words + 3962) (List.range' (c.bitmap true) (c.words + 3962))).length := by
        rw [e1, List.length_range']; omega
      refine List.mem_flatten.2 ⟨_, List.getElem_mem lt, ?_⟩
      rw [← List.getD_eq_getElem _ [] lt, e2]
      exact List.mem_iff_getElem.2 ⟨i % 4, by simp; omega, by simp; omega⟩
    obtain ⟨l, hl, hi⟩ := List.mem_flatten.1 hm
    exact forall_of hz l hl _ hi
  refine ⟨?_, by omega, ?_⟩
  · simp only [tupleAt, Descent.Written.mk.injEq]
    refine ⟨?_, by omega, hone _ one, funext fun j => funext fun l => ?_⟩
    · obtain ⟨k, hk, e1, e2⟩ : ∃ k, 0 < k ∧ 2 ^ c.ln = 64 * k ∧ c.words = 2 ^ c.height * k := by
        simp only [classes, List.mem_cons, List.not_mem_nil, or_false] at hc
        rcases hc with rfl | rfl | rfl
        exacts [⟨4, by decide, by decide, by decide⟩, ⟨16, by decide, by decide, by decide⟩, ⟨16, by decide, by decide, by decide⟩]
      have lk : bits.length = k := by rw [lb', e1]; omega
      have U := number_lt c.height fun e => held σ digits e = 1
      generalize hU : (number c.height fun e => decide (held σ digits e = 1)) = u₀ at U ⊢
      have word : ∀ u < 2 ^ c.height, ∀ i < k, stated σ (216 + (u * k + i)) = if u = u₀ then held σ bits i else 0 := by
        intro u hu i hi
        have h := forall_of hmap u (List.mem_range.2 hu) (fun d hd => hvar d (List.mem_append_left _ hd)) i (lk ▸ hi)
        have bit : ∀ d ∈ digits, vk σ d = 0 ∨ vk σ d = 1 := fun d hd =>
          (bit_of_sq (hbit d hd)).imp (fun e => vk_eq (by simpa using e)) fun e => vk_eq (by simpa using e)
        rw [sel_eq _ _ _ (by simpa using bit), lk, add_assoc] at h
        have iff : (∀ e < (digits.map (vk σ)).length, u.testBit (0 + e) = decide ((digits.map (vk σ)).getD e 0 = 1)) ↔ u = u₀ := by
          have num1 : ∀ e, (held σ digits e = 1) = (vk σ (digits.getD e []) = 1) := fun e => propext ⟨fun h => by
            rw [← (Top.word_num (vk σ (digits.getD e []))).1]; exact (congrArg Fields.word h).trans pinned.one, fun h => by
            rw [held, h, ← X.one, num_word hw (by norm_num)]⟩
          simp only [List.length_map, ld, zero_add, getD_vk, ← num1]
          refine ⟨fun h => ?_, fun h e he => by rw [h, ← hU, number_bit]; simp [he]⟩
          rw [← hU, ← number_self hu]
          exact number_congr h
        by_cases e : u = u₀
        · rw [if_pos (iff.2 e), map_one, one_mul] at h
          rw [if_pos e]; exact stated_eq h
        · rw [if_neg (mt iff.1 e), map_zero, zero_mul] at h
          rw [if_neg e]; exact holds_eq L (holds_own hw _) (holds_nil L) h
      ext i
      simp only [setAt, mem_filter, mem_range, mem_image, e1, e2, Nat.mul_div_cancel_left _ (show 0 < 64 by norm_num), zero_add]
      constructor
      · rintro ⟨hi, h⟩
        have := word (i / 64 / k) ((Nat.div_lt_iff_lt_mul hk).2 (by omega)) (i / 64 % k) (Nat.mod_lt _ hk)
        rw [Nat.div_add_mod'] at this
        rw [show c.bitmap false = 216 from rfl, this] at h
        split_ifs at h with e
        · have := Nat.div_add_mod' (i / 64) k
          have := Nat.mod_lt (i / 64) hk
          refine ⟨64 * (i / 64 % k) + i % 64, ⟨by omega, ?_⟩, by
            rw [← e, show i / 64 / k * (64 * k) = 64 * (i / 64 / k * k) by ring]; omega⟩
          rwa [show (64 * (i / 64 % k) + i % 64) / 64 = i / 64 % k by omega, show (64 * (i / 64 % k) + i % 64) % 64 = i % 64 by omega]
        · simp at h
      · rintro ⟨j, ⟨hj, h⟩, rfl⟩
        have := word u₀ U (j / 64) (by omega)
        rw [if_pos rfl] at this
        refine ⟨?_, ?_⟩
        · have : (u₀ + 1) * k ≤ 2 ^ c.height * k := Nat.mul_le_mul_right k U
          rw [show u₀ * (64 * k) = 64 * (u₀ * k) by ring]
          rw [add_mul] at this
          omega
        rw [show c.bitmap false = 216 from rfl, show u₀ * (64 * k) = 64 * (u₀ * k) by ring,
          show (64 * (u₀ * k) + j) / 64 = u₀ * k + j / 64 by omega, show (64 * (u₀ * k) + j) % 64 = j % 64 by omega, this]
        exact h
    · obtain ⟨y, hy, S, hS, h⟩ := hcols j
      rw [← h l]
      exact number_congr fun e he => congrArg (Nat.testBit · l) (forall_of hout _ hy e he _ (hS e))
  · have z (i : ℕ) (h : c.bitmap true ≤ i) (h' : i < c.bitmap true + (c.words + 3962)) : stated σ i = 0 := by
      simpa [Nat.add_sub_cancel' h] using zero (i - c.bitmap true) (by omega)
    simp only [tupleAt, Descent.Written.mk.injEq]
    refine ⟨filter_eq_empty_iff.2 fun i hi => ?_, z _ ?_ ?_, z _ ?_ ?_, funext fun j => funext fun l => ?_⟩
    · rw [zero _ (by have := mem_range.1 hi; omega)]; simp
    any_goals simp only [Size.signers, Size.proofs, Size.bitmap, if_true]; omega
    refine sum_eq_zero fun e he => ?_
    have := spot_lt L hw j.2 (mem_range.1 he)
    simp [z (c.sum true + spot j e) (by simp only [Size.sum, Size.proofs, Size.bitmap, if_true]; omega)
      (by simp only [Size.sum, Size.proofs, Size.bitmap, if_true]; omega)]

omit L hw in
theorem Proof.rules : Rules := fun _ _ _ _ _ _ L hw c hc =>
  ⟨wrap_rules L hw c hc, join_rules L hw c, outer_rules L hw c⟩

end Aggregate.Tree
