import Aggregate.Circuit.Proof.Fidelity.Tie
import Aggregate.Kernel.Proof.RowsDefs

namespace Aggregate.Iop.Fidelity.Kernel

open Aggregate.Iop.Fields Aggregate.Iop.Fidelity.Tie

theorem lit_at {α : Type} (n : ℕ) (k : ℕ → α) : lit n k = k n := rfl

theorem nv_toNat (x : UInt64) : nv x = x.toNat := rfl

theorem w64_toNat (n : ℕ) : (w64 n).toNat = n % 2 ^ 64 := rfl

theorem w64_xor (a b : ℕ) : w64 (a ^^^ b) = w64 a ^^^ w64 b :=
  UInt64.toNat_inj.1 (by rw [UInt64.toNat_xor, w64_toNat, w64_toNat, w64_toNat, Nat.xor_mod_two_pow])

theorem ofN_xor' (a b : ℕ) : ofN (a ^^^ b) = ofN a + ofN b := by
  show ofN (a ^^^ b) = Q.add (ofN a) (ofN b)
  simp only [ofN, Q.add, Nat.shiftRight_eq, Nat.shiftRight_xor_distrib, w64_xor]

theorem bit_pack (p : Q) (i : ℕ) : (pack p).testBit i =
    if i < 64 then p.a.toNat.testBit i else if i < 128 then p.b.toNat.testBit (i - 64)
    else if i < 192 then p.c.toNat.testBit (i - 128) else p.d.toNat.testBit (i - 192) := by
  have z : ∀ (x : UInt64) j, 64 ≤ j → x.toNat.testBit j = false := fun x j h =>
    Nat.testBit_lt_two_pow (x.toNat_lt.trans_le (Nat.pow_le_pow_right (by norm_num) h))
  simp only [pack, nv_toNat, Nat.lor_eq, Nat.shiftLeft_eq', Nat.testBit_or, Nat.testBit_shiftLeft]
  split_ifs with h1 h2 h3
  · simp [show ¬ i ≥ 64 by omega, show ¬ i ≥ 128 by omega, show ¬ i ≥ 192 by omega]
  · simp [z p.a i (by omega), show i ≥ 64 by omega, show ¬ i ≥ 128 by omega, show ¬ i ≥ 192 by omega]
  · simp [z p.a i (by omega), z p.b (i - 64) (by omega), show i ≥ 128 by omega, show ¬ i ≥ 192 by omega]
  · simp [z p.a i (by omega), z p.b (i - 64) (by omega), z p.c (i - 128) (by omega),
      show i ≥ 192 by omega]

theorem pack_lt' (p : Q) : pack p < 2 ^ 256 :=
  Nat.lt_pow_two_of_testBit _ fun i hi => by
    rw [bit_pack, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    exact Nat.testBit_lt_two_pow (p.d.toNat_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))

theorem ofN_pack' (p : Q) : ofN (pack p) = p := by
  have k : ∀ (x : UInt64) (s : ℕ), (∀ i < 64, (pack p).testBit (s + i) = x.toNat.testBit i) →
      w64 (pack p >>> s) = x := fun x s h => UInt64.toNat_inj.1 (Nat.eq_of_testBit_eq fun i => by
    rw [w64_toNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
    by_cases hi : i < 64
    · simp [hi, h i hi]
    · simp [hi, Nat.testBit_lt_two_pow
        (x.toNat_lt.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hi)))])
  obtain ⟨a, b, c, d⟩ := p
  simp only [ofN, Nat.shiftRight_eq, Q.mk.injEq]
  refine ⟨k a 0 fun i hi => ?_, k b 64 fun i hi => ?_, k c 128 fun i hi => ?_, k d 192 fun i hi => ?_⟩ <;>
    rw [bit_pack]
  · rw [if_pos (by omega), Nat.zero_add]
  · rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

theorem ofN_congr {a b : ℕ} (h : ∀ i < 256, a.testBit i = b.testBit i) : ofN a = ofN b := by
  have k : ∀ s ≤ 192, w64 (a >>> s) = w64 (b >>> s) := fun s hs =>
    UInt64.toNat_inj.1 (Nat.eq_of_testBit_eq fun i => by
      rw [w64_toNat, w64_toNat, Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow,
        Nat.testBit_shiftRight, Nat.testBit_shiftRight]
      by_cases hi : i < 64
      · rw [h _ (by omega)]
      · simp [hi])
  simp only [ofN, Nat.shiftRight_eq, Q.mk.injEq]
  exact ⟨k 0 (by omega), k 64 (by omega), k 128 (by omega), k 192 (by omega)⟩

theorem pack_ofN' {n : ℕ} (h : n < 2 ^ 256) : pack (ofN n) = n :=
  Nat.eq_of_testBit_eq fun i => by
    rw [bit_pack]
    have w : ∀ m j, (w64 m).toNat.testBit j = (decide (j < 64) && m.testBit j) := fun m j => by
      rw [w64_toNat, Nat.testBit_mod_two_pow]
    dsimp only [ofN]
    rw [w, w, w, w, Nat.shiftRight_eq, Nat.shiftRight_eq, Nat.shiftRight_eq, Nat.testBit_shiftRight,
      Nat.testBit_shiftRight, Nat.testBit_shiftRight]
    split_ifs with h1 h2 h3
    · rw [decide_eq_true h1, Bool.true_and]
    · rw [show 64 + (i - 64) = i by omega, decide_eq_true (by omega), Bool.true_and]
    · rw [show 128 + (i - 128) = i by omega, decide_eq_true (by omega), Bool.true_and]
    · rw [show 192 + (i - 192) = i by omega]
      by_cases hi : i < 256
      · rw [decide_eq_true (by omega), Bool.true_and]
      · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by omega) (not_lt.1 hi))),
          Bool.and_false]

noncomputable def el (n : ℕ) : E4 := emb (ofN n)

theorem el_pack (p : Q) : el (pack p) = emb p := by rw [el, ofN_pack']

theorem el_zero : el 0 = 0 := emb_zero

noncomputable def laneEl (n c : ℕ) : E4 := el (n >>> (256 * c))

theorem lane_xor (a b c : ℕ) : laneEl (a ^^^ b) c = laneEl a c + laneEl b c := by
  simp only [laneEl, el, Nat.shiftRight_xor_distrib, ofN_xor', emb_add]

theorem lane_zero (c : ℕ) : laneEl 0 c = 0 := by simp [laneEl, el_zero]

theorem lane_shift {a : ℕ} (h : a < 2 ^ 256) (c' c : ℕ) :
    laneEl (a <<< (256 * c')) c = if c' = c then el a else 0 := by
  split_ifs with e
  · subst e; rw [laneEl, Nat.shiftLeft_shiftRight]
  · rw [← el_zero, laneEl, el, el]
    congr 1
    refine ofN_congr fun i hi => ?_
    rw [Nat.testBit_shiftRight, Nat.testBit_shiftLeft, Nat.zero_testBit]
    by_cases g : 256 * c + i ≥ 256 * c'
    · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))]; simp
    · simp [g]

noncomputable def blockEl (b x y : ℕ) : E4 := if b = y / 64 then laneEl x (y % 64) else 0

noncomputable def sumB (l : List (ℕ × ℕ)) (y : ℕ) : E4 := (l.map fun e => blockEl e.1 e.2 y).sum

theorem one_xor (b x z y : ℕ) : blockEl b (x ^^^ z) y = blockEl b x y + blockEl b z y := by
  unfold blockEl; split_ifs <;> simp [lane_xor]

theorem one_zero (b y : ℕ) : blockEl b 0 y = 0 := by simp [blockEl, lane_zero]

theorem one_shift (p : Q) (a y : ℕ) :
    blockEl (a / 64) (pack p <<< (256 * (a % 64))) y = if a = y then emb p else 0 := by
  rw [blockEl, lane_shift (pack_lt' p), el_pack]
  split_ifs <;> first | rfl | omega

theorem sumB_cons (b x : ℕ) (l : List (ℕ × ℕ)) (y : ℕ) : sumB ((b, x) :: l) y = blockEl b x y + sumB l y := by
  simp [sumB]

theorem sumB_put (b x : ℕ) (l : List (ℕ × ℕ)) (y : ℕ) : sumB (putB b x l) y = blockEl b x y + sumB l y := by
  induction l with
  | nil => simp [putB, sumB]
  | cons e l ih =>
    obtain ⟨c, z⟩ := e
    by_cases h : b = c
    · subst h; simp [putB, sumB_cons, one_xor, add_assoc]
    · have : Nat.beq b c = false := by simpa [← Nat.beq_eq] using h
      simp only [putB, this, cond_false, sumB_cons, ih]; ring

theorem sumB_zeros {l : List (ℕ × ℕ)} (h : zeros l = true) (y : ℕ) : sumB l y = 0 := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    obtain ⟨b, x⟩ := e
    simp only [zeros, Bool.cond_eq_ite, Nat.beq_eq] at h
    split_ifs at h with hx
    rw [sumB_cons, hx, one_zero, ih h, add_zero]

variable (D : Dat) (mul : ℕ → ℕ → ℕ)

noncomputable def gives (sh y : ℕ) (h : Hit) : E4 :=
  if f16 h.wide sh = 0 then 0 else blockEl h.base (rowOf D mul (f16 h.wide sh) h.coef) y

theorem sweep_sum {sh : ℕ} {l : List Hit} {r : List (ℕ × ℕ)} (h : sweep D mul sh l r = true) (y : ℕ) :
    (l.map (gives D mul sh y)).sum + sumB r y = 0 := by
  induction l generalizing r with
  | nil => simpa using sumB_zeros h y
  | cons a l ih =>
    obtain ⟨m, k, c⟩ := a
    simp only [sweep, lit_at, Bool.cond_eq_ite, Nat.beq_eq] at h
    rw [List.map_cons, List.sum_cons, gives]
    split_ifs at h ⊢ with hz
    · simpa using ih h
    · have := ih h
      rw [sumB_put] at this
      rw [← this]; ring

theorem union_zero {sh : ℕ} {l : List Hit} (h : f16 (unionGo l) sh = 0) (y : ℕ) :
    (l.map (gives D mul sh y)).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [unionGo, f16, Nat.lor_eq, Nat.land_eq, Nat.shiftRight_eq, Nat.shiftRight_or_distrib,
      Nat.and_or_distrib_right, Nat.or_eq_zero_iff] at h
    rw [List.map_cons, List.sum_cons, ih h.2, gives, if_pos (show f16 a.wide sh = 0 from h.1), add_zero]

theorem f16_cut (m g : ℕ) {sh M : ℕ} (hM : ∀ i < 256, M.testBit i = true) (h : sh ≤ 240) :
    f16 (Nat.land (Nat.shiftRight m (Nat.mul 256 g)) M) sh = f16 m (256 * g + sh) := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  have e : ∀ n : ℕ, n &&& 65535 = n % 2 ^ 16 := fun n => Nat.and_two_pow_sub_one_eq_mod n 16
  simp only [f16, Nat.land_eq, Nat.shiftRight_eq, Nat.mul_eq, e, Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight, Nat.testBit_and, Nat.add_assoc]
  by_cases hi : i < 16
  · rw [hM _ (by omega), Bool.and_true]
  · rw [decide_eq_false hi, Bool.false_and, Bool.false_and]

theorem ones : ∀ i < 256, Nat.testBit
    115792089237316195423570985008687907853269984665640564039457584007913129639935 i = true := by
  decide +kernel

theorem gives_zero (sh y k c : ℕ) : gives D mul sh y ⟨0, k, c⟩ = 0 := if_pos (by simp [f16])

theorem subGo_sum (g : ℕ) {sh : ℕ} (h : sh ≤ 240) (y : ℕ) (l : List Hit) :
    ((subGo g l).map (gives D mul sh y)).sum = (l.map (gives D mul (256 * g + sh) y)).sum := by
  induction l with
  | nil => rw [subGo, List.map_nil, List.map_nil]
  | cons a l ih =>
    obtain ⟨m, k, c⟩ := a
    have e := f16_cut m g ones h
    rw [subGo, lit_at, List.map_cons, List.sum_cons]
    generalize Nat.land (Nat.shiftRight m (Nat.mul 256 g)) _ = w at e ⊢
    have e' : gives D mul (256 * g + sh) y ⟨m, k, c⟩ = gives D mul sh y ⟨w, k, c⟩ := by
      simp only [gives, e]
    rw [e']
    cases w with
    | zero => rw [gives_zero, zero_add, ← ih, show Nat.beq 0 0 = true from rfl, cond_true]
    | succ w => rw [← ih, show Nat.beq (w + 1) 0 = false from rfl, cond_false, List.map_cons, List.sum_cons]

theorem getD_array (p : Plc) (x : ℕ) : p.array.getD x 0 = p.at x := by
  by_cases h : x < p.size
  · simp [Plc.array, Array.getD_eq_getD_getElem?, h]
  · have : Nat.ble p.size x = true := Nat.ble_eq_true_of_le (not_lt.1 h)
    simp [Plc.array, Array.getD_eq_getD_getElem?, h, Plc.at, this]

theorem at_le (p : Plc) (x : ℕ) : p.at x ≤ p.mask := by
  unfold Plc.at; cases Nat.ble p.size x
  · exact Nat.and_le_right
  · exact Nat.zero_le _

structure Room : Prop where
  wire : D.wire.mask < 2 ^ D.ly.mu
  unit : 64 * (D.unit.mask + 1) ≤ 2 ^ D.ly.mu
  and : 64 * (D.and.mask / 8 + 1) ≤ 2 ^ D.ly.mu
  sl : D.ly.sl ≤ 60
  stn : D.stn = 2 ^ D.ly.sl
  st0 : D.st0 = 2 ^ D.ly.mu - D.ly.cut - 2 ^ D.ly.sl
  top : D.st0 + D.stn ≤ 2 ^ D.ly.mu

theorem addrOf_cert (v : ℕ) : addrOf D.ly D.cert v =
    if v / 2 ^ 60 = 0 then D.wire.at (v % 2 ^ 60)
    else if v / 2 ^ 60 = 1 then 64 * D.unit.at (v % 2 ^ 60 / 64) + v % 2 ^ 60 % 64
    else if v / 2 ^ 60 = 2 then 64 * (D.and.at (v % 2 ^ 60 / 4) / 8) + D.and.at (v % 2 ^ 60 / 4) % 8 +
      8 * (v % 2 ^ 60 % 4)
    else if v / 2 ^ 60 = 3 then 2 ^ D.ly.mu - D.ly.cut - 2 ^ D.ly.sl + v % 2 ^ 60
    else v % 2 ^ 60 := by
  rw [← getD_array, ← getD_array, ← getD_array]; rfl

def placeG (A B C v : Nat) (k : Nat → Nat → Bool) : Bool :=
  cond (Nat.ble A v)
    (cond (Nat.ble B v)
      (cond (Nat.ble C v)
        (lit (Nat.sub v C) fun x => cond (Nat.ble D.stn x) false
          (lit (Nat.add D.st0 x) fun a => lit (Nat.shiftRight a 6) fun b => k b (Nat.mul 256 (Nat.land a 63))))
        (lit (Nat.shiftRight (Nat.sub v B) 2) fun u => lit (andAt D u) fun s =>
          lit (Nat.shiftRight s 3) fun b =>
            k b (Nat.mul 256 (Nat.add (Nat.land s 7) (Nat.mul 8 (Nat.land v 3))))))
      (lit (Nat.shiftRight (Nat.sub v A) 6) fun u => lit (unitB D u) fun b =>
        k b (Nat.mul 256 (Nat.land v 63))))
    (lit (wireB D v) fun b => k b (wireS D v))

variable {D}

theorem placeG_cases {A B C v : ℕ} {k : ℕ → ℕ → Bool} (h : placeG D A B C v k = true) :
    (v < A ∧ k (D.wire.at v / 64) (256 * (D.wire.at v % 64)) = true) ∨
    (A ≤ v ∧ v < B ∧ k (D.unit.at ((v - A) / 64)) (256 * (v % 64)) = true) ∨
    (B ≤ v ∧ v < C ∧ k (D.and.at ((v - B) / 4) / 8)
      (256 * (D.and.at ((v - B) / 4) % 8 + 8 * (v % 4))) = true) ∨
    (C ≤ v ∧ v - C < D.stn ∧ k ((D.st0 + (v - C)) / 64) (256 * ((D.st0 + (v - C)) % 64)) = true) := by
  have a63 : ∀ n : ℕ, n &&& 63 = n % 64 := fun n => Nat.and_two_pow_sub_one_eq_mod n 6
  have a7 : ∀ n : ℕ, n &&& 7 = n % 8 := fun n => Nat.and_two_pow_sub_one_eq_mod n 3
  have a3 : ∀ n : ℕ, n &&& 3 = n % 4 := fun n => Nat.and_two_pow_sub_one_eq_mod n 2
  simp only [placeG, lit_at, Bool.cond_eq_ite, Nat.ble_eq, wireB, wireS, wireAt, unitB, andAt,
    Nat.land_eq, Nat.shiftRight_eq, Nat.shiftRight_eq_div_pow, Nat.mul_eq, Nat.add_eq, Nat.sub_eq,
    a63, a7, a3, show 2 ^ 6 = 64 from rfl, show 2 ^ 2 = 4 from rfl, show 2 ^ 3 = 8 from rfl] at h
  split_ifs at h with h1 h2 h3 h4
  · exact .inr (.inr (.inr ⟨h3, not_le.1 h4, h⟩))
  · exact .inr (.inr (.inl ⟨h2, not_le.1 h3, h⟩))
  · exact .inr (.inl ⟨h1, not_le.1 h2, h⟩)
  · exact .inl ⟨not_le.1 h1, h⟩

theorem place_addr (hr : Room D) {v : ℕ} {k : ℕ → ℕ → Bool} (h : place D v k = true) :
    addrOf D.ly D.cert v < 2 ^ D.ly.mu ∧
      k (addrOf D.ly D.cert v / 64) (256 * (addrOf D.ly D.cert v % 64)) = true := by
  have hs : D.stn ≤ 2 ^ 60 := hr.stn ▸ Nat.pow_le_pow_right (by norm_num) hr.sl
  rw [addrOf_cert]
  rcases placeG_cases (A := 1152921504606846976) (B := 2305843009213693952)
    (C := 3458764513820540928) h with ⟨h1, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩ | ⟨h1, h2, h⟩
  · have e : v % 2 ^ 60 = v := by omega
    rw [if_pos (by omega), e]
    exact ⟨(at_le _ _).trans_lt hr.wire, h⟩
  · have e : v % 2 ^ 60 / 64 = (v - 1152921504606846976) / 64 := by omega
    have e' : v % 2 ^ 60 % 64 = v % 64 := by omega
    rw [if_neg (by omega), if_pos (by omega), e, e']
    have := at_le D.unit ((v - 1152921504606846976) / 64)
    have := hr.unit
    generalize D.unit.at ((v - 1152921504606846976) / 64) = u at *
    refine ⟨by omega, ?_⟩
    rwa [show (64 * u + v % 64) / 64 = u by omega, show (64 * u + v % 64) % 64 = v % 64 by omega]
  · have e : v % 2 ^ 60 / 4 = (v - 2305843009213693952) / 4 := by omega
    have e' : v % 2 ^ 60 % 4 = v % 4 := by omega
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), e, e']
    have := at_le D.and ((v - 2305843009213693952) / 4)
    have := hr.and
    generalize D.and.at ((v - 2305843009213693952) / 4) = u at *
    refine ⟨by omega, ?_⟩
    rwa [show (64 * (u / 8) + u % 8 + 8 * (v % 4)) / 64 = u / 8 by omega,
      show (64 * (u / 8) + u % 8 + 8 * (v % 4)) % 64 = u % 8 + 8 * (v % 4) by omega]
  · have e : v % 2 ^ 60 = v - 3458764513820540928 := by omega
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega), ← hr.st0, e]
    exact ⟨by have := hr.top; omega, h⟩

theorem keys_sum (hr : Room D) {k : List (ℕ × ℕ) → Bool} {l : Lc Q} {b x : ℕ} {r : List (ℕ × ℕ)}
    (h : keys D k l b x r = true) : (∀ t ∈ l, addrOf D.ly D.cert t.1 < 2 ^ D.ly.mu) ∧
      ∃ r', k r' = true ∧ ∀ y, sumB r' y = sumB ((b, x) :: r) y +
        tot emb (List.map (fun t => (addrOf D.ly D.cert t.1, t.2)) l) y := by
  induction l generalizing b x r with
  | nil => exact ⟨by simp, _, h, fun y => by simp [tot, sumB_put, sumB_cons]⟩
  | cons t l ih =>
    obtain ⟨v, c⟩ := t
    simp only [keys, lit_at] at h
    obtain ⟨hv, h⟩ := place_addr hr h
    simp only [Bool.cond_eq_ite, Nat.beq_eq, Nat.xor_eq, Nat.shiftLeft_eq'] at h
    have e : ∀ y, tot emb (List.map (fun t => (addrOf D.ly D.cert t.1, t.2)) ((v, c) :: l)) y =
        blockEl (addrOf D.ly D.cert v / 64) (pack c <<< (256 * (addrOf D.ly D.cert v % 64))) y +
        tot emb (List.map (fun t => (addrOf D.ly D.cert t.1, t.2)) l) y := fun y => by
      rw [one_shift]; simp [tot]
    split_ifs at h with hb
    all_goals
      obtain ⟨a, r', hk, s⟩ := ih h
      refine ⟨by simpa using ⟨hv, by simpa using a⟩, r', hk, fun y => ?_⟩
      rw [s, e]
    · rw [← hb]; simp only [sumB_cons, one_xor]; ring
    · simp only [sumB_cons, sumB_put]; ring

theorem opens_sum (hr : Room D) {k : List (ℕ × ℕ) → Bool} {l : Lc Q} (h : opens D k l = true) :
    (∀ t ∈ l, addrOf D.ly D.cert t.1 < 2 ^ D.ly.mu) ∧ ∃ r', k r' = true ∧ ∀ y,
      sumB r' y = tot emb (List.map (fun t => (addrOf D.ly D.cert t.1, t.2)) l) y := by
  cases l with
  | nil => exact ⟨by simp, _, h, fun y => rfl⟩
  | cons t l =>
    obtain ⟨v, c⟩ := t
    simp only [opens, lit_at] at h
    obtain ⟨hv, h⟩ := place_addr hr h
    obtain ⟨a, r', hk, s⟩ := keys_sum hr h
    refine ⟨by simpa using ⟨hv, by simpa using a⟩, r', hk, fun y => ?_⟩
    rw [s, sumB_cons, Nat.shiftLeft_eq', one_shift]
    simp [tot, sumB]

theorem fits_sum (hr : Room D) {R g sh : ℕ} (hs : sh ≤ 240) {l : Lc Q}
    (h : rowFits D mul R g sh l = true) :
    (∀ t ∈ l, addrOf D.ly D.cert t.1 < 2 ^ D.ly.mu) ∧ ∀ y,
      ((hits D R).map (gives D mul (256 * g + sh) y)).sum =
        tot emb (List.map (fun t => (addrOf D.ly D.cert t.1, t.2)) l) y := by
  simp only [rowFits, Bool.cond_eq_ite, Nat.beq_eq] at h
  simp only [← subGo_sum D mul g hs]
  split_ifs at h with hz
  · obtain rfl := List.isEmpty_iff.1 h
    exact ⟨by simp, fun y => union_zero D mul hz y⟩
  · obtain ⟨a, r', hk, s⟩ := opens_sum hr h
    refine ⟨a, fun y => ?_⟩
    have := sweep_sum D mul hk y
    rwa [s, CharTwo.add_eq_zero] at this

end Aggregate.Iop.Fidelity.Kernel
