import Refine.Aggregate.Proof.Unpack.Basic
/-! # The range decoder on packed probabilities

The 102 tables of 256 probabilities are kept in a tree, each as one number with 16 bits per entry. A table of numbers gives the channel and the value of
each read; the kernel tests that the decoder returns these values in sequence. -/

namespace Refine.Aggregate.Unpack

open Packed Packed.Dec Aggregate.Iop.Fidelity.Kernel Aggregate.Iop.Fidelity.Kernel.Files

local notation:10 "force_as " T " or_else " z " case_on " n " giving " k => @Nat.rec (fun _ => T) z (fun m _ => k m) (Nat.succ n)
local notation:10 "bool_as " T " case_on " c " if_yes " a " if_no " b => @Bool.rec (fun _ => T) b a c
local notation:35 a " and_then " b:34 => @Bool.rec (fun _ => Bool) false b a

/-- Position, code, range and probabilities. -/
structure Ks where
  (pos code range : Nat)
  t : NT

noncomputable section

def setK (t : NT) : Nat → Nat → (NT → Bool) → Bool :=
  @NT.rec (fun _ => Nat → Nat → (NT → Bool) → Bool) (fun _ _ x κ => κ (.l x)) (fun a b ia ib i x κ =>
    force_as Bool or_else false case_on Nat.shiftRight i (nat_lit 1) giving fun j =>
    bool_as Bool case_on Nat.beq (Nat.land i (nat_lit 1)) (nat_lit 0) if_yes ia j x (fun a' => κ (.n a' b)) if_no ib j x (fun b' => κ (.n a b'))) t

def eqNT (t : NT) : NT → Bool :=
  @NT.rec (fun _ => NT → Bool) (fun x u => @NT.rec (fun _ => Bool) (fun y => Nat.beq x y) (fun _ _ _ _ => false) u)
    (fun _ _ ia ib u => @NT.rec (fun _ => Bool) (fun _ => false) (fun a b _ _ => ia a and_then ib b) u) t

def eqKs (a b : Ks) : Bool :=
  Nat.beq a.pos b.pos and_then Nat.beq a.code b.code and_then Nat.beq a.range b.range and_then eqNT a.t b.t

abbrev Next := Nat → Nat → Nat → Nat → Nat → Bool

/-- Turns the entry p at bit s into p'. Entry 0, which the decoder never reads, takes changing bits, since Lean hashes a number by its low bits. -/
def turnK (w s p p' salt : Nat) : Nat := Nat.xor w (Nat.xor (Nat.shiftLeft (Nat.xor p p') s) (Nat.mod salt (nat_lit 65536)))

def pickK (ih : Next) (w pos code range m : Nat) : Bool :=
  force_as Bool or_else false case_on Nat.shiftLeft m (nat_lit 4) giving fun s =>
  force_as Bool or_else false case_on f16 w s giving fun p =>
  force_as Bool or_else false case_on Nat.mul (Nat.div range (nat_lit 2048)) p giving fun bound =>
  bool_as Bool case_on Nat.ble bound code if_yes
    (force_as Bool or_else false case_on turnK w s p (Nat.sub p (Nat.div p (nat_lit 32))) bound giving fun w' =>
     force_as Bool or_else false case_on Nat.sub code bound giving fun code' =>
     force_as Bool or_else false case_on Nat.sub range bound giving fun range' =>
     force_as Bool or_else false case_on Nat.add (Nat.mul (nat_lit 2) m) (nat_lit 1) giving ih w' pos code' range') if_no
    (force_as Bool or_else false case_on turnK w s p (Nat.add p (Nat.div (Nat.sub (nat_lit 2048) p) (nat_lit 32))) bound giving fun w' =>
     force_as Bool or_else false case_on Nat.mul (nat_lit 2) m giving ih w' pos code bound)

variable (g : Nat → Nat)

def bitsK (κ : Next) (n : Nat) : Next :=
  @Nat.rec (fun _ => Next) κ (fun _ ih w pos code range m =>
    bool_as Bool case_on Nat.ble (nat_lit 16777216) range if_yes pickK ih w pos code range m if_no
      (force_as Bool or_else false case_on Nat.lor (Nat.mod (Nat.mul code (nat_lit 256)) (nat_lit 4294967296)) (g pos) giving fun code' =>
       force_as Bool or_else false case_on Nat.mod (Nat.mul range (nat_lit 256)) (nat_lit 4294967296) giving fun range' =>
       force_as Bool or_else false case_on Nat.succ pos giving fun pos' => pickK ih w pos' code' range' m)) n

def byteK (ch place : Nat) (s : Ks) (κ : Nat → Ks → Bool) : Bool :=
  @Ks.rec (fun _ => Bool) (fun pos code range t =>
    force_as Bool or_else false case_on Nat.add (Nat.mul (nat_lit 3) ch) (min place 2) giving fun tb =>
    Nat.ble tb (nat_lit 101) and_then (force_as Bool or_else false case_on getK t tb giving fun w =>
      bitsK g (fun w pos code range m => setK t tb w fun t' =>
        force_as Bool or_else false case_on Nat.mod (Nat.sub m (nat_lit 256)) (nat_lit 256) giving fun b => κ b ⟨pos, code, range, t'⟩)
        (nat_lit 8) w pos code range (nat_lit 1))) s

def varK (ch : Nat) (κ : Nat → Ks → Bool) (n : Nat) : Nat → Nat → Ks → Bool :=
  @Nat.rec (fun _ => Nat → Nat → Ks → Bool) (fun _ x s => κ x s) (fun _ ih k x s => byteK g ch k s fun b s' =>
    force_as Bool or_else false case_on Nat.lor x (Nat.mod (Nat.mul (Nat.mod b (nat_lit 128)) (Nat.pow (nat_lit 2) (Nat.mul (nat_lit 7) k)))
      (nat_lit 18446744073709551616)) giving fun y =>
    bool_as Bool case_on Nat.ble (nat_lit 128) b if_yes (force_as Bool or_else false case_on Nat.succ k giving fun k' => ih k' y s') if_no κ y s') n

/-- Read i returns the value that the table gives. An entry of the table is a channel plus 64 times a value. -/
def feedK (num : Nat → Nat) (i : Nat) (s : Ks) (κ : Ks → Bool) : Bool :=
  force_as Bool or_else false case_on num i giving fun w =>
  force_as Bool or_else false case_on Nat.mod w (nat_lit 64) giving fun ch =>
    varK g ch (fun x s' => Nat.beq x (Nat.div w (nat_lit 64)) and_then κ s') (nat_lit 10) (nat_lit 0) (nat_lit 0) s

end

def Full : Nat → NT → Prop
  | 0, t => ∃ x, t = .l x
  | d + 1, t => ∃ a b, t = .n a b ∧ Full d a ∧ Full d b

theorem setK_elim : ∀ {d t i x κ}, Full d t → i < 2 ^ d → setK t i x κ = true →
    ∃ t', Full d t' ∧ (∀ j < 2 ^ d, getK t' j = if j = i then x else getK t j) ∧ κ t' = true
  | 0, _, i, x, _, ⟨_, rfl⟩, hi, h => ⟨.l x, ⟨x, rfl⟩, fun j hj => by rw [if_pos (by omega)]; rfl, h⟩
  | d + 1, _, i, x, κ, ⟨a, b, rfl, fa, fb⟩, hi, h => by
    have get : ∀ a b j, getK (.n a b) j = if j % 2 = 0 then getK a (j / 2) else getK b (j / 2) := fun a b j => by
      rw [getK_eq, NT.get, ← getK_eq, ← getK_eq, Nat.land_eq, Nat.and_one_is_mod, Nat.shiftRight_eq, Nat.shiftRight_one]
      by_cases c : j % 2 = 0
      · rw [if_pos c, c]; rfl
      · rw [if_neg c, show j % 2 = 1 by omega]; rfl
    have h : (bool_as Bool case_on Nat.beq (i &&& 1) 0 if_yes setK a (i >>> 1) x (fun a' => κ (.n a' b))
      if_no setK b (i >>> 1) x (fun b' => κ (.n a b'))) = true := h
    rw [Nat.and_one_is_mod, Nat.shiftRight_one] at h
    have hi' : i / 2 < 2 ^ d := by rw [pow_succ] at hi; omega
    by_cases c : i % 2 = 0
    · rw [c] at h
      obtain ⟨a', f, e, k⟩ := setK_elim fa hi' h
      refine ⟨.n a' b, ⟨a', b, rfl, f, fb⟩, fun j hj => ?_, k⟩
      rw [get, get, e _ (by rw [pow_succ] at hj; omega)]
      split_ifs <;> first | rfl | omega
    · rw [show i % 2 = 1 by omega] at h
      obtain ⟨b', f, e, k⟩ := setK_elim fb hi' h
      refine ⟨.n a b', ⟨a, b', rfl, fa, f⟩, fun j hj => ?_, k⟩
      rw [get, get, e _ (by rw [pow_succ] at hj; omega)]
      split_ifs <;> first | rfl | omega

theorem eqNT_eq : ∀ {t u}, eqNT t u = true → t = u
  | .l _, .l _, h => congrArg _ (Nat.eq_of_beq_eq_true h)
  | .l _, .n _ _, h => nomatch h
  | .n _ _, .l _, h => nomatch h
  | .n a b, .n c d, h => by
    obtain ⟨h₁, h₂⟩ := and_then_iff.1 h
    rw [eqNT_eq (t := a) (u := c) h₁, eqNT_eq (t := b) (u := d) h₂]

theorem eqKs_eq (a b : Ks) (h : eqKs a b = true) : a = b := by
  simp only [eqKs, and_then_iff, Nat.beq_eq] at h
  cases a; cases b
  simp only [Ks.mk.injEq]
  exact ⟨h.1, h.2.1, h.2.2.1, eqNT_eq h.2.2.2⟩

theorem f16_lt (w s : Nat) : f16 w s < 65536 := Nat.lt_succ_of_le Nat.and_le_right

theorem f16_turn {w m p' salt : Nat} (h : p' < 65536) {j : Nat} (hj : j ≠ 0) :
    f16 (turnK w (m <<< 4) (f16 w (m <<< 4)) p' salt) (j <<< 4) = if j = m then p' else f16 w (j <<< 4) := by
  show f16 (w ^^^ ((f16 w (m <<< 4) ^^^ p') <<< (m <<< 4) ^^^ salt % 2 ^ 16)) (j <<< 4) = _
  have lt : f16 w (m <<< 4) ^^^ p' < 2 ^ 16 := Nat.xor_lt_two_pow (f16_lt _ _) h
  have bit : ∀ w s i, (f16 w s).testBit i = (w.testBit (s + i) && decide (i < 16)) := fun w s i => by
    show (w >>> s &&& (2 ^ 16 - 1)).testBit i = _
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [bit, Nat.testBit_xor, Nat.testBit_xor, Nat.testBit_shiftLeft, Nat.testBit_mod_two_pow,
    decide_eq_false (show ¬ j <<< 4 + i < 16 by rw [Nat.shiftLeft_eq]; omega), Bool.false_and, Bool.xor_false]
  simp only [Nat.shiftLeft_eq] at *
  by_cases hi : i < 16
  · by_cases c : j = m
    · subst c
      rw [if_pos rfl, Nat.add_sub_cancel_left, Nat.testBit_xor, bit]
      simp [hi]
    · rw [if_neg c, bit]
      by_cases d : j < m
      · rw [decide_eq_false (show ¬ j * 2 ^ 4 + i ≥ m * 2 ^ 4 by omega)]; simp
      · rw [Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]; simp
  · rw [decide_eq_false hi, Bool.and_false]
    split_ifs
    · exact (Nat.testBit_lt_two_pow ((show p' < 2 ^ 16 from h).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))).symm
    · rw [bit, decide_eq_false hi, Bool.and_false]

variable {g : Nat → Nat}

/-- The state of the decoder, with the probability at place a given by P. -/
structure Has (g : Nat → Nat) (s : Cd) (pos code range : Nat) (P : Nat → Nat) : Prop where
  body : ∀ i, s.body.getD i 0 = g i
  pos : s.pos = pos
  code : s.code = code
  range : s.range = range
  size : s.probs.size = 26112
  probs : ∀ a < 26112, s.probs.getD a 0 = P a ∧ P a ≤ 2048

/-- Entry j of a table. -/
def entry (w j : Nat) : Nat := if j = 0 then 1024 else f16 w (j <<< 4)

/-- The probabilities of a tree, with the table tb taken from w. -/
noncomputable def withTab (t : NT) (tb w a : Nat) : Nat := entry (if a / 256 = tb then w else getK t (a / 256)) (a % 256)

theorem Has.set {s pos code range t tb w m p' code' range' salt} (h : Has g s pos code range (withTab t tb w)) (hm : 0 < m ∧ m < 256) (ht : 256 * tb + m < 26112)
    (hp : p' ≤ 2048) : Has g ⟨s.body, s.pos, code', range', s.probs.setIfInBounds (256 * tb + m) p'⟩ pos code' range'
      (withTab t tb (turnK w (m <<< 4) (f16 w (m <<< 4)) p' salt)) := by
  refine ⟨h.body, h.pos, rfl, rfl, by simpa using h.size, fun a ha => ?_⟩
  have old := h.probs a ha
  have e : withTab t tb (turnK w (m <<< 4) (f16 w (m <<< 4)) p' salt) a = if a = 256 * tb + m then p' else withTab t tb w a := by
    unfold withTab
    by_cases c : a / 256 = tb
    · rw [if_pos c, if_pos c, entry, entry]
      by_cases z : a % 256 = 0
      · rw [if_pos z, if_pos z, if_neg (by omega)]
      · rw [if_neg z, if_neg z, f16_turn (by omega) z]
        split_ifs <;> first | rfl | omega
    · rw [if_neg c, if_neg c, if_neg (by omega)]
  rw [e, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases c : a = 256 * tb + m
  · rw [if_pos c.symm, if_pos (by rw [h.size]; omega), if_pos c]; exact ⟨rfl, hp⟩
  · rw [if_neg (Ne.symm c), if_neg c, ← Array.getD_eq_getD_getElem?]; exact old

theorem pickK_elim {ih : Next} {s pos code range t tb w m} (h : Has g s pos code range (withTab t tb w)) (ht : tb ≤ 101) (hm : 0 < m ∧ m < 256)
    (e : pickK ih w pos code range m = true) : ∃ w' code' range' b s', s.pick (256 * tb + m) = (b, s') ∧
      b ≤ 1 ∧ Has g s' pos code' range' (withTab t tb w') ∧ ih w' pos code' range' (2 * m + b) = true := by
  obtain ⟨hp, le⟩ := h.probs (256 * tb + m) (by omega)
  have ov : withTab t tb w (256 * tb + m) = f16 w (m <<< 4) := by
    rw [withTab, if_pos (by omega), show (256 * tb + m) % 256 = m by omega, entry, if_neg (by omega)]
  rw [ov] at hp le
  have e : (bool_as Bool case_on Nat.ble (range / 2048 * f16 w (m <<< 4)) code if_yes
    ih (turnK w (m <<< 4) (f16 w (m <<< 4)) (f16 w (m <<< 4) - f16 w (m <<< 4) / 32) (range / 2048 * f16 w (m <<< 4))) pos (code - range / 2048 * f16 w (m <<< 4))
      (range - range / 2048 * f16 w (m <<< 4)) (2 * m + 1) if_no
    ih (turnK w (m <<< 4) (f16 w (m <<< 4)) (f16 w (m <<< 4) + (2048 - f16 w (m <<< 4)) / 32) (range / 2048 * f16 w (m <<< 4))) pos code
      (range / 2048 * f16 w (m <<< 4)) (2 * m)) = true := e
  obtain ⟨body, pos', code', range', probs⟩ := s
  obtain rfl : code' = code := h.code
  obtain rfl : range' = range := h.range
  simp only [Cd.pick] at hp ⊢
  rw [hp]
  by_cases c : code' < range' / 2048 * f16 w (m <<< 4)
  · rw [show Nat.ble _ code' = false from Bool.eq_false_iff.2 fun x => absurd (Nat.le_of_ble_eq_true x) (by omega)] at e
    rw [if_pos c]
    exact ⟨_, _, _, _, _, rfl, Nat.zero_le _, h.set hm (by omega) (by omega), e⟩
  · rw [Nat.ble_eq_true_of_le (by omega)] at e
    rw [if_neg c]
    exact ⟨_, _, _, _, _, rfl, Nat.le_refl _, h.set hm (by omega) (by omega), e⟩

theorem bitsK_elim {κ : Next} {t tb} (ht : tb ≤ 101) : ∀ {n i s pos code range w m}, Has g s pos code range (withTab t tb w) →
    0 < m ∧ (m + 1) * 2 ^ n ≤ 512 → bitsK g κ n w pos code range m = true → ∃ w' pos' code' range' m' s',
      iter (bitStep (256 * tb)) n i (m, s) = (m', s') ∧ Has g s' pos' code' range' (withTab t tb w') ∧ κ w' pos' code' range' m' = true
  | 0, _, _, _, _, _, _, _, h, _, e => ⟨_, _, _, _, _, _, rfl, h, e⟩
  | n + 1, i, s, pos, code, range, w, m, h, b, e => by
    have e : (bool_as Bool case_on Nat.ble 16777216 range if_yes pickK (bitsK g κ n) w pos code range m if_no
      pickK (bitsK g κ n) w (pos + 1) (code * 256 % 4294967296 ||| g pos) (range * 256 % 4294967296) m) = true := e
    have pw : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hm : 0 < m ∧ m < 256 := ⟨b.1, by rw [pow_succ] at b; nlinarith [b.2]⟩
    have : ∃ pos' code' range', Has g s.refill pos' code' range' (withTab t tb w) ∧ pickK (bitsK g κ n) w pos' code' range' m = true := by
      unfold Cd.refill
      by_cases c : s.range < 2 ^ 24
      · rw [show Nat.ble _ range = false from Bool.eq_false_iff.2 fun x => absurd (Nat.le_of_ble_eq_true x) (by rw [← h.range]; omega)] at e
        rw [if_pos c]
        exact ⟨_, _, _, ⟨h.body, by rw [← h.pos], by rw [← h.code, ← h.pos, ← h.body], by rw [← h.range], h.size, h.probs⟩, e⟩
      · rw [Nat.ble_eq_true_of_le (by rw [← h.range]; omega)] at e
        rw [if_neg c]
        exact ⟨_, _, _, h, e⟩
    obtain ⟨pos', code', range', h', e'⟩ := this
    obtain ⟨w', code'', range'', x, s', r, le, h'', e''⟩ := pickK_elim h' ht hm e'
    rw [iter, bitStep, Cd.bit, r]
    exact bitsK_elim ht (n := n) (i := i + 1) h'' ⟨by omega, by rw [pow_succ] at b; nlinarith [b.2]⟩ e''

/-- The state of the decoder is the packed state. -/
def Is (g : Nat → Nat) (s : Cd) (k : Ks) : Prop :=
  Full 7 k.t ∧ Has g s k.pos k.code k.range fun a => entry (getK k.t (a / 256)) (a % 256)

theorem byteK_elim {ch place s k κ} (h : Is g s k) (e : byteK g ch place k κ = true) :
    ∃ b s' k', s.byte ch place = (b, s') ∧ Is g s' k' ∧ κ b k' = true := by
  obtain ⟨pos, code, range, t⟩ := k
  obtain ⟨ht, e⟩ := and_then_iff.1 e
  have ht : 3 * ch + min place 2 ≤ 101 := Nat.le_of_ble_eq_true ht
  have h' : Has g s pos code range (withTab t (3 * ch + min place 2) (getK t (3 * ch + min place 2))) := by
    have : withTab t (3 * ch + min place 2) (getK t (3 * ch + min place 2)) = fun a => entry (getK t (a / 256)) (a % 256) := by
      funext a; unfold withTab; split_ifs with c
      · rw [c]
      · rfl
    rw [this]; exact h.2
  have e : bitsK g (fun w pos code range m => setK t (3 * ch + min place 2) w fun t' => κ ((m - 256) % 256) ⟨pos, code, range, t'⟩) 8
    (getK t (3 * ch + min place 2)) pos code range 1 = true := e
  obtain ⟨w', pos', code', range', m', s', r, h'', e'⟩ := bitsK_elim (i := 0) ht h' (by decide) e
  obtain ⟨t', f, get, e''⟩ := setK_elim h.1 (by omega) e'
  refine ⟨_, s', ⟨pos', code', range', t'⟩, by simp only [Cd.byte, r], ⟨f, h''.body, h''.pos, h''.code, h''.range, h''.size, fun a ha => ?_⟩, e''⟩
  have := h''.probs a ha
  rwa [withTab, ← get _ (by omega)] at this

theorem varK_elim {ch κ} : ∀ {n k x s ks}, Is g s ks → varK g ch κ n k x ks = true →
    ∃ y s' ks', varint Cd.byte ch n k x s = (y, s') ∧ Is g s' ks' ∧ κ y ks' = true
  | 0, _, _, _, ks, h, e => ⟨_, _, ks, rfl, h, e⟩
  | n + 1, k, x, s, ks, h, e => by
    have e : byteK g ch k ks (fun b s' => bool_as Bool case_on Nat.ble 128 b if_yes
      varK g ch κ n (k + 1) (x ||| b % 128 * 2 ^ (7 * k) % 18446744073709551616) s' if_no
      κ (x ||| b % 128 * 2 ^ (7 * k) % 18446744073709551616) s') = true := e
    obtain ⟨b, s', ks', r, h', e'⟩ := byteK_elim h e
    rw [show 18446744073709551616 = 2 ^ 64 by norm_num] at e'
    simp only [varint, r]
    by_cases c : b < 128
    · rw [show Nat.ble 128 b = false from Bool.eq_false_iff.2 fun x => absurd (Nat.le_of_ble_eq_true x) (by omega)] at e'
      rw [if_pos c]; exact ⟨_, _, ks', rfl, h', e'⟩
    · rw [Nat.ble_eq_true_of_le (by omega)] at e'
      rw [if_neg c]; exact varK_elim h' e'

/-- The state after i reads on the channels of the table. -/
def at' (num : Nat → Nat) (s : Cd) (i : Nat) : Cd := iter (fun j s => (v (num j % 64) s).2) i 0 s

theorem at'_succ (num : Nat → Nat) (s : Cd) (i : Nat) : at' num s (i + 1) = (v (num i % 64) (at' num s i)).2 := by
  rw [at', iter_add, Nat.zero_add]; rfl

/-- The first n reads return the values of the table. -/
def Good (num : Nat → Nat) (s : Cd) (n : Nat) : Prop := ∀ i < n, (v (num i % 64) (at' num s i)).1 = num i / 64

def FedRel (g num : Nat → Nat) (s : Cd) (i : Nat) (k : Ks) (t : Cd) : Prop := t = at' num s i ∧ Is g t k ∧ Good num s i

theorem feed_follows (g num : Nat → Nat) (s : Cd) :
    Follows (feedK g num) (fun j s => (v (num j % 64) s).2) (FedRel g num s) := fun i k t κ ⟨e, h, good⟩ f => by
  have f : varK g (num i % 64) (fun x s' => Nat.beq x (num i / 64) and_then κ s') 10 0 0 k = true := f
  obtain ⟨y, s', k', r, h', f'⟩ := varK_elim h f
  replace r : v (num i % 64) t = (y, s') := r
  obtain ⟨f₁, f₂⟩ := and_then_iff.1 f'
  refine ⟨k', ⟨by rw [at'_succ, e], by simp only [r]; exact h', fun j hj => ?_⟩, f₂⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
  · exact good j c
  · rw [← e, r]; exact Nat.eq_of_beq_eq_true f₁

/-- The first i reads return the values of the table, and leave the packed state k. -/
def Fed (g num : Nat → Nat) (s : Cd) (i : Nat) (k : Ks) : Prop := Reach (fun j s => (v (num j % 64) s).2) (FedRel g num s) s i k

theorem Fed.next {g num s i k n k'} (i' : Nat) (r : Fed g num s i k) (e : loopK (feedK g num) n i k (eqKs k') = true)
    (hi : Nat.beq i' (i + n) = true := by decide +kernel) : Fed g num s i' k' := Reach.next (feed_follows g num s) eqKs_eq i' r e hi

theorem Fed.good {g num s i k} (r : Fed g num s i k) : Good num s i := r.2.2

/-- A tree of depth d with x at each leaf. -/
def flat (x : Nat) : Nat → NT
  | 0 => .l x
  | d + 1 => .n (flat x d) (flat x d)

theorem flat_full (x : Nat) : ∀ d, Full d (flat x d)
  | 0 => ⟨x, rfl⟩
  | d + 1 => ⟨_, _, rfl, flat_full x d, flat_full x d⟩

theorem flat_get (x : Nat) : ∀ d i, getK (flat x d) i = x
  | 0, _ => rfl
  | d + 1, i => by
    rw [getK_eq, flat, NT.get, ← getK_eq, flat_get x d, Bool.cond_self]

/-- The table with 1024 in each of its 256 entries. -/
def even : Nat := 1024 * ((2 ^ 4096 - 1) / 65535)

theorem even_at : ∀ j < 256, entry even j = 1024 := by decide +kernel

/-- Byte i of a file of n bytes, or zero. -/
def byteAt (f : Nat → Nat) (n i : Nat) : Nat := cond (Nat.blt i n) (f i) 0

theorem Fed.start {f num : Nat → Nat} {n off code : Nat}
    (h : (Nat.beq (varint (fun i _ _ => (byteAt f n i, i + 1)) 0 10 0 0 4).2 off && Nat.beq code
      (byteAt f n (off + 1) * 2 ^ 24 ||| byteAt f n (off + 2) * 2 ^ 16 ||| byteAt f n (off + 3) * 2 ^ 8 ||| byteAt f n (off + 4))) = true) :
    Fed (fun i => byteAt f n (Nat.add off i)) num (coded (tab f n)) 0 ⟨5, code, 4294967295, flat even 7⟩ := by
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
  have get : ∀ i, (tab f n).getD i 0 = byteAt f n i := fun i => tab_getD f n i 0
  have body : ∀ i, ((tab f n).extract off (tab f n).size).getD i 0 = byteAt f n (off + i) := fun i => by
    rw [← get, Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_extract]
    split_ifs with c
    · rfl
    · rw [Array.getElem?_eq_none (by omega)]
  refine ⟨rfl, ⟨flat_full _ _, ?_⟩, nofun⟩
  show Has _ (coded (tab f n)) _ _ _ _
  unfold coded
  simp only [get, h.1]
  refine ⟨body, rfl, by simp only [body, h.2], rfl, by simp, fun a ha => ?_⟩
  rw [flat_get, even_at _ (Nat.mod_lt _ (by decide))]
  exact ⟨by simp [ha], by decide⟩

end Refine.Aggregate.Unpack
