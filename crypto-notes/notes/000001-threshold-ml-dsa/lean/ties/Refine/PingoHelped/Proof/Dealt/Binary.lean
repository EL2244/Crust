import Refine.PingoHelped.Proof.Dealt.Poly
import Refine.Pingo.Proof.Engine.Ext
import Refine.Pingo.Proof.Steps.Read
import Refine.Pingo.Proof.Names.Tree
import Refine.Pingo.Proof.Wire.Masked
/-! # The binary fields -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open Finset (range)
open AdjoinRoot (of)
open ControlFlow Rust.Scalar
open Refine.Pingo.Eng (getA updA getS up_loop and_one_shift Holes holes_all or_eq_xor testBit_number)

namespace Gf
theorem small_val : gf.SMALL.val = 5 := by simp [gf.SMALL]
theorem degree_val : gf.DEGREE.val = 51 := by simp [gf.DEGREE]
theorem bytes_val : gf.BYTES.val = 32 := by simp [gf.BYTES]
theorem size64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem size128 : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]

/-! ## B -/

def dbl (x : ℕ) : ℕ := (x <<< 1 % 256 &&& 31) ^^^ ((256 - (x >>> 4 &&& 1)) % 256 &&& 5)
theorem dbl_bits : ∀ x < 32, dbl x < 32 ∧ (dbl x).testBit 0 = x.testBit 4 ∧ (dbl x).testBit 1 = x.testBit 0 ∧
    (dbl x).testBit 2 = (x.testBit 1 ^^ x.testBit 4) ∧ (dbl x).testBit 3 = x.testBit 2 ∧ (dbl x).testBit 4 = x.testBit 3 := by decide
theorem ofB_dbl {x : ℕ} (h : x < 32) : ofB (dbl x) = yB * ofB x := by
  obtain ⟨-, a0, a1, a2, a3, a4⟩ := dbl_bits x h
  simp only [ofB_eq, pw, Finset.sum_range_succ, Finset.sum_range_zero, bit, a0, a1, a2, a3, a4]
  cases x.testBit 1 <;> cases x.testBit 4 <;> simp <;>
    first | ring1 | linear_combination -relB + (yB ^ 2 + 1) * twoB | linear_combination -relB + twoB
theorem ofB_zero : ofB 0 = 0 := by rw [ofB_eq, pw_zero]
theorem neg8 (x : U8) : core.num.U8.wrapping_neg x ⦃ r => r.val = (256 - x.val) % 256 ⦄ := by
  simp only [core.num.U8.wrapping_neg, spec_ok]; exact BitVec.toNat_neg x.bv
theorem mask8 : ∀ x < 32, ∀ b : Bool, x &&& (256 - b.toNat) % 256 = if b then x else 0 := by decide
theorem mul_any (a b : U8) (ha : a.val < 32) : gf.mul a b ⦃ r => r.val < 32 ∧ ofB r.val = ofB a.val * ofB b.val ⦄ := by
  unfold gf.mul gf.mul_loop
  refine index_loop _ (fun k (s : U8 × U8) => s.1.val < 32 ∧ s.2.val < 32 ∧ ofB s.1.val = ofB a.val * pw yB k b.val ∧
    ofB s.2.val = yB ^ k * ofB a.val) _ _ _ _ (by simp) ⟨by simp, ha, by simp [pw, ofB_zero], by simp⟩ ?_ ?_
  · rintro c it it' ⟨o, x⟩ hc e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    rw [small_val] at hc
    simp only [gf.mul_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i, hi, _⟩
    step with neg8 as ⟨i2, g2⟩
    step as ⟨i4, g4, _⟩
    step as ⟨i6, g6, _⟩
    step with neg8 as ⟨i8, g8⟩
    have b1 := and_one_shift i 1#u8 rfl b.val c.val hi
    have e1 : (o ^^^ (x &&& i2)).val = o.val ^^^ if b.val.testBit c.val then x.val else 0 := by
      rw [UScalar.val_xor, UScalar.val_and, g2, b1, mask8 _ h2]
    have e2 : ((i4 &&& 31#u8) ^^^ (i8 &&& 5#u8)).val = dbl x.val := by
      rw [UScalar.val_xor, UScalar.val_and, UScalar.val_and, g8, UScalar.val_and, g6, g4, dbl]; simp [U8.size, U8.numBits]
    refine ⟨_, rfl, ?_, e2 ▸ (dbl_bits _ h2).1, ?_, ?_⟩
    · rw [e1]; exact Nat.xor_lt_two_pow (n := 5) h1 (by split <;> omega)
    · show ofB (o ^^^ (x &&& i2)).val = _
      rw [e1, ofB_xor, h3, pw, pw, Finset.sum_range_succ, bit]
      cases b.val.testBit c.val <;> simp [h4, ofB_zero]
      ring
    · show ofB ((i4 &&& 31#u8) ^^^ (i8 &&& 5#u8)).val = _
      rw [e2, ofB_dbl h2, h4]; ring
  · rintro it it' ⟨o, x⟩ e ⟨h1, -, h3, -⟩
    simp only [gf.mul_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, h1, by rw [h3, small_val, ← ofB_eq]⟩
theorem mul_spec {a b x y} (ha : IsB a x) (hb : IsB b y) : gf.mul a b ⦃ (IsB · (x * y)) ⦄ :=
  spec_mono (mul_any a b ha.1) fun _ h => ⟨h.1, by rw [h.2, ha.2, hb.2]⟩
theorem inverse_spec {a x} (ha : IsB a x) : gf.inverse a ⦃ (IsB · (x ^ 30)) ⦄ := by
  unfold gf.inverse
  step with mul_spec ha ha as ⟨a2, h2⟩
  step with mul_spec h2 h2 as ⟨a4, h4⟩
  step with mul_spec h4 h2 as ⟨a6, h6⟩
  step with mul_spec h6 h6 as ⟨a12, h12⟩
  step with mul_spec h12 h12 as ⟨a24, h24⟩
  exact spec_mono (mul_spec h24 h6) fun _ h => ⟨h.1, h.2.trans (by ring)⟩
theorem isB_sub {a b x y} (ha : IsB a x) (hb : IsB b y) : IsB (a ^^^ b) (x - y) :=
  ⟨by rw [UScalar.val_xor]; exact Nat.xor_lt_two_pow (n := 5) ha.1 hb.1, by rw [UScalar.val_xor, ofB_xor, ha.2, hb.2]; linear_combination y * twoB⟩
theorem isB_one : IsB 1#u8 1 := ⟨by simp, by
  show ∑ c ∈ range 5 with Nat.testBit 1 c, yB ^ c = 1
  rw [show (range 5).filter (fun c => Nat.testBit 1 c) = {0} by decide]; simp⟩
theorem isB_zero : IsB 0#u8 0 := ⟨by simp, ofB_zero⟩
theorem erase_succ (j k : ℕ) (f : ℕ → B) : ∏ l ∈ (range (k + 1)).erase j, f l = (∏ l ∈ (range k).erase j, f l) * if k = j then 1 else f k := by
  rw [Finset.range_add_one]
  split_ifs with h
  · rw [h, Finset.erase_insert (by simp), Finset.erase_eq_of_notMem (by simp), mul_one]
  · rw [Finset.erase_insert_of_ne h, Finset.prod_insert (by simp), mul_comm]
theorem weights_spec (xs : Slice U8) (v : List B) (h : List.Forall₂ IsB xs.val v) (x z) (hx : IsB x z) :
    gf.weights xs x ⦃ r => r.length = v.length ∧ ∀ j < v.length, IsB r.val[j]! (weight 30 v z j) ⦄ := by
  have len := h.length_eq
  have get (l : ℕ) (hl : l < xs.val.length) : IsB xs.val[l]! v[l]! := by
    rw [getElem!_pos xs.val l hl, getElem!_pos v l (len ▸ hl)]; exact h.get hl (len ▸ hl)
  unfold gf.weights gf.weights_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.length = k ∧ ∀ j < k, IsB o.val[j]! (weight 30 v z j)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' o hj e ⟨h1, h2⟩
    have hj : j.val < xs.val.length := by simpa using hj
    have inner : gf.weights_loop0_loop0 ⟨0#usize, xs.len⟩ xs x j 1#u8 1#u8 ⦃ a b => IsB a (∏ l ∈ (range v.length).erase j.val, (z - v[l]!)) ∧
        IsB b (∏ l ∈ (range v.length).erase j.val, (v[j.val]! - v[l]!)) ⦄ := by
      unfold gf.weights_loop0_loop0
      refine index_loop _ (fun k (s : U8 × U8) => IsB s.1 (∏ l ∈ (range k).erase j.val, (z - v[l]!)) ∧
        IsB s.2 (∏ l ∈ (range k).erase j.val, (v[j.val]! - v[l]!))) _ _ _ _ (by simp) (by simpa using isB_one) ?_ ?_
      · rintro l it it' ⟨a, b⟩ hl e ⟨g1, g2⟩
        have hl : l.val < xs.val.length := by simpa using hl
        simp only [gf.weights_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, getS xs l hl, getS xs j hj]
        split
        · have ne : l.val ≠ j.val := by scalar_tac
          step with mul_spec g1 (isB_sub hx (get _ hl)) as ⟨a1, k1⟩
          step with mul_spec g2 (isB_sub (get _ hj) (get _ hl)) as ⟨b1, k2⟩
          exact ⟨_, rfl, by rwa [erase_succ, if_neg ne], by rwa [erase_succ, if_neg ne]⟩
        · have eq : l.val = j.val := by scalar_tac
          exact (spec_ok _).2 ⟨_, rfl, by rwa [erase_succ, if_pos eq, mul_one], by rwa [erase_succ, if_pos eq, mul_one]⟩
      · rintro it it' ⟨a, b⟩ e g
        simp only [gf.weights_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
        exact ⟨_, rfl, by simpa [len] using g⟩
    simp only [gf.weights_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step with inner as ⟨a, b, k1, k2⟩
    step with inverse_spec k2 as ⟨i, k3⟩
    step with mul_spec k1 k3 as ⟨w, k4⟩
    have := xs.property
    step as ⟨o1, k5⟩
    refine ⟨_, rfl, by simp [k5, h1], fun i hi => ?_⟩
    have h1' : o.val.length = j.val := h1
    rw [k5]
    by_cases c : i = j.val
    · rw [c, ← h1', List.getElem!_eq_getElem?_getD, List.getElem?_concat_length, h1']; exact k4
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]; exact h2 i (by omega)
  · rintro it it' o e g
    simp only [gf.weights_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa [len] using g⟩
theorem lagrange_spec (t j : Usize) (hj : j.val < t.val) (ht : t.val < 32) : gf.lagrange t j ⦃ (IsB · (lagrangeB t.val j.val)) ⦄ := by
  unfold gf.lagrange gf.lagrange_loop
  refine spec_bind (index_loop _ (fun k (o : alloc.vec.Vec U8) => List.Forall₂ IsB o.val ((List.range k).map fun l => ofB (l + 1)))
    (fun o : alloc.vec.Vec U8 => List.Forall₂ IsB o.val ((List.range t.val).map fun l => ofB (l + 1))) _ _ _ (by simp) .nil ?_ ?_) fun xs h => ?_
  · intro l it it' o hl e g
    have := g.length_eq
    simp only [List.length_map, List.length_range] at this
    have big := @usize_big
    simp only [gf.lagrange_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    have c : (UScalar.cast .U8 l).val = l.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp; omega)
    step as ⟨i, hi⟩
    step as ⟨o1, h1⟩
    refine ⟨_, rfl, ?_⟩
    rw [h1, List.range_succ, List.map_append]
    exact List.rel_append g (.cons ⟨by omega, by rw [hi, c]⟩ .nil)
  · intro it it' o e g
    simp only [gf.lagrange_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, g⟩
  · step with weights_spec xs.deref ((List.range t.val).map fun l => ofB (l + 1)) (by rwa [deref_val]) _ _ isB_zero as ⟨w, h1, h2⟩
    simp only [List.length_map, List.length_range] at h1 h2
    have h1' : w.val.length = t.val := h1
    step as ⟨r, hr⟩
    have := h2 j.val hj
    rwa [getElem!_pos w.val _ (by omega), ← hr] at this

/-! ## Five words -/

abbrev Five := Std.Array U64 5#usize
def word (x : Five) (c : ℕ) : ℕ := (x.val[c]!).val
def Holds5 (x : Five) (v : L) : Prop := (∀ c < 5, word x c < 2 ^ 51) ∧ lanes (word x) = v
theorem get5 (a : Five) (i : Usize) (h : i.val < 5) : Array.index_usize a i = ok a.val[i.val]! := getA a i h
theorem upd5 (a : Five) (i : Usize) (v) (h : i.val < 5) : Array.update a i v = ok (a.set i v) := updA a i v h
theorem five_cases (x : Five) : ∃ a b c d e, x.val = [a, b, c, d, e] := by
  have : x.val.length = 5 := x.property
  match hv : x.val, this with
  | [a, b, c, d, e], _ => exact ⟨_, _, _, _, _, rfl⟩
theorem digits_bits {w : ℕ → ℕ} (h : ∀ c < 5, w c < 2 ^ 51) : Nat.ofDigits (2 ^ 51) [w 0, w 1, w 2, w 3, w 4] < 2 ^ 255 ∧
    ∀ c < 5, ∀ z < 51, (w c).testBit z = (Nat.ofDigits (2 ^ 51) [w 0, w 1, w 2, w 3, w 4]).testBit (51 * c + z) := by
  have e : Nat.ofDigits (2 ^ 51) [w 0, w 1, w 2, w 3, w 4] = 2 ^ 51 * (2 ^ 51 * (2 ^ 51 * (2 ^ 51 * w 4 + w 3) + w 2) + w 1) + w 0 := by
    simp only [Nat.ofDigits_cons, Nat.ofDigits_nil]; ring
  have := h 0 (by omega); have := h 1 (by omega); have := h 2 (by omega); have := h 3 (by omega); have := h 4 (by omega)
  refine ⟨by rw [e]; omega, fun c hc z hz => ?_⟩
  rw [e, Nat.testBit_two_pow_mul_add _ (h 0 (by omega)), Nat.testBit_two_pow_mul_add _ (h 1 (by omega)),
    Nat.testBit_two_pow_mul_add _ (h 2 (by omega)), Nat.testBit_two_pow_mul_add _ (h 3 (by omega))]
  interval_cases c <;> split_ifs <;> first | omega | exact congrArg _ (by omega)
theorem nats_five (x : Five) : nats x.val = [word x 0, word x 1, word x 2, word x 3, word x 4] := by
  obtain ⟨a, b, c, d, e, h⟩ := five_cases x
  simp [nats, word, h]
theorem isL_iff {x : Five} {v} : IsL x v ↔ Holds5 x v := by
  show (∀ a ∈ nats x.val, a < 2 ^ 51) ∧ ofL (Nat.ofDigits (2 ^ 51) (nats x.val)) = v ↔ _
  rw [nats_five]
  have : (∀ a ∈ [word x 0, word x 1, word x 2, word x 3, word x 4], a < 2 ^ 51) ↔ ∀ c < 5, word x c < 2 ^ 51 := by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨fun ⟨a, b, c, d, e⟩ i hi => by interval_cases i <;> assumption, fun h => ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega)⟩⟩
  rw [this]
  exact and_congr_right fun h => by rw [ofL_lanes h (digits_bits h).2]
theorem word_set (x : Five) (i : Usize) (hi : i.val < 5) (v : U64) (c : ℕ) : word (x.set i v) c = if c = i.val then v.val else word x c := by
  unfold word; rw [Sq.set_get x i v c hi]; split <;> rfl
theorem word_zero (c : ℕ) (hc : c < 5) : word (Array.repeat 5#usize 0#u64) c = 0 := by unfold word; rw [Sq.rep_get _ _ hc]; rfl
theorem lanes_congr {u w : ℕ → ℕ} (h : ∀ c < 5, u c = w c) : lanes u = lanes w :=
  Finset.sum_congr rfl fun c hc => by rw [h c (Finset.mem_range.1 hc)]
theorem lanes_xor (u w : ℕ → ℕ) : lanes (fun c => u c ^^^ w c) = lanes u + lanes w := by
  simp only [lanes, pw_xor twoL, mul_add, Finset.sum_add_distrib]
theorem lanes_zero : lanes (fun _ => 0) = 0 := by simp [lanes, pw_zero]
theorem holds_zero : Holds5 (Array.repeat 5#usize 0#u64) 0 :=
  ⟨fun c hc => by rw [word_zero c hc]; positivity, (lanes_congr word_zero).trans lanes_zero⟩
theorem isL_zero : IsL gf.Big.ZERO 0 := by unfold gf.Big.ZERO; exact isL_iff.2 holds_zero

theorem plus_spec {a b x y} (ha : IsL a x) (hb : IsL b y) : gf.Big.plus a b ⦃ (IsL · (x + y)) ⦄ := by
  obtain ⟨a1, rfl⟩ := isL_iff.1 ha
  obtain ⟨b1, rfl⟩ := isL_iff.1 hb
  simp (disch := decide) only [gf.Big.plus, getA, bind_tc_ok, lift, spec_ok]
  have e : ∀ c < 5, word (Array.make 5#usize [a.val[0]! ^^^ b.val[0]!, a.val[1]! ^^^ b.val[1]!, a.val[2]! ^^^ b.val[2]!, a.val[3]! ^^^ b.val[3]!,
      a.val[4]! ^^^ b.val[4]!]) c = word a c ^^^ word b c := fun c hc => by interval_cases c <;> simp [word, Array.make]
  exact isL_iff.2 ⟨fun c hc => (e c hc).symm ▸ Nat.xor_lt_two_pow (a1 c hc) (b1 c hc), (lanes_congr e).trans (lanes_xor _ _)⟩
theorem double_spec {a : Five} {x} (ha : Holds5 a x) : gf.double a ⦃ (Holds5 · (y * x)) ⦄ := by
  obtain ⟨a1, rfl⟩ := ha
  simp (disch := decide) only [gf.double, getA, bind_tc_ok, lift, spec_ok]
  have e : ∀ c < 5, word (Array.make 5#usize [a.val[4]!, a.val[0]!, a.val[1]! ^^^ a.val[4]!, a.val[2]!, a.val[3]!]) c =
      [word a 4, word a 0, word a 1 ^^^ word a 4, word a 2, word a 3][c]! := fun c hc => by interval_cases c <;> simp [word, Array.make]
  refine ⟨fun c hc => ?_, (lanes_congr e).trans ?_⟩
  · have := Nat.xor_lt_two_pow (a1 1 (by omega)) (a1 4 (by omega))
    refine (e c hc).symm ▸ ?_
    interval_cases c <;> first | exact this | exact a1 _ (by omega)
  · simp [lanes, Finset.sum_range_succ, pw_xor twoL]
    linear_combination -pw Z 128 (word a 4) * rely + (y ^ 2 + 1) * pw Z 128 (word a 4) * twoL
theorem mask64 (b : Bool) (x : ℕ) (h : x < 2 ^ 51) : x &&& (2 ^ 64 - b.toNat) % 2 ^ 64 = if b then x else 0 := by
  cases b
  · simp
  · rw [Bool.toNat_true, Nat.mod_eq_of_lt (by norm_num), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega), if_pos rfl]
/-- One turn of scale or times: out takes power if the bit is set. -/
theorem add_turn {o p : Five} {u v} (ho : Holds5 o u) (hp : Holds5 p v) (b : Bool) (m : U64) (hm : m.val = (2 ^ 64 - b.toNat) % 2 ^ 64)
    (body : Span × Five → Result (ControlFlow (Span × Five) Five))
    (hs : ∀ (i : Usize) it it' q, i.val < 5 → nextOf it = ok (some i, it') → body (it, q) = ok (cont (it', q.set i (q.val[i.val]! ^^^ (p.val[i.val]! &&& m)))))
    (hd : ∀ it it' q, nextOf it = ok (none, it') → body (it, q) = ok (done q)) :
    loop body (⟨0#usize, gf.SMALL⟩, o) ⦃ (Holds5 · (u + b.toNat * v)) ⦄ := by
  refine index_loop _ (fun k (q : Five) => ∀ c < 5, word q c = if c < k then word o c ^^^ (if b then word p c else 0) else word o c) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' q hi e g
    rw [small_val] at hi
    rw [hs i it it' q hi e]
    refine (spec_ok _).2 ⟨_, rfl, fun c hc => ?_⟩
    rw [word_set _ _ hi]
    by_cases s : c = i.val
    · rw [if_pos s, if_pos (by omega), UScalar.val_xor, UScalar.val_and, hm, s]
      have := g _ hi
      rw [if_neg (lt_irrefl _)] at this
      exact congrArg₂ _ this (mask64 b _ (hp.1 _ hi))
    · rw [if_neg s, g c hc]; simp only [show c < i.val + 1 ↔ c < i.val by omega]
  · intro it it' q e g
    rw [hd it it' q e]
    have g' : ∀ c < 5, word q c = word o c ^^^ (if b then word p c else 0) := fun c hc => (g c hc).trans (if_pos (small_val ▸ hc))
    refine (spec_ok _).2 ⟨_, rfl, fun c hc => g' c hc ▸ Nat.xor_lt_two_pow (ho.1 c hc) (by split; exacts [hp.1 c hc, by positivity]), ?_⟩
    rw [lanes_congr g', lanes_xor, ho.2, ← hp.2]
    cases b <;> simp [lanes_zero]
theorem scale_turn {o p : Five} {u v} (ho : Holds5 o u) (hp : Holds5 p v) (b : Bool) (m : U64) (hm : m.val = (2 ^ 64 - b.toNat) % 2 ^ 64) :
    gf.scale_loop0_loop0 ⟨0#usize, gf.SMALL⟩ o p m ⦃ (Holds5 · (u + b.toNat * v)) ⦄ :=
  add_turn ho hp b m hm _ (fun i it it' q hi e => by
    simp only [gf.scale_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, get5 _ i hi, upd5 _ i _ hi]) fun it it' q e => by
    simp only [gf.scale_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
theorem times_turn {o p : Five} {u v} (ho : Holds5 o u) (hp : Holds5 p v) (b : Bool) (m : Five) (k : Usize) (hk : k.val < 5)
    (hm : word m k.val = (2 ^ 64 - b.toNat) % 2 ^ 64) : gf.times_loop0_loop0 ⟨0#usize, gf.SMALL⟩ m o p k ⦃ (Holds5 · (u + b.toNat * v)) ⦄ :=
  add_turn ho hp b _ hm _ (fun i it it' q hi e => by
    simp only [gf.times_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, get5 _ i hi, get5 _ k hk, upd5 _ i _ hi]) fun it it' q e => by
    simp only [gf.times_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
theorem shr8 (a : U8) (c : Usize) (h : c.val < 5) : a >>> c ⦃ i => i.val = a.val >>> c.val ⦄ := by
  step as ⟨i, hi, _⟩
  exact hi
theorem bit_mask (a : U8) (c : Usize) (i : U8) (hi : i.val = a.val >>> c.val) :
    core.num.U64.wrapping_neg (UScalar.cast .U64 (i &&& 1#u8)) ⦃ m => m.val = (2 ^ 64 - (a.val.testBit c.val).toNat) % 2 ^ 64 ⦄ := by
  step as ⟨m, hm⟩
  rw [hm, U8.cast_U64_val_eq, and_one_shift i 1#u8 rfl a.val c.val hi]
theorem scale_any {a x} (ha : IsL a x) (c : U8) : gf.Big.scale a c ⦃ (IsL · (x * of _ (ofB c.val))) ⦄ := by
  replace ha := isL_iff.1 ha
  unfold gf.Big.scale gf.scale gf.scale_loop0
  refine spec_bind (Pₘ := (IsL · (x * of _ (ofB c.val)))) ?_ fun r hr => (spec_ok _).2 hr
  refine index_loop _ (fun k (s : Five × Five) => Holds5 s.1 (x * pw y k c.val) ∧ Holds5 s.2 (y ^ k * x)) _ _ _ _ (by simp)
    ⟨by simpa [pw] using holds_zero, by simpa using ha⟩ ?_ ?_
  · rintro k it it' ⟨o, p⟩ hk e ⟨h1, h2⟩
    rw [small_val] at hk
    simp only [gf.scale_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (shr8 c k hk) fun i hi => ?_
    refine spec_bind (bit_mask c k i hi) fun m hm => ?_
    refine spec_bind (scale_turn h1 h2 _ m hm) fun o1 g1 => spec_bind (double_spec h2) fun p1 g2 => (spec_ok _).2 ?_
    exact ⟨_, rfl, by convert g1 using 1; rw [pw, pw, Finset.sum_range_succ, bit]; ring, by convert g2 using 1; ring⟩
  · rintro it it' ⟨o, p⟩ e ⟨h1, -⟩
    simp only [gf.scale_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, isL_iff.2 (by rw [small_val] at h1; rwa [of_ofB])⟩
theorem times_small_any {a x} (ha : IsL a x) (c : U8) : gf.Big.times_small a c ⦃ (IsL · (x * of _ (ofB c.val))) ⦄ := by
  replace ha := isL_iff.1 ha
  unfold gf.Big.times_small gf.Big.times_small_loop
  refine spec_bind (index_loop _ (fun k (m : Five) => ∀ j < k, word m j = (2 ^ 64 - (c.val.testBit j).toNat) % 2 ^ 64)
    (fun m : Five => ∀ j < 5, word m j = (2 ^ 64 - (c.val.testBit j).toNat) % 2 ^ 64) _ _ _ (by simp) (by simp) ?_ ?_) fun m hm => ?_
  · intro k it it' q hk e g
    rw [small_val] at hk
    simp only [gf.Big.times_small_loop.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨i, hi, _⟩
    step with bit_mask c k i hi as ⟨m, hm⟩
    simp only [core.hint.black_box, bind_tc_ok, upd5 _ k _ hk, spec_ok]
    refine ⟨_, rfl, fun j hj => ?_⟩
    rw [word_set _ _ hk]; split_ifs with s
    · rw [hm, s]
    · exact g j (by omega)
  · intro it it' q e g
    simp only [gf.Big.times_small_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, small_val ▸ g⟩
  unfold gf.times gf.times_loop0
  refine spec_bind (Pₘ := (IsL · (x * of _ (ofB c.val)))) ?_ fun r hr => (spec_ok _).2 hr
  refine index_loop _ (fun k (s : Five × Five) => Holds5 s.1 (x * pw y k c.val) ∧ Holds5 s.2 (y ^ k * x)) _ _ _ _ (by simp)
    ⟨by simpa [pw] using holds_zero, by simpa using ha⟩ ?_ ?_
  · rintro k it it' ⟨o, p⟩ hk e ⟨h1, h2⟩
    rw [small_val] at hk
    simp only [gf.times_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step with times_turn h1 h2 _ m k hk (hm _ hk) as ⟨o1, g1⟩
    step with double_spec h2 as ⟨p1, g2⟩
    exact ⟨_, rfl, by convert g1 using 1; rw [pw, pw, Finset.sum_range_succ, bit]; ring, by convert g2 using 1; ring⟩
  · rintro it it' ⟨o, p⟩ e ⟨h1, -⟩
    simp only [gf.times_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, isL_iff.2 (by rw [small_val] at h1; rwa [of_ofB])⟩

/-! ## The product in L -/

theorem shl_holes (r : I32) (k : ℕ) (hr : r.val = k) (hk : k < 4) : ∃ m : U64, gf.carryless.HOLES <<< r = ok m ∧ Holes m.val k 64 := by
  obtain ⟨m, e, h, -⟩ := spec_imp_exists (U64.ShiftLeft_IScalar_spec gf.carryless.HOLES r (by omega) (by omega))
  refine ⟨m, e, ?_⟩
  rw [h, show IScalar.toNat r = k by simp [IScalar.toNat, hr], size64, gf.carryless.HOLES]
  exact (holes_all k hk).1
theorem carryless_spec (a b : U64) (ha : a.val < 2 ^ 51) (hb : b.val < 2 ^ 51) :
    gf.carryless a b ⦃ r => r.val < 2 ^ 102 ∧ pw Z 128 r.val = pw Z 128 a.val * pw Z 128 b.val ⦄ := by
  let t (r i : ℕ) := cls Z r (part a.val i * 2 ^ i * (part b.val ((r + 4 - i) % 4) * 2 ^ ((r + 4 - i) % 4)))
  unfold gf.carryless gf.carryless_loop0
  refine up_loop _ (fun j (o : U128) => o.val < 2 ^ 102 ∧ pw Z 128 o.val = ∑ r ∈ range j, ∑ i ∈ range 4, t r i ∧
    ∀ p, o.val.testBit p = true → p % 4 < j) _ _ 4 rfl _ (by simp [pw_zero]) ?_ ?_
  · intro k r it it' o hk hr e ⟨g0, g1, g2⟩
    have inner : gf.carryless_loop0_loop0 ⟨0#i32, 4#i32⟩ a b r 0#u128 ⦃ s => s.val < 2 ^ 102 ∧ cls Z k s.val = ∑ i ∈ range 4, t k i ⦄ := by
      unfold gf.carryless_loop0_loop0
      refine up_loop _ (fun j (s : U128) => s.val < 2 ^ 102 ∧ cls Z k s.val = ∑ i ∈ range j, t k i) _ _ 4 rfl _ (by simp [cls_zero]) ?_ ?_
      · intro j i it it' s hj hi e g
        obtain ⟨m, e1, h1⟩ := shl_holes i j hi hj
        simp only [gf.carryless_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, e1]
        step as ⟨i4, h4⟩
        step as ⟨i5, h5⟩
        step as ⟨i6, h6⟩
        obtain ⟨m', e2, h2⟩ := shl_holes i6 ((k + 4 - j) % 4) (by rw [h6, Int.tmod_eq_emod_of_nonneg (by omega)]; omega) (by omega)
        simp only [e2, bind_tc_ok, spec_ok]
        have l : (a.val &&& m.val) * (b.val &&& m'.val) < 2 ^ 102 :=
          (Nat.mul_lt_mul'' (Nat.and_le_left.trans_lt ha) (Nat.and_le_left.trans_lt hb)).trans_eq (by norm_num)
        have w : (core.num.U128.wrapping_mul (UScalar.cast .U128 (a &&& m)) (UScalar.cast .U128 (b &&& m'))).val =
            (a.val &&& m.val) * (b.val &&& m'.val) := by
          rw [core.num.U128.wrapping_mul_val_eq, U64.cast_U128_val_eq, U64.cast_U128_val_eq, UScalar.val_and, UScalar.val_and]
          exact Nat.mod_eq_of_lt (l.trans (by simp [size128]))
        refine ⟨_, rfl, by rw [UScalar.val_xor, w]; exact Nat.xor_lt_two_pow g.1 l, ?_⟩
        rw [UScalar.val_xor, cls_xor twoL, g.2, Finset.sum_range_succ, w, and_holes ha hj h1, and_holes hb (by omega) h2]
      · intro it it' s e g
        simp only [gf.carryless_loop0_loop0.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, g⟩
    simp only [gf.carryless_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step with inner as ⟨s, hs0, hs⟩
    step as ⟨i1, k1, _⟩
    step as ⟨m, k4, _⟩
    have h1 : Holes m.val k 128 := by
      rw [k4, UScalar.val_or, k1, U64.cast_U128_val_eq, show r.val.toNat = k by simp [hr], size128, gf.carryless.HOLES]
      exact holes_wide k hk
    have bt (p) (hp : (s.val &&& m.val).testBit p = true) : p % 4 = k := by
      rw [Nat.testBit_and, Bool.and_eq_true] at hp
      by_cases c : p < 128
      · simpa [h1 p c] using hp.2
      · rw [Nat.testBit_lt_two_pow (hs0.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega : 102 ≤ p)))] at hp; simp at hp
    refine ⟨_, rfl, ?_, ?_, fun p hp => ?_⟩
    · rw [UScalar.val_or, UScalar.val_and]; exact Nat.or_lt_two_pow g0 (Nat.and_le_left.trans_lt hs0)
    · rw [UScalar.val_or, UScalar.val_and, or_eq_xor fun p ⟨a, b⟩ => by have := g2 p a; have := bt p b; omega, pw_xor twoL, g1, pw_holes Z _ hk h1, hs,
        Finset.sum_range_succ _ k]
    · rw [UScalar.val_or, UScalar.val_and, Nat.testBit_or, Bool.or_eq_true] at hp
      rcases hp with a | a
      · have := g2 p a; omega
      · have := bt p a; omega
  · intro it it' o e g
    simp only [gf.carryless_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, g.1, by rw [g.2.1, pw_short Z ha (show 51 ≤ 128 by omega), pw_short Z hb (show 51 ≤ 128 by omega),
      ← pw_short Z ha (show 51 ≤ 52 by omega), ← pw_short Z hb (show 51 ≤ 52 by omega)]; exact parts_mul twoL Z _ _⟩

abbrev Nine := Std.Array U128 9#usize
/-- The first n of nine words stand for v. -/
def Sums (n : ℕ) (s : Nine) (v : L) : Prop := (∀ k < 9, (s.val[k]!).val < 2 ^ 102) ∧ ∑ k ∈ range n, y ^ k * pw Z 128 (s.val[k]!).val = v
theorem get9 (a : Nine) (i : Usize) (h : i.val < 9) : Array.index_usize a i = ok a.val[i.val]! := getA a i h
theorem upd9 (a : Nine) (i : Usize) (v) (h : i.val < 9) : Array.update a i v = ok (a.set i v) := updA a i v h
theorem Sums.add {n s v} (h : Sums n s v) (i : Usize) (hi : i.val < n) (hn : n ≤ 9) (w : U128) (hw : w.val < 2 ^ 102) :
    Sums n (s.set i (s.val[i.val]! ^^^ w)) (v + y ^ i.val * pw Z 128 w.val) := by
  refine ⟨fun k hk => ?_, ?_⟩
  · rw [Sq.set_get s i _ k (show i.val < 9 by omega)]
    split
    · rw [UScalar.val_xor]; exact Nat.xor_lt_two_pow (h.1 _ (by omega)) hw
    · exact h.1 k hk
  · rw [← h.2, show y ^ i.val * pw Z 128 w.val = ∑ k ∈ range n, if k = i.val then y ^ k * pw Z 128 w.val else 0 by simp [hi], ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Sq.set_get s i _ k (show i.val < 9 by omega)]
    split
    · rename_i e; rw [UScalar.val_xor, pw_xor twoL, mul_add, e]
    · rw [add_zero]
theorem sum_add_spec {s v} (h : Sums 9 s v) {a b : Five} {x z} (ha : Holds5 a x) (hb : Holds5 b z) : gf.Sum.add s a b ⦃ (Sums 9 · (v + x * z)) ⦄ := by
  let A (i : ℕ) := pw Z 128 (word a i)
  let B (i : ℕ) := pw Z 128 (word b i)
  let Own (k : ℕ) (o : Std.Array U128 5#usize) := ∀ i < k, (o.val[i]!).val < 2 ^ 102 ∧ pw Z 128 (o.val[i]!).val = A i * B i
  unfold gf.Sum.add gf.Sum.add_loop0
  refine spec_bind (index_loop _ (fun k (q : Nine × Five × Five × Std.Array U128 5#usize) => q.2.1 = a ∧ q.2.2.1 = b ∧ Own k q.2.2.2 ∧
    Sums 9 q.1 (v + ∑ i ∈ range k, y ^ (2 * i) * (A i * B i))) (fun q : Nine × Five × Five × Std.Array U128 5#usize => q.2.1 = a ∧ q.2.2.1 = b ∧
    Own 5 q.2.2.2 ∧ Sums 9 q.1 (v + ∑ i ∈ range 5, y ^ (2 * i) * (A i * B i))) _ _ _ (by simp) ⟨rfl, rfl, by simp [Own], by simpa using h⟩ ?_ ?_) ?_
  · rintro i it it' ⟨q, a', b', o⟩ hi e ⟨ea, eb, g1, g2⟩
    dsimp only at ea eb g1 g2
    subst a' b'
    rw [small_val] at hi
    have hi' : i.val < (5#usize).val := hi
    simp only [gf.Sum.add_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, get5 _ i hi]
    step with carryless_spec _ _ (ha.1 _ hi) (hb.1 _ hi) as ⟨w, w1, w2⟩
    simp only [updA o i _ hi', getA _ i hi', bind_tc_ok, Sq.set_get o i w i.val hi', if_true]
    step as ⟨j, hj⟩
    simp only [get9 q j (by omega), upd9 q j _ (by omega), bind_tc_ok, spec_ok]
    refine ⟨_, rfl, rfl, rfl, fun k hk => ?_, ?_⟩
    · dsimp only; rw [Sq.set_get o i w k hi']; split
      · rename_i c; rw [c]; exact ⟨w1, w2⟩
      · exact g1 k (by omega)
    · have := g2.add j (by omega) le_rfl w w1
      rw [w2] at this
      convert this using 1
      rw [Finset.sum_range_succ, hj]; exact (add_assoc ..).symm
  · rintro it it' ⟨q, a', b', o⟩ e g
    rw [small_val] at g
    simp only [gf.Sum.add_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, g⟩
  rintro ⟨q, a', b', o⟩ ⟨ea, eb, g1, g2⟩
  dsimp only at ea eb
  subst a' b'
  let T (i j : ℕ) := y ^ (i + j) * (A i * B j + A j * B i)
  dsimp only at g1 g2
  simp only [uncurry_apply_pair]
  generalize hu : v + ∑ i ∈ range 5, y ^ (2 * i) * (A i * B i) = u at g2
  unfold gf.Sum.add_loop1
  refine index_loop _ (fun k (r : Nine × Five × Five) => r.2.1 = a ∧ r.2.2 = b ∧ Sums 9 r.1 (u + ∑ i ∈ range k, ∑ j ∈ Finset.Ico (i + 1) 5, T i j))
    _ _ _ _ (by simp) ⟨rfl, rfl, by simpa using g2⟩ ?_ ?_
  · rintro i it it' ⟨r, a', b'⟩ hi e ⟨ea, eb, g⟩
    dsimp only at ea eb g
    subst a' b'
    rw [small_val] at hi
    simp only [gf.Sum.add_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨i1, h1⟩
    generalize hu' : u + ∑ i ∈ range i.val, ∑ j ∈ Finset.Ico (i + 1) 5, T i j = u' at g
    have inner : gf.Sum.add_loop1_loop0 ⟨i1, gf.SMALL⟩ r a b o i ⦃ r' a' b' => a' = a ∧ b' = b ∧
        Sums 9 r' (u' + ∑ j ∈ Finset.Ico (i.val + 1) 5, T i.val j) ⦄ := by
      unfold gf.Sum.add_loop1_loop0
      refine index_loop _ (fun k (r : Nine × Five × Five) => i.val < k ∧ r.2.1 = a ∧ r.2.2 = b ∧ Sums 9 r.1 (u' + ∑ j ∈ Finset.Ico (i.val + 1) k, T i.val j))
        _ _ _ _ (by rw [small_val]; omega) ⟨by omega, rfl, rfl, by simpa [h1] using g⟩ ?_ ?_
      · rintro j it it' ⟨r, a', b'⟩ hj e ⟨lt, ea, eb, g⟩
        dsimp only at ea eb g
        subst a' b'
        rw [small_val] at hj
        simp only [gf.Sum.add_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, get5 _ i hi, get5 _ j hj,
          getA o i hi, getA o j hj]
        step with carryless_spec (a.val[i.val]! ^^^ a.val[j.val]!) (b.val[i.val]! ^^^ b.val[j.val]!)
          (by rw [UScalar.val_xor]; exact Nat.xor_lt_two_pow (ha.1 _ hi) (ha.1 _ hj))
          (by rw [UScalar.val_xor]; exact Nat.xor_lt_two_pow (hb.1 _ hi) (hb.1 _ hj)) as ⟨w, w1, w2⟩
        step as ⟨k, hk⟩
        simp only [get9 r k (by omega), upd9 r k _ (by omega), bind_tc_ok, spec_ok]
        refine ⟨_, rfl, by omega, rfl, rfl, ?_⟩
        have := g.add k (by omega) le_rfl (w ^^^ o.val[i.val]! ^^^ o.val[j.val]!) (by
          rw [UScalar.val_xor, UScalar.val_xor]; exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow w1 (g1 _ hi).1) (g1 _ hj).1)
        rw [Finset.sum_Ico_succ_top (by omega), ← add_assoc]
        convert this using 2
        rw [UScalar.val_xor, UScalar.val_xor, pw_xor twoL, pw_xor twoL, w2, UScalar.val_xor, UScalar.val_xor, pw_xor twoL, pw_xor twoL,
          (g1 _ hi).2, (g1 _ hj).2, hk]
        show y ^ (i.val + j.val) * (A i.val * B j.val + A j.val * B i.val) =
          y ^ (i.val + j.val) * ((A i.val + A j.val) * (B i.val + B j.val) + A i.val * B i.val + A j.val * B j.val)
        linear_combination -y ^ (i.val + j.val) * (A i.val * B i.val + A j.val * B j.val) * twoL
      · rintro it it' ⟨r, a', b'⟩ e ⟨-, g⟩
        rw [small_val] at g
        simp only [gf.Sum.add_loop1_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
        exact ⟨_, rfl, g⟩
    step with inner as ⟨r', a', b', k1, k2, k3⟩
    exact ⟨_, rfl, k1, k2, by rwa [Finset.sum_range_succ, ← add_assoc, hu']⟩
  · rintro it it' ⟨r, a', b'⟩ e ⟨-, -, g⟩
    simp only [gf.Sum.add_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [small_val] at g
    convert g using 1
    rw [← hu, ← ha.2, ← hb.2]
    simp only [lanes, Finset.sum_range_succ, Finset.sum_range_zero, Finset.sum_Ico_eq_sum_range, T]
    norm_num only
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, A, B]
    ring
def fold51 (x : ℕ) : ℕ := x % 2 ^ 51 ^^^ x / 2 ^ 51 ^^^ x / 2 ^ 51 * 2 ^ 1 ^^^ x / 2 ^ 51 * 2 ^ 3 ^^^ x / 2 ^ 51 * 2 ^ 6
theorem fold51_spec {x n m : ℕ} (h : x < 2 ^ (51 + n)) (hn : n ≤ 51) (h1 : 51 ≤ m) (h2 : n + 6 ≤ m) :
    fold51 x < 2 ^ m ∧ pw Z 128 (fold51 x) = pw Z 128 x := by
  have d : x / 2 ^ 51 < 2 ^ n := by rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, Nat.add_comm]; exact h
  have up (k) (hk : k ≤ 6) : x / 2 ^ 51 * 2 ^ k < 2 ^ m :=
    (Nat.mul_lt_mul_of_pos_right d (by positivity)).trans_le (by rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (Nat.xor_lt_two_pow ((Nat.mod_lt _ (by positivity)).trans_le
    (Nat.pow_le_pow_right (by norm_num) h1)) (by simpa using up 0 (by omega))) (up 1 (by omega))) (up 3 (by omega))) (up 6 (by omega)), ?_⟩
  rw [fold51, pw_split Z x 51 (h.trans_le (Nat.pow_le_pow_right (by norm_num) (show 51 + n ≤ 128 by omega))) (by omega)]
  simp only [pw_xor twoL]
  rw [pw_shift Z d 1 128 (by omega), pw_shift Z d 3 128 (by omega), pw_shift Z d 6 128 (by omega)]
  linear_combination -pw Z 128 (x / 2 ^ 51) * relZ + (Z ^ 6 + Z ^ 3 + Z + 1) * pw Z 128 (x / 2 ^ 51) * twoL
theorem plane_spec : gf.PLANE ⦃ r => r.val = 2 ^ 51 - 1 ⦄ := by
  unfold gf.PLANE
  have := degree_val
  step as ⟨i, hi, _⟩
  rw [this, size64] at hi
  step as ⟨j, hj⟩
  rw [hj, hi]; decide
theorem reduce_spec {s v} (h : Sums 9 s v) : gf.Sum.reduce s ⦃ (IsL · v) ⦄ := by
  have := small_val
  unfold gf.Sum.reduce
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  have n9 : n.val = 9 := by omega
  simp only [core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  unfold gf.Sum.reduce_loop0
  refine spec_bind (Nm.falling_loop _ (fun k (p : Nine) => Sums k p v) (fun p : Nine => Sums 5 p v) _ _ _ (by omega) (n9 ▸ h) ?_ ?_) fun p hp => ?_
  · intro k it it' p h1 h2 e g
    simp only [gf.Sum.reduce_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, get9 p k (by omega)]
    step as ⟨i1, k1⟩
    simp only [get9 p i1 (by omega), upd9 p i1 _ (by omega), get9 _ k (by omega), bind_tc_ok]
    step as ⟨i5, k5⟩
    simp only [get9 _ i5 (by omega), upd9 _ i5 _ (by omega), bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [Sq.set_get p i1 _ k.val (show i1.val < 9 by omega), if_neg (by omega)]
    have base : Sums k.val p (∑ c ∈ range k.val, y ^ c * pw Z 128 (p.val[c]!).val) := ⟨g.1, rfl⟩
    have := (base.add i1 (by omega) (by omega) _ (g.1 k.val (by omega))).add i5 (by omega) (by omega) _ (g.1 k.val (by omega))
    convert this using 1
    rw [← g.2, Finset.sum_range_succ, show i5.val = i1.val + 2 by omega, show k.val = i1.val + 5 by omega]
    linear_combination y ^ i1.val * pw Z 128 (p.val[i1.val + 5]!).val * rely - y ^ i1.val * (y ^ 2 + 1) * pw Z 128 (p.val[i1.val + 5]!).val * twoL
  · intro it it' p e g
    simp only [gf.Sum.reduce_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, small_val ▸ g⟩
  refine spec_bind (Pₘ := (IsL · v)) ?_ fun r hr => (spec_ok _).2 hr
  unfold gf.Sum.reduce_loop1
  refine index_loop _ (fun k (o : Five) => ∀ c < k, word o c = fold51 (fold51 (p.val[c]!).val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro c it it' o hc e g
    rw [small_val] at hc
    have := degree_val
    have l := hp.1 c.val (by omega)
    have l1 := (fold51_spec (n := 51) (m := 57) l (by omega) (by omega) (by omega)).1
    obtain ⟨m, em, hm⟩ := spec_imp_exists plane_spec
    simp only [gf.Sum.reduce_loop1.body, e, bind_tc_ok, uncurry_apply_pair, lift, get9 p c (by omega), em]
    step as ⟨i1, k1, _⟩
    have hi : (UScalar.cast .U64 i1).val = (p.val[c.val]!).val / 2 ^ 51 := by
      rw [UScalar.cast_val_eq, k1, this, Nat.shiftRight_eq_div_pow]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    step as ⟨a1, e1, _⟩
    step as ⟨a3, e3, _⟩
    step as ⟨a6, e6, _⟩
    rw [hi, size64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)] at e1 e3 e6
    have once : ((UScalar.cast .U64 p.val[c.val]! &&& m) ^^^ UScalar.cast .U64 i1 ^^^ a1 ^^^ a3 ^^^ a6).val = fold51 (p.val[c.val]!).val := by
      simp only [UScalar.val_xor, UScalar.val_and, hm, hi, e1, e3, e6, Nat.and_two_pow_sub_one_eq_mod, fold51]
      rw [UScalar.cast_val_eq, Nat.mod_mod_of_dvd _ (by simp only [UScalarTy.numBits]; norm_num)]
    generalize (UScalar.cast .U64 p.val[c.val]! &&& m) ^^^ UScalar.cast .U64 i1 ^^^ a1 ^^^ a3 ^^^ a6 = w at once
    step as ⟨h1, f0, _⟩
    rw [once, this, Nat.shiftRight_eq_div_pow] at f0
    step as ⟨b1, f1, _⟩
    step as ⟨b3, f3, _⟩
    step as ⟨b6, f6, _⟩
    rw [f0, size64, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)] at f1 f3 f6
    simp only [upd5 _ c _ hc, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, fun d hd => ?_⟩
    rw [word_set _ _ hc]; split
    · rename_i s
      simp only [UScalar.val_xor, UScalar.val_and, hm, once, f0, f1, f3, f6, Nat.and_two_pow_sub_one_eq_mod, s]
      rfl
    · exact g d (by omega)
  · intro it it' o e g
    simp only [gf.Sum.reduce_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [small_val] at g
    have two (c) (hc : c < 5) := And.intro (fold51_spec (n := 51) (m := 57) (hp.1 c (by omega)) (by omega) (by omega) (by omega))
      (fold51_spec (n := 6) (m := 51) (fold51_spec (n := 51) (m := 57) (hp.1 c (by omega)) (by omega) (by omega) (by omega)).1 (by omega) (by omega) (by omega))
    refine ⟨_, rfl, isL_iff.2 ⟨fun c hc => g c hc ▸ (two c hc).2.1, ?_⟩⟩
    rw [← hp.2]
    exact Finset.sum_congr rfl fun c hc => by have hc := Finset.mem_range.1 hc; rw [g c hc, (two c hc).2.2, (two c hc).1.2]
theorem times_spec {a b x z} (ha : IsL a x) (hb : IsL b z) : gf.Big.times a b ⦃ (IsL · (x * z)) ⦄ := by
  have h0 : Sums 9 gf.Sum.ZERO 0 := by
    unfold gf.Sum.ZERO
    exact ⟨fun k hk => by rw [Sq.rep_get (N := 9#usize) _ _ hk]; simp, Finset.sum_eq_zero fun k hk => by
      rw [Sq.rep_get (N := 9#usize) _ _ (Finset.mem_range.1 hk)]; simp [pw_zero]⟩
  unfold gf.Big.times
  step with sum_add_spec h0 (isL_iff.1 ha) (isL_iff.1 hb) as ⟨s, hs⟩
  exact reduce_spec (zero_add (x * z) ▸ hs)

/-! ## Bytes -/

theorem plane_bits {x : Five} {n : ℕ} (h : ∀ c < 5, ∀ z, (word x c).testBit z = (decide (z < 51) && n.testBit (51 * c + z))) : IsL x (ofL n) := by
  have l (c) (hc : c < 5) : word x c < 2 ^ 51 := Nat.lt_pow_two_of_testBit _ fun z hz => by rw [h c hc, decide_eq_false (by omega)]; rfl
  exact isL_iff.2 ⟨l, (ofL_lanes l fun c hc z hz => by rw [h c hc, decide_eq_true hz]; rfl).symm⟩
theorem of_spec (v : Slice U8) (h : 51 ≤ v.length) : gf.Big.of v ⦃ (IsL · (lOf (nats v.val))) ⦄ := by
  unfold gf.Big.of gf.Big.of_loop0
  refine spec_bind (Pₘ := (IsL · (lOf (nats v.val)))) ?_ fun r hr => (spec_ok _).2 hr
  refine index_loop _ (fun k (o : Five) => ∀ c < 5, ∀ j, (word o c).testBit j = (decide (j < k) && (v.val[j]!).val.testBit c)) _ _ _ _ (by simp)
    (fun c hc j => by rw [word_zero c hc]; simp) ?_ ?_
  · intro z it it' o hz e g
    rw [degree_val] at hz
    have hv : z.val < v.val.length := by simp at h; omega
    have inner : gf.Big.of_loop0_loop0 ⟨0#usize, gf.SMALL⟩ v o z ⦃ r => ∀ c < 5, ∀ j, (word r c).testBit j =
        (decide (j < z.val + 1) && (v.val[j]!).val.testBit c) ⦄ := by
      unfold gf.Big.of_loop0_loop0
      refine index_loop _ (fun k (r : Five) => ∀ c < 5, ∀ j, (word r c).testBit j =
        (decide (j < z.val + if c < k then 1 else 0) && (v.val[j]!).val.testBit c)) _ _ _ _ (by simp) (by simpa using g) ?_ ?_
      · intro c it it' r hc e g
        rw [small_val] at hc
        simp only [gf.Big.of_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, getS v z hv]
        step as ⟨i, hi, _⟩
        step as ⟨s, hs, _⟩
        simp only [get5 _ c hc, upd5 _ c _ hc, bind_tc_ok, spec_ok]
        refine ⟨_, rfl, fun d hd j => ?_⟩
        rw [word_set _ _ hc]
        by_cases q : d = c.val
        · have := g _ hc j
          rw [if_neg (lt_irrefl _), add_zero] at this
          rw [if_pos q, if_pos (by omega), q, UScalar.val_or, Nat.testBit_or, show (r.val[c.val]!).val = word r c.val from rfl, this, hs, size64,
            Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, U8.cast_U64_val_eq, and_one_shift i 1#u8 rfl _ c.val hi]
          rcases lt_trichotomy j z.val with l | rfl | l
          · simp [l, l.not_ge, l.le, Nat.lt_succ_iff]
          · cases (v.val[z.val]!).val.testBit c.val <;> simp; omega
          · rw [Nat.testBit_lt_two_pow (x := Bool.toNat _) ((Bool.toNat_lt _).trans_le (Nat.le_self_pow (by omega) 2))]
            simp [l.not_gt, l.not_ge, Nat.lt_succ_iff]
        · rw [if_neg q, g d hd j]; simp only [show d < c.val + 1 ↔ d < c.val by omega]
      · intro it it' r e g
        simp only [gf.Big.of_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
        exact ⟨_, rfl, fun c hc j => by rw [g c hc j, if_pos (small_val ▸ hc)]⟩
    simp only [gf.Big.of_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    step with inner as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · intro it it' o e g
    simp only [gf.Big.of_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [degree_val] at g
    have l (c) (hc : c < 5) : word o c < 2 ^ 51 := Nat.lt_pow_two_of_testBit _ fun z hz => by rw [g c hc, decide_eq_false (by omega)]; rfl
    refine ⟨_, rfl, isL_iff.2 ⟨l, ?_⟩⟩
    simp only [lanes, lOf, of_ofB]
    rw [Finset.sum_congr rfl fun c hc => by rw [pw_short Z (l c (Finset.mem_range.1 hc)) (by norm_num)]]
    simp only [pw, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun z hz => Finset.sum_congr rfl fun c hc => ?_
    have hz := Finset.mem_range.1 hz
    have hv : z < v.val.length := by simp at h; omega
    rw [bit, bit, g c (Finset.mem_range.1 hc), decide_eq_true hz, Bool.true_and, show (nats v.val)[z]! = (v.val[z]!).val by simp [nats, hv]]
    ring
theorem of_stream_spec (b : Std.Array U8 32#usize) : gf.Big.of_stream b ⦃ (IsL · (ofL (number (bytes b.val)))) ⦄ := by
  have len : b.val.length = 32 := b.property
  have := degree_val
  have := bytes_val
  have big := @usize_big
  unfold gf.Big.of_stream gf.Big.of_stream_loop0
  refine spec_bind (Pₘ := (IsL · (ofL (number (bytes b.val))))) ?_ fun r hr => (spec_ok _).2 hr
  refine index_loop _ (fun k (o : Five) => ∀ c < k, ∀ z, (word o c).testBit z = (decide (z < 51) && (number (bytes b.val)).testBit (51 * c + z)))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro c it it' o hc e g
    rw [small_val] at hc
    simp only [gf.Big.of_stream_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    step as ⟨a, ha⟩
    rw [degree_val] at ha
    have inner : gf.Big.of_stream_loop0_loop0 ⟨0#usize, 8#usize⟩ b a 0#u64 ⦃ w => ∀ j, w.val.testBit j =
        (decide (j < 64) && (number (bytes b.val)).testBit (8 * (a.val / 8) + j)) ⦄ := by
      unfold gf.Big.of_stream_loop0_loop0
      refine index_loop _ (fun k (w : U64) => ∀ j, w.val.testBit j = (decide (j < 8 * k) && (number (bytes b.val)).testBit (8 * (a.val / 8) + j)))
        _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro i it it' w hi e g
        have hi : i.val < 8 := hi
        simp only [gf.Big.of_stream_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
        step as ⟨i1, k1⟩
        step as ⟨i2, k2⟩
        split
        · have lt : i2.val < 32 := by scalar_tac
          step as ⟨i3, k3⟩
          step as ⟨i4, k4⟩
          rw [getA b i4 (show i4.val < 32 by omega), bind_tc_ok]
          step as ⟨i7, k7⟩
          step as ⟨i8, k8, _⟩
          refine ⟨_, rfl, fun j => ?_⟩
          have bl : (b.val[i4.val]!).val < 2 ^ 8 := U8.lt_succ_max _
          rw [UScalar.val_or, Nat.testBit_or, g j, k8, size64, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, U8.cast_U64_val_eq, k7]
          by_cases c1 : j < 8 * i.val
          · simp [c1, c1.not_ge, show j < 8 * (i.val + 1) by omega]
          by_cases c2 : j < 8 * (i.val + 1)
          · rw [testBit_number, show (8 * (a.val / 8) + j) / 8 = i4.val by omega, show (8 * (a.val / 8) + j) % 8 = j - 8 * i.val by omega,
              List.getD_eq_getElem _ _ (by simp; omega), getElem!_pos b.val _ (by omega)]
            simp [c1, c2, bytes, show j < 64 by omega, show 8 * i.val ≤ j by omega]
          · rw [Nat.testBit_lt_two_pow (bl.trans_le (Nat.pow_le_pow_right (by norm_num) (show 8 ≤ j - 8 * i.val by omega)))]
            simp [c1, c2]
        · have ge : 32 ≤ i2.val := by scalar_tac
          refine (spec_ok _).2 ⟨_, rfl, fun j => ?_⟩
          rw [g j]
          by_cases c1 : j < 8 * i.val
          · simp [c1, show j < 8 * (i.val + 1) by omega]
          · rw [testBit_number, List.getD_eq_default _ _ (by simp; omega)]; simp
      · intro it it' w e g
        simp only [gf.Big.of_stream_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
        exact ⟨_, rfl, g⟩
    step with inner as ⟨w, hw⟩
    step as ⟨i, hi⟩
    step as ⟨s, hs, _⟩
    step with plane_spec as ⟨m, hm⟩
    simp only [upd5 _ c _ hc, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, fun d hd z => ?_⟩
    rw [word_set _ _ hc]; split
    · rename_i q
      rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod, Nat.testBit_mod_two_pow, hs, Nat.testBit_shiftRight, hw, q]
      by_cases c1 : z < 51
      · rw [decide_eq_true (show i.val + z < 64 by omega), show 8 * (a.val / 8) + (i.val + z) = 51 * c.val + z by omega]; rfl
      · simp [c1]
    · exact g d (by omega) z
  · intro it it' o e g
    simp only [gf.Big.of_stream_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, plane_bits (small_val ▸ g)⟩
theorem top_bit (b : Bytes) (h : b.length = 32) : number b < 2 ^ 255 ↔ (b.getD 31 0).val < 128 := by
  have bit (i) : (b.getD i 0).val < 2 ^ 8 := (b.getD i 0).2
  constructor
  · intro l
    have := Nat.testBit_lt_two_pow l
    rw [testBit_number] at this
    by_contra c
    have b31 := bit 31
    rw [Nat.testBit_eq_decide_div_mod_eq] at this
    simp only [show 255 / 8 = 31 from rfl, show 255 % 8 = 7 from rfl, decide_eq_false_iff_not] at this
    omega
  · intro l
    refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
    rw [testBit_number]
    by_cases c : i = 255
    · rw [c]; exact Nat.testBit_lt_two_pow (i := 7) l
    · rw [List.getD_eq_default _ _ (by omega)]; simp
theorem decode_spec (b : Std.Array U8 32#usize) : gf.Big.decode b ⦃ r => Option.Rel IsL r (getL (bytes b.val)) ⦄ := by
  have len : b.val.length = 32 := b.property
  have := bytes_val
  unfold gf.Big.decode getL
  step as ⟨i, hi⟩
  rw [getA b i (show i.val < 32 by omega), bind_tc_ok]
  step as ⟨s, hs, _⟩
  have top := top_bit (bytes b.val) (by simp [len])
  rw [List.getD_eq_getElem _ _ (by simp [len]), show ((bytes b.val)[31]'(by simp [len])).val = (b.val[i.val]!).val by
    rw [show i.val = 31 by omega, getElem!_pos b.val _ (by omega)]; simp [bytes]] at top
  rw [Nat.shiftRight_eq_div_pow] at hs
  split
  · rename_i c
    have : s.val = 0 := by rw [c]; rfl
    rw [if_pos (top.2 (by omega))]
    step with of_stream_spec as ⟨x, hx⟩
    exact .some hx
  · rename_i c
    have : s.val ≠ 0 := fun e => c (UScalar.eq_of_val_eq e)
    rw [if_neg fun l => by have := top.1 l; omega]
    exact (spec_ok _).2 .none
theorem draw_spec {s f i} (h : Gives s f i) : gf.Big.draw s ⦃ x t => IsL x (ofL (number (read f i 32))) ∧ Gives t f (i + 32) ⦄ := by
  unfold gf.Big.draw
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    bind_tc_ok, uncurry_apply_pair, core.array.Array.index_mut, core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexRangeFullSlice, core.slice.index.SliceIndexRangeFullSlice.index_mut]
  step with Mldsa.squeeze_spec s _ h as ⟨s', u, h1, h2, h3⟩
  have l3 : (Array.to_slice (Array.repeat 32#usize 0#u8)).val.length = 32 := by simp
  rw [l3] at h1 h2 h3
  step with of_stream_spec as ⟨x, hx⟩
  exact ⟨by rwa [back_val _ _ h1, h2] at hx, h3⟩
theorem encode_spec (hw : Words64) {a x} (ha : IsL a x) (out : alloc.vec.Vec U8) (hl : out.length < 2 ^ 62) :
    gf.Big.encode a out ⦃ r => bytes r.val = bytes out.val ++ putL x ⦄ := by
  have a5 := (isL_iff.1 ha).1
  have := hw.max
  have := degree_val
  have hl' : (bytes out.val).length < 2 ^ 62 := by simpa using hl
  let V (k : ℕ) := ∑ c ∈ range k, word a c * 2 ^ (51 * c)
  have flush {V B} (hB : B ≤ 255) (o : alloc.vec.Vec U8) (acc : U128) (n : Usize) (h : Wrote (bytes out.val) (bytes o.val) acc.val n.val V B) :
      gf.Big.encode_loop0_loop0 o acc n ⦃ o' acc' n' => Wrote (bytes out.val) (bytes o'.val) acc'.val n'.val V B ∧ n'.val < 8 ⦄ := by
    unfold gf.Big.encode_loop0_loop0
    refine loop.spec_decr_nat (fun x => x.2.2.val) (fun x => Wrote (bytes out.val) (bytes x.1.val) x.2.1.val x.2.2.val V B) _ _ _ ?_ h
    rintro ⟨o, acc, n⟩ h
    dsimp only at h
    simp only [gf.Big.encode_loop0_loop0.body]
    split
    · have c : 8 ≤ n.val := by scalar_tac
      have l := h.length
      rw [bytes_length o.val] at l
      simp only [lift, bind_tc_ok]
      step as ⟨o1, h1⟩
      step as ⟨acc1, h2⟩
      step as ⟨n1, h3⟩
      refine ⟨?_, by omega⟩
      rw [h1, bytes_append, h2, h3, Nat.shiftRight_eq_div_pow]
      simpa [cast8_128] using h.push c
    · exact (spec_ok _).2 ⟨h, by scalar_tac⟩
  unfold gf.Big.encode gf.Big.encode_loop0
  refine spec_bind (index_loop _ (fun k (s : Five × alloc.vec.Vec U8 × U128 × Usize) => s.1 = a ∧
    Wrote (bytes out.val) (bytes s.2.1.val) s.2.2.1.val s.2.2.2.val (V k) (51 * k) ∧ s.2.2.2.val < 8)
    (fun s : alloc.vec.Vec U8 × U128 => ∃ n < 8, Wrote (bytes out.val) (bytes s.1.val) s.2.val n (V 5) 255) _ _ _ (by simp)
    ⟨rfl, by simpa [V] using Wrote.start _, by simp⟩ ?_ ?_) ?_
  · rintro c it it' ⟨a', o, acc, n⟩ hc e ⟨ea, g1, g2⟩
    dsimp only at ea g1 g2
    subst a'
    rw [small_val] at hc
    simp only [gf.Big.encode_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift, get5 _ c hc]
    step as ⟨s, hs, _⟩
    step as ⟨n1, h1⟩
    have l : (a.val[c.val]!).val < 2 ^ 51 := a5 _ hc
    rw [U64.cast_U128_val_eq, size128, Nat.shiftLeft_eq, Nat.mod_eq_of_lt ((Nat.mul_lt_mul'' l
      (Nat.pow_lt_pow_right (a := 2) (by norm_num) g2)).trans (by norm_num))] at hs
    have w := g1.add l
    rw [← Scalar.or_high g1.lt hs, ← this, ← h1] at w
    step with flush (V := V (c.val + 1)) (B := 51 * (c.val + 1)) (by omega) o _ n1 (by
      rw [show V (c.val + 1) = _ from Finset.sum_range_succ _ _, Nat.mul_succ]; rwa [this] at w) as ⟨o', acc', n', k1, k2⟩
    exact ⟨_, rfl, rfl, k1, k2⟩
  · rintro it it' ⟨a', o, acc, n⟩ e ⟨-, g1, g2⟩
    rw [small_val] at g1
    simp only [gf.Big.encode_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, _, g2, g1⟩
  · rintro ⟨o, acc⟩ ⟨n, g1, g2⟩
    dsimp only at g2
    have l := g2.length
    rw [bytes_length o.val] at l
    simp only [uncurry_apply_pair, lift, bind_tc_ok]
    step as ⟨r, hr⟩
    have e : V 5 = Nat.ofDigits (2 ^ 51) [word a 0, word a 1, word a 2, word a 3, word a 4] := by
      simp only [V, Finset.sum_range_succ, Finset.sum_range_zero, Nat.ofDigits_cons, Nat.ofDigits_nil]; ring
    have last := g2.last (by omega) g1
    rw [hr, bytes_append, ← ha.2, nats_five, putL_ofL (digits_bits a5).1, ← e]
    simpa [cast8_128] using last

end Gf
open Gf
theorem binary : Binary := fun hw => ⟨fun _ _ _ _ ha hb => ⟨mul_spec ha hb, inverse_spec ha⟩, lagrange_spec,
  fun _ _ _ _ ha hb => ⟨plus_spec ha hb, times_spec ha hb, fun c _ hc => hc.2 ▸ ⟨scale_any ha c, times_small_any ha c⟩, encode_spec hw ha⟩,
  of_spec, decode_spec, fun _ _ _ h => Glaze.Runs.some (draw_spec h)⟩

end Refine.PingoHelped.Dealt
