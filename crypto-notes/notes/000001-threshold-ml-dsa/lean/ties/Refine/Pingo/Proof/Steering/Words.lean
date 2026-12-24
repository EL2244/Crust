import Refine.Pingo.Proof.Steering.Base
import Refine.Pingo.Proof.Wire.Bits
import Rust.Std.SpecBits
/-! # mu and w1 in words -/
noncomputable section
namespace Refine.Pingo.St
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow Finset
open Common (Bytes Fq q)
open _root_.JointTest (Rules bestOffset largest offsetVec)
open Refine.Glaze.Steer (Has Upto u32 row_set rows_spec)
open Refine.Glaze.Play (key65 Cols)
open Refine.Glaze.Steering (phase coarse turn sign grid)
open Refine.Mldsa (Poly read_spec set_get)
open Refine.Glaze.Ans (get_set q_eq)
open Ch
theorem digits (f : ℕ → ℕ) (hf : ∀ i, f i < 16) : ∀ n, ∑ i ∈ range n, f i * 2 ^ (4 * i) < 2 ^ (4 * n) ∧
    ∀ t < 4 * n, (∑ i ∈ range n, f i * 2 ^ (4 * i)).testBit t = (f (t / 4)).testBit (t % 4)
  | 0 => by simp
  | n + 1 => by
    obtain ⟨a, b⟩ := digits f hf n
    have := hf n
    rw [sum_range_succ, add_comm, mul_comm (f n)]
    refine ⟨by rw [mul_add 4, pow_add]; generalize 2 ^ (4 * n) = P at a ⊢; have := Nat.mul_le_mul_left P (show f n ≤ 15 by omega); omega, fun t ht => ?_⟩
    rw [Nat.testBit_two_pow_mul_add _ a]
    split_ifs with c
    · exact b t c
    · rw [show t / 4 = n by omega, show t - 4 * n = t % 4 by omega]
/-- Bit t of a string. -/
def bit (b : Bytes) (t : ℕ) : Bool := (b.getD (t / 8) 0).val.testBit (t % 8)
theorem bit_ext {a b : Bytes} (l : a.length = b.length) (h : ∀ t < 8 * a.length, bit a t = bit b t) : a = b :=
  List.ext_getElem l fun i h1 h2 => Fin.ext (Nat.eq_of_testBit_eq fun j => by
    by_cases c : j < 8
    · have := h (8 * i + j) (by omega)
      rwa [bit, bit, show (8 * i + j) / 8 = i by omega, show (8 * i + j) % 8 = j by omega, List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at this
    · have p : 256 ≤ 2 ^ j := Nat.pow_le_pow_right (n := 2) (i := 8) (by omega) (by omega)
      rw [Nat.testBit_lt_two_pow (a[i].2.trans_le p), Nat.testBit_lt_two_pow (b[i].2.trans_le p)])
theorem bit_append (a b : Bytes) (t : ℕ) : bit (a ++ b) t = if t < 8 * a.length then bit a t else bit b (t - 8 * a.length) := by
  unfold bit; split_ifs with c
  · rw [List.getD_append _ _ _ _ (by omega)]
  · rw [List.getD_append_right _ _ _ _ (by omega), show (t - 8 * a.length) / 8 = t / 8 - a.length by omega, show (t - 8 * a.length) % 8 = t % 8 by omega]
theorem byte_bit (x j b : ℕ) (hb : b < 8) : (Fin.ofNat 256 (x / 256 ^ j)).val.testBit b = x.testBit (8 * j + b) := by
  show (x / 256 ^ j % 2 ^ 8).testBit b = _
  rw [Nat.testBit_mod_two_pow, show 256 ^ j = 2 ^ (8 * j) by rw [pow_mul]; rfl, Nat.testBit_div_two_pow, add_comm]; simp [hb]
theorem bit_le (x t : ℕ) (h : t < 64) : bit (le 8 x) t = x.testBit t := by
  rw [bit, List.getD_eq_getElem _ _ (by rw [le_length]; omega)]
  conv_rhs => rw [← Nat.div_add_mod t 8, ← byte_bit _ _ _ (Nat.mod_lt _ (by omega))]
  simp [le]
theorem flat_length (x : List Lanes) (l : ℕ) : (x.flatMap fun w => le 8 (w.val[l]!).val).length = 8 * x.length := by
  induction x with
  | nil => rfl
  | cons w x ih => rw [List.flatMap_cons, List.length_append, ih, le_length, List.length_cons]; omega
theorem bit_flat (l : ℕ) : ∀ (x : List Lanes) (t : ℕ), t < 64 * x.length →
    bit (x.flatMap fun w => le 8 (w.val[l]!).val) t = ((x[t / 64]!).val[l]!).val.testBit (t % 64)
  | [], _, h => by simp at h
  | w :: x, t, h => by
    rw [List.flatMap_cons, bit_append, le_length]
    split_ifs with c
    · rw [bit_le _ _ c, show t / 64 = 0 by omega, Nat.mod_eq_of_lt c]; rfl
    · rw [bit_flat l x _ (by simp at h; omega), show t / 64 = (t - 8 * 8) / 64 + 1 by omega, show (t - 8 * 8) % 64 = t % 64 by omega, List.getElem!_cons_succ]
/-- Nibble n of mu and w1. -/
def nib (mu : Bytes) (hi : Common.Vec 6 (ZMod 16)) (n : ℕ) : ℕ :=
  if n < 128 then (mu.getD (n / 2) 0).val / 2 ^ (4 * (n % 2)) % 2 ^ 4 else if h : n - 128 < 6 * 256 then (hi ⟨n - 128, h⟩).val else 0
theorem nib_lt (mu hi n) : nib mu hi n < 16 := by
  unfold nib; split_ifs
  exacts [Nat.mod_lt _ (by omega), ZMod.val_lt _, by omega]
theorem enc_length (mu : Bytes) (hm : mu.length = 64) (hi) : (mu ++ Common.w1Encode hi).length = 832 := by
  rw [List.length_append, hm, Common.w1Encode_form, Common.bitPack, List.length_ofFn]
theorem bit_enc (mu : Bytes) (hm : mu.length = 64) (hi) (t : ℕ) (h : t < 64 * 104) : bit (mu ++ Common.w1Encode hi) t = (nib mu hi (t / 4)).testBit (t % 4) := by
  rw [bit_append, hm, nib]
  by_cases c : t < 8 * 64
  · rw [if_pos c, if_pos (by omega), bit, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, show t / 4 / 2 = t / 8 by omega,
      show t % 4 + 4 * (t / 4 % 2) = t % 8 by omega]
    simp [Nat.mod_lt]
  · have s : ∑ i : Fin (6 * 256), (hi i).val * 2 ^ (4 * i.val) = ∑ i ∈ range (6 * 256), nib mu hi (i + 128) * 2 ^ (4 * i) := by
      rw [← Fin.sum_univ_eq_sum_range fun i => nib mu hi (i + 128) * 2 ^ (4 * i)]
      exact sum_congr rfl fun i _ => by have := i.2; rw [nib, if_neg (by omega), dif_pos (by omega)]; simp only [Nat.add_sub_cancel]
    rw [if_neg c, bit, Common.w1Encode_form, Common.bitPack, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn, byte_bit _ _ _ (by omega), s,
      (digits _ (fun i => nib_lt mu hi (i + 128)) _).2 _ (by omega), nib]
    dsimp only
    rw [show (8 * ((t - 8 * 64) / 8) + (t - 8 * 64) % 8) / 4 + 128 = t / 4 by omega, show (8 * ((t - 8 * 64) / 8) + (t - 8 * 64) % 8) % 4 = t % 4 by omega]
abbrev Input := Std.Array Lanes 104#usize
/-- Lane l holds the nibbles f. -/
def Nibs (x : Input) (l : ℕ) (f : ℕ → ℕ) : Prop := ∀ w < 104, ∀ t < 64, ((x.val[w]!).val[l]!).val.testBit t = (f (16 * w + t / 4)).testBit (t % 4)
theorem nibs_iff (x : Input) (l : ℕ) (mu : Bytes) (hm : mu.length = 64) (hi) :
    mu ++ Common.w1Encode hi = x.val.flatMap (fun w => le 8 (w.val[l]!).val) ↔ Nibs x l (nib mu hi) := by
  have lx : x.val.length = 104 := x.property
  refine ⟨fun e w hw t ht => ?_, fun h => bit_ext (by rw [enc_length _ hm, flat_length, lx]) fun t ht => ?_⟩
  · have := bit_flat l x.val (64 * w + t) (by omega)
    rw [← e, bit_enc _ hm _ _ (by omega), show (64 * w + t) / 64 = w by omega, show (64 * w + t) % 64 = t by omega] at this
    rw [← this, show (64 * w + t) / 4 = 16 * w + t / 4 by omega, show (64 * w + t) % 4 = t % 4 by omega]
  · rw [enc_length _ hm] at ht
    rw [bit_enc _ hm _ _ (by omega), bit_flat _ _ _ (by omega), h _ (by omega) _ (by omega), show 16 * (t / 64) + t % 64 / 4 = t / 4 by omega,
      show t % 64 % 4 = t % 4 by omega]

theorem word_spec (mu : Std.Array U8 64#usize) (high : Slice Poly) (hi) (h : HighIs high.val hi) (w : Usize) (hw : w.val < 104) :
    steer.words_loop0_loop0 ⟨0#usize, 16#usize⟩ mu high w 0#u64 ⦃ r => r.val = ∑ j ∈ range 16, nib (bytes mu.val) hi (16 * w.val + j) * 2 ^ (4 * j) ⦄ := by
  unfold steer.words_loop0_loop0
  refine index_loop _ (fun n (r : U64) => r.val = ∑ j ∈ range n, nib (bytes mu.val) hi (16 * w.val + j) * 2 ^ (4 * j)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro j it it' r hj e a
    have hj : j.val < 16 := hj
    have lm : mu.val.length = 64 := mu.property
    simp only [steer.words_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
    refine spec_bind (Pₘ := fun p => p.val = nib (bytes mu.val) hi (16 * w.val + j.val)) ?_ fun p hp => ?_
    · split <;> rename_i c
      · have c : w.val < 8 := c
        step*
        rw [nib, if_pos (by omega), Scalar.and_low (k := 4) rfl]
        simp only [*, UScalar.cast_val_eq, Nat.shiftRight_eq_div_pow, UScalarTy.numBits]
        rw [Nat.mod_mod_of_dvd _ (by decide), List.getD_eq_getElem _ _ (by simp [bytes]; omega), show (16 * w.val + j.val) % 2 = j.val % 2 by omega]
        simp only [bytes, List.getElem_map, show (16 * w.val + j.val) / 2 = 8 * w.val + j.val / 2 by omega]
        rfl
      · have c : ¬ w.val < 8 := c
        have := h.1
        step*
        have g := h.2 ⟨16 * w.val + j.val - 128, by omega⟩
        rw [nib, if_neg (by omega), dif_pos (by omega), ← g]
        dsimp only
        rw [show (16 * w.val + j.val - 128) / 256 = (w.val - 8) / 16 by omega, show (16 * w.val + j.val - 128) % 256 = 16 * ((w.val - 8) % 16) + j.val by omega,
          getElem!_pos high.val _ (by omega), getElem!_pos _ _ (by simp; omega)]
        simp only [*]
    · have lt := nib_lt (bytes mu.val) hi (16 * w.val + j.val)
      have c : (UScalar.cast .U64 p).val = p.val := by scalar_tac
      generalize UScalar.cast .U64 p = y at c
      step as ⟨s, es⟩
      step as ⟨z, ez⟩
      have big : p.val * 2 ^ (4 * j.val) < 2 ^ 64 := by
        have : 2 ^ (4 * j.val) ≤ 2 ^ 60 := Nat.pow_le_pow_right (by omega) (by omega)
        nlinarith
      have ez : z.val = p.val * 2 ^ (4 * j.val) := by rw [ez, c, es, Nat.shiftLeft_eq]; simp only [U64.size, U64.numBits, UScalarTy.numBits]; exact Nat.mod_eq_of_lt big
      refine ⟨_, rfl, ?_⟩
      rw [Scalar.or_high (a ▸ (digits _ (fun i => nib_lt _ hi (16 * w.val + i)) _).1) ez, sum_range_succ, a, hp]
  · intro it it' r e a
    simp only [steer.words_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a⟩

theorem words_spec (mu : Std.Array U8 64#usize) (high : Slice Poly) {hi} (h : HighIs high.val hi) :
    steer.words mu high ⦃ r => WordsAre r.val fun _ => bytes mu.val ++ Common.w1Encode hi ⦄ := by
  unfold steer.words steer.words_loop0
  simp only [K_eq, bind_tc_ok]
  step as ⟨a, ea⟩
  step as ⟨n, en⟩
  have en : n.val = 104 := by rw [en, ea]
  refine index_loop _ (fun m (x : Input) => ∀ l < 4, ∀ w < m, ∀ t < 64, ((x.val[w]!).val[l]!).val.testBit t = (nib (bytes mu.val) hi (16 * w + t / 4)).testBit (t % 4))
    _ _ _ _ (by simp) (fun _ _ => nofun) ?_ ?_
  · intro w it it' x hw e g
    rw [en] at hw
    simp only [steer.words_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (word_spec mu high hi h w hw) fun r hr => ?_
    rw [upd (N := 104#usize) x w _ hw, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun l hl v hv t ht => ?_⟩
    rw [set_get (N := 104#usize) _ _ _ _ hw]
    split_ifs with c
    · rw [Mldsa.repeat_get _ _ _ hl, hr, c, (digits _ (fun i => nib_lt _ hi (16 * w.val + i)) _).2 t ht]
    · exact g l hl v (by omega) t ht
  · intro it it' x e g
    simp only [steer.words_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun l hl => (nibs_iff x l _ (by simp [bytes]) hi).2 fun w hw => g l hl w (by omega)⟩

/-- The moves of the first m places. -/
def upToMove (N : Fin 6 ↪ Place6) (lo : Common.Vec 6 ℤ) (hi : Common.Vec 6 (ZMod 16)) (j m : ℕ) : Common.Vec 6 (ZMod 16) := fun i =>
  hi i + ((if ∃ n, n.val < m ∧ N n = i ∧ j.testBit n then (if 0 ≤ lo i then 1 else -1) else 0 : ℤ) : ZMod 16)
theorem moved_words_spec (plain : Input) (high : Slice Poly) (near : Near) (other : Std.Array U32 6#usize) (a : Usize) (ha : a.val + 4 ≤ 64) {hi lo N} {mu : Std.Array U8 64#usize}
    (h1 : HighIs high.val hi) (h2 : NearIs near N) (h3 : OtherIs other hi lo N) (h4 : WordsAre plain.val fun _ => bytes mu.val ++ Common.w1Encode hi) :
    steer.moved_words plain high near other a ⦃ r => WordsAre r.val fun l => bytes mu.val ++ Common.w1Encode fun i => hi i + (moveOf N lo (a.val + l) i : ZMod 16) ⦄ := by
  have lm : (bytes mu.val).length = 64 := by simp [bytes]
  generalize bytes mu.val = m at *
  unfold steer.moved_words steer.moved_words_loop0
  refine index_loop _ (fun n (x : Input) => ∀ l < 4, Nibs x l (nib m (upToMove N lo hi (a.val + l) n))) _ _ _ _ (by simp) (fun l hl => ?_) ?_ ?_
  · rw [show upToMove N lo hi (a.val + l) (0#usize).val = hi from funext fun i => by simp [upToMove]]
    exact (nibs_iff _ l m lm hi).1 (h4 l hl)
  · intro n it it' x hn e g
    have hn : n.val < 6 := hn
    obtain ⟨g1, g2⟩ := h2 ⟨n.val, hn⟩
    have v1 := h1.2 (N ⟨n.val, hn⟩)
    have v2 := h3 ⟨n.val, hn⟩
    have pl := (N ⟨n.val, hn⟩).2
    simp only [steer.moved_words_loop0.body, e, bind_tc_ok, uncurry_apply_pair, rd near n hn]
    dsimp only at g1 g2 v2
    generalize near.val[n.val]! = y at g1 g2
    obtain ⟨_, k, i⟩ := y
    dsimp only at g1 g2
    rw [← g1, ← g2] at v1
    simp only [uncurry_apply_pair]
    have same (l : ℕ) (p : Place6) (c : ¬ (N ⟨n.val, hn⟩ = p ∧ (a.val + l).testBit n.val)) :
        upToMove N lo hi (a.val + l) (n.val + 1) p = upToMove N lo hi (a.val + l) n.val p := by
      unfold upToMove
      congr 2
      refine ite_congr (propext ⟨fun ⟨u, u1, u2⟩ => ⟨u, ?_, u2⟩, fun ⟨u, u1, u2⟩ => ⟨u, by omega, u2⟩⟩) (fun _ => rfl) fun _ => rfl
      by_contra z
      obtain rfl : u = ⟨n.val, hn⟩ := Fin.ext (by dsimp only; omega)
      exact c u2
    have : steer.moved_words_loop0_loop0 ⟨0#usize, stream.LANES⟩ high other a x n k i ⦃ r => ∀ l < 4, Nibs r l (nib m (upToMove N lo hi (a.val + l) (n.val + 1))) ⦄ := by
      have four : stream.LANES.val = 4 := by simp [stream.LANES]
      unfold steer.moved_words_loop0_loop0
      refine index_loop _ (fun u (x : Input) => ∀ l < 4, Nibs x l (nib m (upToMove N lo hi (a.val + l) (if l < u then n.val + 1 else n.val)))) _ _ _ _ (by simp)
        (fun l hl => g l hl) ?_ ?_
      · intro l it it' x hl e g
        rw [four] at hl
        simp only [steer.moved_words_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair, lift]
        step as ⟨j, ej⟩
        step with Usize.ShiftRight_spec j n (by cases System.Platform.numBits_eq <;> omega) as ⟨s, es⟩
        have tb : (s &&& 1#usize) = 1#usize ↔ (a.val + l.val).testBit n.val := by
          rw [UScalar.eq_equiv, Scalar.and_low (k := 1) rfl, es, ej, Nat.testBit, Nat.one_and_eq_mod_two]; simp
        split <;> rename_i c
        · have c := tb.1 c
          obtain ⟨b1, x1, y1⟩ := times 16#usize k (by simp; omega)
          obtain ⟨b2, x2, y2⟩ := plus 8#usize b1 (by simp at y1 ⊢; omega)
          simp only [rds high k (by rw [h1.1]; omega), rd other n hn, bind_tc_ok, x1, x2]
          rw [rd (N := 256#usize) _ i (by simp; omega), bind_tc_ok]
          generalize (high.val[k.val]!).val[i.val]! = h0 at v1
          generalize other.val[n.val]! = o at v2
          have lt1 : h0.val < 2 ^ 4 := v1 ▸ ZMod.val_lt _
          have lt2 : o.val < 2 ^ 4 := v2 ▸ ZMod.val_lt _
          have cx : (UScalar.cast .U64 (h0 ^^^ o)).val = h0.val ^^^ o.val := by
            rw [UScalar.cast_val_eq, UScalar.val_xor]; exact Nat.mod_eq_of_lt ((Nat.xor_lt_two_pow lt1 lt2).trans (by decide))
          generalize UScalar.cast .U64 (h0 ^^^ o) = d at cx
          step as ⟨i8, e8⟩
          step as ⟨i9, e9⟩
          step as ⟨sh, esh⟩
          step as ⟨i13, e13⟩
          obtain ⟨w, xw, yw⟩ := plus b2 i13 (by simp at y1 y2; omega)
          have yw : w.val = 8 + 16 * k.val + i.val / 16 := by simp at y1 y2; omega
          obtain ⟨back, z1, z2⟩ := poke_arr x w (by simp; omega)
          simp only [xw, bind_tc_ok, rd (N := 104#usize) x w (by simp; omega), z1, uncurry_apply_pair]
          rw [rd (N := 4#usize) _ l hl, bind_tc_ok, upd (N := 4#usize) _ l _ hl, bind_tc_ok]
          refine (spec_ok _).2 ⟨_, rfl, fun l' hl' v hv t ht => ?_⟩
          rw [z2, poked_get (N := 4#usize) _ _ (by rw [x.property]; simp; omega) hl]
          by_cases c1 : l' = l.val
          · subst c1
            have old := g _ hl v hv t ht
            rw [if_neg (lt_irrefl _)] at old
            rw [if_pos (Nat.lt_succ_self _)]
            have keep (c2 : 16 * v + t / 4 ≠ 128 + (N ⟨n.val, hn⟩).val) : nib m (upToMove N lo hi (a.val + l.val) (n.val + 1)) (16 * v + t / 4) =
                nib m (upToMove N lo hi (a.val + l.val) n.val) (16 * v + t / 4) := by
              unfold nib; split_ifs <;> first | rfl | rw [same _ _ fun z => c2 (by rw [z.1]; dsimp only; omega)]
            by_cases c3 : v = w.val
            · rw [if_pos ⟨c3, rfl⟩, UScalar.val_xor, Nat.testBit_xor, ← c3, old, esh, cx, Nat.shiftLeft_eq, e9, e8]
              simp only [U64.size, U64.numBits, UScalarTy.numBits, Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, ht, decide_true, Bool.true_and]
              by_cases c2 : 16 * v + t / 4 = 128 + (N ⟨n.val, hn⟩).val
              · have n1 : ¬ ∃ u : Fin 6, u.val < n.val ∧ N u = N ⟨n.val, hn⟩ ∧ (a.val + l.val).testBit u := fun ⟨u, u1, u2, _⟩ => by
                  rw [N.injective u2] at u1; exact lt_irrefl _ u1
                have n2 : ∃ u : Fin 6, u.val < n.val + 1 ∧ N u = N ⟨n.val, hn⟩ ∧ (a.val + l.val).testBit u := ⟨⟨n.val, hn⟩, Nat.lt_succ_self _, rfl, c⟩
                have at1 (z) : nib m z (16 * v + t / 4) = (z (N ⟨n.val, hn⟩)).val := by
                  rw [c2, nib, if_neg (by omega), dif_pos (by omega)]; simp only [Nat.add_sub_cancel_left]
                rw [at1, at1, upToMove, upToMove, if_neg n1, if_pos n2, Int.cast_zero, add_zero, ← v1, Int.cast_ite, Int.cast_one, Int.cast_neg, Int.cast_one, ← v2,
                  show t - 4 * (i.val % 16) = t % 4 by omega, Nat.testBit_xor, decide_eq_true (by omega : 4 * (i.val % 16) ≤ t)]
                simp
              · rw [keep c2]
                by_cases c5 : 4 * (i.val % 16) ≤ t
                · have p : 2 ^ 4 ≤ 2 ^ (t - 4 * (i.val % 16)) := Nat.pow_le_pow_right (by omega) (by omega)
                  rw [Nat.testBit_lt_two_pow ((Nat.xor_lt_two_pow lt1 lt2).trans_le p)]; simp
                · simp [c5]
            · rw [if_neg (fun z => c3 z.1), old, keep (by omega)]
          · rw [if_neg (fun z => c1 z.2), g l' hl' v hv t ht]
            rw [show (if l' < l.val + 1 then n.val + 1 else n.val) = if l' < l.val then n.val + 1 else n.val by split_ifs <;> omega]
        · refine (spec_ok _).2 ⟨_, rfl, fun l' hl' => ?_⟩
          have := g l' hl'
          by_cases c1 : l' = l.val
          · subst c1
            rw [if_neg (lt_irrefl _)] at this
            rwa [if_pos (Nat.lt_succ_self _), show upToMove N lo hi _ (n.val + 1) = _ from funext fun p => same _ p fun z => c (tb.2 z.2)]
          · rwa [show (if l' < l.val + 1 then n.val + 1 else n.val) = if l' < l.val then n.val + 1 else n.val by split_ifs <;> omega]
      · intro it it' x e g
        simp only [steer.moved_words_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, fun l hl => by have := g l hl; rwa [if_pos (by omega)] at this⟩
    exact spec_bind this fun r hr => (spec_ok _).2 ⟨_, rfl, hr⟩
  · intro it it' x e g
    simp only [steer.moved_words_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun l hl => (nibs_iff x l m lm _).2 ?_⟩
    have := g l hl
    have e : upToMove N lo hi (a.val + l) (6#usize).val = fun i => hi i + (moveOf N lo (a.val + l) i : ZMod 16) := funext fun p => by
      simp only [upToMove, moveOf, show ∀ u : Fin 6, u.val < (6#usize).val from fun u => u.2, true_and]
    exact e ▸ this

end Refine.Pingo.St
