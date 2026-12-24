import Refine.RimeWider.Proof.Base
import Refine.AllLive.Proof.Accept
/-! # Numbers of six words -/
noncomputable section
namespace Refine.RimeWider.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (get_set up128)
open Refine.Mldsa (read_spec)

set_option exponentiation.threshold 400
/-- The number that the first n words of a list hold. -/
def low (l : List U64) : ℕ → ℕ
  | 0 => 0
  | n + 1 => low l n + (l[n]!).val * 2 ^ (64 * n)
/-- The number that six words hold. -/
def wideVal (x : wide.Wide) : ℕ := low x.val 6

theorem word_lt (x : U64) : x.val < 2 ^ 64 := by scalar_tac
theorem low_lt (l : List U64) : ∀ n, low l n < 2 ^ (64 * n)
  | 0 => by simp [low]
  | n + 1 => by
    have := low_lt l n; have := word_lt l[n]!
    rw [low, show 64 * (n + 1) = 64 + 64 * n by ring, pow_add]; nlinarith
theorem low_congr {l l' : List U64} : ∀ {n}, (∀ i < n, l[i]! = l'[i]!) → low l n = low l' n
  | 0, _ => rfl
  | n + 1, h => by rw [low, low, low_congr fun i hi => h i (by omega), h n (by omega)]
theorem low_set (a : Array U64 6#usize) (i : Usize) (x : U64) (hi : i.val < 6) :
    low (a.set i x).val (i.val + 1) = low a.val i.val + x.val * 2 ^ (64 * i.val) ∧
      ∀ j, j ≠ i.val → (a.set i x).val[j]! = a.val[j]! := by
  have hl : i.val < a.val.length := by simpa using hi
  have e (j) : (a.set i x).val[j]! = if j = i.val then x else a.val[j]! := by rw [Array.set_val_eq, get_set _ _ _ _ hl]
  exact ⟨by rw [low, e, if_pos rfl, low_congr fun j hj => (e j).trans (if_neg (by omega))], fun j hj => (e j).trans (if_neg hj)⟩
theorem WORDS_val : wide.WORDS = 6#usize := by unfold wide.WORDS; rfl
theorem down64 (x : U128) : (UScalar.cast .U64 x).val = x.val % 2 ^ 64 := by rw [UScalar.cast_val_eq]; rfl
theorem shr64 (x : U128) : (x >>> 64#i32 : Result U128) ⦃ y => y.val = x.val / 2 ^ 64 ⦄ :=
  spec_mono (UScalar.ShiftRight_IScalar_spec x _ (by simp) (by simp)) fun y h => by rw [h.1, Nat.shiftRight_eq_div_pow]; rfl
theorem top64 : (1#u128 <<< 64#i32 : Result U128) ⦃ y => y.val = 2 ^ 64 ⦄ := by step*
theorem wideVal_zero : wideVal (Array.repeat 6#usize 0#u64) = 0 := by decide
theorem wideVal_lt (x : wide.Wide) : wideVal x < 2 ^ 384 := low_lt _ 6
theorem no_carry {a t s P : ℕ} (h : a + t * P = s) (hs : s < P) : a = s := by
  rcases t with _ | t
  · simpa using h
  · nlinarith

theorem magnitude_spec (x : I128) : wide.magnitude x ⦃ m s => m.val = x.val.natAbs ∧ Mask s (x.val < 0) ⦄ := by
  unfold wide.magnitude
  refine spec_bind (IScalar.ShiftRight_IScalar_spec _ _ (by simp) (by simp)) fun s ⟨hs, _⟩ => ?_
  have hs : s.val = if x.val < 0 then -1 else 0 := hs.trans (shr_sign x (k := 127) rfl)
  have m := mask_of_sign hs .U128
  have hx : (IScalar.hcast .U128 x).val = (x.val % 2 ^ 128).toNat := IScalar.hcast_val_eq _ x
  have b := x.hBounds
  simp only [lift, bind_tc_ok, core.hint.black_box]
  generalize IScalar.hcast .U128 s = t at m ⊢
  generalize IScalar.hcast .U128 x = y at hx ⊢
  have e := m.xor_val y
  have v := m.val
  refine (spec_ok _).2 ⟨?_, Mask.of_val ?_⟩
  · rw [AllLive.Tie.sub128, e, v]
    simp only [UScalarTy.numBits, IScalarTy.numBits] at *
    split_ifs <;> omega
  · rw [down64, v]; split_ifs <;> rfl

theorem wide_add_spec (x y : wide.Wide) (h : wideVal x + wideVal y < 2 ^ 384) :
    wide.add x y ⦃ z => wideVal z = wideVal x + wideVal y ⦄ := by
  unfold wide.add wide.add_loop
  rw [WORDS_val]
  refine spec_bind (index_loop _ (fun k (s : wide.Wide × wide.Wide × Array U64 6#usize × U128) => s.1 = x ∧ s.2.1 = y ∧
    s.2.2.2.val ≤ 1 ∧ low s.2.2.1.val k + s.2.2.2.val * 2 ^ (64 * k) = low x.val k + low y.val k)
    (fun z => wideVal z = wideVal x + wideVal y) _ _ _ (by simp) (by simp [low]) ?_ ?_) fun z hz => (spec_ok _).2 hz
  · rintro i it it' ⟨_, _, out, c⟩ hi e ⟨rfl, rfl, h1, h2⟩
    have hi : i.val < 6 := hi
    dsimp only at h1 h2
    simp only [wide.add_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (read_spec _ i hi) fun a ha => spec_bind (read_spec _ i hi) fun b hb => ?_
    have := word_lt a; have := word_lt b; have ua := up128 a; have ub := up128 b
    refine spec_bind (U128.add_spec (by scalar_tac)) fun s hs => spec_bind (U128.add_spec (by scalar_tac)) fun cur hc => ?_
    refine spec_bind (Array.update_spec out i _ (by simpa using hi)) fun o ho => spec_bind (shr64 cur) fun d hd => ?_
    refine (spec_ok _).2 ⟨_, rfl, rfl, rfl, by dsimp only; omega, ?_⟩
    dsimp only
    rw [ho, (low_set out i _ hi).1, down64, hd, low, low, ← ha, ← hb, show 64 * (i.val + 1) = 64 + 64 * i.val by ring, pow_add]
    have := Nat.mod_add_div cur.val (2 ^ 64)
    rw [hs, ua, ub] at hc
    generalize 2 ^ (64 * i.val) = P at *
    nlinarith
  · rintro it it' ⟨_, _, out, c⟩ e ⟨rfl, rfl, h1, h2⟩
    simp only [wide.add_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, no_carry (P := 2 ^ 384) h2 h⟩

theorem less_one_spec (x : wide.Wide) (down : U64) (hd : down.val ≤ 1) (h : down.val ≤ wideVal x) :
    wide.less_one x down ⦃ y => wideVal y = wideVal x - down.val ⦄ := by
  unfold wide.less_one wide.less_one_loop
  rw [WORDS_val]
  simp only [lift, bind_tc_ok]
  refine spec_bind (index_loop _ (fun k (s : wide.Wide × Array U64 6#usize × U128) => s.1 = x ∧
    s.2.2.val ≤ 1 ∧ low s.2.1.val k + down.val = low x.val k + s.2.2.val * 2 ^ (64 * k))
    (fun z => wideVal z = wideVal x - down.val) _ _ _ (by simp) (by simp [low, hd]) ?_ ?_) fun z hz => (spec_ok _).2 hz
  · rintro i it it' ⟨_, out, c⟩ hi e ⟨rfl, h1, h2⟩
    have hi : i.val < 6 := hi
    dsimp only at h1 h2
    simp only [wide.less_one_loop.body, e, bind_tc_ok, lift]
    refine spec_bind top64 fun t ht => spec_bind (read_spec _ i hi) fun a ha => ?_
    have := word_lt a; have ua := up128 a
    refine spec_bind (U128.add_spec (by scalar_tac)) fun s hs => spec_bind (U128.sub_spec (by scalar_tac)) fun cur hc => ?_
    refine spec_bind (Array.update_spec out i _ (by simpa using hi)) fun o ho => spec_bind (shr64 cur) fun d hd => ?_
    have hc : cur.val + c.val = 2 ^ 64 + a.val := by omega
    refine spec_bind (U128.sub_spec (by scalar_tac)) fun b hb => ?_
    have hb : b.val + cur.val / 2 ^ 64 = 1 := by scalar_tac
    refine (spec_ok _).2 ⟨_, rfl, rfl, by dsimp only; omega, ?_⟩
    dsimp only
    rw [ho, (low_set out i _ hi).1, down64, low, ← ha, show 64 * (i.val + 1) = 64 + 64 * i.val by ring, pow_add]
    have := Nat.mod_add_div cur.val (2 ^ 64)
    generalize 2 ^ (64 * i.val) = P at *
    nlinarith
  · rintro it it' ⟨_, out, c⟩ e ⟨-, h1, h2⟩
    simp only [wide.less_one_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have h3 : wideVal out + down.val = wideVal x + c.val * 2 ^ 384 := h2
    refine (no_carry (t := c.val) (P := 2 ^ 384) ?_ (wideVal_lt out)).symm
    generalize c.val * 2 ^ 384 = u at h3 ⊢
    omega

theorem low_lt_iff (a b : List U64) (n : ℕ) : low a (n + 1) < low b (n + 1) ↔
    (a[n]!).val < (b[n]!).val + if low a n < low b n then 1 else 0 := by
  have := low_lt a n; have := low_lt b n
  rw [low, low]
  generalize 2 ^ (64 * n) = P at *
  rcases lt_trichotomy (a[n]!).val (b[n]!).val with c | c | c
  · exact iff_of_true (by nlinarith) (by omega)
  · rw [c]; split_ifs <;> omega
  · exact iff_of_false (by nlinarith) (by split_ifs <;> omega)
theorem reaches_spec (a b : wide.Wide) : wide.reaches a b ⦃ m => Mask m (wideVal b ≤ wideVal a) ⦄ := by
  unfold wide.reaches wide.reaches_loop
  rw [WORDS_val]
  refine spec_bind (index_loop _ (fun k (s : wide.Wide × wide.Wide × U128) => s.1 = a ∧ s.2.1 = b ∧
    s.2.2.val = if low a.val k < low b.val k then 1 else 0)
    (fun z => z.val = if wideVal a < wideVal b then 1 else 0) _ _ _ (by simp) (by simp [low]) ?_ ?_) fun z hz => ?_
  · rintro i it it' ⟨_, _, c⟩ hi e ⟨rfl, rfl, h1⟩
    have hi : i.val < 6 := hi
    dsimp only at h1
    have hc1 : c.val ≤ 1 := by rw [h1]; split_ifs <;> omega
    simp only [wide.reaches_loop.body, e, bind_tc_ok, lift]
    refine spec_bind top64 fun t ht => spec_bind (read_spec _ i hi) fun x hx => ?_
    have := word_lt x; have ux := up128 x
    refine spec_bind (U128.add_spec (by scalar_tac)) fun s hs => spec_bind (read_spec _ i hi) fun y hy => ?_
    have := word_lt y; have uy := up128 y
    refine spec_bind (U128.sub_spec (by scalar_tac)) fun u hu => spec_bind (U128.sub_spec (by scalar_tac)) fun cur hc => ?_
    refine spec_bind (shr64 cur) fun d hd => ?_
    have hc : cur.val + c.val + y.val = 2 ^ 64 + x.val := by omega
    refine spec_bind (U128.sub_spec (by scalar_tac)) fun w hw => ?_
    have hw : w.val + cur.val / 2 ^ 64 = 1 := by scalar_tac
    refine (spec_ok _).2 ⟨_, rfl, rfl, rfl, ?_⟩
    dsimp only
    simp only [low_lt_iff, ← hx, ← hy, ← h1]
    split_ifs <;> omega
  · rintro it it' ⟨_, _, c⟩ e ⟨rfl, rfl, h1⟩
    simp only [wide.reaches_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h1⟩
  · simp only [lift, bind_tc_ok, core.hint.black_box]
    refine (spec_ok _).2 ((mask_of_pred (c := wideVal a < wideVal b) ?_ rfl).congr not_lt)
    rw [down64, hz]; split_ifs <;> rfl

theorem low_rest (l : List U64) (k : ℕ) (hk : k ≤ 1) : ∃ t, low l 6 * 2 ^ (64 * k) = low l (6 - k) * 2 ^ (64 * k) + t * 2 ^ 384 := by
  obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
  · exact ⟨0, by simp⟩
  · exact ⟨(l[5]!).val, by rw [low]; ring⟩
theorem times_row (x : wide.Wide) (words : Array U64 2#usize) (out : Array U64 6#usize) (k n : Usize) (hk : k.val < 2)
    (hn : n.val = 6 - k.val) : wide.times_loop0_loop0 ⟨0#usize, n⟩ x words out k 0#u128 ⦃ x' o => x' = x ∧
      ∃ t, low o.val 6 + t * 2 ^ 384 = low out.val 6 + low x.val 6 * ((words.val[k.val]!).val * 2 ^ (64 * k.val)) ⦄ := by
  unfold wide.times_loop0_loop0
  refine index_loop _ (fun j (s : wide.Wide × Array U64 6#usize × U128) => s.1 = x ∧ s.2.2.val < 2 ^ 64 ∧
    (∀ i, j + k.val ≤ i → s.2.1.val[i]! = out.val[i]!) ∧ low s.2.1.val (j + k.val) + s.2.2.val * 2 ^ (64 * (j + k.val)) =
      low out.val (j + k.val) + low x.val j * ((words.val[k.val]!).val * 2 ^ (64 * k.val))) _ _ _ _ (by simp) (by simp [low]) ?_ ?_
  · rintro i it it' ⟨_, o, c⟩ hi e ⟨rfl, h1, h2, h3⟩
    dsimp only at h1 h2 h3
    simp only [wide.times_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    have hj6 : j.val < 6 := by omega
    refine spec_bind (read_spec _ j hj6) fun a ha => spec_bind (read_spec _ i (show i.val < 6 by omega)) fun b hb => ?_
    refine spec_bind (read_spec _ k hk) fun w hw => ?_
    have := word_lt a; have ua := up128 a; have ub := up128 b; have uw := up128 w
    have hm := AllLive.Tie.half_mul (word_lt b) (word_lt w)
    refine spec_bind (U128.mul_spec (by rw [ub, uw]; scalar_tac)) fun p hp => ?_
    rw [ub, uw] at hp
    refine spec_bind (U128.add_spec (by scalar_tac)) fun s hs => spec_bind (U128.add_spec (by scalar_tac)) fun cur hc => ?_
    step as ⟨j', hj'⟩
    obtain rfl : j' = j := by scalar_tac
    refine spec_bind (Array.update_spec o j' _ (by simpa using hj6)) fun o' ho => spec_bind (shr64 cur) fun d hd => ?_
    have hcur : cur.val < 2 ^ 128 := by scalar_tac
    refine (spec_ok _).2 ⟨_, rfl, rfl, by dsimp only; omega, fun m hm => ?_, ?_⟩
    · dsimp only; rw [ho, (low_set o j' _ hj6).2 m (by omega), h2 m (by omega)]
    · dsimp only
      rw [show i.val + 1 + k.val = j'.val + 1 by omega, ho, (low_set o j' _ hj6).1, down64, hd, low, low, ← h2 _ hj.ge, ← ha, ← hb, ← hw,
        show 64 * (j'.val + 1) = 64 + 64 * j'.val by ring, pow_add]
      rw [← hj, ← hw] at h3
      have e2 : 2 ^ (64 * j'.val) = 2 ^ (64 * i.val) * 2 ^ (64 * k.val) := by rw [← pow_add, hj]; congr 1; ring
      have := Nat.mod_add_div cur.val (2 ^ 64)
      rw [hs, ua, hp] at hc
      rw [e2] at h3 ⊢
      generalize 2 ^ (64 * i.val) = P at *
      generalize 2 ^ (64 * k.val) = Q at *
      generalize cur.val % 2 ^ 64 = r at *
      generalize cur.val / 2 ^ 64 = s' at *
      have : (r + 2 ^ 64 * s') * (P * Q) = (a.val + b.val * w.val + c.val) * (P * Q) := by rw [this, hc]
      nlinarith
  · rintro it it' ⟨x', o, c⟩ e ⟨hx, h1, h2, h3⟩
    simp only [wide.times_loop0_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hx, ?_⟩
    dsimp only at h3 ⊢
    rw [show n.val + k.val = 6 by omega, hn] at h3
    obtain ⟨t, ht⟩ := low_rest x.val k.val (by omega)
    refine ⟨c.val + t * (words.val[k.val]!).val, ?_⟩
    have : low x.val 6 * ((words.val[k.val]!).val * 2 ^ (64 * k.val)) = low x.val 6 * 2 ^ (64 * k.val) * (words.val[k.val]!).val := by ring
    rw [this, ht, add_mul (low x.val (6 - k.val) * _), add_mul c.val, ← add_assoc, h3]
    generalize 2 ^ 384 = P
    ring
theorem times_spec (x : wide.Wide) (a : U128) (h : wideVal x * a.val < 2 ^ 384) :
    wide.times x a ⦃ y => wideVal y = wideVal x * a.val ⦄ := by
  unfold wide.times wide.times_loop0
  simp only [lift, bind_tc_ok]
  refine spec_bind (shr64 a) fun b hb => ?_
  have ha : low (Array.make 2#usize [UScalar.cast .U64 a, UScalar.cast .U64 b]).val 2 = a.val := by
    have : a.val < 2 ^ 128 := by scalar_tac
    simp only [low, Array.make, Array.from_val, List.getElem!_cons_zero, List.getElem!_cons_succ, down64, hb]; omega
  generalize Array.make 2#usize [UScalar.cast .U64 a, UScalar.cast .U64 b] = words at ha ⊢
  refine spec_bind (index_loop _ (fun k (s : wide.Wide × Array U64 6#usize) => s.1 = x ∧
    ∃ t, low s.2.val 6 + t * 2 ^ 384 = low x.val 6 * low words.val k)
    (fun z => wideVal z = wideVal x * a.val) _ _ _ (by simp) ⟨rfl, 0, by simp [low]⟩ ?_ ?_) fun z hz => (spec_ok _).2 hz
  · rintro k it it' ⟨_, o⟩ hk e ⟨rfl, t, h1⟩
    have hk : k.val < 2 := hk
    simp only [wide.times_loop0.body, e, bind_tc_ok, WORDS_val]
    step as ⟨n, hn⟩
    refine spec_bind (times_row _ words o k n hk (by omega)) ?_
    rintro ⟨_, o'⟩ ⟨rfl, u, hu⟩
    refine (spec_ok _).2 ⟨_, rfl, rfl, t + u, ?_⟩
    dsimp only at h1 hu ⊢
    rw [low.eq_2 words.val]; nlinarith
  · rintro it it' ⟨_, o⟩ e ⟨rfl, t, h1⟩
    simp only [wide.times_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have h1 : wideVal o + t * 2 ^ 384 = wideVal _ * low words.val 2 := h1
    exact no_carry (ha ▸ h1) h
theorem product_spec (a b : U128) : wide.product a b ⦃ y => wideVal y = a.val * b.val ⦄ := by
  unfold wide.product
  simp only [lift, bind_tc_ok]
  refine spec_bind (Array.update_spec _ _ _ (by simp)) fun x1 h1 => spec_bind (shr64 a) fun c hc => ?_
  refine spec_bind (Array.update_spec _ _ _ (by simp)) fun x2 h2 => ?_
  have ha : a.val < 2 ^ 128 := by scalar_tac
  have hb : b.val < 2 ^ 128 := by scalar_tac
  have e : wideVal x2 = a.val := by
    simp only [wideVal, low, h2, h1, Array.set_val_eq, Array.repeat_val]
    simp [down64, hc, List.replicate]; omega
  exact e ▸ times_spec x2 b (by rw [e]; exact (Nat.mul_lt_mul'' ha hb).trans (by norm_num))
end Refine.RimeWider.Check
