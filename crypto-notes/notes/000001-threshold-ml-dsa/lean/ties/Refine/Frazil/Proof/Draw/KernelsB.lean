import Refine.Frazil.Proof.Draw.Modulus
import Refine.Frazil.Proof.Draw.Uses
import Refine.SeedEngine.Proof.Gr.Scaled
import Refine.SeedEngine.Proof.Fq.Residues
/-! # The loops on halves, folds and readings -/
noncomputable section
namespace Refine.Frazil.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open _root_.MoulinTables.Two (scaled near)
open Refine.SeedEngine.Large (P room IsP pointP)
open Refine.Mldsa (read)
open Rust.Scalar
open Refine.SeedEngine.Proof.Roots (sget vget vmut vmut' set_same set_other rewrite_loop)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)

/-- The first string of lane s among L. -/
def laneStart (L s : ℕ) : ℕ := ∑ i ∈ Finset.range s, ceilDiv (1280 - i) L

theorem nats_ext {ty : UScalarTy} {l : List (UScalar ty)} {m : List ℕ} (hl : l.length = m.length) (h : ∀ i < l.length, nth l i = m[i]!) :
    nats l = m := by
  refine List.ext_getElem (by simpa using hl) fun i h1 h2 => ?_
  have := h i (by simpa using h1)
  rwa [nth, getElem!_pos (nats l) i h1, getElem!_pos m i h2] at this
theorem map_at {l : List ℕ} (f : ℕ → ℕ) {i : ℕ} (h : i < l.length) : (l.map f)[i]! = f l[i]! := by
  rw [getElem!_pos _ _ (by simpa using h), getElem!_pos l i h, List.getElem_map]
theorem sset {T : Type} (s : Slice T) (i : Usize) (v : T) (h : i.val < s.val.length) : Slice.update s i v = ok (s.set i v) := by
  obtain ⟨x, e, rfl⟩ := spec_imp_exists (Slice.update_spec s i v h)
  exact e
theorem N_val : draw.N.val = 256 := by simp [draw.N]

/-- A loop that writes place i of two slices at turn i. -/
theorem pair_loop {T : Type} [Inhabited T] (body : Span × Slice T × Slice T → Result (ControlFlow (Span × Slice T × Slice T) (Slice T × Slice T)))
    (Q : ℕ → T → T → Prop) (b : Usize) (s t : Slice T) (hb : s.val.length = b.val ∧ t.val.length = b.val)
    (hs : ∀ (i : Usize) it it' (x y : Slice T), i.val < b.val → nextOf it = ok (some i, it') → x.val.length = b.val → y.val.length = b.val →
      x.val[i.val]! = s.val[i.val]! → y.val[i.val]! = t.val[i.val]! →
      body (it, x, y) ⦃ r => ∃ u v, Q i.val u v ∧ r = .cont (it', x.set i u, y.set i v) ⦄)
    (hd : ∀ it it' x y, nextOf it = ok (none, it') → body (it, x, y) ⦃ r => r = .done (x, y) ⦄) :
    loop body (⟨0#usize, b⟩, s, t) ⦃ x y => x.val.length = b.val ∧ y.val.length = b.val ∧ ∀ j < b.val, Q j x.val[j]! y.val[j]! ⦄ := by
  refine index_loop body (fun k z => z.1.val.length = b.val ∧ z.2.val.length = b.val ∧ (∀ j < k, Q j z.1.val[j]! z.2.val[j]!) ∧
    ∀ j, k ≤ j → z.1.val[j]! = s.val[j]! ∧ z.2.val[j]! = t.val[j]!) _ _ b (s, t) (by simp)
    ⟨hb.1, hb.2, fun j h => by simp at h, fun _ _ => ⟨rfl, rfl⟩⟩ ?_ ?_
  · rintro i it it' ⟨x, y⟩ hi e ⟨h0, h0', h1, h2⟩
    dsimp only at h0 h0' h1 h2
    refine spec_mono (hs i it it' x y hi e h0 h0' (h2 _ le_rfl).1 (h2 _ le_rfl).2) ?_
    rintro _ ⟨u, v, hv, rfl⟩
    refine ⟨_, rfl, by simpa using h0, by simpa using h0', fun j hj => ?_, fun j hj => ?_⟩
    · simp only [Slice.set_val_eq]
      by_cases c : i.val = j
      · subst c; rwa [set_same (by omega), set_same (by omega)]
      · rw [set_other _ c, set_other _ c]; exact h1 j (by omega)
    · simp only [Slice.set_val_eq]
      rw [set_other _ (by omega), set_other _ (by omega)]; exact h2 j (by omega)
  · rintro it it' ⟨x, y⟩ e ⟨h0, h0', h1, -⟩
    exact spec_mono (hd it it' x y e) fun _ h' => ⟨(x, y), h', h0, h0', h1⟩

theorem low_bits (x : U32) (mask : U64) {k : ℕ} (h : mask.val = 2 ^ k - 1) : (UScalar.cast .U64 x &&& mask).val = x.val % 2 ^ k := by
  rw [and_low h, U32.cast_U64_val_eq]
theorem narrowed (x : U64) (h : x.val < 2 ^ 32) : (UScalar.cast .U64 (UScalar.cast .U32 x)).val = x.val := by
  rw [U32.cast_U64_val_eq, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt h
theorem add_mul64 (a b c : U64) (h : a.val + b.val * c.val < 2 ^ 64) :
    (core.num.U64.wrapping_add a (core.num.U64.wrapping_mul b c)).val = a.val + b.val * c.val := by
  have := wmul64 b c (by omega)
  rw [wadd64 _ _ (by omega), this]

theorem rounded_under {n v : ℕ} (hn : 1 ≤ n) (h : v < 2 ^ n) : (v * (P % 2 ^ n) + 2 ^ (n - 1)) / 2 ^ n ≤ 2 ^ n := by
  have a := Nat.mul_le_mul h.le (Nat.mod_lt P (Nat.two_pow_pos n)).le
  have b : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right one_lt_two (by omega)
  refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos n)).2 ?_)
  rw [Nat.succ_mul]; omega
theorem add_rounded_spec (low high : Slice U64) (x : Slice U32) (n : Usize) (h : Array U64 4#usize) (hn : n.val = 17 ∨ n.val = 18)
    (hl : low.val.length = 256 ∧ high.val.length = 256 ∧ 256 ≤ x.val.length) (hh : ∀ j < 4, nth h.val j < 2 ^ 25)
    (hb : ∀ i < 256, nth low.val i < 2 ^ 63 ∧ nth high.val i < 2 ^ 63) : draw.add_rounded low high x n h ⦃ l' h' =>
      l'.val.length = 256 ∧ h'.val.length = 256 ∧ ∀ i < 256, let r := nth x.val i % 2 ^ n.val; let t := (r * (P % 2 ^ n.val) + 2 ^ (n.val - 1)) / 2 ^ n.val
        nth l'.val i = nth low.val i + r * nth h.val 0 + t * nth h.val 2 ∧ nth h'.val i = nth high.val i + r * nth h.val 1 + t * nth h.val 3 ⦄ := by
  unfold draw.add_rounded draw.add_rounded_loop
  refine spec_bind (mask_spec n (by omega)) fun mask hm => spec_bind inP.1 fun p hp => ?_
  have pw : 2 ^ n.val ≤ 2 ^ 18 ∧ 2 ^ (n.val - 1) ≤ 2 ^ 17 := by rcases hn with e | e <;> rw [e] <;> norm_num
  simp only [lift, bind_tc_ok]
  have er : (p &&& mask).val = P % 2 ^ n.val := by rw [and_low hm, hp]
  generalize p &&& mask = rest at er
  have lr : rest.val < 2 ^ 18 := er ▸ (Nat.mod_lt _ (Nat.two_pow_pos _)).trans_le pw.1
  have hN := N_val
  refine spec_mono (pair_loop _ (fun i u v => let r := nth x.val i % 2 ^ n.val; let t := (r * (P % 2 ^ n.val) + 2 ^ (n.val - 1)) / 2 ^ n.val
    u.val = nth low.val i + r * nth h.val 0 + t * nth h.val 2 ∧ v.val = nth high.val i + r * nth h.val 1 + t * nth h.val 3) _ low high
    (by omega) ?_ ?_) ?_
  · rintro i it it' a b hi nx la lb ea eb
    have b1 := hb i.val (by omega)
    have h0 := hh 0 (by norm_num)
    have h1 := hh 1 (by norm_num)
    have h2 := hh 2 (by norm_num)
    have h3 := hh 3 (by norm_num)
    simp only [nth, nats_at] at b1 h0 h1 h2 h3 ⊢
    simp only [draw.add_rounded_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget x i (by omega), sget a i (by omega),
      sget b i (by omega), lift, aget h 0#usize (by simp), aget h 1#usize (by simp), aget h 2#usize (by simp), aget h 3#usize (by simp), ea, eb]
    have e1 := low_bits x.val[i.val]! mask hm
    generalize UScalar.cast .U64 x.val[i.val]! &&& mask = r at e1 ⊢
    have l0 : r.val < 2 ^ n.val := e1 ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
    have l1 : r.val < 2 ^ 18 := by omega
    have p1 : r.val * rest.val < 2 ^ 18 * 2 ^ 18 := Nat.mul_lt_mul'' l1 lr
    have : n.val < 64 := by omega
    have : 1 ≤ n.val := by omega
    step as ⟨i4, e4⟩
    step as ⟨i5, e5, _⟩
    have e5' : i5.val = 2 ^ (n.val - 1) := by rw [e5, e4]; rcases hn with e | e <;> rw [e] <;> simp [U64.size, U64.numBits]
    step as ⟨i7, e7, _⟩
    rw [wadd64 _ _ (by rw [wmul64 _ _ (by omega)]; omega), wmul64 _ _ (by omega), Nat.shiftRight_eq_div_pow, e5'] at e7
    have l7 : i7.val ≤ 2 ^ n.val := by rw [e7, er]; exact rounded_under (by omega) l0
    have e8 := narrowed i7 (by omega)
    generalize UScalar.cast .U64 (UScalar.cast .U32 i7) = t at e8 ⊢
    have l2 : t.val < 2 ^ 19 := by omega
    have q0 := Nat.mul_lt_mul'' l1 h0
    have q1 := Nat.mul_lt_mul'' l1 h1
    have q2 := Nat.mul_lt_mul'' l2 h2
    have q3 := Nat.mul_lt_mul'' l2 h3
    rw [sset a i _ (by omega), bind_tc_ok, sset b i _ (by omega), bind_tc_ok]
    refine (spec_ok _).2 ⟨_, _, and_assoc.1 ⟨?_, rfl⟩⟩
    have a1 := add_mul64 low.val[i.val]! r h.val[0]! (by omega)
    have a2 := add_mul64 high.val[i.val]! r h.val[1]! (by omega)
    have t1 : t.val = (x.val[i.val]!.val % 2 ^ n.val * (P % 2 ^ n.val) + 2 ^ (n.val - 1)) / 2 ^ n.val := by rw [e8, e7, e1, er]
    rw [← t1, ← e1]
    have a3 := add_mul64 (core.num.U64.wrapping_add low.val[i.val]! (core.num.U64.wrapping_mul r h.val[0]!)) t h.val[2]! (by omega)
    have a4 := add_mul64 (core.num.U64.wrapping_add high.val[i.val]! (core.num.U64.wrapping_mul r h.val[1]!)) t h.val[3]! (by omega)
    rw [a1] at a3
    rw [a2] at a4
    exact ⟨a3, a4⟩
  · rintro it it' a b nx
    simp only [draw.add_rounded_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rintro ⟨a, b⟩ ⟨la, lb, q⟩
    refine ⟨by omega, by omega, fun i hi => ?_⟩
    have := q i (by omega)
    simpa only [nth, nats_at] using this

theorem add_tossed_spec (low high : Slice U64) (x : Slice U32) (n : Usize) (m : U64) (h : Array U64 4#usize) (hn : 17 ≤ n.val ∧ n.val ≤ 19)
    (hm : m.val < 2 ^ 28) (hl : low.val.length = 256 ∧ high.val.length = 256 ∧ 512 ≤ x.val.length)
    (hh : nth h.val 2 < 2 ^ 14 ∧ nth h.val 3 < 2 ^ 14) (hb : ∀ i < 256, nth low.val i < 2 ^ 63 ∧ nth high.val i < 2 ^ 63) :
    draw.add_tossed low high x (n, m, true) h ⦃ l' h' => l'.val.length = 256 ∧ h'.val.length = 256 ∧ ∀ i < 256,
      let t := (m.val * (nth x.val i % 2 ^ n.val) + nth x.val (256 + i) % 2 ^ n.val) / 2 ^ n.val
      nth l'.val i = nth low.val i + t * nth h.val 2 ∧ nth h'.val i = nth high.val i + t * nth h.val 3 ⦄ := by
  unfold draw.add_tossed draw.add_tossed_loop
  dsimp only
  refine spec_bind (mask_spec n (by omega)) fun mask hk => ?_
  simp only [lift, bind_tc_ok]
  have em := narrowed m (by omega)
  generalize UScalar.cast .U64 (UScalar.cast .U32 m) = m1 at em ⊢
  have hN := N_val
  step as ⟨i1, e1⟩
  step as ⟨coins, hc, lc⟩
  have lc : coins.val.length = 256 := by rw [show coins.val.length = _ from lc]; omega
  have ec : ∀ i < 256, coins.val[i]! = x.val[256 + i]! := fun i hi => by
    rw [hc, List.getElem!_slice _ _ _ _ (by omega), hN]
  simp only [if_true, bind_tc_ok, Std.uncurry_apply_pair]
  have pw : 2 ^ 17 ≤ 2 ^ n.val ∧ 2 ^ n.val ≤ 2 ^ 19 := ⟨Nat.pow_le_pow_right two_pos hn.1, Nat.pow_le_pow_right two_pos hn.2⟩
  refine spec_mono (pair_loop _ (fun i u v => let t := (m.val * (nth x.val i % 2 ^ n.val) + nth x.val (256 + i) % 2 ^ n.val) / 2 ^ n.val
    u.val = nth low.val i + t * nth h.val 2 ∧ v.val = nth high.val i + t * nth h.val 3) _ low high (by omega) ?_ ?_) ?_
  · rintro i it it' a b hi nx la lb ea eb
    have b1 := hb i.val (by omega)
    obtain ⟨h2, h3⟩ := hh
    simp only [nth, nats_at] at b1 h2 h3 ⊢
    simp only [draw.add_tossed_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget x i (by omega), sget a i (by omega),
      sget b i (by omega), sget coins i (by omega), lift, aget h 2#usize (by simp), aget h 3#usize (by simp), ea, eb, ec i.val (by omega)]
    have e1 := low_bits x.val[i.val]! mask hk
    have e2 := low_bits x.val[256 + i.val]! mask hk
    generalize UScalar.cast .U64 x.val[i.val]! &&& mask = r at e1 ⊢
    generalize UScalar.cast .U64 x.val[256 + i.val]! &&& mask = c at e2 ⊢
    have e3 : (c ||| 0#u64).val = c.val := by rw [UScalar.val_or]; exact Nat.or_zero _
    have l1 : r.val < 2 ^ n.val := e1 ▸ Nat.mod_lt _ (by omega)
    have l2 : c.val < 2 ^ n.val := e2 ▸ Nat.mod_lt _ (by omega)
    have p1 : r.val * m1.val < 2 ^ 19 * 2 ^ 28 := Nat.mul_lt_mul'' (by omega) (by omega)
    have : n.val < 64 := by omega
    step as ⟨i9, e9, _⟩
    rw [wadd64 _ _ (by rw [wmul64 _ _ (by omega)]; omega), wmul64 _ _ (by omega), Nat.shiftRight_eq_div_pow, e3, em, Nat.mul_comm] at e9
    have l3 : i9.val < 2 ^ 31 := by
      rw [e9, Nat.div_lt_iff_lt_mul (by omega)]
      rw [em, Nat.mul_comm] at p1
      omega
    have e8 := narrowed i9 (by omega)
    generalize UScalar.cast .U64 (UScalar.cast .U32 i9) = t at e8 ⊢
    have l4 : t.val < 2 ^ 31 := by omega
    have q2 := Nat.mul_lt_mul'' l4 h2
    have q3 := Nat.mul_lt_mul'' l4 h3
    rw [sset a i _ (by omega), bind_tc_ok, sset b i _ (by omega), bind_tc_ok]
    refine (spec_ok _).2 ⟨_, _, and_assoc.1 ⟨?_, rfl⟩⟩
    rw [← e1, ← e2, ← e9, ← e8]
    exact ⟨add_mul64 _ t h.val[2]! (by omega), add_mul64 _ t h.val[3]! (by omega)⟩
  · rintro it it' a b nx
    simp only [draw.add_tossed_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rintro ⟨a, b⟩ ⟨la, lb, q⟩
    refine ⟨by omega, by omega, fun i hi => ?_⟩
    have := q i (by omega)
    simpa only [nth, nats_at] using this

theorem add_strings_spec (sums : Slice U128) (x : Slice U64) (w : U64) (h : x.val.length ≤ sums.val.length)
    (hb : ∀ i < x.val.length, nth sums.val i + nth x.val i * w.val < 2 ^ 128) : draw.add_strings sums x w ⦃ r =>
      r.val.length = sums.val.length ∧ ∀ i, nth r.val i = nth sums.val i + if i < x.val.length then nth x.val i * w.val else 0 ⦄ := by
  unfold draw.add_strings draw.add_strings_loop
  refine spec_mono (each_loop _ (fun j (v : U128) => v.val = nth sums.val j + nth x.val j * w.val) _ _ (by simpa using h) ?_ ?_)
    fun r ⟨l, p, q⟩ => ⟨l, fun i => ?_⟩
  · rintro i it it' y hi nx l e
    have hi : i.val < x.val.length := by simpa using hi
    have b := hb _ hi
    simp only [nth, nats_at] at b ⊢
    simp only [draw.add_strings_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget y i (by omega), sget x i hi, lift, e]
    step as ⟨t, ht⟩
    refine ⟨_, ?_, by rw [ht]⟩
    have m1 := wmul128 (UScalar.cast .U128 x.val[i.val]!) (UScalar.cast .U128 w) (by rw [U64.cast_U128_val_eq, U64.cast_U128_val_eq]; omega)
    rw [U64.cast_U128_val_eq, U64.cast_U128_val_eq] at m1
    rw [wadd128 _ _ (by omega), m1]
  · rintro it it' y nx
    simp only [draw.add_strings_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · split
    · rw [nth, nats_at]; exact p i (by simpa using ‹_›)
    · rw [nth, nth, nats_at, nats_at, q i (by simpa using Nat.le_of_not_lt ‹_›), Nat.add_zero]

theorem fold_q_spec (sums : Slice U64) : draw.fold_q sums ⦃ r => nats r.val = (nats sums.val).map (· % q) ⦄ := by
  unfold draw.fold_q draw.fold_q_loop
  refine spec_mono (each_loop _ (fun j (v : U64) => v.val = (sums.val[j]!).val % q) _ _ (by simp) ?_ ?_)
    fun r ⟨l, p, _⟩ => nats_ext (by simpa using l) fun j hj => ?_
  · rintro i it it' y hi nx l e
    have hi : i.val < sums.val.length := by simpa using hi
    simp only [draw.fold_q_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget y i (by omega), e]
    refine spec_bind (Refine.SeedEngine.Proof.reduce_word_spec _) fun v hv => ?_
    simp only [lift, bind_tc_ok]
    step as ⟨t, ht⟩
    exact ⟨_, by rw [U32.cast_U64_val_eq, hv], by rw [ht]⟩
  · rintro it it' y nx
    simp only [draw.fold_q_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rw [nth, nats_at, p j (by simpa [l] using hj), map_at _ (by simpa [l] using hj), nats_at]

theorem fold_halves_spec {x : draw.Modulus} {m : ℕ} (hx : IsModulus x m) (half : Usize) (hh : half.val ≤ 25) (low high : Slice U64)
    (hl : low.val.length = 256 ∧ high.val.length = 256) : draw.fold_halves x half low high ⦃ l' h' =>
      l'.val.length = 256 ∧ h'.val.length = 256 ∧ ∀ i < 256, nth l'.val i = (nth low.val i + 2 ^ half.val * nth high.val i) % m ∧ nth h'.val i = 0 ⦄ := by
  unfold draw.fold_halves draw.fold_halves_loop
  have hN := N_val
  refine spec_mono (pair_loop _ (fun i (u v : U64) => u.val = (nth low.val i + 2 ^ half.val * nth high.val i) % m ∧ v.val = 0) _ low high
    (by omega) ?_ ?_) ?_
  · rintro i it it' a b hi nx la lb ea eb
    simp only [nth, nats_at]
    simp only [draw.fold_halves_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget a i (by omega), sget b i (by omega), lift, ea, eb]
    have l1 : (low.val[i.val]!).val < 2 ^ 64 := (low.val[i.val]!).hBounds
    have l2 : (high.val[i.val]!).val < 2 ^ 64 := (high.val[i.val]!).hBounds
    have pw : 2 ^ half.val ≤ 2 ^ 25 := Nat.pow_le_pow_right (by norm_num) hh
    have pr : (high.val[i.val]!).val * 2 ^ half.val ≤ 2 ^ 64 * 2 ^ 25 := Nat.mul_le_mul l2.le pw
    step as ⟨i3, e3, _⟩
    rw [U64.cast_U128_val_eq, Nat.shiftLeft_eq, show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits], Nat.mod_eq_of_lt (by omega)] at e3
    have e := wadd128 i3 (UScalar.cast .U128 low.val[i.val]!) (by rw [U64.cast_U128_val_eq]; omega)
    rw [U64.cast_U128_val_eq] at e
    refine spec_bind (reduce_spec hx _ (by omega)) fun v hv => ?_
    rw [sset a i _ (by omega), bind_tc_ok, sset b i _ (by omega), bind_tc_ok]
    exact (spec_ok _).2 ⟨v, 0#u64, by rw [hv, e, e3, Nat.add_comm, Nat.mul_comm], rfl, rfl⟩
  · rintro it it' a b nx
    simp only [draw.fold_halves_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rintro ⟨a, b⟩ ⟨la, lb, q⟩
    refine ⟨by omega, by omega, fun i hi => ?_⟩
    have := q i (by omega)
    simpa only [nth, nats_at] using this

theorem laneStart_succ (L s : ℕ) : laneStart L (s + 1) = laneStart L s + ceilDiv (1280 - s) L := Finset.sum_range_succ ..
theorem laneStart_le : ∀ L < 12, ∀ s < L, 2 ≤ L → laneStart L (s + 1) ≤ 1280 := by decide +kernel
/-- Bundle t has a place in lane s. -/
theorem in_lane {L s t : ℕ} (hL : 0 < L) (hs : s < 1280) : t < ceilDiv (1280 - s) L ↔ L * t + s < 1280 := by
  rw [ceilDiv, ← Nat.succ_le_iff, Nat.le_div_iff_mul_le hL, Nat.succ_mul, Nat.mul_comm]; omega
theorem lane_place (L i : ℕ) (hL : 2 ≤ L ∧ L ≤ 11) (hi : i < 1280) : laneStart L (i % L) + i / L < 1280 := by
  have h1 := Nat.mod_lt i (show 0 < L by omega)
  have h2 := laneStart_le L (by omega) _ h1 hL.1
  have h3 := (in_lane (L := L) (s := i % L) (t := i / L) (by omega) (by omega)).2 (by rw [Nat.div_add_mod]; exact hi)
  rw [laneStart_succ] at h2; omega
theorem places_spec : Array.index_usize profile.PLACES 0#usize = ok 1280#usize := by
  rw [aget _ _ (by simp)]; simp [profile.PLACES, Array.make]
theorem lane_len (L s : Usize) (hL : 2 ≤ L.val ∧ L.val ≤ 11) (hs : s.val < L.val) :
    items.in_slot 1280#usize L s ⦃ r => r.val = ceilDiv (1280 - s.val) L.val ⦄ := by
  unfold items.in_slot
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  rw [hd, ceilDiv]; congr 1; omega

theorem one_lane (L : Usize) (sums : Slice U64) (out : alloc.vec.Vec U32) (first s len : Usize) (hL : 2 ≤ L.val ∧ L.val ≤ 11) (hs : s.val < L.val)
    (hx : sums.val.length = 1280 ∧ ∀ i < 1280, nth sums.val i < 2 ^ 32) (ho : out.val.length = 1280) (hf : first.val = laneStart L.val s.val)
    (hl : len.val = ceilDiv (1280 - s.val) L.val) : draw.by_place_loop0_loop0 ⟨0#usize, len⟩ L sums out first s ⦃ r => r.val.length = 1280 ∧
      ∀ i < 1280, nth r.val i = if i % L.val = s.val then nth sums.val (first.val + i / L.val) else nth out.val i ⦄ := by
  unfold draw.by_place_loop0_loop0
  have top := laneStart_le L.val (by omega) _ hs hL.1
  rw [laneStart_succ, ← hf, ← hl] at top
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => r.val.length = 1280 ∧ ∀ i < 1280,
    nth r.val i = if i % L.val = s.val ∧ i / L.val < k then nth sums.val (first.val + i / L.val) else nth out.val i) _ _ _ _ (by simp)
    ⟨ho, fun i _ => by simp⟩ ?_ ?_
  · rintro t it it' y ht nx ⟨l, p⟩
    have pl := (in_lane (L := L.val) (s := s.val) (t := t.val) (by omega) (by omega)).1 (by omega)
    simp only [draw.by_place_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨i, ei⟩
    rw [sget sums i (by omega)]
    simp only [bind_tc_ok]
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [vmut' y i3 (by omega)]
    simp only [bind_tc_ok, lift, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, by simpa using l, fun j hj => ?_⟩
    have m1 : i3.val % L.val = s.val := by rw [e3, e2, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
    have m2 : i3.val / L.val = t.val := by rw [e3, e2, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hs, Nat.add_zero]
    rw [nth, nats_at, alloc.vec.Vec.set_val_eq]
    by_cases c : i3.val = j
    · subst c
      have b := hx.2 i.val (by omega)
      rw [nth, nats_at] at b
      rw [set_same (by omega), if_pos ⟨m1, by omega⟩, m2, ← ei, nth, nats_at, UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt b
    · rw [set_other _ c, ← nats_at]
      refine (p j hj).trans (if_congr ⟨fun g => ⟨g.1, by omega⟩, fun g => ⟨g.1, ?_⟩⟩ rfl rfl)
      have := Nat.div_add_mod j L.val
      by_contra d
      rw [g.1, show j / L.val = t.val by omega] at this
      omega
  · rintro it it' y nx ⟨l, p⟩
    simp only [draw.by_place_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, l, fun j hj => (p j hj).trans (if_congr ⟨fun g => g.1, fun g => ⟨g, ?_⟩⟩ rfl rfl)⟩
    rw [hl, in_lane (by omega) (by omega), ← g, Nat.div_add_mod]; exact hj

theorem by_place_spec (L : Usize) (sums : Slice U64) (hL : 2 ≤ L.val ∧ L.val ≤ 11) (hs : sums.val.length = 1280 ∧ ∀ i < 1280, nth sums.val i < 2 ^ 32) :
    draw.by_place L sums ⦃ r => nats r.val = (List.range 1280).map fun i => nth sums.val (laneStart L.val (i % L.val) + i / L.val) ⦄ := by
  unfold draw.by_place draw.by_place_loop0
  rw [places_spec]
  simp only [bind_tc_ok]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun out ⟨_, ol⟩ => ?_
  refine index_loop _ (fun k (z : alloc.vec.Vec U32 × Usize) => z.1.val.length = 1280 ∧ z.2.val = laneStart L.val k ∧ ∀ i < 1280,
    i % L.val < k → nth z.1.val i = nth sums.val (laneStart L.val (i % L.val) + i / L.val)) _ _ _ _ (by simp)
    ⟨ol, by simp [laneStart], fun i _ h => by simp at h⟩ ?_ ?_
  · rintro s it it' ⟨y, f⟩ hi nx ⟨l, e, p⟩
    dsimp only at l e p
    have top := laneStart_le L.val (by omega) _ hi hL.1
    rw [laneStart_succ, ← e] at top
    simp only [draw.by_place_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, places_spec]
    refine spec_bind (lane_len L s hL hi) fun len hl => spec_bind (one_lane L sums y f s len hL hi hs l e hl) fun r ⟨rl, q⟩ => ?_
    step as ⟨g, hg⟩
    refine ⟨_, rfl, rl, by rw [laneStart_succ, ← e, ← hl]; exact hg, fun i hi' h => ?_⟩
    show nth r.val i = _
    rw [q i hi']
    split
    · rw [‹i % L.val = s.val›, e]
    · exact p i hi' (by omega)
  · rintro it it' ⟨y, f⟩ nx ⟨l, -, p⟩
    simp only [draw.by_place_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, nats_ext (by simpa using l) fun i hi => ?_⟩
    have hi : i < 1280 := l ▸ hi
    rw [p i hi (Nat.mod_lt _ (by omega)), getElem!_pos _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

theorem narrow_spec (sums : Slice U64) (h : ∀ x ∈ sums.val, x.val < 2 ^ 32) : draw.narrow sums ⦃ r => nats r.val = nats sums.val ⦄ := by
  unfold draw.narrow draw.narrow_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun out ⟨_, ol⟩ => ?_
  refine spec_mono (rewrite_loop _ (fun j v => v.val = (sums.val[j]!).val) _ out ol ?_ ?_) fun r ⟨l, p⟩ => nats_ext (by simpa using l) fun j hj => ?_
  · rintro i it it' y hi nx l -
    have hi' : i.val < sums.val.length := by simpa using hi
    have mem : sums.val[i.val]! ∈ sums.val := by rw [getElem!_pos sums.val i.val hi']; exact List.getElem_mem hi'
    simp only [draw.narrow_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget sums i hi']
    rw [vmut y i (by omega)]
    simp only [bind_tc_ok, lift, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (h _ mem), rfl⟩
  · rintro it it' y nx
    simp only [draw.narrow_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · rw [nth, nats_at, p j (by omega), nats_at]

theorem reduce_large_spec (sums : Slice U128) : draw.reduce_large sums ⦃ r => nats r.val = (nats sums.val).map (· % P) ⦄ := by
  unfold draw.reduce_large draw.reduce_large_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun out ⟨_, ol⟩ => ?_
  refine spec_mono (rewrite_loop _ (fun j v => v.val = (sums.val[j]!).val % P) _ out ol ?_ ?_) fun r ⟨l, p⟩ => nats_ext (by simpa using l) fun j hj => ?_
  · rintro i it it' y hi nx l -
    have hi' : i.val < sums.val.length := by simpa using hi
    have mem : sums.val[i.val]! ∈ sums.val := by rw [getElem!_pos sums.val i.val hi']; exact List.getElem_mem hi'
    simp only [draw.reduce_large_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget sums i hi']
    refine spec_bind (inP.2.2.1 _).1 fun v hv => ?_
    rw [vmut y i (by omega)]
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨v, hv, rfl⟩
  · rintro it it' y nx
    simp only [draw.reduce_large_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · have hj' : j < sums.val.length := by simpa [l] using hj
    rw [nth, nats_at, p j (by simpa using hj'), map_at _ (by simpa using hj'), nats_at]

theorem reduce_all_spec {x : draw.Modulus} {m : ℕ} (hx : IsModulus x m) (sums : Slice U128) (h : ∀ y ∈ sums.val, y.val < 2 ^ 120) :
    draw.reduce_all x sums ⦃ r => nats r.val = (nats sums.val).map (· % m) ⦄ := by
  unfold draw.reduce_all draw.reduce_all_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun out ⟨_, ol⟩ => ?_
  refine spec_mono (rewrite_loop _ (fun j v => v.val = (sums.val[j]!).val % m) _ out ol ?_ ?_) fun r ⟨l, p⟩ => nats_ext (by simpa using l) fun j hj => ?_
  · rintro i it it' y hi nx l -
    have hi' : i.val < sums.val.length := by simpa using hi
    have mem : sums.val[i.val]! ∈ sums.val := by rw [getElem!_pos sums.val i.val hi']; exact List.getElem_mem hi'
    simp only [draw.reduce_all_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget sums i hi']
    refine spec_bind (reduce_spec hx _ ((h _ mem).trans (by norm_num))) fun v hv => ?_
    rw [vmut y i (by omega)]
    simp only [bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨v, hv, rfl⟩
  · rintro it it' y nx
    simp only [draw.reduce_all_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · have hj' : j < sums.val.length := by simpa [l] using hj
    rw [nth, nats_at, p j (by simpa using hj'), map_at _ (by simpa using hj'), nats_at]

theorem reduce_labels_spec {x : draw.Modulus} {m : ℕ} (hx : IsModulus x m) (sums : Slice U128) (hm : sums.val = [] ∨ m < 2 ^ 32)
    (h : ∀ y ∈ sums.val, y.val < 2 ^ 120) : draw.reduce_labels x sums ⦃ r => nats r.val = (nats sums.val).map (· % m) ⦄ := by
  unfold draw.reduce_labels draw.reduce_labels_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun out ⟨_, ol⟩ => ?_
  refine spec_mono (rewrite_loop _ (fun j v => v.val = (sums.val[j]!).val % m) _ out ol ?_ ?_) fun r ⟨l, p⟩ => nats_ext (by simpa using l) fun j hj => ?_
  · rintro i it it' y hi nx l -
    have hi' : i.val < sums.val.length := by simpa using hi
    have mem : sums.val[i.val]! ∈ sums.val := by rw [getElem!_pos sums.val i.val hi']; exact List.getElem_mem hi'
    simp only [draw.reduce_labels_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget sums i hi']
    refine spec_bind (reduce_spec hx _ ((h _ mem).trans (by norm_num))) fun v hv => ?_
    rw [vmut y i (by omega)]
    simp only [bind_tc_ok, lift, Std.uncurry_apply_pair]
    have hm : m < 2 ^ 32 := hm.resolve_left fun e => by rw [e] at hi'; simp at hi'
    have lv : v.val < m := hv ▸ Nat.mod_lt _ (by have := hx.range; omega)
    exact (spec_ok _).2 ⟨_, by rw [UScalar.cast_val_eq, ← hv]; exact Nat.mod_eq_of_lt (lt_trans lv hm), rfl⟩
  · rintro it it' y nx
    simp only [draw.reduce_labels_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
  · have hj' : j < sums.val.length := by simpa [l] using hj
    rw [nth, nats_at, p j (by simpa using hj'), map_at _ (by simpa using hj'), nats_at]

end Refine.Frazil.Draw
