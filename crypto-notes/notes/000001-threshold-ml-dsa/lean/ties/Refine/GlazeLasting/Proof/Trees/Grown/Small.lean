import Refine.GlazeLasting.Proof.Trees.Grown.Bits
import Refine.GlazeLasting.Proof.Trees.Level
import Refine.Mldsa.Proof.Keccak
/-! # The small calls of trees.rs -/
noncomputable section
namespace Refine.GlazeLasting.Trees
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar glaze_lasting Classical
open Common (Bytes)
open Glaze (Words64)

theorem take_write {α : Type} (l s : List α) {i n} (hs : s.length = n) (h : i + n ≤ l.length) : (l.setSlice! i s).take (i + n) = l.take i ++ s := by
  subst hs
  simp only [List.setSlice!, show min s.length (l.length - i) = s.length by omega, List.take_length]
  rw [List.take_left' (by simp; omega)]
theorem vec_write {α : Type} (v : alloc.vec.Vec α) (i) (s : List α) : (v.setSlice! i s).val = v.val.setSlice! i s := Slice.setSlice!_val ..
theorem full_at {α : Type} {N} (a : Std.Array α N) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexRangeFullSlice α)) a () = ok a.to_slice := rfl
theorem full_mut {α : Type} {N} (a : Std.Array α N) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexRangeFullSlice α)) a () = ok (a.to_slice, a.from_slice) := by
  unfold core.array.Array.index_mut
  show Std.bind (ok (a.to_slice, fun u : Slice α => u)) _ = _
  simp
theorem le8 (x : U64) : bytes (core.num.U64.to_le_bytes x).to_slice.val = le 8 x.val := by rw [to_slice_val, u64_to_le]
theorem big64 (w : Words64) : Usize.size = 2 ^ 64 ∧ Usize.max = 2 ^ 64 - 1 ∧ System.Platform.numBits = 64 := by
  have : System.Platform.numBits = 64 := w
  simp [Usize.size, Usize.max, Usize.numBits, this]
theorem shl_spec (w : Words64) (x l : Usize) (hx : x.val ≤ 2 ^ 10) (hl : l.val ≤ 12) : x <<< l ⦃ r => r.val = x.val * 2 ^ l.val ⦄ := by
  obtain ⟨w1, -, w3⟩ := big64 w
  step as ⟨r, hr, _⟩
  have : 2 ^ l.val ≤ 2 ^ 12 := Nat.pow_le_pow_right (by norm_num) hl
  rw [hr, w1, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by nlinarith)]

theorem head_val (w : Words64) (c l : Usize) (i : U64) (hc : c.val < 256) (hl : l.val < 256) (hi : i.val < 2 ^ 40) :
    trees.head c l i ⦃ r => r.val = title c.val l.val i.val ⦄ := by
  unfold trees.head
  simp only [lift, bind_tc_ok]
  have s64 : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  step as ⟨a, ha, _⟩
  step as ⟨b, hb, _⟩
  rw [usize_cast_u64, Nat.shiftLeft_eq, s64, Nat.mod_eq_of_lt (by omega)] at ha
  rw [Nat.shiftLeft_eq, s64, Nat.mod_eq_of_lt (by omega)] at hb
  have h1 := or_high (x := UScalar.cast .U64 c) (y := a) (k := 8) (by rw [usize_cast_u64]; exact hc) ha
  rw [or_high (k := 16) (by rw [h1, usize_cast_u64]; omega) hb, h1, usize_cast_u64, title]; ring

theorem reversed_spec (w : Words64) (y b : Usize) (hb : b.val ≤ 12) (hy : y.val < 2 ^ b.val) : trees.reversed y b ⦃ r => r.val = rev b.val y.val ⦄ := by
  unfold trees.reversed trees.reversed_loop
  obtain ⟨w1, w2, w3⟩ := big64 w
  refine index_loop _ (fun i (o : Usize) => ∀ j, o.val.testBit j = (decide (j < b.val ∧ b.val - 1 - j < i) && y.val.testBit (b.val - 1 - j))) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e h
    simp only [trees.reversed_loop.body, e, bind_tc_ok, lift]
    step as ⟨i1, h1, _⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    have a : (i1 &&& 1#usize).val = i1.val % 2 ^ 1 := and_low rfl
    step with shl_spec w (i1 &&& 1#usize) i4 (by omega) (by omega) as ⟨i5, h5⟩
    refine ⟨_, rfl, fun j => ?_⟩
    rw [UScalar.val_or, Nat.testBit_or, h, h5, Nat.testBit_mul_two_pow, a, Nat.testBit_mod_two_pow, h1, Nat.testBit_shiftRight]
    by_cases c : j = i4.val
    · simp [c, show b.val - 1 - i4.val = i.val by omega, show i4.val < b.val by omega]
    · rw [show (decide (i4.val ≤ j) && (decide (j - i4.val < 1) && y.val.testBit (i.val + (j - i4.val)))) = false by simp; omega, Bool.or_false]
      congr 1; exact decide_eq_decide.2 (by omega)
  · intro it it' o e h
    simp only [trees.reversed_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, Nat.eq_of_testBit_eq fun j => ?_⟩
    rw [h, rev_bit hy]; congr 1; exact decide_eq_decide.2 (by omega)

/-- The node at place p of a level. -/
def held (v : trees.Level) (p : ℕ) : Bytes := ws 4 fun w => v.words.val[w * v.size.val + p]!.val
theorem row_lt {n p : ℕ} (w : ℕ) (hw : w < 5) (hp : p < n) : w * n + p < 5 * n := by nlinarith

theorem get_spec (v : trees.Level) (hv : v.words.val.length = 5 * v.size.val) (p : Usize) (hp : p.val < v.size.val) (out : Slice U8) (ho : out.length = 32) :
    trees.Level.get v p out ⦃ r => bytes r.val = held v p.val ⦄ := by
  unfold trees.Level.get trees.Level.get_loop
  have mx : v.words.val.length ≤ Usize.max := v.words.property
  refine index_loop _ (fun j (o : Slice U8) => o.length = 32 ∧ bytes (o.val.take (8 * j)) = ws j fun w => v.words.val[w * v.size.val + p.val]!.val) _ _ _ _
    (by simp) ⟨ho, rfl⟩ ?_ ?_
  · rintro k it it' o hk e ⟨h1, h2⟩
    have hk : k.val < 4 := hk
    have := row_lt k.val (by omega) hp
    simp only [trees.Level.get_loop.body, e, bind_tc_ok, lift, sec_deref, alloc.vec.Vec.index_slice_index]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨s, back, hs, ls, hb⟩
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨x, hx⟩
    step as ⟨s2, hs2⟩
    refine ⟨_, rfl, by simpa [hb] using h1, ?_⟩
    rw [hb, Slice.setSlice!_val, hi, Nat.mul_succ, take_write _ _ (by simp [hs2]) (by simp at h1; omega), bytes_append, h2, ws_succ, hs2, le8, hx,
      getElem!_pos _ _ (by omega)]
    simp only [hi4, hi3]
  · rintro it it' o e ⟨h1, h2⟩
    simp only [trees.Level.get_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp at h1 ⊢; omega)] at h2⟩

theorem sum_spec (v : trees.Level) (hv : v.words.val.length = 5 * v.size.val) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ v.size.val) :
    trees.Level.sum v a b ⦃ r => bytes r.val.val = xorAll 32 ((List.range' a.val (b.val - a.val)).map (held v)) ⦄ := by
  unfold trees.Level.sum trees.Level.sum_loop0
  have mx : v.words.val.length ≤ Usize.max := v.words.property
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine index_loop _ (fun j (q : trees.Level × zeroize.Zeroizing (Std.Array U8 32#usize)) => q.1 = v ∧ bytes (q.2.val.val.take (8 * j)) =
    ws j fun w => (List.range' a.val (b.val - a.val)).foldl (fun x p => x ^^^ v.words.val[w * v.size.val + p]!.val) 0) _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro k it it' ⟨u, o⟩ hk e ⟨hu, h2⟩
    obtain rfl : v = u := hu.symm
    have hk : k.val < 4 := hk
    simp only [trees.Level.sum_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine spec_bind (Pₘ := fun (q : trees.Level × U64) => q.1 = v ∧ q.2.val =
      (List.range' a.val (b.val - a.val)).foldl (fun x p => x ^^^ v.words.val[k.val * v.size.val + p]!.val) 0) ?_ ?_
    · unfold trees.Level.sum_loop0_loop0
      refine index_loop _ (fun j (x : U64) => a.val ≤ j ∧ x.val =
        (List.range' a.val (j - a.val)).foldl (fun x p => x ^^^ v.words.val[k.val * v.size.val + p]!.val) 0) _ _ _ _ hab (by simp) ?_ ?_
      · rintro p it it' x hp e ⟨h3, h4⟩
        have := row_lt k.val (by omega) (show p.val < v.size.val by omega)
        simp only [trees.Level.sum_loop0_loop0.body, e, bind_tc_ok, lift, sec_deref, alloc.vec.Vec.index_slice_index]
        step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        step as ⟨y, hy⟩
        refine ⟨_, rfl, by omega, ?_⟩
        rw [show p.val + 1 - a.val = p.val - a.val + 1 by omega, List.range'_concat, List.foldl_concat, ← h4, UScalar.val_xor, hy, getElem!_pos _ _ (by omega)]
        simp only [hi1, hi, show a.val + 1 * (p.val - a.val) = p.val by omega]
      · rintro it it' x e ⟨-, h4⟩
        simp only [trees.Level.sum_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, rfl, h4⟩
    · rintro ⟨u, x⟩ ⟨hu, hx⟩
      obtain rfl : v = u := hu.symm
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨s, back, hs, ls, hb⟩
      step as ⟨s2, hs2⟩
      refine ⟨_, rfl, rfl, ?_⟩
      dsimp only at hx h2 ⊢
      rw [hb, hi, Nat.mul_succ, take_write _ _ (by simp [hs2]) (by simp; omega), bytes_append, h2, ws_succ, hs2, le8, hx]
  · rintro it it' ⟨u, o⟩ e ⟨-, h2⟩
    simp only [trees.Level.sum_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp)] at h2
    exact h2.trans (ws_fold 4 (fun p w => _) _)

theorem level_bytes_spec (w : Words64) (v : trees.Level) (hv : v.words.val.length = 5 * v.size.val) (hl : v.level.val ≤ 11) (hs : 2 ^ v.level.val ≤ v.size.val) :
    trees.Level.bytes v ⦃ r => bytes r.val = (List.range (2 ^ v.level.val)).flatMap (fun y => held v (rev v.level.val y)) ∧ r.val.length = 32 * 2 ^ v.level.val ⦄ := by
  unfold trees.Level.bytes
  obtain ⟨w1, w2, w3⟩ := big64 w
  have pw : 2 ^ v.level.val ≤ 2 ^ 11 := Nat.pow_le_pow_right (by norm_num) hl
  step with shl_spec w 32#usize v.level (by simp) (by omega) as ⟨i, hi⟩
  step as ⟨z, hz, lz⟩
  simp only [sec_new, bind_tc_ok]
  step with shl_spec w 1#usize v.level (by simp) (by omega) as ⟨n, hn⟩
  rw [one_mul] at hn
  unfold trees.Level.bytes_loop
  refine index_loop _ (fun j (o : alloc.vec.Vec U8) => o.val.length = 32 * 2 ^ v.level.val ∧
    bytes (o.val.take (32 * j)) = (List.range j).flatMap fun y => held v (rev v.level.val y)) _ _ _ _ (by simp) ⟨by simp [hz, hi], rfl⟩ ?_ ?_
  · rintro y it it' o hy e ⟨h1, h2⟩
    simp only [trees.Level.bytes_loop.body, e, bind_tc_ok, sec_mut]
    step with reversed_spec w y v.level (by omega) (by omega) as ⟨p, hp⟩
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    step as ⟨s, back, hs1, ls, hb⟩
    step with get_spec v hv p (by have := rev_lt v.level.val y.val; omega) s (by omega) as ⟨s2, hs2⟩
    have l2 : s2.val.length = 32 := by simpa [held] using congrArg List.length hs2
    refine ⟨_, rfl, by simpa [hb] using h1, ?_⟩
    rw [hb, vec_write, h4, Nat.mul_succ, take_write _ _ l2 (by omega), bytes_append, h2, hs2, hp, List.range_succ, List.flatMap_append]
    simp
  · rintro it it' o e ⟨h1, h2⟩
    simp only [trees.Level.bytes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn, List.take_of_length_le (by omega)] at h2, h1⟩

/-- Mark y among words. -/
def eight (m : List U64) (y : ℕ) : Bytes := ws 8 fun w => m[8 * y + w]!.val
theorem folded_spec (m : Slice U64) (n) (hm : m.length = 8 * n) (a : Usize) (ha : a.val ≤ n) :
    trees.folded m a ⦃ r => (ws 8 fun w => r.val[w]!.val) = xorAll 64 ((List.range' a.val (n - a.val)).map (eight m.val)) ⦄ := by
  unfold trees.folded trees.folded_loop
  have mx : m.val.length ≤ Usize.max := m.property
  simp only [Slice.length] at hm
  step as ⟨i, hi⟩
  refine index_loop _ (fun j (o : Std.Array U64 8#usize) => 8 * a.val ≤ j ∧ ∀ w < 8, o.val[w]!.val =
    (List.range' a.val ((j + 7 - w) / 8 - a.val)).foldl (fun x y => x ^^^ m.val[8 * y + w]!.val) 0) _ _ _ _ (by simp; omega)
    ⟨by omega, fun w hw => by rw [show (i.val + 7 - w) / 8 - a.val = 0 by omega]; interval_cases w <;> rfl⟩ ?_ ?_
  · rintro j it it' o hj e ⟨h1, h2⟩
    have hj : j.val < m.val.length := by simpa using hj
    simp only [trees.folded_loop.body, e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step as ⟨k, hk⟩
    step as ⟨y, hy⟩
    step as ⟨o', ho⟩
    refine ⟨_, rfl, by omega, fun w hw => ?_⟩
    rw [ho, Array.set_val_eq, get_set _ _ _ _ (by simp; omega)]
    split
    · next c =>
      rw [show (j.val + 1 + 7 - w) / 8 - a.val = (j.val + 7 - w) / 8 - a.val + 1 by omega, List.range'_concat, List.foldl_concat, ← h2 w hw,
        UScalar.val_xor, hx, hy, getElem!_pos _ _ (by simp; omega), getElem!_pos _ _ (by omega)]
      simp only [c, show 8 * (a.val + 1 * ((j.val + 7 - k.val) / 8 - a.val)) + k.val = j.val by omega]
    · rw [h2 w hw]; congr 3; omega
  · rintro it it' o e ⟨h1, h2⟩
    simp only [trees.folded_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, (ws_congr fun w hw => ?_).trans (ws_fold 8 (fun y w => m.val[8 * y + w]!.val) _)⟩
    rw [h2 w hw]; congr 3; simp; omega

theorem check_holds (w : Words64) {n N} (h : IsNames n N) (b c : Usize) (hb : b.val < 256) (hc : c.val < 256) (m : Slice U64) :
    trees.check n b c m ⦃ r => bytes r.val = treeCheck N b.val c.val ((List.range (m.length / 8)).map (eight m.val)) ⦄ := by
  unfold trees.check
  have mx : m.val.length ≤ Usize.max := m.property
  have dm : lanes.DOMAIN.val = 31 := by simp [lanes.DOMAIN]
  step with Mldsa.turbo_shake256_spec lanes.DOMAIN (by omega) (by omega) as ⟨x, hx⟩
  rw [show byte lanes.DOMAIN = 0x1F from Fin.ext dm] at hx
  step with Mldsa.with_spec x _ hx as ⟨x1, h1⟩
  step with head_val w c b 0#u64 hc hb (by simp) as ⟨i, hi⟩
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.new]
  refine spec_bind (Mldsa.with_spec x1 _ h1) fun x2 h2 => ?_
  rw [le8, hi, deref_val, h.2.2.2, List.nil_append] at h2
  step as ⟨k, hk⟩
  have hk : k.val = m.val.length / 8 := by simpa using hk
  refine spec_bind (Pₘ := fun y => Mldsa.Took y 136 12 0x1F (N.check ++ le 8 (title c.val b.val 0) ++ ((List.range k.val).map (eight m.val)).flatten)) ?_
    fun y hy => spec_mono (Mldsa.digest64_spec y hy) fun r hr => by rw [hr, hk, ← Fips204.Keccak.turboShake256_form]; rfl
  unfold trees.check_loop0
  refine index_loop _ (fun j (q : mldsa.keccak.Xof × zeroize.Zeroizing (Std.Array U8 64#usize)) =>
    Mldsa.Took q.1 136 12 0x1F (N.check ++ le 8 (title c.val b.val 0) ++ ((List.range j).map (eight m.val)).flatten)) _ _ _ _ (by simp) (by simpa using h2) ?_ ?_
  · rintro j it it' ⟨y, z⟩ hj e hy
    simp only [trees.check_loop0.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    refine spec_bind (Pₘ := fun (o : zeroize.Zeroizing (Std.Array U8 64#usize)) => bytes o.val.val = eight m.val j.val) ?_ fun o ho => ?_
    · unfold trees.check_loop0_loop0
      refine index_loop _ (fun t (o : zeroize.Zeroizing (Std.Array U8 64#usize)) => bytes (o.val.val.take (8 * t)) = ws t fun w => m.val[8 * j.val + w]!.val)
        _ _ _ _ (by simp) rfl ?_ ?_
      · intro t it it' o ht e ho
        have ht : t.val < 8 := ht
        simp only [trees.check_loop0_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
        step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        step as ⟨i3, hi3⟩
        step as ⟨s, back, hs, ls, hb⟩
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        step as ⟨u, hu⟩
        step as ⟨s2, hs2⟩
        refine ⟨_, rfl, ?_⟩
        dsimp only
        rw [hb, hi1, Nat.mul_succ, take_write _ _ (by simp [hs2]) (by simp; omega), bytes_append, ho, ws_succ, hs2, le8, hu, getElem!_pos _ _ (by omega)]
        simp only [hi5, hi4]
      · intro it it' o e ho
        simp only [trees.check_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at ho⟩
    · rw [full_at, bind_tc_ok]
      step with Mldsa.absorb_spec y _ hy as ⟨y', hy'⟩
      refine ⟨_, rfl, ?_⟩
      rw [to_slice_val, ho] at hy'
      simpa [List.range_succ] using hy'
  · rintro it it' ⟨y, z⟩ e hy
    simp only [trees.check_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hy⟩

theorem pad_spec [S : Sponges.Laws] (w : Words64) {n N} (h : IsNames n N) (c l : Usize) (hc : c.val < 256) (hl : l.val < 256) (side : U64) (hs : side.val < 2)
    (s : Std.Array U8 32#usize) : trees.pad n c l side s ⦃ r => bytes r.val.val = pad N c.val l.val side.val (bytes s.val) ⦄ := by
  unfold trees.pad
  simp only [bind_tc_ok, zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
  step with head_val w c l side hc hl (by omega) as ⟨i, hi⟩
  rw [full_mut, bind_tc_ok]
  refine spec_bind (S.squeeze i s _ h.2.2.1) fun u ⟨lu, hu⟩ => (spec_ok _).2 ?_
  rw [Array.from_slice_val _ _ (by simpa using lu), hu, hi]; simp [pad]
end Refine.GlazeLasting.Trees
