import Refine.Pingo.Proof.Score.Lines
import Refine.Glaze.Proof.Link.Ring
import Refine.Glaze.Proof.Draw.Stream
import Refine.Mldsa.Proof.Wipe
/-! # The rounding of the score -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo ControlFlow
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Rust.Scalar Glaze.Fx
open Refine.Glaze (Runs firstKept ip)
open _root_.Pingo.Relation (spin)

namespace Sc
abbrev Back := core.iter.adapters.rev.Rev (core.ops.range.Range Usize)
abbrev back (it : Back) := core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) it
/-- A loop from n - 1 down to 0. I k s holds when k turns are left. -/
theorem back_loop {σ β : Type} (body : Back × σ → Result (ControlFlow (Back × σ) β)) (I : ℕ → σ → Prop) (post : β → Prop) (n : Usize) (s : σ)
    (h0 : I n.val s)
    (hs : ∀ (i : Usize) it it' s, i.val < n.val → back it = ok (some i, it') → I (i.val + 1) s →
      body (it, s) ⦃ r => ∃ s', r = cont (it', s') ∧ I i.val s' ⦄)
    (hd : ∀ it it' s, back it = ok (none, it') → I 0 s → body (it, s) ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body (⟨⟨0#usize, n⟩⟩, s) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun s => s.1.iter.end.val)
    (fun s => s.1.iter.start.val = 0 ∧ s.1.iter.end.val ≤ n.val ∧ I s.1.iter.end.val s.2) _ _ _ ?_ ⟨rfl, le_rfl, h0⟩
  rintro ⟨⟨a, b⟩, r⟩ ⟨h1, h3, h4⟩
  dsimp only at h1 h3 h4
  by_cases h : a.val < b.val
  · have one : (1#usize).val ≤ b.val := by simp; omega
    have e : ∃ i : Usize, i.val = b.val - 1 ∧ back ⟨⟨a, b⟩⟩ = ok (some i, ⟨⟨a, i⟩⟩) := by
      simp only [back, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
        core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.UScalarStep,
        core.iter.range.UScalarStep.backward_checked, core.cmp.impls.PartialOrdUsize.lt, bind_tc_ok, h, decide_true, if_true,
        dif_pos one]
      exact ⟨_, by simp, rfl⟩
    obtain ⟨i, vi, e⟩ := e
    refine spec_mono (hs i _ _ r (by omega) e (by rwa [show i.val + 1 = b.val by omega])) ?_
    rintro _ ⟨s', rfl, k⟩
    exact ⟨⟨h1, by dsimp only; omega, k⟩, by dsimp only; omega⟩
  · have e : back ⟨⟨a, b⟩⟩ = ok (none, ⟨⟨a, b⟩⟩) := by
      simp [back, core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
        core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.UScalarStep,
        core.cmp.impls.PartialOrdUsize.lt, h]
    refine spec_mono (hd _ _ r e (by rwa [show b.val = 0 by omega] at h4)) ?_
    rintro _ ⟨y, rfl, k⟩
    exact k
end Sc
open Sc

theorem up_spec (x : U128) (hx : x.val < 2 ^ 80) :
    score.up x ⦃ e => (e.val : ℤ) = Squares.horner Squares.ups x.val 80 ∧ e.val < 2 ^ 85 ⦄ := by
  have hB : score.BITS.val = 80 := by simp [score.BITS]
  have hU : ∀ k < 9, ((score.UP.val[k]!).val : ℤ) = Pins.upList[k]! ∧ (score.UP.val[k]!).val < 2 ^ 81 := by
    unfold score.UP; decide +kernel
  unfold score.up score.up_loop
  simp only [lift, core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default, bind_tc_ok]
  have l9 : score.UP.to_slice.len.val = 9 := by simp
  rw [Pins.ups_eq]
  refine back_loop _ (fun k (e : U128) => (e.val : ℤ) = Squares.horner (Pins.upList.drop k) x.val 80 ∧ e.val ≤ (9 - k) * 2 ^ 81) _ _ _
    (by rw [l9]; exact ⟨rfl, by simp⟩) ?_ ?_
  · intro i it it' e hi he ⟨h1, h2⟩
    rw [l9] at hi
    simp only [score.up_loop.body, he, lift, bind_tc_ok]
    step as ⟨hi', lo, ew⟩
    step as ⟨u, eu⟩
    rw [← getElem!_pos score.UP.val _ (by simpa using hi)] at eu
    obtain ⟨u1, u2⟩ := hU _ hi
    rw [← eu] at u1 u2
    step as ⟨s, es⟩
    step as ⟨a, ea⟩
    step as ⟨b, eb⟩
    have q : e.val * x.val / 2 ^ 80 ≤ e.val := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hx.le)
    have p : e.val * x.val < 2 ^ 85 * 2 ^ 80 := Nat.mul_lt_mul'' (by omega) hx
    have l := lt128 lo
    rw [hB, Nat.shiftRight_eq_div_pow] at eb
    rw [shl_val, show s.val = 48 by omega, Nat.mod_eq_of_lt (by clear * - ew p; omega)] at ea
    have v : (a ||| b).val = e.val * x.val / 2 ^ 80 := by
      rw [show a ||| b = b ||| a from ueq (BitVec.or_comm _ _), or_high (k := 48) (by clear * - l eb; omega) ea, eb, ← ew]
      clear * -; omega
    generalize a ||| b = c at v ⊢
    step as ⟨y, ey⟩
    refine ⟨y, rfl, ?_, by omega⟩
    have hl : i.val < Pins.upList.length := hi
    rw [List.drop_eq_getElem_cons hl, Squares.horner, List.foldr_cons, ← Squares.horner, ← h1, ← getElem!_pos Pins.upList _ hl, ← u1, ey, v]
    push_cast; rfl
  · intro it it' e he ⟨h1, h2⟩
    simp only [score.up_loop.body, he, bind_tc_ok]
    exact (spec_ok _).2 ⟨e, rfl, h1, by omega⟩

theorem round_at_spec (x : I128) (u₁ u₂ u : U128) (hx : |x.val| < 2 ^ 120) (h1 : u₁.val < 2 ^ 70) (h2 : u₂.val < 2 ^ 70) (h3 : u.val < 2 ^ 80) :
    score.round_at x u₁ u₂ u ⦃ n => n.val = Squares.scored x.val u₁.val u₂.val u.val ⦄ := by
  have hB : score.BITS.val = 80 := by simp [score.BITS]
  have hD : score.DITHER.val = 260138115340208 := by simp [score.DITHER]
  have bx := abs_lt.1 hx
  unfold score.round_at
  simp only [lift, bind_tc_ok]
  step as ⟨i, ei⟩
  have v1 : (UScalar.hcast .I128 i).val = u₁.val + u₂.val := by rw [hcastI, bmod128 (by rw [abs_lt]; omega), ei]; push_cast; rfl
  generalize UScalar.hcast .I128 i = i1 at v1 ⊢
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  rw [shl128 _ (by norm_num)] at e3
  step as ⟨i4, e4⟩
  step as ⟨y, ey⟩
  step as ⟨i6, e6⟩
  have v6 : i6.val = 2 ^ 80 := by rw [e6, hB]; simp [U128.size, U128.numBits, Nat.shiftLeft_eq]
  step as ⟨i7, e7⟩
  have v8 : ((IScalar.hcast .U128 y &&& i7).val : ℤ) = y.val % 2 ^ 80 := by
    rw [and_low (k := 80) (by omega)]; have := hcastU y; clear * - this; omega
  generalize IScalar.hcast .U128 y &&& i7 = i8 at v8 ⊢
  step with up_spec i8 (by clear * - v8; omega) as ⟨ch, c1, c2⟩
  step as ⟨i9, e9⟩
  rw [hB, shr_eq] at e9
  have b9 : -2 ^ 41 < i9.val ∧ i9.val < 2 ^ 41 := by clear * - e9 ey e4 e3 e2 v1 bx h1 h2 hD; omega
  have v10 : (IScalar.cast .I64 i9).val = i9.val := by
    rw [IScalar.cast_val_eq]; show i9.val.bmod (2 ^ 64) = _; exact Int.bmod_eq_of_le (by omega) (by omega)
  step as ⟨i12, e12⟩
  have t : i12.val = if u.val < ch.val then 1 else 0 := e12.trans (top_of_sub (k := 127) rfl (by omega) (by omega))
  have v13 : (UScalar.hcast .I64 i12).val = if u.val < ch.val then 1 else 0 := by rw [UScalar.hcast_val_eq, t]; split <;> rfl
  have b13 : 0 ≤ (UScalar.hcast .I64 i12).val ∧ (UScalar.hcast .I64 i12).val ≤ 1 := by rw [v13]; split <;> simp
  step as ⟨n, en⟩
  have Y : y.val = x.val + u₁.val + u₂.val - 2 ^ 70 - 260138115340208 := by omega
  rw [en, v10, v13, e9, Squares.scored, Pins.offset_eq, ← Y, ← v8, ← c1]
  simp only [Nat.cast_lt]
theorem scored_small {X u₁ u₂ u : ℤ} (hX : |X| < 2 ^ 111) (h1 : 0 ≤ u₁ ∧ u₁ < 2 ^ 70) (h2 : 0 ≤ u₂ ∧ u₂ < 2 ^ 70) :
    |Squares.scored X u₁ u₂ u| < 2 ^ 40 := by
  have := abs_lt.1 hX
  rw [Squares.scored, Pins.offset_eq, abs_lt]; split <;> omega

theorem corner_spec (u₁ u₂ u : U128) (h1 : u₁.val < 2 ^ 70) (h2 : u₂.val < 2 ^ 70) (h3 : u.val < 2 ^ 80) :
    score.corner u₁ u₂ u ⦃ b => (b = false ↔ Kept (u₁.val, u₂.val, u.val)) ⦄ := by
  unfold score.corner
  simp only [lift, bind_tc_ok]
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨c, ec⟩
  step as ⟨i3, e3⟩
  have v3 : i3.val = 2 ^ 26 := by rw [e3]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
  step as ⟨top, et⟩
  step as ⟨i9, e9⟩
  have v9 : i9.val = 2 ^ 36 := by rw [e9]; simp [U64.size, U64.numBits, Nat.shiftLeft_eq]
  step as ⟨i10, e10⟩
  rw [Nat.shiftRight_eq_div_pow] at ea eb ec
  have va : (UScalar.cast .U64 a).val = u₁.val / 2 ^ 44 := by rw [c64]; omega
  have vb : (UScalar.cast .U64 b).val = u₂.val / 2 ^ 44 := by rw [c64]; omega
  have vc : (UScalar.cast .U64 c).val = u.val / 2 ^ 44 := by rw [c64]; omega
  simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, UScalar.eq_equiv, UScalar.val_or, UScalar.val_xor, va, vb, vc, Kept, ne_eq,
    Prod.mk.injEq, show (0#u64).val = 0 from rfl, Nat.or_eq_zero_iff, Nat.xor_eq_zero_iff]
  clear * - et v3 e10 v9
  omega

theorem score_word_spec {f i} (s) (h : Gives s f i) (n : U32) (hn : n.val < 128) : score.word s n ⦃ x s' =>
    x.val = number (read f i ((n.val + 7) / 8)) % 2 ^ n.val ∧ Gives s' f (i + (n.val + 7) / 8) ⦄ := by
  unfold score.word
  simp only [lift, bind_tc_ok]
  step as ⟨w, ew⟩
  have vw : (UScalar.cast .Usize w).val = (n.val + 7) / 8 := by scalar_tac
  generalize UScalar.cast .Usize w = k at vw ⊢
  step as ⟨t, bk, t1, t2, t3⟩
  step with Glaze.fill_spec s t h as ⟨s', y, y1, y2, y3⟩
  step as ⟨a, ea⟩
  have va : a.val = 2 ^ n.val := by
    rw [ea, Nat.shiftLeft_eq, Nat.one_mul, show U128.size = 2 ^ 128 by simp [U128.size, U128.numBits]]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) hn)
  have := Nat.two_pow_pos n.val
  step as ⟨m, em⟩
  have lt : t.length = (n.val + 7) / 8 := by scalar_tac
  rw [lt] at y1 y2 y3
  refine ⟨?_, y3⟩
  rw [and_low (k := n.val) (by omega), u128_from_le, t3, ← y2]
  congr 1
  rw [← number_zeros (bytes y.val) (16 - y.val.length)]
  congr 1
  have ly : y.val.length ≤ 16 := by have : y.val.length = (n.val + 7) / 8 := y1; omega
  rw [Array.repeat_val, List.setSlice!, List.take_zero, List.nil_append, List.take_of_length_le (by simpa using ly), bytes_append,
    List.drop_replicate]
  simp [bytes, min_eq_left ly]; exact .inr rfl

theorem read_add (f : Flow) (i a b : ℕ) : read f i (a + b) = read f i a ++ read f (i + a) b := by
  simp only [Mldsa.read, List.ofFn_add, Fin.val_castLE, Fin.val_natAdd, add_assoc]
theorem tried_read (f : Flow) (j : ℕ) : tried (read f j 28) = (((number (read f j 9) % 2 ^ 70 : ℕ) : ℤ), ((number (read f (j + 9) 9) % 2 ^ 70 : ℕ) : ℤ),
    ((number (read f (j + 9 + 9) 10) % 2 ^ 80 : ℕ) : ℤ)) := by
  have l (i n) : (read f i n).length = n := by simp [Mldsa.read]
  have e : read f j 28 = read f j 9 ++ (read f (j + 9) 9 ++ read f (j + 9 + 9) 10) := by rw [← read_add, ← read_add]
  rw [tried, e, List.take_left' (l _ _), List.drop_left' (l _ _), List.take_left' (l _ _), ← List.append_assoc,
    List.drop_left' (by rw [List.length_append, l, l])]
theorem tried_range (b : Bytes) : (0 ≤ (tried b).1 ∧ (tried b).1 < 2 ^ 70) ∧ (0 ≤ (tried b).2.1 ∧ (tried b).2.1 < 2 ^ 70) := by
  simp only [tried]; omega

theorem dither_runs {f i} (s) (h : Gives s f i) : Runs (score.rounded_loop s) (dither f i) fun r u =>
    ((r.2.1.val, r.2.2.1.val, r.2.2.2.val) : ℤ × ℤ × ℤ) = u.1 ∧ r.2.1.val < 2 ^ 70 ∧ r.2.2.1.val < 2 ^ 70 ∧ r.2.2.2.val < 2 ^ 80 ∧ Gives r.1 f u.2 := by
  have hB : score.BITS.val = 80 := by simp [score.BITS]
  unfold score.rounded_loop dither
  refine Runs.firstKept _ _ _ f (fun s j => Gives s f j) _ s i h fun s j hs => ?_
  unfold score.rounded_loop.body
  step with score_word_spec s hs 70#u32 (by simp) as ⟨a, s1, a1, a2⟩
  step with score_word_spec s1 a2 70#u32 (by simp) as ⟨b, s2, b1, b2⟩
  step with score_word_spec s2 b2 score.BITS (by omega) as ⟨c, s3, c1, c2⟩
  rw [hB] at c1 c2
  have la : a.val < 2 ^ 70 := a1 ▸ Nat.mod_lt _ (by norm_num)
  have lb : b.val < 2 ^ 70 := b1 ▸ Nat.mod_lt _ (by norm_num)
  have lc : c.val < 2 ^ 80 := c1 ▸ Nat.mod_lt _ (by norm_num)
  step with corner_spec a b c la lb lc as ⟨k, hk⟩
  step as ⟨k', hk'⟩
  have e : tried (read f j 28) = ((a.val : ℤ), (b.val : ℤ), (c.val : ℤ)) := by rw [tried_read, a1, b1, c1]
  rw [e, hk']
  cases k
  · rw [if_pos (c := Kept _) (hk.1 rfl)]; exact (spec_ok _).2 ⟨_, rfl, rfl, la, lb, lc, c2⟩
  · rw [if_neg (c := Kept _) fun h => by simpa using hk.2 h]; exact (spec_ok _).2 ⟨_, rfl, c2⟩

theorem spin_comm (k c : Std.Array I64 256#usize) {x y : Fin 256 → ℤ} (hk : IntsAre k.val x) (hc : IntsAre c.val y) (t : Fin 256) :
    (Mldsa.intProduct (ip k) (ip c))[t] = spin y x t := by
  have a (e : Fin 256) : (ip k)[e] = x e := (Glaze.ip_get k e e.isLt).trans (ints_get_sc hk e)
  have b (e : Fin 256) : (ip c)[e] = y e := (Glaze.ip_get c e e.isLt).trans (ints_get_sc hc e)
  simp only [Mldsa.intProduct, Fin.getElem_fin, Vector.getElem_ofFn, spin, Int.cast_id]
  simp only [← Fin.getElem_fin, a, b, Fin.eta]
  refine Fintype.sum_equiv (Equiv.subLeft t) _ _ fun e => ?_
  have : e ≤ t ↔ t - e ≤ t := by rw [Fin.le_def, Fin.le_def, Fin.sub_def]; have := e.isLt; have := t.isLt; dsimp only; omega
  simp only [Equiv.subLeft_apply, sub_sub_cancel, this]
  split <;> ring

theorem rounded_runs {d r} (h : OnRow d r) {s f i} (hs : Gives s f i) (k c : Std.Array I64 256#usize) (l : glaze.latent.Latent) (κ y γ)
    (hk : IntsAre k.val (Relation.whole κ)) (bk : ∀ t, |κ t| < 2 ^ 31) (hc : IntsAre c.val y) (bc : ∀ t, |y t| ≤ 1) (hg : IntsAre l.g.val γ)
    (bg : ∀ t : Fin 257, |γ t| < 2 ^ 96) : if ∑ t, spin y (Relation.whole κ) t ^ 2 ≤ (r.Bt : ℤ) ^ 2 then
    Runs (score.rounded s d k c l) (dither f i) fun x u =>
      x.1.map (·.val) = some (Squares.scored (Scores.unitsOf r κ y γ) u.1.1 u.1.2.1 u.1.2.2) ∧ Gives x.2 f u.2 ∧ ∀ v ∈ x.1, |v.val| < 2 ^ 40
    else score.rounded s d k c l = .ok (none, s) := by
  have hB := h.bounds.Bt; have vb := h.1.Bt
  have sm (a : Std.Array I64 256#usize) (x : Fin 256 → ℤ) (e : ℕ) (ha : IntsAre a.val x) (b : ∀ t, |x t| < 2 ^ e) : Glaze.Small e (ip a) := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := Vector.getElem_of_mem hv
    rw [Glaze.ip_get, ints_get_sc ha ⟨j, hj⟩]; exact b _
  obtain ⟨o, eo, o1, o2⟩ := spec_imp_exists (Glaze.pad_spec k c d.b (sm c y 1 hc fun t => (bc t).trans_lt (by norm_num))
    (sm k _ 31 hk fun t => by unfold Relation.whole; split_ifs <;> first | exact bk _ | (rw [abs_neg]; exact bk _) | norm_num) (by rw [vb, abs_lt]; omega))
  have sq : ((Mldsa.intProduct (ip k) (ip c)).toList.map (· ^ 2)).sum = ∑ t, spin y (Relation.whole κ) t ^ 2 := by
    rw [← Finset.sum_congr rfl fun t _ => congrArg (· ^ 2) (spin_comm k c hk hc t), ← List.sum_ofFn]
    generalize Mldsa.intProduct (ip k) (ip c) = v
    refine congrArg List.sum (List.ext_getElem (by rw [List.length_map, List.length_ofFn, Vector.length_toList]) fun j _ _ => ?_)
    rw [List.getElem_map, List.getElem_ofFn, Vector.getElem_toList]; rfl
  rw [sq, vb] at o1
  unfold score.rounded
  rw [eo, bind_tc_ok]
  split_ifs with room
  · obtain ⟨⟨kc, p⟩, rfl⟩ := Option.isSome_iff_exists.1 (o1.2 room)
    have e : IntsAre kc.val (spin y (Relation.whole κ)) := by
      have := o2 _ rfl
      refine List.ext_getElem (by rw [ints_length, List.length_ofFn]; exact kc.property) fun j h1 h2 => ?_
      have hj : j < 256 := by rwa [List.length_ofFn] at h2
      rw [List.getElem_ofFn, ← spin_comm k c hk hc, ← this, Fin.getElem_fin, Glaze.ip_get, getElem!_pos kc.val _ (by simpa using hj)]
      simp [ints]
    simp only [branch_some, bind_tc_ok]
    obtain ⟨x, ex, x1, x2⟩ := spec_imp_exists (plain_spec h kc l.g.deref κ y γ e (by simpa using hg) room bg)
    obtain ⟨z, ez⟩ := Mldsa.array_zeroize_returns (zeroize.Zeroize.Blanket I64.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) kc
    show Runs (score.plain d.b kc l.g.deref >>= _) _ _
    rw [ex, bind_tc_ok, ez, bind_tc_ok, ← Option.map_id_apply (x := dither f i)]
    refine Runs.map (dither_runs s hs) ?_
    rintro ⟨s', a, b, u⟩ w - ⟨w1, w2, w3, w4, w5⟩
    dsimp only at w1 w2 w3 w4 w5
    show (score.round_at x a b u >>= _) ⦃ _ ⦄
    step with round_at_spec x a b u (x2.trans (by norm_num)) w2 w3 w4 as ⟨n, hn⟩
    refine ⟨by simp [hn, x1, ← w1], w5, ?_⟩
    rintro v ⟨⟩
    rw [hn]; exact scored_small x2 (by omega) (by omega)
  · cases o with
    | some _ => exact absurd (o1.1 rfl) room
    | none => simp

theorem scoring : Scoring := ⟨fun _ => rfl, ⟨fun _ _ h kc g κ c γ => plain_spec h kc g κ c γ, round_at_spec⟩,
  fun _ _ h _ _ _ hs k c l κ y γ hk bk hc bc hg bg => by
    have := rounded_runs h hs k c l κ y γ hk bk hc bc hg bg
    split_ifs at this ⊢
    exacts [this.mono fun _ _ _ e => ⟨e.1, e.2.1⟩, this]⟩

end Refine.Pingo
