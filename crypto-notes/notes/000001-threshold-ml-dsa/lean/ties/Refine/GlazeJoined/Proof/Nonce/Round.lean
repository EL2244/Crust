import Refine.GlazeJoined.Proof.Nonce.Place
import Refine.GlazeProof.Proof.HashDraws
/-! # The rounding of one centre -/
noncomputable section
namespace Refine.GlazeJoined.Fast
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec read)
open Glaze (Flow Runs Words64 Ints Vec ip rounded roundedUp)
open Glaze.Fx Glaze.Nm Rust.Scalar
open Glaze.Normal (mass)

theorem word_spec (b : Std.Array U8 24#usize) (a : Usize) (h : a.val ≤ 16) :
    nonce.word b a ⦃ x => x.val = number (((bytes b.val).drop a.val).take 8) ⦄ := by
  unfold nonce.word
  have lb : b.val.length = 24 := b.property
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step as ⟨i, ei⟩
  step as ⟨s, es1, es2⟩
  step as ⟨t, et⟩
  refine (Glaze.Argument.le_word _ _ rfl).trans ?_
  rw [et, Array.from_slice_val _ _ (by simpa using (show s.val.length = 8 by simp [es1, List.slice]; omega)), es1, List.slice, bytes_take, bytes_drop]
  rw [show i.val - a.val = 8 by omega]; simp

theorem chance_spec (p : U64) (hp : p.val ≤ 449) (x s : I128) (bx : |x.val| ≤ 2 ^ 63) (hs : s.val = rounded (x.val * x.val) 64) :
    nonce.chance p x s ⦃ c => c.val = if p.val < 449 then Glaze.Normal.chebyshev (ints glaze.tables.KEEP.val)
      ((2 * ((p.val : ℤ) - 224) * x.val - rounded (x.val * x.val) 64) * 2 ^ 40) / 2 ^ 48 else 0 ⦄ := by
  have hW := SERIES_val; have hF := FRAC_val; have hR := REACH_val
  unfold nonce.chance
  simp only [lift, bind_tc_ok]
  have vr : (UScalar.hcast .I128 nonce.REACH).val = 224 := by rw [UScalar.hcast_val_eq, hR]; rfl
  have ey := wsub128 (UScalar.hcast .I128 p) (UScalar.hcast .I128 nonce.REACH) (by rw [nat128, vr, abs_lt]; omega)
  rw [nat128, vr] at ey
  generalize core.num.I128.wrapping_sub (UScalar.hcast .I128 p) (UScalar.hcast .I128 nonce.REACH) = y at ey ⊢
  step as ⟨y2, ey2⟩
  have ey2 : y2.val = 2 * y.val := by rw [ey2, Int.shiftLeft_eq, bmod_small (by rw [abs_lt]; simp; omega)]; simp [mul_comm]
  have b1 := twice_le (y := y.val) (by rw [abs_le]; omega) bx
  have b2 := square_le bx
  have v4 : (core.num.I128.wrapping_mul y2 x).val = 2 * y.val * x.val := by
    rw [core.num.I128.wrapping_mul_val_eq, ey2]; exact bmod128 (b1.trans_lt (by norm_num))
  rw [← ey, ← v4, ← hs]
  rw [← v4, abs_le] at b1
  rw [← hs, abs_le] at b2
  have ea := wsub128 (core.num.I128.wrapping_mul y2 x) s (by rw [abs_lt]; omega)
  rw [← ea]
  generalize core.num.I128.wrapping_sub (core.num.I128.wrapping_mul y2 x) s = a at ea ⊢
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨t, et⟩
  have ba : |a.val * 2 ^ 40| ≤ 2 ^ 112 := by rw [abs_le]; omega
  have vt : t.val = a.val * 2 ^ 40 := by
    rw [et, e8, e7, hW, hF, Int.shiftLeft_eq, bmod_small (ba.trans_lt (by norm_num))]
  have keep : nonce.keep t ⦃ v => v.val = Glaze.Normal.chebyshev (ints glaze.tables.KEEP.val) t.val ⦄ := by
    unfold nonce.keep
    simp only [lift, bind_tc_ok]
    exact spec_mono (clenshaw_spec (Array.to_slice glaze.tables.KEEP) t (vt ▸ ba) (by simpa using keep_fine)) fun v e => by simpa using e
  step with keep as ⟨v, ev⟩
  rw [← vt, ← ev]
  step as ⟨i10, e10⟩
  step as ⟨w, ew⟩
  rw [e10, hW, hF, shr_eq] at ew
  step with PLACES_spec as ⟨n, en⟩
  have vn : (UScalar.hcast .I128 n).val = 449 := by rw [UScalar.hcast_val_eq, en]; rfl
  have ed := wsub128 (UScalar.hcast .I128 p) (UScalar.hcast .I128 n) (by rw [nat128, vn, abs_lt]; omega)
  step with minus_spec as ⟨o, eo⟩
  rw [(sign_and eo w).2, ed, nat128, vn, ew]
  exact if_congr (by omega) rfl rfl

theorem try_spec {f j} (r d b) (x s : I128) (hr : IsFast r) (bx : |x.val| ≤ 2 ^ 63) (hs : s.val = rounded (x.val * x.val) 64) (g : Gives d f j) (n : ℕ)
    (K : Prop) [Decidable K] (hn : n = (List.range 449).countP (mass · ≤ Glaze.Normal.wide (read f j 24)))
    (hk : K ↔ n < 449 ∧ (number ((read f j 24).drop 16) : ℤ) < Glaze.Normal.chebyshev (ints glaze.tables.KEEP.val)
      ((2 * ((n : ℤ) - 224) * x.val - rounded (x.val * x.val) 64) * 2 ^ 40) / 2 ^ 48) :
    nonce.Rounder.round_loop.body r x s d b ⦃ o => ∃ (d' : glaze.draw.Draw) (p : U64) (b' : Std.Array U8 24#usize), Gives d' f (j + 24) ∧ p.val = n ∧
      o = if K then done (d', p) else cont (d', b') ⦄ := by
  unfold nonce.Rounder.round_loop.body
  simp only [lift, bind_tc_ok, Array.to_slice_mut]
  step with Glaze.fill_spec d _ g as ⟨d1, s1, l1, e1, g1⟩
  have l0 : (Array.to_slice b).length = 24 := by simp
  rw [l0] at l1 e1 g1
  have eb : bytes (b.from_slice s1).val = read f j 24 := by rw [Array.from_slice_val _ _ (by simpa using l1), e1]
  generalize b.from_slice s1 = c at eb ⊢
  step with word_spec c 0#usize (by simp) as ⟨hi, ehi⟩
  step as ⟨sh, esh⟩
  step with word_spec c 8#usize (by simp) as ⟨lo, elo⟩
  have l1 := lt64 hi; have l2 := lt64 lo
  have vs : sh.val = hi.val * 2 ^ 64 := by
    rw [esh, c128, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
  have vu : (sh ||| UScalar.cast .U128 lo).val = Glaze.Normal.wide (read f j 24) := by
    rw [UScalar.val_or, Nat.or_comm, ← UScalar.val_or, or_high (k := 64) (by rw [c128]; exact l2) vs, c128, ehi, elo, eb, Glaze.Normal.wide, Nat.add_comm]; rfl
  step with place_spec r hr as ⟨p, ep⟩
  rw [vu, ← hn] at ep
  have lp : p.val ≤ 449 := by rw [ep, hn]; exact List.countP_le_length.trans (by simp)
  step with word_spec c 16#usize (by simp) as ⟨z, ez⟩
  step with chance_spec p lp x s bx hs as ⟨w, ew⟩
  have last : number ((read f j 24).drop 16) = z.val := by
    rw [ez, eb, List.take_of_length_le (by simp [Glaze.Nm.read_length])]
  simp only [ct.open, bind_tc_ok]
  rw [last, ← ep] at hk
  have test : UScalar.hcast .I128 z < w ↔ K := by
    show (UScalar.hcast .I128 z).val < w.val ↔ _
    rw [nat128, ew, hk]; split <;> omega
  by_cases c : K
  · simp only [test.2 c, decide_true, if_true]
    exact (spec_ok _).2 ⟨d1, p, b, g1, ep, (if_pos c).symm⟩
  · simp only [mt test.1 c, decide_false, Bool.false_eq_true, if_false]
    exact (spec_ok _).2 ⟨d1, p, _, g1, ep, (if_neg c).symm⟩

theorem round_runs {f i} (r d) (c : I128) (hr : IsFast r) (hc : |c.val| < 2 ^ 120) (h : Gives d f i) :
    Runs (nonce.Rounder.round r d c) (Glaze.Normal.round c.val f i) fun r y => r.1.val = y.1 ∧ Gives r.2 f y.2 := by
  have hF := FRAC_val; have hR := REACH_val
  have loop : ∀ (x s : I128) b, x.val = c.val - roundedUp c.val 64 * 2 ^ 64 → s.val = rounded (x.val * x.val) 64 → Runs (nonce.Rounder.round_loop r d x s b)
      (Glaze.Normal.round c.val f i) fun r y => roundedUp c.val 64 + ((r.2.val : ℤ) - 224) = y.1 ∧ Gives r.1 f y.2 := by
    intro x s b ex es
    have bx : |x.val| ≤ 2 ^ 63 := ex ▸ rest_le c.val
    obtain ⟨keep, e1, e2⟩ : ∃ keep : Bytes → Option ℤ, Glaze.Normal.round c.val = Glaze.firstKept 24 keep ∧ ∀ b (n : ℕ),
        n = (List.range 449).countP (mass · ≤ Glaze.Normal.wide b) → keep b =
          if n < 449 ∧ (number (b.drop 16) : ℤ) < Glaze.Normal.chebyshev (ints glaze.tables.KEEP.val)
            ((2 * ((n : ℤ) - 224) * x.val - rounded (x.val * x.val) 64) * 2 ^ 40) / 2 ^ 48
          then some (roundedUp c.val 64 + ((n : ℤ) - 224)) else none := ⟨_, rfl, fun b n hn => by rw [hn, ex]⟩
    unfold nonce.Rounder.round_loop
    rw [e1]
    refine Glaze.Runs.firstKept _ _ _ _ (fun (u : glaze.draw.Draw × Std.Array U8 24#usize) j => Gives u.1 f j) _ (d, b) i h fun ⟨d, b⟩ j g => ?_
    obtain ⟨n, hn⟩ : ∃ n, n = (List.range 449).countP (mass · ≤ Glaze.Normal.wide (read f j 24)) := ⟨_, rfl⟩
    have e := e2 _ n hn
    have one := try_spec r d b x s hr bx es g n _ hn Iff.rfl
    clear e1 e2 hn
    refine spec_mono one ?_
    rintro _ ⟨d', y, b', g', ey, rfl⟩
    split at e <;> rename_i c <;> rw [e]
    · exact ⟨_, if_pos c, by rw [← ey], g'⟩
    · exact ⟨_, if_neg c, g'⟩
  unfold nonce.Rounder.round glaze.fixed.ONE
  have := abs_lt.1 hc
  refine Glaze.Runs.step ?_; step as ⟨one, e0⟩
  rw [hF, Int.shiftLeft_eq, bmod_small (by norm_num)] at e0
  refine Glaze.Runs.step ?_; step as ⟨half, e1⟩
  have e1 : half.val = 2 ^ 63 := by rw [e1, e0]; decide
  simp only [lift, bind_tc_ok]
  have e2 := wadd128 c half (by rw [abs_lt]; omega)
  refine Glaze.Runs.step ?_; step as ⟨base, e3⟩
  have vb : base.val = roundedUp c.val 64 := by rw [e3, hF, shr_eq, e2, e1]; rfl
  have bb : -2 ^ 57 ≤ base.val ∧ base.val ≤ 2 ^ 57 := by rw [vb, roundedUp]; omega
  refine Glaze.Runs.step ?_; step as ⟨t, e4⟩
  rw [hF, Int.shiftLeft_eq, bmod_small (by rw [abs_lt]; omega)] at e4
  have e5 := wsub128 c t (by rw [abs_lt]; omega)
  rw [e4, vb] at e5
  refine Glaze.Runs.step ?_
  step with Glaze.mul_spec' _ _ ((square_le (e5 ▸ rest_le c.val)).trans_lt (by norm_num)) as ⟨s, es⟩
  have l := loop _ s (Array.repeat 24#usize 0#u8) e5 es
  cases e : Glaze.Normal.round c.val f i with
  | none => rw [e] at l; rw [show nonce.Rounder.round_loop r d _ s _ = .div from l]; show _ = _; simp
  | some y =>
    rw [e] at l
    have b := abs_le.1 (Glaze.round_le e).1
    refine Glaze.Runs.some (spec_bind l ?_)
    rintro ⟨d1, z⟩ ⟨a, g⟩
    dsimp only at a g
    refine (spec_ok _).2 ⟨?_, g⟩
    have vr : (UScalar.hcast .I128 nonce.REACH).val = 224 := by rw [UScalar.hcast_val_eq, hR]; rfl
    have v1 := wadd128 base (UScalar.hcast .I128 z) (by rw [nat128, abs_lt]; omega)
    have v2 := wsub128 (core.num.I128.wrapping_add base (UScalar.hcast .I128 z)) (UScalar.hcast .I128 nonce.REACH) (by rw [v1, nat128, vr, abs_lt]; omega)
    show (IScalar.cast .I64 _).val = _
    rw [down64 _ (by rw [v2, v1, nat128, vr, abs_lt]; omega), v2, v1, nat128, vr]; omega

end Refine.GlazeJoined.Fast
