import Refine.Pingo.Proof.Draws.Round.Tries
/-! # Four tries side by side -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Refine.Glaze (Runs firstKept draws retry)
open _root_.Pingo.Squares (Vectors horner variance)
open _root_.Pingo.Relation (spin adjoint)
namespace Rn
open Rust.Scalar Sq

theorem LANES_val : stream.LANES.val = 4 := by simp [stream.LANES]
theorem b128 {x : ℤ} (h : -2 ^ 127 ≤ x) (h' : x < 2 ^ 127) : x.bmod (2 ^ 128) = x := Int.bmod_eq_of_le (by omega) (by omega)
theorem keep_get (k : Usize) (h : k.val < 22) : Array.index_usize round.KEEP k ⦃ v => (v.val : ℤ) = keepList[k.val]! ⦄ :=
  spec_mono (get_spec _ k h) fun v e => by
    have : ∀ k < 22, ((round.KEEP.val[k]!).val : ℤ) = keepList[k]! := by unfold round.KEEP; decide +kernel
    rw [e, this _ h]
theorem tail_le (k : ℕ) (x : ℤ) (h0 : 0 ≤ x) (h1 : x ≤ 2 ^ 80) : 0 ≤ horner (keepList.drop k) x 80 ∧ horner (keepList.drop k) x 80 < 2 ^ 81 := by
  have p : ∀ a ∈ keepList, 0 ≤ a := by decide +kernel
  have := horner_le (keepList.drop k) (fun a ha => p a (List.mem_of_mem_drop ha)) x h0 h1
  have s : (keepList.drop k).sum ≤ keepList.sum := (List.drop_sublist k _).sum_le_sum p
  have : keepList.sum < 2 ^ 81 := by decide +kernel
  omega
theorem shr128 (x : I128) (k : I32) (n : ℕ) (hk : k.val = n) (hn : n < 128) : x >>> k ⦃ r => r.val = x.val / 2 ^ n ⦄ := by
  step as ⟨r, e⟩
  rw [e, Int.shiftRight_eq_div_pow, show k.val.toNat = n by simp [hk]]; push_cast; rfl
theorem shl128 (x : I128) (k : I32) (n : ℕ) (hk : k.val = n) (hn : n < 128) (h : |x.val * 2 ^ n| < 2 ^ 127) :
    x <<< k ⦃ r => r.val = x.val * 2 ^ n ⦄ := by
  step as ⟨r, e⟩
  have := abs_lt.1 h
  rw [e, show k.val.toNat = n by simp [hk], Int.shiftLeft_eq]
  simp only [I128.size, I128.numBits, IScalarTy.numBits]
  exact b128 (by omega) (by omega)

theorem widen (x : I64) : (IScalar.cast .I128 x).val = x.val := by
  have : -2 ^ 63 ≤ x.val ∧ x.val < 2 ^ 63 := by scalar_tac
  rw [IScalar.cast_val_eq]; exact b64 this.1 this.2
theorem narrow (x : I128) (h : -2 ^ 63 ≤ x.val) (h' : x.val < 2 ^ 63) : (IScalar.cast .I64 x).val = x.val := by
  rw [IScalar.cast_val_eq]; exact b64 h h'
theorem keep_spec (y : Std.Array I64 4#usize) (f : Std.Array I128 4#usize) (hy : ∀ l < 4, |(y.val[l]!).val| ≤ 212)
    (hf : ∀ l < 4, -2 ^ 63 ≤ (f.val[l]!).val ∧ (f.val[l]!).val < 2 ^ 63) : round.keep y f ⦃ e => ∀ l < 4,
      ((e.val[l]!).val : ℤ) = horner keepList (arg (y.val[l]!).val (f.val[l]!).val) 80 ∧ (e.val[l]!).val < 2 ^ 81 ⦄ := by
  have am (l) (h : l < 4) := arg_mem (hy l h) (show |(f.val[l]!).val| ≤ 2 ^ 63 by have := hf l h; rw [abs_le]; omega)
  unfold round.keep
  simp only [lift, bind_tc_ok, core.iter.traits.iterator.Iterator.rev.trait_default, core.iter.traits.iterator.Iterator.rev.default]
  have len : round.KEEP.to_slice.len.val = 22 := by simp
  step as ⟨i1, e1⟩
  step with keep_get i1 (by omega) as ⟨i2, e2⟩
  have one : round.keep_loop0 ⟨0#usize, stream.LANES⟩ y f (Array.repeat 4#usize 0#u128) ⦃ x => ∀ l < 4,
      ((x.val[l]!).val : ℤ) = arg (y.val[l]!).val (f.val[l]!).val ⦄ := by
    unfold round.keep_loop0
    refine spec_mono (fill_loop _ (fun l (v : U128) => (v.val : ℤ) = arg (y.val[l]!).val (f.val[l]!).val) _ _ _ (by simp)
      (by simp [LANES_val]) ?_ ?_) fun x h l hl => h.1 l (by simp) (by rwa [LANES_val])
    · intro i it it' x _ hi e _ _
      rw [LANES_val] at hi
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := am i.val hi
      obtain ⟨f1, f2⟩ := hf i.val hi
      have := abs_le.1 a2
      simp only [round.keep_loop0.body, e, bind_tc_ok, lift]
      step with get_spec y i hi as ⟨a, ea⟩
      step with get_spec f i hi as ⟨b, eb⟩
      rw [← ea, ← eb] at a1 a2 a5 a6 this
      rw [← eb] at a3 a4 f1 f2
      generalize hy1 : IScalar.cast .I128 a = y1
      generalize hf1 : IScalar.cast .I128 (IScalar.cast .I64 b) = g
      have vy : y1.val = a.val := by rw [← hy1, widen]
      have vg : g.val = b.val := by rw [← hf1, widen, narrow b f1 f2]
      generalize hs : core.num.I128.wrapping_mul g g = s
      have vs : s.val = b.val * b.val := by rw [← hs, core.num.I128.wrapping_mul_val_eq, vg]; exact b128 (by omega) (by omega)
      have n : core.num.I128.wrapping_neg s ⦃ r => r.val = -s.val ⦄ := by
        simp only [core.num.I128.wrapping_neg, spec_ok]
        show (-s.bv).toInt = _
        rw [BitVec.toInt_neg]; exact b128 (by show _ ≤ -s.val; omega) (by show -s.val < _; omega)
      step with n as ⟨m, em⟩
      step with shr128 m 57#i32 57 rfl (by norm_num) as ⟨q, eq⟩
      generalize hp : core.num.I128.wrapping_mul y1 g = p
      have vp : p.val = a.val * b.val := by rw [← hp, core.num.I128.wrapping_mul_val_eq, vy, vg]; exact b128 (by omega) (by omega)
      step with shl128 p 8#i32 8 rfl (by norm_num) (by rw [vp, abs_lt]; omega) as ⟨p8, e8⟩
      step with shl128 897#i128 69#i32 69 rfl (by norm_num) (by simp) as ⟨c, ec⟩
      step with upd_spec x i _ hi as ⟨r, er⟩
      refine ⟨_, ?_, by rw [er]⟩
      rw [← ea, ← eb]
      have vc : c.val = 897 * 2 ^ 69 := ec
      rw [IScalar.hcast_val_eq, core.num.I128.wrapping_add_val_eq, core.num.I128.wrapping_add_val_eq, e8, eq, em, vs, vp, vc]
      show ((Int.bmod (Int.bmod _ (2 ^ 128) + _) (2 ^ 128) % 2 ^ 128).toNat : ℤ) = _
      rw [b128 (x := a.val * b.val * 2 ^ 8 + -(b.val * b.val) / 2 ^ 57) (by omega) (by omega), ← a1, b128 (by omega) (by omega)]; omega
    · intro it it' x e
      simp only [round.keep_loop0.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  step with one as ⟨x, hx⟩
  step as ⟨i4, e4⟩
  have v4 : i4.val = 21 := by omega
  unfold round.keep_loop1
  refine Glaze.Rotation.down_loop _ (fun k (e : Std.Array U128 4#usize) => ∀ l < 4,
    ((e.val[l]!).val : ℤ) = horner (keepList.drop k) (arg (y.val[l]!).val (f.val[l]!).val) 80) _ _ _ ?_ ?_ ?_
  · intro l hl
    rw [rep_get _ _ hl, e2, v4, show i1.val = 21 by omega]; simp [keepList, horner]
  · intro k it it' e hk en h
    simp only [round.keep_loop1.body, en, bind_tc_ok]
    have two : round.keep_loop1_loop0 ⟨0#usize, stream.LANES⟩ x e k ⦃ r => ∀ l < 4,
        ((r.val[l]!).val : ℤ) = horner (keepList.drop k.val) (arg (y.val[l]!).val (f.val[l]!).val) 80 ⦄ := by
      unfold round.keep_loop1_loop0
      refine spec_mono (fill_loop _ (fun l (v : U128) => (v.val : ℤ) = horner (keepList.drop k.val) (arg (y.val[l]!).val (f.val[l]!).val) 80)
        _ _ _ (by simp) (by simp [LANES_val]) ?_ ?_) fun x h l hl => h.1 l (by simp) (by rwa [LANES_val])
      · intro i it it' z _ hi en _ hz
        rw [LANES_val] at hi
        obtain ⟨-, -, -, -, a5, a6⟩ := am i.val hi
        have t1 := tail_le (k.val + 1) _ a5 a6.le
        have t2 := tail_le k.val _ a5 a6.le
        simp only [round.keep_loop1_loop0.body, en, bind_tc_ok, lift]
        step with keep_get k (by omega) as ⟨c, ec⟩
        step with get_spec z i hi as ⟨a, ea⟩
        step with get_spec x i hi as ⟨b, eb⟩
        have va := h i.val hi
        have vb := hx i.val hi
        rw [← hz i.val (.inr le_rfl), ← ea] at va
        rw [← eb] at vb
        step with mul_spec a b (by omega) (by omega) as ⟨m, em⟩
        step with upd_spec z i _ hi as ⟨r, er⟩
        refine ⟨_, ?_, by rw [er]⟩
        have d : keepList.drop k.val = keepList[k.val]! :: keepList.drop (k.val + 1) := by
          have : k.val < keepList.length := by show _ < 22; omega
          rw [getElem!_pos keepList k.val this]; exact List.drop_eq_getElem_cons this
        have s : horner (keepList.drop k.val) (arg (y.val[i.val]!).val (f.val[i.val]!).val) 80 = c.val + m.val := by
          rw [d, em, ← ec]; push_cast; rw [va, vb]; rfl
        rw [s] at t2
        rw [core.num.U128.wrapping_add_val_eq, size_eq, s]
        show (((c.val + m.val) % 2 ^ 128 : ℕ) : ℤ) = _
        omega
      · intro it it' x e
        simp only [round.keep_loop1_loop0.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
    step with two as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · intro it it' e en h
    simp only [round.keep_loop1.body, en, bind_tc_ok]
    refine ⟨_, rfl, fun l hl => ⟨h l hl, ?_⟩⟩
    obtain ⟨-, -, -, -, a5, a6⟩ := am l hl
    have := tail_le 0 _ a5 a6.le
    have := h l hl
    omega

/-- One try at the centre c, on a word for the table and a coin. -/
def tryVal (c : ℤ) (u coin : ℕ) : Option ℤ :=
  (tab u).bind fun y => if (coin : ℝ) < 2 ^ 80 * Scores.keepOf c y then some ((c + 2 ^ 63) / 2 ^ 64 + y) else none
theorem join64 (a b : U64) (x : U128) (hx : x.val = a.val * 2 ^ 64) : (x ||| UScalar.cast .U128 b).val = a.val * 2 ^ 64 + b.val := by
  have hb : b.val < 2 ^ 64 := b.hBounds
  rw [UScalar.val_or, hx, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by show _ < 2 ^ 128; omega), Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hb]
theorem shl64 (a : U128) (h : a.val < 2 ^ 64) : a <<< 64#i32 ⦃ r => r.val = a.val * 2 ^ 64 ⦄ := by
  step as ⟨r, e⟩
  rw [e, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; exact Nat.mod_eq_of_lt (by omega)

theorem tries_spec {x} (hx : IsRounder x) (c : Std.Array I128 4#usize) (w : Slice Lanes) (coins : Std.Array U128 4#usize) (lw : w.length = 2)
    (bc : ∀ l < 4, |(c.val[l]!).val| < 2 ^ 110) (bk : ∀ l < 4, (coins.val[l]!).val < 2 ^ 80) : round.Rounder.tries x c w coins ⦃ z kept => ∀ l < 4,
      (if kept.val[l]! then some (z.val[l]!).val else none) =
        tryVal (c.val[l]!).val (((w.val[0]!).val[l]!).val * 2 ^ 64 + ((w.val[1]!).val[l]!).val) (coins.val[l]!).val ∧
      |(z.val[l]!).val - ((c.val[l]!).val + 2 ^ 63) / 2 ^ 64| ≤ 212 ⦄ := by
  unfold round.Rounder.tries
  let u (l : ℕ) := ((w.val[0]!).val[l]!).val * 2 ^ 64 + ((w.val[1]!).val[l]!).val
  let P (l : ℕ) (y z : I64) (f : I128) (m : U64) := |y.val| ≤ 212 ∧ Mask m (tab (u l)).isSome ∧ (∀ t ∈ tab (u l), y.val = t) ∧
    f.val = (c.val[l]!).val - ((c.val[l]!).val + 2 ^ 63) / 2 ^ 64 * 2 ^ 64 ∧ z.val = ((c.val[l]!).val + 2 ^ 63) / 2 ^ 64 + y.val
  have one : round.Rounder.tries_loop0 ⟨0#usize, stream.LANES⟩ x c w (Array.repeat 4#usize 0#i64) (Array.repeat 4#usize 0#i64)
      (Array.repeat 4#usize 0#i128) (Array.repeat 4#usize 0#u64) ⦃ y z f m => ∀ l < 4, P l y.val[l]! z.val[l]! f.val[l]! m.val[l]! ⦄ := by
    unfold round.Rounder.tries_loop0
    refine index_loop _ (fun k (s : Std.Array I64 4#usize × Std.Array I64 4#usize × Std.Array I128 4#usize × Std.Array U64 4#usize) =>
      ∀ l < k, P l s.1.val[l]! s.2.1.val[l]! s.2.2.1.val[l]! s.2.2.2.val[l]!) _ _ _ _ (by simp) (fun l h => absurd h (Nat.not_lt_zero _)) ?_ ?_
    · rintro i it it' ⟨y, z, f, m⟩ hi e h
      rw [LANES_val] at hi
      have := abs_lt.1 (bc i.val hi)
      simp only [round.Rounder.tries_loop0.body, e, bind_tc_ok, lift]
      step with get_spec c i hi as ⟨a, ea⟩
      rw [← ea] at this
      step with shl128 1#i128 63#i32 63 rfl (by norm_num) (by simp) as ⟨h63, e63⟩
      have v63 : h63.val = 2 ^ 63 := by simpa using e63
      generalize hs : core.num.I128.wrapping_add a h63 = s
      have vs : s.val = a.val + 2 ^ 63 := by rw [← hs, core.num.I128.wrapping_add_val_eq, v63]; exact b128 (by omega) (by omega)
      step with shr128 s 64#i32 64 rfl (by norm_num) as ⟨base, eb⟩
      rw [vs] at eb
      step with get_spec c i hi as ⟨a', ea'⟩
      step with shl128 base 64#i32 64 rfl (by norm_num) (by rw [abs_lt]; omega) as ⟨b64', e64⟩
      step with upd_spec f i _ hi as ⟨f', ef⟩
      step as ⟨w0, e0⟩
      step with get_spec w0 i hi as ⟨p, ep⟩
      step with shl64 (UScalar.cast .U128 p) (by rw [UScalar.cast_val_eq]; have : p.val < 2 ^ 64 := p.hBounds; exact (Nat.mod_le _ _).trans_lt this) as ⟨p8, e8⟩
      step as ⟨w1, e1⟩
      step with get_spec w1 i hi as ⟨q, eq⟩
      have vu : (p8 ||| UScalar.cast .U128 q).val = u i.val := by
        have : p.val < 2 ^ 64 := p.hBounds
        rw [join64 p q p8 (by rw [e8, UScalar.cast_val_eq, Nat.mod_eq_of_lt (by show _ < 2 ^ 128; omega)]), ep, eq, e0, e1]
        simp only [u]; rw [getElem!_pos w.val 0 (by scalar_tac), getElem!_pos w.val 1 (by scalar_tac)]
      step with value_spec hx (p8 ||| UScalar.cast .U128 q) as ⟨v, mk, g1, g2, g3⟩
      rw [vu] at g2 g3
      step with upd_spec y i _ hi as ⟨y', ey⟩
      step with upd_spec m i _ hi as ⟨m', em⟩
      step with get_spec y' i hi as ⟨v', ev⟩
      step with upd_spec z i _ hi as ⟨z', ez⟩
      rw [ey, set_get _ _ _ _ hi, if_pos rfl] at ev
      refine ⟨_, rfl, fun l hl => ?_⟩
      dsimp only
      rw [ey, ez, ef, em, set_get _ _ _ _ hi, set_get _ _ _ _ hi, set_get _ _ _ _ hi, set_get _ _ _ _ hi]
      by_cases d : l = i.val
      · subst d
        simp only [if_true]
        have := abs_le.1 g1
        refine ⟨g1, g2, g3, ?_, ?_⟩
        · rw [core.num.I128.wrapping_sub_val_eq, e64, eb, ea', ← ea]; exact b128 (by omega) (by omega)
        · rw [core.num.I64.wrapping_add_val_eq, narrow base (by omega) (by omega), ev, eb, ← ea]
          exact b64 (by omega) (by omega)
      · simp only [d, Ne.symm d, if_false]; exact h l (by omega)
    · rintro it it' ⟨y, z, f, m⟩ e h
      simp only [round.Rounder.tries_loop0.body, e, bind_tc_ok]
      rw [LANES_val] at h
      exact ⟨_, rfl, h⟩
  step with one as ⟨y, z, f, m, h⟩
  step with keep_spec y f (fun l hl => (h l hl).1) (fun l hl => by rw [(h l hl).2.2.2.1]; omega) as ⟨ch, hc⟩
  have two : round.Rounder.tries_loop1 ⟨0#usize, stream.LANES⟩ coins m ch (Array.repeat 4#usize false) ⦃ k => ∀ l < 4,
      (k.val[l]! = true ↔ (coins.val[l]!).val < (ch.val[l]!).val ∧ (tab (u l)).isSome) ⦄ := by
    unfold round.Rounder.tries_loop1
    refine spec_mono (fill_loop _ (fun l (v : Bool) => (v = true ↔ (coins.val[l]!).val < (ch.val[l]!).val ∧ (tab (u l)).isSome)) _ _ _ (by simp)
      (by simp [LANES_val]) ?_ ?_) fun x h l hl => h.1 l (by simp) (by rwa [LANES_val])
    · intro i it it' k _ hi e _ _
      rw [LANES_val] at hi
      simp only [round.Rounder.tries_loop1.body, e, bind_tc_ok, lift, ct.open]
      step with get_spec coins i hi as ⟨a, ea⟩
      step with get_spec ch i hi as ⟨b, eb⟩
      step as ⟨t, et⟩
      step with get_spec m i hi as ⟨n, en⟩
      step with upd_spec k i _ hi as ⟨r, er⟩
      refine ⟨_, ?_, by rw [er]⟩
      have b1 := bk i.val hi
      have b2 := (hc i.val hi).2
      have mk := ((h i.val hi).2.1).and_right (UScalar.cast .U64 t)
      rw [← ea] at b1; rw [← eb] at b2; rw [← en] at mk
      rw [core.num.U128.wrapping_sub_val_eq, size_eq, Nat.shiftRight_eq_div_pow] at et
      have vt : t.val = if a.val < b.val then 1 else 0 := by
        rw [et]; show (_ + (2 ^ 128 - _)) % 2 ^ 128 / _ = _; split <;> omega
      rw [← ea, ← eb, bne_iff_ne, Ne, UScalar.eq_equiv, mk, UScalar.cast_val_eq, vt]
      change ¬ (if (tab (u i.val)).isSome = true then _ else 0) = 0 ↔ _
      generalize (tab (u i.val)).isSome = s
      by_cases c1 : a.val < b.val <;> cases s <;> simp [c1]
    · intro it it' x e
      simp only [round.Rounder.tries_loop1.body, e, bind_tc_ok]; exact (spec_ok _).2 rfl
  step with two as ⟨k, hk⟩
  intro l hl
  obtain ⟨g1, -, g3, g4, g5⟩ := h l hl
  refine ⟨?_, by rw [g5, add_sub_cancel_left]; exact g1⟩
  have e := hk l hl
  show _ = tryVal _ (u l) _
  unfold tryVal
  cases ht : tab (u l) with
  | none => rw [if_neg (by rw [e, ht]; simp)]; rfl
  | some t =>
    have := g3 t ht
    rw [Option.bind_some, g5, this]
    exact if_congr (by rw [keepOf_iff, ← g4, ← this, ← (hc l hl).1, e, ht]; simp) rfl rfl
end Rn

end Refine.Pingo
