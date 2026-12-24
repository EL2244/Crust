import Refine.PingoHelped.Proof.Dealt.Own.Rows
import Refine.Pingo.Proof.Draws.Joined
import Refine.Pingo.Proof.Steering.Read
/-! # An attempt on dealt masks -/
noncomputable section
namespace Refine.PingoHelped.Far
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open glaze_helped
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow Runs two)
open Finset Dealt Sq

theorem limb_spec : dealt.attempt.LIMB ⦃ x => x.val = 2 ^ 17 - 1 ⦄ := by
  have : dealt.attempt.LIMB_BITS.val = 17 := by simp [dealt.attempt.LIMB_BITS]
  unfold dealt.attempt.LIMB
  step as ⟨i, hi⟩
  have : i.val = 2 ^ 17 := by rw [hi, this]; simp [U32.size, U32.numBits, Nat.shiftLeft_eq]
  step as ⟨j, hj⟩
  omega
theorem and_limb (a m : U32) (h : m.val = 2 ^ 17 - 1) : (a &&& m).val = a.val % 2 ^ 17 := by
  rw [UScalar.val_and, h, Nat.and_two_pow_sub_one_eq_mod]

theorem limits_spec : dealt.attempt.LIMITS ⦃ a => ∀ t : Fin 2, ∀ l < 16, (((a.val[t.val]!).val[l]!).val : ℤ) = limit t l ⦄ := by
  have bits : dealt.attempt.LIMB_BITS.val = 17 := by simp [dealt.attempt.LIMB_BITS]
  have st : ∀ j < 16, Scores.start j ≤ 2 ^ 32 := by decide
  unfold dealt.attempt.LIMITS dealt.attempt.limits
  have key : dealt.attempt.limits_loop (Array.repeat 2#usize (Array.repeat 16#usize 2#u32)) 0#usize ⦃ a => ∀ l < 16,
      ((a.val[0]!).val[l]!).val = (if l < 13 then Scores.start l / 2 ^ 15 else 2) ∧ ((a.val[1]!).val[l]!).val = if l < 13 then 2 ^ 17 else 2 ⦄ := by
    unfold dealt.attempt.limits_loop
    apply loop.spec_decr_nat (measure := fun x => 13 - x.2.val) (inv := fun x => x.2.val ≤ 13 ∧ ∀ l < 16,
      ((x.1.val[0]!).val[l]!).val = (if l < x.2.val then Scores.start l / 2 ^ 15 else 2) ∧ ((x.1.val[1]!).val[l]!).val = if l < x.2.val then 2 ^ 17 else 2)
    · rintro ⟨o, l⟩ ⟨h1, h2⟩
      dsimp only at h1 h2
      simp only [dealt.attempt.limits_loop.body, lift, bind_tc_ok]
      split
      · have hl : l.val < 13 := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨x, hx⟩
        have vx : x.val = Scores.start l.val := by rw [← ha l.val (by omega), hx, getElem!_pos _ _ (by simp; omega)]
        have := st l.val (by omega)
        step as ⟨y, hy⟩
        have vy : (UScalar.cast .U32 y).val = Scores.start l.val / 2 ^ 15 := by
          rw [UScalar.cast_val_eq, hy, vx, Nat.shiftRight_eq_div_pow]; exact Nat.mod_eq_of_lt (by show _ < 2 ^ 32; omega)
        step as ⟨a1, b1, e1, f1⟩
        step as ⟨a2, e2⟩
        step as ⟨a3, b3, e3, f3⟩
        step as ⟨z, hz⟩
        have vz : z.val = 2 ^ 17 := by rw [hz, bits]; simp [U32.size, U32.numBits, Nat.shiftLeft_eq]
        step as ⟨a4, e4⟩
        step as ⟨l1, e5⟩
        refine ⟨by omega, fun k hk => ?_, by omega⟩
        obtain ⟨p0, p1, ep⟩ := List.length_eq_two.1 (show o.val.length = 2 from o.property)
        have g := h2 k hk
        simp only [f3, e4, e3, f1, e2, e1, Array.set_val_eq, ep, e5] at g ⊢
        by_cases c : k = l.val
        · subst c
          have l0 : l.val < p0.val.length := by rw [show p0.val.length = 16 from p0.property]; omega
          have l1 : l.val < p1.val.length := by rw [show p1.val.length = 16 from p1.property]; omega
          simp [List.getElem?_set_self l0, List.getElem?_set_self l1, vy, vz]
        · have : (k < l.val + 1) = (k < l.val) := by apply propext; omega
          simp only [this]
          simpa [List.getElem?_set_ne (Ne.symm c)] using g
      · refine (spec_ok _).2 fun k hk => ?_
        have : l.val = 13 := by scalar_tac
        exact this ▸ h2 k hk
    · refine ⟨by simp, fun l hl => ?_⟩
      interval_cases l <;> exact ⟨rfl, rfl⟩
  step with key as ⟨o, h⟩
  step as ⟨a1, b1, e1, f1⟩
  step as ⟨x, hx⟩
  have vx : x.val = 2 ^ 16 := by rw [hx]; simp [U32.size, U32.numBits, Nat.shiftLeft_eq]
  step as ⟨a2, e2⟩
  step as ⟨a3, b3, e3, f3⟩
  step as ⟨y, hy⟩
  have vy : y.val = 2 ^ 10 := by rw [hy]; simp [U32.size, U32.numBits, Nat.shiftLeft_eq]
  step as ⟨a4, e4⟩
  obtain ⟨p0, p1, ep⟩ := List.length_eq_two.1 (show o.val.length = 2 from o.property)
  intro t l hl
  have g := h l hl
  simp only [f3, e4, e3, f1, e2, e1, Array.set_val_eq, ep] at g ⊢
  have l1 : p1.val.length = 16 := p1.property
  fin_cases t
  · simp only [List.getElem!_cons_zero] at g
    simp only [limit]
    have : (l ≤ 12) = (l < 13) := by apply propext; omega
    have g1 := g.1
    simp only [List.getElem!_eq_getElem?_getD] at g1
    simp [this, g1]
  · have g2 := g.2
    simp only [limit]
    by_cases c13 : l = 13
    · subst c13; simp [vx, l1]
    by_cases c14 : l = 14
    · subst c14; simp [vy, l1]
    have e : ((p1.val.set 13 x).set 14 y)[l]! = p1.val[l]! := by
      simp [List.getElem?_set_ne (Ne.symm c13), List.getElem?_set_ne (Ne.symm c14)]
    simp only [List.getElem!_cons_succ, List.getElem!_cons_zero] at g2
    have : (((p1.val.set 13 x).set 14 y)[l]!).val = if l < 13 then 2 ^ 17 else 2 := by rw [e, g2]
    by_cases c : l < 13
    · simp [show l ≤ 12 by omega] at this ⊢; simp [c] at this; exact_mod_cast this
    · obtain rfl : l = 15 := by omega
      simp at this ⊢; exact_mod_cast this

theorem shell_spec (u σ) : dealt.attempt.shell u σ ⦃ l => l.val = shellOf (nats u.val) (nats σ.val) ∧ l.val < 16 ⦄ := by
  have S := SHELLS_val
  have lm : ∀ t : Fin 2, ∀ j < 16, limit t j ≤ 2 ^ 17 := by decide
  obtain ⟨u0, u1, eu⟩ := List.length_eq_two.1 (show u.val.length = 2 from u.property)
  obtain ⟨s0, s1, es⟩ := List.length_eq_two.1 (show σ.val.length = 2 from σ.property)
  unfold dealt.attempt.shell
  simp only [lift, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step with limb_spec as ⟨m, hm⟩
  step as ⟨c, hc⟩
  step as ⟨d, hd⟩
  step with limb_spec as ⟨m', hm'⟩
  have w (x y : U32) (m : U32) (h : m.val = 2 ^ 17 - 1) : (core.num.U32.wrapping_add x y &&& m).val = (x.val + y.val) % 2 ^ 17 := by
    rw [and_limb _ _ h, core.num.U32.wrapping_add_val_eq, Scalar.size_eq]; exact Nat.mod_mod_of_dvd _ (by decide)
  have v1 := w a b m hm
  have v2 := w c d m' hm'
  generalize core.num.U32.wrapping_add a b &&& m = one at v1
  generalize core.num.U32.wrapping_add c d &&& m' = two at v2
  let In (j : ℕ) : Prop := (one.val : ℤ) < limit 0 j ∧ (two.val : ℤ) < limit 1 j
  have key : dealt.attempt.shell_loop ⟨1#usize, params.SHELLS⟩ one two 0#u64 ⦃ l => l.val = #{j ∈ Ico 1 16 | In j} ⦄ := by
    unfold dealt.attempt.shell_loop
    refine index_loop _ (fun k (l : U64) => 1 ≤ k ∧ l.val = #{j ∈ Ico 1 k | In j}) _ _ _ _ (by simp [S]) ⟨by simp, by simp⟩ ?_ ?_
    · intro i it it' l hi e ⟨h1, hl⟩
      have le : l.val ≤ i.val := hl ▸ (card_filter_le _ _).trans (by simp)
      have hi : i.val < 16 := by omega
      simp only [dealt.attempt.shell_loop.body, e, bind_tc_ok, lift]
      have up (x : U32) : (UScalar.cast .U64 x).val = x.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt_trans x.bv.isLt (by decide))
      step with limits_spec as ⟨A, hA⟩
      step as ⟨r0, e0⟩
      step as ⟨x0, f0⟩
      have g0 : (x0.val : ℤ) = limit 0 i.val := by
        rw [← hA 0 _ hi, f0, e0, getElem!_pos A.val _ (by simp), getElem!_pos _ _ (by simp; omega)]; rfl
      have := lm 0 _ hi
      step with La.below_spec (UScalar.cast .U64 one) (UScalar.cast .U64 x0) (by rw [up]; omega) (by rw [up]; omega) as ⟨m0, n0⟩
      step with limits_spec as ⟨A', hA'⟩
      step as ⟨r1, e1⟩
      step as ⟨x1, f1⟩
      have g1 : (x1.val : ℤ) = limit 1 i.val := by
        rw [← hA' 1 _ hi, f1, e1, getElem!_pos A'.val _ (by simp), getElem!_pos _ _ (by simp; omega)]; rfl
      have := lm 1 _ hi
      step with La.below_spec (UScalar.cast .U64 two) (UScalar.cast .U64 x1) (by rw [up]; omega) (by rw [up]; omega) as ⟨m1, n1⟩
      refine ⟨_, rfl, by omega, ?_⟩
      rw [core.num.U64.wrapping_add_val_eq, Scalar.size_eq, UScalar.val_and, UScalar.val_and, n0, n1, up, up, up, up,
        ← insert_Ico_right_eq_Ico_add_one h1, filter_insert]
      by_cases c : In i.val
      · rw [if_pos c, if_pos (by have := c.1; omega), if_pos (by have := c.2; omega), card_insert_of_notMem (by simp), ← hl]
        exact Nat.mod_eq_of_lt (by show l.val + 1 < 2 ^ 64; omega)
      · rw [if_neg c, ← hl]
        have : ((if one.val < x0.val then 2 ^ 64 - 1 else 0) &&& (if two.val < x1.val then 2 ^ 64 - 1 else 0)) &&& (1#u64).val = 0 := by
          split_ifs with c0 c1
          · exact absurd ⟨by omega, by omega⟩ c
          all_goals simp
        rw [this]
        exact Nat.mod_eq_of_lt (by show l.val + 0 < 2 ^ 64; omega)
    · intro it it' l e ⟨_, hl⟩
      simp only [dealt.attempt.shell_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [hl, S]⟩
  step with key as ⟨l, hl⟩
  have le : l.val ≤ 15 := hl ▸ (card_filter_le _ _).trans (by simp)
  have cl : (UScalar.cast .Usize l).val = l.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt le (by cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]))
  refine ⟨?_, by omega⟩
  rw [cl, hl, shellOf, show Icc 1 15 = Ico 1 16 from (Ico_add_one_right_eq_Icc 1 15).symm]
  refine congrArg card (filter_congr fun j _ => ?_)
  simp only [Fin.forall_fin_two, v1, v2, ha, hb, hc, hd, eu, es, nats]
  simp

theorem rank_spec (l : Usize) (hl : l.val < 16) :
    dealt.attempt.draw_loop ⟨0#usize, params.SHELLS⟩ l 0#u64 ⦃ r => r.val = Scores.start l.val - 1 ⦄ := by
  have S := SHELLS_val
  have st : ∀ j < 16, 1 ≤ Scores.start j ∧ Scores.start j ≤ 2 ^ 32 := by decide
  unfold dealt.attempt.draw_loop
  refine index_loop _ (fun k (r : U64) => r.val = if l.val < k then Scores.start l.val - 1 else 0) _ _ _ _ (by simp [S]) (by simp) ?_ ?_
  · intro i it it' r hi e h
    have hi : i.val < 16 := by omega
    simp only [dealt.attempt.draw_loop.body, e, bind_tc_ok, lift, core.hint.black_box]
    have mask : ∀ a < 16, ∀ b < 16, ∀ x : I64, x.val = (a ^^^ b : ℕ) → core.num.I64.wrapping_neg x ⦃ y => ((x ||| y) >>> 63#i32) ⦃ z =>
        (IScalar.hcast .U64 (~~~ z)).val = if a = b then 2 ^ 64 - 1 else 0 ⦄ ⦄ := by
      intro a ha b hb x hx
      have n : a ^^^ b < 16 := Nat.xor_lt_two_pow (n := 4) ha hb
      have z : (a = b) = (a ^^^ b = 0) := by simp
      simp only [z]
      generalize a ^^^ b = n0 at n hx
      obtain rfl : x = ⟨BitVec.ofNat 64 n0⟩ := IScalar.eq_of_val_eq (by rw [hx]; interval_cases n0 <;> rfl)
      interval_cases n0 <;> exact (spec_ok _).2 ((spec_ok _).2 rfl)
    have vo : (UScalar.hcast .I64 (l ^^^ i)).val = (l.val ^^^ i.val : ℕ) := by
      have n : l.val ^^^ i.val < 16 := Nat.xor_lt_two_pow (n := 4) hl hi
      rw [UScalar.hcast_val_eq, UScalar.val_xor]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
    refine spec_bind (mask _ hl _ hi _ vo) fun y hy => spec_bind hy fun z hz => ?_
    step as ⟨a, ha⟩
    step as ⟨x, hx⟩
    have vx : x.val = Scores.start i.val := by rw [← ha i.val (by omega), hx, getElem!_pos _ _ (by simp; omega)]
    have := st i.val hi
    step as ⟨y1, hy1⟩
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, UScalar.val_and, hz, h, hy1, vx]
    by_cases c : l.val = i.val
    · rw [if_pos c, if_neg (by omega), if_pos (by omega), c, Nat.zero_or, Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_eq_of_lt (by show _ - 1 < _; omega)
    · rw [if_neg c, Nat.zero_and, Nat.or_zero]
      have : (l.val < i.val + 1) = (l.val < i.val) := by apply propext; omega
      simp only [this]
  · intro it it' r e h
    simp only [dealt.attempt.draw_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h, if_pos (by omega)]⟩

theorem latents : Dealt.Latents := by
  intro hw d f i x w hat T hd hx hh hs hT l
  have st : ∀ j < 16, 1 ≤ Scores.start j ∧ Scores.start j ≤ 2 ^ 32 ∧ Scores.shell (Scores.rank (Scores.start j - 1) 0) = j ∧
    0 ≤ Squares.least j ∧ Scores.ends j ≤ 2 ^ 17 := by decide
  unfold dealt.attempt.draw
  refine Runs.step (spec_mono (shell_spec _ _) fun n ⟨hn, n16⟩ => ?_)
  refine Runs.step (spec_mono (rank_spec n n16) fun r hr => ?_)
  have hn : n.val = l := hn
  have l16 : l < 16 := hn ▸ n16
  clear_value l
  obtain ⟨s1, s2, s3, s4, s5⟩ := st l l16
  have vr : (r.val : ℤ) = Scores.start l - 1 := by rw [hr, hn]; omega
  have := Refine.Pingo.latents hw d f i { x.base with u := r } w.rotation hat T hd hx hh (by show r.val < _; omega) (by omega) hT
  rw [hs] at this
  simp only [vr, Nat.cast_zero] at this
  rw [← Option.map_id_apply (x := latentAt _ _ _ _ _ _)]
  refine Runs.map this ?_
  rintro ⟨l1, d1⟩ y hy ⟨a1, a2, a3, a4, a5⟩
  have e : y.1.1 = l := by 
    unfold latentAt at hy
    obtain ⟨z, -, e⟩ := Option.map_eq_some_iff.1 hy
    rw [← e]; exact s3
  rw [e] at a3 a4
  exact (spec_ok _).2 ⟨a1, e, l16, a2, ⟨r, vr, rfl⟩, by show |y.1.2.1| < _; rw [abs_lt]; omega, a5⟩

theorem fixes : Dealt.Fixes := by
  intro _ hw d f i hd
  unfold dealt.attempt.fix fixOf
  refine Runs.map (Refine.Pingo.fixes hw d f i hd) ?_
  rintro ⟨x, d1⟩ y - ⟨h1, h2, h3, h4, h5⟩
  dsimp only at h1 h2 ⊢
  simp only [uncurry_apply_pair]
  step as ⟨s, back, e1, e2⟩
  have ls : s.length = 6 := by rw [Slice.length, e1]; simp
  step with Glaze.fill_spec d1 s h2 as ⟨d2, s1, g1, g2, g3⟩
  rw [ls] at g1 g2 g3
  have eb : (back s1).val = s1.val := by rw [e2]; exact Glaze.back_val _ _ g1
  generalize back s1 = b at eb
  have key : dealt.attempt.fix_loop ⟨0#usize, 2#usize⟩ (Array.repeat 2#usize 0#u32) b ⦃ a => ∀ t < 2, (a.val[t]!).val =
      ((b.val[3 * t]!).val + 256 * (b.val[3 * t + 1]!).val + 65536 * (b.val[3 * t + 2]!).val) % 2 ^ 17 ⦄ := by
    unfold dealt.attempt.fix_loop
    refine index_loop _ (fun k (a : Std.Array U32 2#usize) => ∀ t < k, (a.val[t]!).val =
      ((b.val[3 * t]!).val + 256 * (b.val[3 * t + 1]!).val + 65536 * (b.val[3 * t + 2]!).val) % 2 ^ 17) _ _ _ _ (by simp) (by simp) ?_ ?_
    · intro t it it' a ht e h
      have ht : t.val < 2 := ht
      have up (x : U8) : (UScalar.cast .U32 x).val = x.val := by
        rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (lt_trans x.bv.isLt (by decide))
      simp only [dealt.attempt.fix_loop.body, e, bind_tc_ok, lift]
      step as ⟨i0, f0⟩
      step with get_spec b i0 (by simp; omega) as ⟨x0, v0⟩
      step as ⟨i1, f1⟩
      step as ⟨i2, f2⟩
      step with get_spec b i2 (by simp; omega) as ⟨x1, v1⟩
      step as ⟨y1, w1⟩
      step as ⟨i3, f3⟩
      step as ⟨i4, f4⟩
      step with get_spec b i4 (by simp; omega) as ⟨x2, v2⟩
      step as ⟨y2, w2⟩
      step with limb_spec as ⟨m, hm⟩
      step with upd_spec a t _ (by simpa using ht) as ⟨a1, ea⟩
      refine ⟨_, rfl, fun k hk => ?_⟩
      rw [ea, Sq.set_get _ _ _ _ (by simpa using ht)]
      split_ifs with c
      · have b0 := x0.bv.isLt; have b1 := x1.bv.isLt; have b2 := x2.bv.isLt
        have b0 : x0.val < 256 := b0
        have b1 : x1.val < 256 := b1
        have b2 : x2.val < 256 := b2
        have z1 : y1.val = 2 ^ 8 * x1.val := by rw [w1, up, Nat.shiftLeft_eq]; simp only [U32.size, U32.numBits]; norm_num; omega
        have z2 : y2.val = 2 ^ 16 * x2.val := by rw [w2, up, Nat.shiftLeft_eq]; simp only [U32.size, U32.numBits]; norm_num; omega
        rw [and_limb _ _ hm, UScalar.val_or, UScalar.val_or, up, z1, z2, Nat.or_comm x0.val, ← Nat.two_pow_add_eq_or_of_lt (by omega),
          Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega), c, show 3 * t.val = i0.val by omega, show i0.val + 1 = i2.val by omega,
          show i0.val + 2 = i4.val by omega, ← v0, ← v1, ← v2]
        congr 1; omega
      · exact h k (by omega)
    · intro it it' a e h
      simp only [dealt.attempt.fix_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, h⟩
  step with key as ⟨a, ha⟩
  obtain ⟨z, ez⟩ := Mldsa.array_zeroize_returns (glaze_helped.zeroize.Zeroize.Blanket glaze_helped.U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) b
  rw [ez]
  simp only [bind_tc_ok, spec_ok]
  obtain ⟨u0, u1, eu⟩ := List.length_eq_two.1 (show a.val.length = 2 from a.property)
  have a0 := ha 0 (by omega)
  have a1 := ha 1 (by omega)
  obtain ⟨c0, c1, c2, c3, c4, c5, ec⟩ : ∃ c0 c1 c2 c3 c4 c5, b.val = [c0, c1, c2, c3, c4, c5] := by
    have : b.val.length = 6 := b.property
    match hb : b.val, this with
    | [c0, c1, c2, c3, c4, c5], _ => exact ⟨_, _, _, _, _, _, rfl⟩
  rw [← eb, ec] at g2
  simp only [eu, ec] at a0 a1
  have r6 : read f y.2 6 = read f y.2 3 ++ read f (y.2 + 3) 3 := by simp [Mldsa.read, Nat.add_assoc]
  rw [r6] at g2
  obtain ⟨q0, q1⟩ := List.append_inj (s₁ := bytes [c0, c1, c2]) (t₁ := bytes [c3, c4, c5]) g2 (by simp [Mldsa.read])
  refine ⟨⟨h1, ?_⟩, g3, h3, fun v hv => ?_, fun v hv => ?_⟩
  · rw [eu, ← q0, ← q1]
    simp only [nats, List.map, bytes, number, byte, Nat.ofDigits] at a0 a1 ⊢
    simp at a0 a1 ⊢
    omega
  · obtain ⟨t, e⟩ := Refine.Pingo.Dr.mem_of h1.2.1 hv; exact e ▸ h4 t
  · rw [eu] at hv
    simp at hv a0 a1
    rcases hv with rfl | rfl <;> omega

theorem twists : Dealt.Twists := by
  intro _ hp hw tr b k p f
  have hx := laws hw
  have nm : Named (Rust.toStr "pingo/twist") "pingo/twist" := ⟨(toStr_bytes _ (by decide)).trans (by decide), by decide, by decide⟩
  have tl : tr.val.length = 64 := tr.property
  unfold dealt.attempt.twist
  simp only [lift, bind_tc_ok]
  refine Glaze.Runs.step ?_; step as ⟨s1, e1, l1⟩
  refine Glaze.Runs.step ?_; step as ⟨s2, e2⟩
  refine Glaze.Runs.step ?_; step as ⟨s3, b3, e3, l3⟩
  refine Glaze.Runs.step ?_; step as ⟨s4, e4, l4⟩
  refine Glaze.Runs.step ?_; step as ⟨s5, e5⟩
  refine Glaze.Runs.step ?_; step as ⟨s6, b6, e6, l6⟩
  refine Glaze.Runs.step ?_; step as ⟨a, ea⟩
  refine Glaze.Runs.step ?_; step as ⟨s8, e8⟩
  refine Glaze.Runs.step ?_; step as ⟨s9, b9, e9, l9⟩
  refine Glaze.Runs.step ?_; step as ⟨a1, ea1⟩
  refine Glaze.Runs.step ?_; step as ⟨s11, e11⟩
  refine Glaze.Runs.step ?_; step as ⟨s12, b12, e12, l12⟩
  obtain ⟨s12, back⟩ := s12
  dsimp only at e12 l12 ⊢
  refine Glaze.Runs.step ?_; step as ⟨a2, ea2⟩
  have l14 : s12.length = a2.to_slice.length := by rw [e12]; simp
  refine Glaze.Runs.step ?_; step as ⟨s14, e14⟩
  refine Glaze.Runs.step ?_; step with Four.new_spec nm as ⟨lb, hl⟩
  have inp : (back s14).val = tr.val.drop 32 ++ a.val ++ a1.val ++ a2.val := by
    rw [l12, l9, l6, l3, e14, e11, e8, e5, e4]
    simp only [to_slice_val]
    exact Turn.four_parts _ (tr.val.drop 32) a.val a1.val a2.val (by simp) (by simp) a.property a1.property a2.property
  refine Glaze.Runs.step ?_
  step with four_new_spec hx hl nm.2.1 nm.2.2 as ⟨x, h0⟩
  obtain ⟨fs, hf, ha⟩ : ∃ fs, f = laced fs ∧ Ahead x fs 0 := by
    refine ⟨_, rfl, fun l hl => ?_⟩
    obtain ⟨Z, z1, z2⟩ := h0 l hl
    refine ⟨Z, fun j => ?_, z2⟩
    rw [← z1 j]
    have g1 : bytes ((Array.repeat 4#usize ((Array.repeat 32#usize 0#u8).from_slice s2)).val[l]!).val = (bytes tr.val).take 32 := by
      rw [Array.repeat_val, getElem!_pos _ _ (by simpa using hl), List.getElem_replicate, Array.from_slice_val _ _ (by simpa [e2] using l1), e2, e1]
      simp [bytes, List.slice, List.map_take]
    have g2 : ((Array.make 4#usize [0#u64, 1#u64, 2#u64, 3#u64]).val[l]!).val = l := by interval_cases l <;> rfl
    have g3 : bytes (back s14).to_slice.val = (bytes tr.val).drop 32 ++ two b.val ++ two k.val ++ two p.val := by
      rw [to_slice_val, inp, bytes_append, bytes_append, bytes_append, ea, ea1, ea2]; simp [bytes, List.map_drop]
    beta_reduce
    rw [g1, g2, g3]
  refine Glaze.Runs.step ?_
  step with block_spec hx ha as ⟨ws, lw, hws, _⟩
  obtain ⟨ws, x'⟩ := ws
  dsimp only at lw hws ⊢
  refine Glaze.Runs.step ?_
  step as ⟨w, ew⟩
  have w0 := hws 0 (by omega) 0 (by scalar_tac)
  have w1 := hws 1 (by omega) 0 (by scalar_tac)
  rw [getElem!_pos ws.val 0 (by scalar_tac), ← ew] at w0 w1
  rw [← Option.map_id_apply (x := vectorsAt f)]
  refine Runs.map (Refine.Pingo.twists hp hw tr b k p) ?_
  rintro r T - ⟨-, r1, r2⟩
  have dn (x : U64) (m : U32) (h : m.val = 2 ^ 17 - 1) : (UScalar.cast .U32 x &&& m).val = x.val % 2 ^ 17 := by
    rw [and_limb _ _ h, UScalar.cast_val_eq]; exact Nat.mod_mod_of_dvd _ (by decide)
  step with get_spec w 0#usize (by simp) as ⟨y0, f0⟩
  step with limb_spec as ⟨m, hm⟩
  step with get_spec w 1#usize (by simp) as ⟨y1, f1⟩
  step with limb_spec as ⟨m', hm'⟩
  refine ⟨?_, rfl, r1, r2⟩
  have p0 : read f 0 8 = read (fs 0) (8 * (17 * 0 + 0)) 8 := by rw [hf]; rfl
  have p1 : read f 8 8 = read (fs 1) (8 * (17 * 0 + 0)) 8 := by rw [hf]; rfl
  rw [p0, p1, ← w0, ← w1]
  show [UScalar.val _, UScalar.val _] = _
  rw [dn _ _ hm, dn _ _ hm', f0, f1]

theorem attempts : Attempts := ⟨fixes, twists, latents⟩

end Refine.PingoHelped.Far
