import Refine.RimeEarned.Proof.Round.Grid
/-! # Round -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Rust.Scalar rime_earned rime_earned.capped RimeCapped Fips204 Finset ControlFlow
set_option linter.unusedSectionVars false
namespace Fx
theorem round_eq (Γ : Grid) (A U : ℕ) {k0 s cu cd p m w Tp Tm x : ℕ} {t Y : ℤ} {f g : ℕ → ℕ} (h1 : k0 = min (A / Γ.D) (Γ.N - 1))
    (h2 : s = A - k0 * Γ.D) (h3 : t = 2 * s - Γ.D) (h4 : (p, m) = Γ.signed (Γ.D * t) 5 4 5)
    (h5 : w = mul Γ.c0 (exp (Γ.scale (t.natAbs ^ 2) >>> 6) 4 4).2) (h6 : cu = min (Γ.N - 1 - k0) Γ.h) (h7 : cd = min (k0 + 1) Γ.h)
    (h8 : Y = if cu < Γ.h then (Γ.D : ℤ) - s + cu * Γ.D else s + cd * Γ.D) (h9 : (Tp, Tm) = Γ.signed (Γ.e * (2 * Y + Γ.e)) 0 0 3)
    (hf : f = fun i => (walk Γ Tm (mul Γ.gam Tm) (mul (mul Γ.gam Γ.lam) Tp) (mul w m) (mul (mul Γ.gam m) m) cd i).1 >>> 31)
    (hg : g = fun i => (walk Γ Tm (mul Γ.gam Tm) (mul (mul Γ.gam Γ.lam) Tp) (mul w p) (mul (mul Γ.gam p) p) cu i).1 >>> 31)
    (hx : x = under U 0 f Γ.h + under U (∑ l ∈ range Γ.h, f l) g Γ.h) :
    Γ.round A U = if x = 2 * Γ.h then none else some (if x < Γ.h then (k0 : ℤ) - x else k0 + 1 + x - Γ.h) := by
  subst h1 h2 h3 h5 h6 h7 h8 hf hg hx
  simp only [Grid.round, ← h4, ← h9, side_eq, count_split]
theorem y_mod {D e h s a b y : ℕ} {c c' : Prop} [Decidable c] [Decidable c'] {Y : ℤ} (hc : c ↔ c') (hD : D < 2 ^ 30) (he : e < 2 ^ 16)
    (hs : s < D + e) (ha : a ≤ h) (hb : b ≤ h) (hh : h ≤ 14 * 2 ^ 30)
    (hy : y = if c then ((D + (2 ^ 64 - s)) % 2 ^ 64 + a % 2 ^ 64) % 2 ^ 64 else (s + b % 2 ^ 64) % 2 ^ 64)
    (hY : Y = if c' then (D : ℤ) - s + a else s + b) :
    (((y * 2 % 2 ^ 64 + e) % 2 ^ 64 : ℕ) : ℤ) % 2 ^ 64 = (2 * Y + e) % 2 ^ 64 ∧ (2 * Y + e).natAbs ≤ 2 * (h + D) + 3 * e := by
  by_cases k : c
  · rw [if_pos k] at hy; rw [if_pos (hc.1 k)] at hY; omega
  · rw [if_neg k] at hy; rw [if_neg (mt hc.2 k)] at hY; omega
theorem k_mod {k0 x h : ℕ} (hk : k0 < 2 ^ 12) (hx : x ≤ 28) (hh : h ≤ 14) :
    (((if x < h then (k0 + (2 ^ 64 - x)) % 2 ^ 64 else ((k0 + 1 + x) % 2 ^ 64 + (2 ^ 64 - h)) % 2 ^ 64 : ℕ) : ℤ)).bmod (2 ^ 32) =
      if x < h then (k0 : ℤ) - x else k0 + 1 + x - h := bmod32 (by split <;> omega) (by split <;> omega)
theorem round_spec {y Γ} (hy : IsGrid y Γ) (h : Γ.Ok) (A : U64) (U : U128) (hA : A.val < Γ.N * Γ.D + Γ.e) (hU : U.val < 2 ^ 96) :
    round.Grid.round y A U ⦃ k fail => match Γ.round A.val U.val with | none => fail.val = 1 | some v => fail.val = 0 ∧ k.val = v ⦄ := by
  obtain ⟨-, -, kg, kl, kT⟩ := constants h
  obtain ⟨⟨s1, s2, s3, s4, s5, s6, s7, -, -, s8⟩, b1, b2, b3, b4, b5, b6, b7, b8⟩ := h
  have o := one_lt
  have nd : Γ.N * Γ.D ≤ 2 ^ 12 * 2 ^ 30 := Nat.mul_le_mul s2 s6.le
  unfold round.Grid.round
  simp only [lift, bind_tc_ok]
  refine spec_bind (shr _ _ 70 rfl (by omega)) fun i2 h2 => ?_
  have : A.val * (2 ^ 70 / Γ.D + 1) ≤ 2 ^ 43 * (2 ^ 70 + 1) := Nat.mul_le_mul (by omega) (Nat.succ_le_succ (Nat.div_le_self _ _))
  rw [wmul, up, hy.inverse, Nat.mod_eq_of_lt (by omega),
    div_inverse (by omega) ((Nat.mul_le_mul_right _ hA.le).trans_lt b1)] at h2
  have wl : A.val / Γ.D ≤ Γ.N := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 (by rw [Nat.succ_mul]; omega))
  have hw : (UScalar.cast .U64 i2).val = A.val / Γ.D := by rw [c64, h2]; omega
  generalize UScalar.cast .U64 i2 = whole at hw ⊢
  refine spec_bind (equal_spec _ _ (by omega) (by rw [hy.points]; omega)) fun i3 h3 => ?_
  have hk : (core.num.U64.wrapping_sub whole i3).val = min (A.val / Γ.D) (Γ.N - 1) := by
    rw [wsub64, h3, hy.points, hw]; split <;> omega
  generalize core.num.U64.wrapping_sub whole i3 = k0 at hk ⊢
  have kd : k0.val * Γ.D ≤ A.val ∧ A.val < k0.val * Γ.D + Γ.D + Γ.e := by
    have a := Nat.div_add_mod A.val Γ.D; have a' := Nat.mod_lt A.val (show 0 < Γ.D by omega)
    rw [Nat.mul_comm] at a
    by_cases c : A.val / Γ.D = Γ.N
    · have : k0.val + 1 = Γ.N := by omega
      rw [c] at a; rw [← this, Nat.succ_mul] at a hA; omega
    · rw [show A.val / Γ.D = k0.val by omega] at a; omega
  have hs : (core.num.U64.wrapping_sub A (core.num.U64.wrapping_mul k0 y.step)).val = A.val - k0.val * Γ.D := by
    rw [wsub64, wmul64, hy.step]; omega
  generalize core.num.U64.wrapping_sub A (core.num.U64.wrapping_mul k0 y.step) = s at hs ⊢
  have sb : s.val < Γ.D + Γ.e := by omega
  have kb : k0.val < Γ.N := by omega
  clear kd h3 hw wl this h2 nd b1 hA
  refine spec_bind (shl64 _ _ 1 rfl (by omega)) fun i5 h5 => ?_
  have ht : (UScalar.hcast .I64 (core.num.U64.wrapping_sub i5 y.step)).val = 2 * s.val - Γ.D :=
    hcastI _ (by rw [wsub64, h5, hy.step]; omega) (by omega)
  generalize UScalar.hcast .I64 (core.num.U64.wrapping_sub i5 y.step) = t at ht ⊢
  have tb : t.val.natAbs ≤ Γ.D + 2 * Γ.e := by omega
  have d7 : (UScalar.hcast .I64 y.step).val = Γ.D := hcastI _ (by rw [hy.step]) (by omega)
  have m8 : (Γ.D * t.val).natAbs ≤ Γ.D * (Γ.D + 2 * Γ.e) := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ tb
  have m8' : Γ.D * (Γ.D + 2 * Γ.e) ≤ 2 ^ 30 * 2 ^ 31 := Nat.mul_le_mul s6.le (by omega)
  have h8 : (core.num.I64.wrapping_mul t (UScalar.hcast .I64 y.step)).val = Γ.D * t.val := by
    rw [core.num.I64.wrapping_mul_val_eq, d7, mul_comm]; exact bmod64 rfl (by omega)
  have w8 : Γ.scale (Γ.D * (Γ.D + 2 * Γ.e)) < 2 ^ 128 :=
    (scale_mono Γ (by rw [pow_two]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _))).trans_lt b2
  obtain ⟨c1, c2, c3, c4⟩ := signed_le Γ _ 5 4 5 m8 (shift_small w8 (by norm_num))
  refine spec_bind (signed_spec y Γ hy.kap hy.shift s8 _ _ _ _ (by omega) (h8 ▸ (scale_mono Γ m8).trans_lt w8) (by simp) (h8 ▸ c1)
    (by simp) (h8 ▸ c2.trans_lt b4)) fun ⟨p, m⟩ hpm => ?_
  replace hpm : (p.val, m.val) = Γ.signed (Γ.D * t.val) 5 4 5 := h8 ▸ hpm
  rw [← hpm] at c3 c4
  replace c3 : p.val ≤ Γ.P := c3
  replace c4 : m.val ≤ Γ.P := c4
  clear c1 c2 w8 h8 m8 m8' d7 h5
  have m9 : t.val.natAbs ^ 2 ≤ (Γ.D + 2 * Γ.e) ^ 2 := Nat.pow_le_pow_left tb 2
  have h10 : (IScalar.hcast .U64 (core.num.I64.wrapping_mul t t)).val = t.val.natAbs ^ 2 := by
    have a := hcastU (core.num.I64.wrapping_mul t t)
    have b : (Γ.D + 2 * Γ.e) ^ 2 ≤ (2 ^ 31) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    have c : t.val * t.val = (t.val.natAbs ^ 2 : ℕ) := by rw [pow_two, Nat.cast_mul, Int.natAbs_mul_self']
    rw [core.num.I64.wrapping_mul_val_eq, c, bmod64 rfl (by omega)] at a
    omega
  have w9 := (scale_mono Γ m9).trans_lt b2
  refine spec_bind (scale_spec y Γ hy.kap hy.shift s8 _ (h10 ▸ w9)) fun i11 h11 => ?_
  refine spec_bind (shr _ _ 6 rfl (by omega)) fun i12 h12 => ?_
  rw [h11, h10, ← Nat.shiftRight_eq_div_pow] at h12
  have b12 : i12.val ≤ 2 ^ 126 := h12 ▸ shift_small w9 (by norm_num)
  refine spec_bind (exp_down_spec _ _ _ b12 (by simp)) fun i13 h13 => ?_
  have b13 : mul y.c0.val i13.val ≤ Γ.c0 := hy.c0 ▸ mul_le_left (h13 ▸ exp_down_le b12 _ _)
  refine spec_bind (fixed_mul_spec _ _ (b13.trans_lt (hy.c0 ▸ lt128 _))) fun w hw' => ?_
  rw [← hw'] at b13
  replace hw' : w.val = mul Γ.c0 (exp (Γ.scale (t.val.natAbs ^ 2) >>> 6) 4 4).2 := by rw [hw', h13, h12, hy.c0]; rfl
  clear h13 b12 h12 h11 w9 h10 m9 b2 tb
  have hp := hy.points; have hh := hy.side
  step as ⟨i14, h14⟩
  have hab : (core.num.U64.wrapping_sub i14 k0).val = Γ.N - 1 - k0.val := by rw [wsub64]; omega
  have hun : (core.num.U64.wrapping_add k0 1#u64).val = k0.val + 1 := by rw [wadd64]; show (_ + 1) % _ = _; omega
  generalize core.num.U64.wrapping_sub i14 k0 = above at hab ⊢
  generalize core.num.U64.wrapping_add k0 1#u64 = un at hun ⊢
  refine spec_bind (below_spec _ _ (by omega) (by omega)) fun up' hup => ?_
  refine spec_bind (pick_spec _ _ _ _ hup) fun cu hcu => ?_
  refine spec_bind (below_spec _ _ (by omega) (by omega)) fun i15 h15 => ?_
  refine spec_bind (pick_spec _ _ _ _ h15) fun cd hcd => ?_
  replace hcu : cu.val = min (Γ.N - 1 - k0.val) Γ.h := by rw [hcu]; split <;> omega
  replace hcd : cd.val = min (k0.val + 1) Γ.h := by rw [hcd]; split <;> omega
  refine spec_bind (pick_spec _ _ _ _ hup) fun yy hyy => ?_
  obtain ⟨Y, hY⟩ : ∃ Y : ℤ, Y = if cu.val < Γ.h then (Γ.D : ℤ) - s.val + cu.val * Γ.D else s.val + cd.val * Γ.D := ⟨_, rfl⟩
  have mu : cu.val * Γ.D ≤ Γ.h * Γ.D := Nat.mul_le_mul_right _ (by omega)
  have md : cd.val * Γ.D ≤ Γ.h * Γ.D := Nat.mul_le_mul_right _ (by omega)
  have mh : Γ.h * Γ.D ≤ 14 * 2 ^ 30 := Nat.mul_le_mul s7 s6.le
  rw [wadd64, wadd64, wsub64, wmul64, wmul64, hy.step] at hyy
  have ey := y_mod (c' := cu.val < Γ.h) (Y := Y) (by omega) s6 s5 (by omega) mu md mh hyy (by rw [hY, Nat.cast_mul, Nat.cast_mul])
  have mz : (Γ.e * (2 * Y + Γ.e)).natAbs ≤ Γ.Z := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ (ey.2.trans_eq (by ring))
  have mz' : Γ.Z ≤ 2 ^ 16 * 2 ^ 35 := Nat.mul_le_mul s5.le (by rw [Nat.mul_assoc, Nat.add_mul Γ.h, Nat.one_mul]; omega)
  have hz : (UScalar.hcast .I64 (core.num.U64.wrapping_mul (core.num.U64.wrapping_add (core.num.U64.wrapping_mul yy 2#u64) y.unit)
      y.unit)).val = Γ.e * (2 * Y + Γ.e) := by
    refine hcastI _ ?_ (by omega)
    rw [wmul64, wadd64, wmul64, hy.unit, Int.natCast_mod, Nat.cast_mul, mul_comm (Γ.e : ℤ)]
    exact (Int.emod_emod_of_dvd _ (by norm_num)).trans (Int.ModEq.mul_right _ ey.1)
  obtain ⟨d1, d2, d3, d4⟩ := signed_le Γ _ 0 0 3 mz b3
  have tl : Γ.T < 2 ^ 128 := by
    have := starts (x := Γ.scale Γ.Z) b3 3
    unfold Grid.T; rw [exp_eq]; exact this.2.2.1
  refine spec_bind (signed_spec y Γ hy.kap hy.shift s8 _ _ _ _ (by omega) (hz ▸ ((scale_mono Γ mz).trans b3).trans_lt (by norm_num))
    (by simp) (hz ▸ d1) (by simp) (hz ▸ d2.trans_lt tl)) fun ⟨tp, tm⟩ htt => ?_
  replace htt : (tp.val, tm.val) = Γ.signed (Γ.e * (2 * Y + Γ.e)) 0 0 3 := hz ▸ htt
  rw [← htt] at d3 d4
  replace d3 : tp.val ≤ Γ.T := d3
  replace d4 : tm.val ≤ Γ.T := d4
  clear d1 d2 tl hz mz mz' ey mu md mh hyy hup h15 hab b3
  have g1 : mul y.gam.val tm.val ≤ ONE := (mul_mono hy.gam.le d4).trans b8
  have g2 : mul y.gam_lam.val tp.val ≤ ONE := (mul_mono (hy.both.le.trans (mul_le_left kl)) d3).trans b8
  have gw {z : ℕ} (hz : z ≤ Γ.P) : mul w.val z < 2 ^ 128 ∧ mul (mul w.val z) tm.val < 2 ^ 128 :=
    ⟨((mul_mono b13 hz).trans (le_mul_left kT)).trans_lt b5, (mul_mono (mul_mono b13 hz) d4).trans_lt b5⟩
  have ga {z : ℕ} (hz : z ≤ Γ.P) : mul y.gam.val z < 2 ^ 128 ∧ mul (mul y.gam.val z) z ≤ ONE ∧
      mul (mul (mul y.gam.val z) z) tm.val ≤ ONE :=
    have a := mul_mono hy.gam.le hz
    ⟨a.trans_lt b6, ((mul_mono a hz).trans (le_mul_left kT)).trans b7, (mul_mono (mul_mono a hz) d4).trans b7⟩
  refine spec_bind (fixed_mul_spec _ _ (g1.trans_lt o)) fun i24 h24 => ?_
  refine spec_bind (fixed_mul_spec _ _ (g2.trans_lt o)) fun i25 h25 => ?_
  refine spec_bind (fixed_mul_spec _ _ (gw c4).1) fun i26 h26 => ?_
  refine spec_bind (fixed_mul_spec _ _ (ga c4).1) fun i27 h27 => ?_
  refine spec_bind (fixed_mul_spec _ _ (h27 ▸ (ga c4).2.1.trans_lt o)) fun i28 h28 => ?_
  rw [h27] at h28
  refine spec_bind (side_spec y Γ ⟨hh, s7⟩ ⟨hy.gam, kg⟩ ⟨hy.lam, kl⟩ _ _ _ _ _ _ (by omega) ⟨h24 ▸ g1, h25 ▸ g2⟩ (h26 ▸ (gw c4).2)
    (h28 ▸ (ga c4).2) hU ⟨by simp, by simp⟩) fun c1 ⟨e1, e2, e3, e4⟩ => ?_
  refine spec_bind (fixed_mul_spec _ _ (gw c3).1) fun i29 h29 => ?_
  refine spec_bind (fixed_mul_spec _ _ (ga c3).1) fun i30 h30 => ?_
  refine spec_bind (fixed_mul_spec _ _ (h30 ▸ (ga c3).2.1.trans_lt o)) fun i31 h31 => ?_
  rw [h30] at h31
  have z0 : (0#u128).val = 0 := rfl
  have z1 : (0#u64).val = 0 := rfl
  dsimp only at e1 e2 e3 e4
  rw [z0, Nat.zero_add] at e1 e3; rw [z1, Nat.zero_add] at e2 e4; rw [z0] at e2
  refine spec_bind (side_spec y Γ ⟨hh, s7⟩ ⟨hy.gam, kg⟩ ⟨hy.lam, kl⟩ _ _ _ _ _ _ (by omega) ⟨h24 ▸ g1, h25 ▸ g2⟩ (h29 ▸ (gw c3).2)
    (h31 ▸ (ga c3).2) hU ⟨e3, e4⟩) fun c2 ⟨_, f2, _, f4⟩ => ?_
  dsimp only at f2
  rw [e2, e1, h24, h25, h26, h28, h29, h31, hy.gam, hy.both] at f2
  rw [round_eq Γ A.val U.val hk hs ht hpm hw' hcu hcd hY htt rfl rfl f2]
  refine spec_bind (below_spec _ _ (by omega) (by omega)) fun i32 h32 => ?_
  refine spec_bind (pick_spec _ _ _ _ h32) fun k hk' => ?_
  step as ⟨i38, h38⟩
  refine spec_bind (equal_spec _ _ (by omega) (by omega)) fun i39 h39 => (spec_ok _).2 ?_
  rw [wsub64, wsub64, wadd64, hun, hh] at hk'
  rw [h38, hh] at h39
  split
  · next e =>
    split at e
    · exact h39.trans (if_pos ‹_›)
    · cases e
  · next v e =>
    split at e; · cases e
    cases e
    refine ⟨h39.trans (if_neg ‹_›), ?_⟩
    show (UScalar.hcast .I32 k).val = _
    rw [UScalar.hcast_val_eq, hk']
    exact k_mod (by omega) (by omega) s7
end Fx
end Refine.RimeEarned
