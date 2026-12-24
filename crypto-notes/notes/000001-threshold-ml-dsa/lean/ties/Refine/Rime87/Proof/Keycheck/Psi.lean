import Refine.Rime87.Proof.Keycheck.Base
/-! # keycheck.rs: Psi -/
namespace Rime.Mldsa87.MaskedForm.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Rime.Mldsa87.MaskedForm.Tie.Kern

namespace Psi
/-- The turn i of Psi's loop. -/
def turn (x p : ℤ) (i : ℕ) : ℤ :=
  2 ^ 30 + (x * p / 2 ^ 30 + 1) * (2 ^ 40 / ((2 * (24 - (i : ℤ)) + 1) * (2 * (24 - (i : ℤ)) + 2)) + 1) / 2 ^ 40 + 1
def after (x : ℤ) (n : ℕ) : ℤ := (List.range n).foldl (turn x) (2 * 2 ^ 30)
theorem after_succ (x : ℤ) (n : ℕ) : after x (n + 1) = turn x (after x n) n := by
  simp only [after, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
theorem psi_eq (u : ℤ) : psi u = after (u * u / 2 ^ 30 + 1) 24 := by
  unfold psi after turn
  simp only [List.pure_def, List.bind_eq_flatMap, ← List.map_eq_flatMap, List.foldl_map]
theorem turn_mono {x y p r : ℤ} (i : ℕ) (hi : i < 24) (hx : 0 ≤ x) (hxy : x ≤ y) (hp : 0 ≤ p) (hpr : p ≤ r) :
    0 ≤ turn x p i ∧ turn x p i ≤ turn y r i := by
  unfold turn
  have hd : 0 ≤ (2 : ℤ) ^ 40 / ((2 * (24 - (i : ℤ)) + 1) * (2 * (24 - (i : ℤ)) + 2)) :=
    Int.ediv_nonneg (by norm_num) (mul_nonneg (by omega) (by omega))
  generalize (2 : ℤ) ^ 40 / ((2 * (24 - (i : ℤ)) + 1) * (2 * (24 - (i : ℤ)) + 2)) = d at hd
  have h1 : 0 ≤ x * p := mul_nonneg hx hp
  have h2 : x * p ≤ y * r := mul_le_mul hxy hpr hp (hx.trans hxy)
  have h3 : 0 ≤ (x * p / 2 ^ 30 + 1) * (d + 1) := mul_nonneg (by omega) (by omega)
  have h4 : (x * p / 2 ^ 30 + 1) * (d + 1) ≤ (y * r / 2 ^ 30 + 1) * (d + 1) :=
    mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega
theorem after_top : ∀ n < 25, after (2 ^ 36 + 1) n ≤ 2 ^ 37 := by decide +kernel
theorem after_bound {x : ℤ} (h0 : 0 ≤ x) (h1 : x ≤ 2 ^ 36 + 1) : ∀ n ≤ 24, 0 ≤ after x n ∧ after x n ≤ after (2 ^ 36 + 1) n
  | 0, _ => ⟨by norm_num [after], le_rfl⟩
  | n + 1, h => by
    have := after_bound h0 h1 n (by omega)
    rw [after_succ, after_succ]
    exact turn_mono n (by omega) h0 h1 this.1 this.2
theorem one_spec : keycheck.ONE ⦃ r => r.val = 2 ^ 30 ⦄ := by
  unfold keycheck.ONE
  exact spec_mono (IScalar.ShiftLeft_IScalar_spec _ _ (by decide) (by decide)) fun _ h => h.1.trans (by decide)
theorem add {x y : I128} {a b : ℤ} (hx : x.val = a) (hy : y.val = b) (h0 : 0 ≤ a + b) (h1 : a + b ≤ 2 ^ 126) :
    x + y ⦃ z => z.val = a + b ⦄ := by
  subst hx hy; exact I128.add_spec (by scalar_tac) (by scalar_tac)
theorem mul {x y : I128} {a b : ℤ} (hx : x.val = a) (hy : y.val = b) (h0 : 0 ≤ a * b) (h1 : a * b ≤ 2 ^ 126) :
    x * y ⦃ z => z.val = a * b ⦄ := by
  subst hx hy; exact I128.mul_spec (by scalar_tac) (by scalar_tac)
theorem shr {x : I128} {a : ℤ} (hx : x.val = a) (y : I32) (k : ℕ) (hy : y.val = k) (hk : k < 128) :
    x >>> y ⦃ z => z.val = a / 2 ^ k ⦄ := by
  refine spec_mono (IScalar.ShiftRight_IScalar_spec x y (by omega) (by show _ < ((128 : ℕ) : ℤ); omega)) fun z h => ?_
  rw [h.1, hx, show IScalar.toNat y = k by simp [IScalar.toNat, hy], Int.shiftRight_eq_div_pow]; norm_cast
theorem body_spec (x p : I128) (i : U32) (it it') (hi : i.val < 24) (h0 : 0 ≤ x.val) (h1 : x.val ≤ 2 ^ 36 + 1)
    (p0 : 0 ≤ p.val) (p1 : p.val ≤ 2 ^ 37)
    (e : core.iter.range.IteratorRange.next core.iter.range.StepU32 it = ok (some i, it')) :
    keycheck.psi_loop.body x it p ⦃ r => ∃ p', r = .cont (it', p') ∧ p'.val = turn x.val p.val i.val ⦄ := by
  unfold keycheck.psi_loop.body
  rw [e]; simp only [bind_tc_ok]
  have a0 : 0 ≤ x.val * p.val := mul_nonneg h0 p0
  have a1 : x.val * p.val ≤ (2 ^ 36 + 1) * 2 ^ 37 := mul_le_mul h1 p1 p0 (by norm_num)
  refine spec_bind (UScalar.hcast_inBounds_spec .I128 i (by scalar_tac)) fun c hc => ?_
  refine spec_bind (I128.sub_spec (by scalar_tac) (by scalar_tac)) fun j hj => ?_
  replace hj : j.val = 24 - (i.val : ℤ) := by rw [hj, hc]; rfl
  refine spec_bind one_spec fun o ho => ?_
  refine spec_bind (IScalar.cast_inBounds_spec .I128 o (by scalar_tac)) fun o' ho' => ?_
  rw [ho] at ho'
  refine spec_bind (mul rfl rfl a0 (by omega)) fun i3 h3 => spec_bind (shr h3 _ 30 rfl (by omega)) fun i4 h4 => ?_
  refine spec_bind (add (b := 1) h4 rfl (by omega) (by omega)) fun i5 h5 => ?_
  refine spec_bind (IScalar.ShiftLeft_IScalar_spec _ _ (by decide) (by decide)) fun i6 h6 => ?_
  replace h6 : i6.val = 2 ^ 40 := h6.1.trans (by decide)
  refine spec_bind (mul (a := 2) rfl hj (by omega) (by omega)) fun i7 h7 => ?_
  refine spec_bind (add (b := 1) h7 rfl (by omega) (by omega)) fun i8 h8 => ?_
  refine spec_bind (mul (a := 2) rfl hj (by omega) (by omega)) fun i9 h9 => ?_
  refine spec_bind (add (b := 2) h9 rfl (by omega) (by omega)) fun i10 h10 => ?_
  have d0 : 0 < (2 * (24 - (i.val : ℤ)) + 1) * (2 * (24 - (i.val : ℤ)) + 2) := mul_pos (by omega) (by omega)
  have d1 : (2 * (24 - (i.val : ℤ)) + 1) * (2 * (24 - (i.val : ℤ)) + 2) ≤ 49 * 50 :=
    mul_le_mul (by omega) (by omega) (by omega) (by omega)
  refine spec_bind (mul h8 h10 d0.le (by omega)) fun i11 h11 => ?_
  refine spec_bind (I128.div_spec (by omega) (by omega)) fun i12 h12 => ?_
  rw [h6, h11, Int.tdiv_eq_ediv_of_nonneg (by norm_num)] at h12
  unfold turn
  generalize (2 * (24 - (i.val : ℤ)) + 1) * (2 * (24 - (i.val : ℤ)) + 2) = d at *
  have q0 : 0 ≤ (2 : ℤ) ^ 40 / d := Int.ediv_nonneg (by norm_num) d0.le
  have q1 : (2 : ℤ) ^ 40 / d ≤ 2 ^ 40 := Int.ediv_le_self _ (by norm_num)
  generalize (2 : ℤ) ^ 40 / d = w at *
  refine spec_bind (add (b := 1) h12 rfl (by omega) (by omega)) fun i13 h13 => ?_
  have b0 : 0 ≤ (x.val * p.val / 2 ^ 30 + 1) * (w + 1) := mul_nonneg (by omega) (by omega)
  have b1 : (x.val * p.val / 2 ^ 30 + 1) * (w + 1) ≤ 2 ^ 45 * 2 ^ 41 := mul_le_mul (by omega) (by omega) (by omega) (by omega)
  refine spec_bind (mul h5 h13 b0 (by omega)) fun i14 h14 => spec_bind (shr h14 _ 40 rfl (by omega)) fun i15 h15 => ?_
  refine spec_bind (add ho' h15 (by omega) (by omega)) fun i16 h16 => ?_
  refine spec_bind (add (b := 1) h16 rfl (by omega) (by omega)) fun i17 h17 => ?_
  exact (spec_ok _).2 ⟨_, rfl, h17⟩
theorem loop_spec (x p : I128) (h0 : 0 ≤ x.val) (h1 : x.val ≤ 2 ^ 36 + 1) (hp : p.val = 2 * 2 ^ 30) :
    keycheck.psi_loop { start := 0#u32, «end» := 24#u32 } x p ⦃ r => r.val = after x.val 24 ⦄ := by
  unfold keycheck.psi_loop
  refine loop.spec_decr_nat (fun s => 24 - s.1.start.val)
    (fun s => s.1.end.val = 24 ∧ s.1.start.val ≤ 24 ∧ s.2.val = after x.val s.1.start.val) _ _ _ ?_ ⟨rfl, Nat.zero_le _, hp⟩
  rintro ⟨it, s⟩ ⟨e1, e2, e3⟩
  dsimp only at e1 e2 e3 ⊢
  by_cases hi : it.start.val < 24
  · obtain ⟨⟨o, it'⟩, e, rfl, f1, f2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_U32_some_spec it (by omega))
    have b := after_bound h0 h1 _ e2
    have t := after_top it.start.val (by omega)
    refine spec_mono (body_spec x s _ it it' hi h0 h1 (by omega) (by omega) e) ?_
    rintro _ ⟨s', rfl, h⟩
    exact ⟨⟨by rw [← e1, ← f2], by dsimp only; omega, by dsimp only; rw [h, f1, after_succ, e3]⟩, by dsimp only; omega⟩
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_U32_none_spec it (by omega))
    unfold keycheck.psi_loop.body
    rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 (e3.trans (by rw [show it'.start.val = 24 by omega]))
end Psi

theorem psi_spec (u : I64) (h0 : 0 ≤ u.val) (h1 : u.val ≤ 8 * 2 ^ 30) :
    keycheck.psi u ⦃ r => r.val = psi u.val ∧ 0 ≤ r.val ∧ r.val ≤ 2 ^ 37 ⦄ := by
  unfold keycheck.psi
  have a0 : 0 ≤ u.val * u.val := mul_nonneg h0 h0
  have a1 : u.val * u.val ≤ 8 * 2 ^ 30 * (8 * 2 ^ 30) := mul_le_mul h1 h1 h0 (by norm_num)
  refine spec_bind (IScalar.cast_inBounds_spec .I128 u (by scalar_tac)) fun c hc => ?_
  refine spec_bind (IScalar.cast_inBounds_spec .I128 u (by scalar_tac)) fun c' hc' => ?_
  refine spec_bind (Psi.mul hc hc' a0 (by omega)) fun i2 h2 => spec_bind (Psi.shr h2 _ 30 rfl (by omega)) fun i3 h3 => ?_
  refine spec_bind (Psi.add (b := 1) h3 rfl (by omega) (by omega)) fun x hx => ?_
  refine spec_bind Psi.one_spec fun o ho => ?_
  refine spec_bind (IScalar.cast_inBounds_spec .I128 o (by scalar_tac)) fun o' ho' => ?_
  rw [ho] at ho'
  refine spec_bind (Psi.mul (a := 2) rfl ho' (by omega) (by omega)) fun p hp => ?_
  refine spec_mono (Psi.loop_spec x p (by omega) (by omega) hp) fun r hr => ?_
  have b := Psi.after_bound (x := x.val) (by omega) (by omega) 24 le_rfl
  have t := Psi.after_top 24 (by omega)
  exact ⟨by rw [hr, Psi.psi_eq, hx], by omega, by omega⟩
end Rime.Mldsa87.MaskedForm.Tie
