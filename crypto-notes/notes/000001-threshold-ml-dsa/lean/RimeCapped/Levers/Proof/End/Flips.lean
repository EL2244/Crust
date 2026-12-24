import RimeCapped.Levers.Proof.End.Flip
import RimeCapped.Levers.Proof.End.Top
import RimeCapped.Proof.End.Flips
/-! # Wins at written inputs, summed over the attempts -/
noncomputable section
namespace RimeCapped.Levers
open Classical Finset Function Common Levers.Row
open scoped ENNReal
namespace End
open RimeCapped.End (Table hro mean_tsum ball)
variable {ρ : Row} {S : Source ρ} {a : Rho × Mat} {img : Vec 6 Fq → Vec 6 Fq}

theorem tails_le (p : Core.Player ρ) (x : Joint S × Table) :
    ∑' j, val a img (Tails j) p x ≤ val a img (fun u => Sim.Unwritten u.s) p x := by
  unfold val
  rw [← mean_tsum]
  refine mean_mono _ fun r _ => ?_
  rcases e : r.1.1.owner r.1.2.2.1 with _ | j
  · simp [Tails, e]
  · rw [tsum_eq_single j fun i hi => ind_neg fun v => hi (Option.some.inj (v.2.2.symm.trans e))]
    exact ind_mono fun v => ⟨v.1, v.2.1⟩
variable (hp : Tidy ρ)
include hp
theorem mem_play {p : Core.Player ρ} {x : Joint S × Table} (h : Sound x) {r} (hr : r ∈ (lawWith hro (play a img p x.1) x.2).support) :
    (∃ T, Sound (r.1.1, T)) ∧ (r.1.2.2.2 → ∃ w, r.1.2.2.1 = r.1.2.1 ++ w1Encode w) := by
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  obtain ⟨z, hz, rfl⟩ := mem_lawWith_map.1 hr
  refine ⟨⟨y.2, lawWith_serve_inv (Inv := fun u T => Sound (u, T)) (fun c u T h r hr => ?_) p h y hy⟩, fun v => (mem_finish hz v).2⟩
  exact h.step hp (a := a) (img := img) (c := c) (r := (r.1.1, r.1.2, r.2)) ((PMF.mem_support_map_iff _ _ _).2 ⟨r, hr, rfl⟩)
theorem approval_le (p : Core.Player ρ) {x : Joint S × Table} (h : Sound x) :
    val a img (fun u => RimeCapped.Core.New .approval u.s.aimed u.s.flagged) p x ≤ val a img (fun u => Sim.Unwritten u.s) p x := by
  refine mean_mono _ fun r hr => ind_mono fun v => ⟨v.1, Option.not_isSome_iff_eq_none.1 fun w => ?_⟩
  obtain ⟨⟨T, s⟩, e⟩ := mem_play hp h hr
  obtain ⟨-, -, mu, m, w', e'⟩ := s.written _ w
  obtain ⟨w'', e⟩ := e v.1
  have n : r.1.2.1 ∉ r.1.1.s.aimed := by simpa only [RimeCapped.Core.New, if_true] using v.2
  exact n ((commitment_inj (e.symm.trans e')).1 ▸ m)
theorem released_le (p : Core.Player ρ) {x : Joint S × Table} (h : Sound x) :
    val a img (fun u => RimeCapped.Core.New .released u.s.aimed u.s.flagged) p x ≤
      val a img (fun u => Sim.Unwritten u.s) p x + ∑' j, val a img (Heads j) p x := by
  unfold val
  rw [← mean_tsum, ← mean_add]
  refine mean_mono _ fun r hr => ?_
  by_cases w : (r.1.1.s.written r.1.2.2.1).isSome
  · obtain ⟨⟨T, s⟩, -⟩ := mem_play hp h hr
    obtain ⟨j, e⟩ := Option.isSome_iff_exists.1 (s.written _ w).2.1
    refine le_add_left (le_trans ?_ (ENNReal.le_tsum j))
    refine ind_mono fun v => ⟨v.1, ?_, w, e⟩
    simpa only [RimeCapped.Core.New, reduceCtorEq, if_false] using v.2
  · exact le_add_right (ind_mono fun v => ⟨v.1, Option.not_isSome_iff_eq_none.1 w⟩)
omit hp in
/-- The arm of an attempt meets the ratio of the flip. -/
theorem toss_mixed {κ : Choice} (F : Fit ρ κ) (base) (T : Table) :
    Mixed ρ (ball T) (toss ρ base T) (.ofReal (1 / if ρ.k < ρ.g then min (ρ.M - 1) (ρ.k * (ρ.M - 1) - 1) else ρ.M - 1)) := by
  have gap := F.flip_pos
  obtain ⟨hk, -, hM, hk', -⟩ := F.pick
  have M1 := F.orders.1
  have g0 : (0 : ℝ) < ρ.g := Nat.cast_pos.2 ρ.g.pos
  have k0 : (0 : ℝ) < ρ.k := Nat.cast_pos.2 ρ.k.pos
  have r0 : 0 ≤ (ρ.g / ρ.k / ρ.M : ℝ) := by positivity
  have r1 : (ρ.g / ρ.k / ρ.M : ℝ) ≤ 1 := (div_le_one (by linarith)).2 hM
  cases base with
  | none => exact ⟨0, 1, fun h => (h rfl).elim, fun φ => by simp [toss], fun _ _ => by simp, fun _ _ => by simp⟩
  | some base =>
  obtain ⟨τ, τ', e, f, h⟩ := tries_mix (ρ := ρ) (ball T) (2 ^ 19)
  obtain ⟨t, t0, rfl⟩ : ∃ t : ℝ, 0 ≤ t ∧ τ = .ofReal t :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (e ▸ le_self_add))).symm⟩
  have t1 : t ≤ 1 := ENNReal.ofReal_le_one.1 (e ▸ le_self_add)
  obtain rfl : τ' = .ofReal (1 - t) := by
    rw [ENNReal.ofReal_sub _ t0, ENNReal.ofReal_one, ← e, ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]
  set D := if ρ.k < ρ.g then min (ρ.M - 1) (ρ.k * (ρ.M - 1) - 1) else ρ.M - 1 with hD
  set α : ℝ := t / ρ.k / ρ.M with hα
  have α0 : 0 ≤ α := by positivity
  have αk : α * ρ.k * ρ.M ≤ 1 := by rw [hα]; field_simp; exact t1
  have eα : ρ.g / ρ.k / ρ.M * t = α * ρ.g := by rw [hα]; ring
  have β0 : 0 ≤ 1 - α * ρ.g := by rw [← eα]; nlinarith
  have e1 : ENNReal.ofReal (α * ρ.g) / (ρ.g : ℕ) = .ofReal α := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_div_of_pos g0, mul_div_cancel_right₀ _ g0.ne']
  have fin (N : ℕ) {x : ℝ} (h : x * D ≤ 1 - α * ρ.g + α * N) :
      ENNReal.ofReal x ≤ .ofReal (1 / D) * (.ofReal (1 - α * ρ.g) + .ofReal α * N) := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul α0, ← ENNReal.ofReal_add β0 (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by rw [one_div_mul_eq_div, le_div_iff₀ gap]; exact h)
  refine ⟨.ofReal (α * ρ.g), .ofReal (1 - α * ρ.g), fun c => f fun z => c ?_, fun φ => ?_, fun N hN => ?_, fun N hN => ?_⟩
  · rw [← eα, ENNReal.ofReal_mul r0, z, mul_zero]
  · simp only [toss, mean_bind, mean_coin r0 r1, Option.isSome_some, and_self, if_true, Bool.false_eq_true, and_false, if_false, mean_pure, h]
    rw [mul_add, ← mul_assoc, ← mul_assoc, add_assoc, ← add_mul, ← ENNReal.ofReal_mul r0, ← ENNReal.ofReal_mul r0,
      ← ENNReal.ofReal_add (mul_nonneg r0 (by linarith)) (by linarith), eα]
    congr 3; rw [← eα]; ring
  · have D1 : D ≤ ρ.M - 1 := by rw [hD]; split_ifs; exacts [min_le_left .., le_rfl]
    have : (ρ.g : ℝ) = N + ρ.k := by exact_mod_cast hN.symm
    rw [e1, ← ENNReal.ofReal_natCast (ρ.k : ℕ), ← ENNReal.ofReal_mul α0]
    exact fin N (by rw [this]; nlinarith [mul_le_mul_of_nonneg_left D1 (mul_nonneg α0 k0.le)])
  · have lt : ρ.k < ρ.g := by show (ρ.k : ℕ) < ρ.g; omega
    have D1 : D ≤ ρ.k * (ρ.M - 1) - 1 := by rw [hD, if_pos lt]; exact min_le_right ..
    have : (ρ.g : ℝ) = N + 1 + ρ.k := by exact_mod_cast hN.symm
    rw [e1]
    exact fin N (by rw [this]; nlinarith [mul_le_mul_of_nonneg_left D1 α0])
theorem val_flip {κ : Choice} (F : Fit ρ κ) (w : Win) (p : Core.Player ρ) (g : Seed → Out) :
    val a img (fun u => RimeCapped.Core.New w u.s.aimed u.s.flagged) p (start S, preload g) ≤
      .ofReal (flip ρ w) * val a img (fun u => Sim.Unwritten u.s) p (start S, preload g) := by
  have h : Sound (start S, preload g) := ⟨fun y hy => by simp only [preload, hy, if_true]; rfl,
    fun y hy e => by simp [preload, hy] at e, fun y e => by cases e⟩
  cases w with
  | approval => simpa only [flip, ENNReal.ofReal_one, one_mul] using approval_le hp p h
  | released =>
    rw [flip, ENNReal.ofReal_add zero_le_one (div_nonneg zero_le_one F.flip_pos.le), ENNReal.ofReal_one, add_mul, one_mul]
    refine (released_le hp p h).trans (add_le_add_right ((ENNReal.tsum_le_tsum fun j =>
      undrawn hp F.pick.1 (toss_mixed F) p _ _ h ⟨Nat.zero_le j, rfl, nofun⟩).trans ?_) _)
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right (tails_le p _) _
end End

theorem flips : Flips := fun ρ κ h S a img w B => by
  rw [Outer.law_preload, Outer.law_preload, ← mean_mul]
  refine mean_mono _ fun g _ => ?_
  rw [End.run_eq, End.run_eq]
  exact End.val_flip ⟨fun c hc => (h.passes c hc).2, fun I x => (h.moves I x).1⟩ h w B g
end RimeCapped.Levers
