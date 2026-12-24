import Ml87.Pingo.Rate.Proof.Rows0
import Ml87.Pingo.Rate.Proof.Rows1
import Ml87.Pingo.Rate.Proof.Rows2
import Ml87.Pingo.Rate.Proof.Rows3
import Ml87.Pingo.Rate.Proof.Rows4
import Ml87.Pingo.Rate.Proof.Rows5
import Ml87.Pingo.Proof.Lifted
import Ml87.Pingo.Rate.Proof.Base.Rate.Union
/-! # The union over all rests on a ramp -/
noncomputable section
namespace Ml87.Pingo.Rate
open Classical Finset Real _root_.Pingo Common Common.Spectrum Coin Ramp Ml87.Pingo.Proof
open JointTest hiding Ends
open _root_.Pingo.Rate (union smooth tilt_ramp rest_near byPart unrounded)
open scoped ENNReal

theorem rows_check (x) (hx : x ∈ rated) : ∃ z, rowCheck x z = true := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have h9 : k < 17 := hk
  have c : checkAt k = true := by
    interval_cases k
    exacts [row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15, row16]
  have l : k < (rated.zip shells).length := h9
  rw [checkAt, List.getElem?_eq_getElem l, List.getElem_zip] at c
  exact ⟨_, c⟩
theorem rampRate : RampRate := by
  refine ⟨rfl, ?_⟩
  rintro _ ⟨⟨⟨ρ, b⟩, ϱ⟩, R⟩ hx _
  have row : (ρ, b) ∈ rows := (ramp_checks _ (List.of_mem_zip hx).1).1
  obtain ⟨z, hc⟩ := rows_check _ hx
  simp only [rowCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨cert, hs, big, few, m1, m2, small, ε0, R0, lev⟩ := hc
  have cert' := cert
  simp only [certified, Bool.and_eq_true, decide_eq_true_eq] at cert'
  obtain ⟨⟨k0, μ0, -, -, ω, -⟩, -⟩ := cert'
  have hw := (rows_wide _ row).1
  set c := certOf (ρ, b) (restVar ρ (rampAt ρ ϱ)).2 z
  have ε1 : (0 : ℝ) ≤ c.ε := by exact_mod_cast ε0
  have main := union ((rampAt ρ ϱ).deal ρ (rampRule (ρ, b))) (ε := 1000001 / 1000000 * c.ε) (by positivity)
    (good := fun x => JointTest.Passes (checked ρ b x) 60 54.9) fun A i hA hi => by
    have card (n : ℕ) : Fintype.card (Sets ρ.N n) ≤ 2 ^ 25 := (Fintype.card_subtype_le _).trans (by
      rw [Fintype.card_finset, Fintype.card_fin]; exact Nat.pow_le_pow_right two_pos few)
    have : Countable ((rampAt ρ ϱ).Draw ρ) := Function.Injective.countable (f := fun d => (d.piece, d.est)) fun d d' e => by
      cases d; cases d'; simpa using e
    have sm := smooth (n := 3840 * (Fintype.card (Sets ρ.N (rampAt ρ ϱ).s) + Fintype.card (Sets ρ.N (ρ.active - 1))))
      (by have := card (rampAt ρ ϱ).s; have := card (ρ.active - 1); omega)
    have tilt := (tilt_ramp hi hA hs big (μ := fun p => 128 * (c.μ * c.k) / byPart (variance (ρ, b) false : ℝ) (variance (ρ, b) true) p) fun p => by
        have k0 : (0 : ℝ) < c.k := by exact_mod_cast k0
        have μ0 : (0 : ℝ) ≤ c.μ := by exact_mod_cast μ0
        have := var_pos hw false; have := var_pos hw true
        unfold byPart; split_ifs
        · exact ⟨by positivity, by exact_mod_cast m1⟩
        · exact ⟨by positivity, by exact_mod_cast m2⟩).mono sm
    rw [deal, mean_map', ENNReal.ofReal_mul (by norm_num)]
    refine le_trans (mean_mono _ fun d _ => ind_mono (mt fun good => ?_)) (ideal_fails hw cert tilt)
    have L0 : 0 < Ramp.scale ρ := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun x hx => by have := (mem_Icc.1 hx).1; simp; omega)
    show JointTest.Passes (checked ρ b (d.store (rampRule (ρ, b)) i A)) 60 54.9
    rw [Draw.store, if_pos hi]
    exact passes_of_ideal (x := (d.part 0 i A).rest) row ω (by positivity) (fun j t => by exact_mod_cast (rest_near hi hA 0 d j t).1)
      (fun j t => (rest_near hi hA 0 d j t).2) small good _
  have lev := (Rat.cast_le (K := ℝ)).2 lev
  push_cast at lev
  exact lev.trans (mul_le_mul_of_nonneg_right (main.trans_eq (congrArg (fun E => (((rampAt ρ ϱ).deal ρ (rampRule (ρ, b))).toOuterMeasure E).toReal)
    (Set.ext fun d => ⟨fun p A _ => p A.1 A.2, fun p A hA => p ⟨A, hA⟩ trivial⟩))) (by exact_mod_cast R0))

theorem linked : Linked := by
  refine ⟨by decide +kernel, ?_⟩
  rintro ⟨ρ, b⟩ row K d A hA i hi
  show JointTest.Passes (checked ρ b (d.store (rampRule (ρ, b)) i A)) 60 54.9 ↔ Squares.Spread ρ (d.store (rampRule (ρ, b)) i A).kappa
  have L0 : 0 < Ramp.scale ρ := Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun x hx => by have := (mem_Icc.1 hx).1; simp; omega)
  have hD : (0 : ℤ) < 1024 * Ramp.scale ρ := by positivity
  rw [Draw.store, if_pos hi]
  set x := (d.part (rampRule (ρ, b)) i A).rest
  have e : (fun j t => ((_root_.round (((1024 * Ramp.scale ρ : ℤ) : ℝ) * x j t) : ℤ) : ℝ) / ((1024 * Ramp.scale ρ : ℤ) : ℝ)) = x := funext₂ fun j t => by
    obtain ⟨n, hn⟩ := (rest_near hi hA (rampRule (ρ, b)) d j t).1
    have hn' : ((1024 * Ramp.scale ρ : ℤ) : ℝ) * x j t = n := by exact_mod_cast hn
    have D0 : ((1024 * Ramp.scale ρ : ℤ) : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
    rw [hn', round_intCast, ← hn', mul_div_cancel_left₀ _ D0]
  have h := (shaped_holds _ row (fun j t => _root_.round (((1024 * Ramp.scale ρ : ℤ) : ℝ) * x j t)) _ (d.part (rampRule (ρ, b)) i A).share hD).1
  rw [e] at h
  exact h.symm
/-- From a free rate to a number. -/
theorem rated_of {Γ : Family} {C : Finset (Party Γ)} {h : Handed Γ} {listed : Team Γ → Prop} {deal : PMF (Dealt Γ × Pair)} {last R}
    (ends : Ends C h listed deal last) (r : Passing listed deal R) (pos : ∀ B, 0 ≤ last B) : Rated C h listed deal last R := by
  intro a s q m α A ha h2 h28 calls
  rw [Passing] at r
  set p := (deal.toOuterMeasure {d | ListedPass listed d}).toReal
  have p0 : 0 < p := ENNReal.toReal_nonneg.lt_of_ne fun z : 0 = p => by rw [← z, zero_mul] at r; linarith
  have x0 := add_nonneg (pos ((test Γ C h listed).forger ⟨a, s, 2 ^ 18⟩ A))
    (show (0 : ℝ) ≤ (q + 2 ^ 27 * m + 4) ^ 2 / 2 ^ 513 from div_nonneg (sq_nonneg _) (pow_nonneg zero_le_two _))
  refine (ends a s q m _ p⁻¹ α A (fun _ _ ok => ok) (mul_inv_cancel₀ p0.ne') ha h2 h28 calls).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_nonneg (inv_pos.2 p0).le x0)
    (mul_le_mul_of_nonneg_right (by rwa [inv_le_iff_one_le_mul₀' p0]) x0) ?_) (Real.exp_pos _).le) _)
  rw [sub_nonneg, div_le_one (by linarith)]; linarith
theorem rampRated_of (ramp : OnRamp) (lift : OnLift) : RampRated := by
  intro _ ρ b ϱ R C U hx hC hU K deal o
  have row := (List.of_mem_zip hx).1
  have r := rampRate.2 _ hx
  have st (B : World.rom.Prog _) : 0 ≤ World.rom.Pr B := Env.pr_nonneg ..
  refine ⟨rated_of (ramp ρ b ϱ _ C U row hC hU).2 r fun B => mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) (st _)),
    fun β hβ => rated_of (lift ρ b ϱ _ C U β row hC hU hβ).2 r fun B => mul_nonneg (by positivity) (Real.rpow_nonneg ?_ _)⟩
  obtain ⟨-, shaped, -, fit, -⟩ := rampRows'.2 _ row
  have x0 := (Env.pr_nonneg ..).trans_eq (Lift.Proof.right_side (W := .rom) (posterior U (dealer (accepting B))) (deviations K ρ) (·.centre U)).symm
  have := solver_le (K := K) (U := U) B
  have : (0 : ℝ) < 1 / 2 ^ 380 := by positivity
  linarith
end Ml87.Pingo.Rate
