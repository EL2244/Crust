import Glaze.Committees.Proof.Core.Plan
/-! # Games 9 and 10: the cut and the ideal test, with the stakes of tossed and future attempts -/
noncomputable section
namespace Glaze.Committees
open Classical Function Common Common.Hop Real Ogive
open scoped ENNReal
open Ogive.Three (Kind Known)
open Ogive.Core (Start start base ro Stake Lazy mean_power held owed gained Dealt held_placed one_le_gained sum_set_le prod_set)
variable {Γ : Setting} {τ : Test} {σ : Type} {θ : ℝ}

/-- Two hosts on one state, with potentials that pay for each step. -/
theorem run_power (h0 : 0 < θ) (h1 : θ < 1) {dealt : σ → Bool} {host host' : (c : Call Γ) → σ → P (c.Reply × σ)} {last : Bytes × Sig → σ → P Bool} {w : Start}
    (Inv : σ → Prop) (Ψ Φ : σ → ℝ≥0∞) (one : ∀ s, Inv s → 1 ≤ Φ s)
    (step : ∀ (c : Call Γ) s T (x y : (c.Reply × σ) × Lazy → ℝ≥0∞), Inv s → Fair w (dealt s) c → (∀ r, x r ≤ 1) →
      (∀ r, Inv r.1.2 → x r ≤ Ψ r.1.2 + Φ r.1.2 ^ θ * y r ^ (1 - θ)) →
      mean (lazyT ro (host c s) T) x ≤ Ψ s + Φ s ^ θ * mean (lazyT ro (host' c s) T) y ^ (1 - θ))
    (p : Prog (Call Γ) Call.Reply (Bytes × Sig)) (s : σ) (T : Lazy) (i : Inv s) :
    lazy ro (run dealt host last w p s) T true ≤ Ψ s + Φ s ^ θ * lazy ro (run dealt host' last w p s) T true ^ (1 - θ) := by
  induction p generalizing s T with
  | ret a =>
    refine le_add_left (le_trans ?_ (le_mul_of_one_le_left' (ENNReal.one_le_rpow (one s i) h0)))
    exact (ENNReal.rpow_one _).ge.trans (ENNReal.rpow_le_rpow_of_exponent_ge (PMF.coe_le_one _ _) (by linarith))
  | draw q k ih =>
    exact (bind_true _ _).trans_le ((mean_power h0 h1 q (fun b _ => ih b s T i) (mean_const ..).le (mean_const ..).le).trans_eq
      (congrArg (fun t => _ + _ * t ^ (1 - θ)) (bind_true _ _).symm))
  | ask c k ih =>
    rw [run, run]
    split_ifs with h
    · rw [lazy_bind, lazy_bind, bind_true, bind_true]
      exact step c s T _ _ i h (fun _ => PMF.coe_le_one _ _) fun r j => ih r.1.1 r.1.2 r.2 j
    · exact le_trans (le_of_eq (by show (PMF.pure false) true = 0; simp)) zero_le

variable {cut gain : (Γ.Party → Pair) → Kind Γ → Known Γ → ℝ≥0∞} {ε G : ℝ≥0∞}
theorem owed_settled (A s j mu k x) (p : Core.Plan (model Γ τ)) :
    owed cut ε (settled A s j mu k x p) = owed cut ε { s with attempts := s.attempts.set j (k, x, .placed none) } := by
  simp only [owed, settled, List.length_set, List.map_set]; rw [held_placed (M := model Γ τ), held_placed (M := model Γ τ)]
theorem gained_settled (A s j mu k x) (p : Core.Plan (model Γ τ)) :
    gained gain G (settled A s j mu k x p) = gained gain G { s with attempts := s.attempts.set j (k, x, .placed none) } := by
  simp only [gained, settled, List.length_set, List.map_set]; rw [held_placed (M := model Γ τ), held_placed (M := model Γ τ)]
theorem plan_step {α : ℝ} (hα : 1 < α) {w : Start} {pl pl' : Plans Γ τ} (fin : ∀ r k x, gain r k x ≠ ⊤)
    (st : ∀ r k, Fine w r → mean (coins Γ) (cut r k) ≤ ε ∧ mean (coins Γ) (gain r k) ≤ G ∧
      ∀ x off, Stake α (pl r k x off) (pl' r k x off) (cut r k x) (gain r k x))
    (c : Call Γ) (σ : Core.Sim.State (model Γ τ)) (T : Lazy) (x y : (c.Reply × Core.Sim.State (model Γ τ)) × Lazy → ℝ≥0∞)
    (i : Dealt (Fine w) σ) (fair : Fair w σ.key.isSome c) (one : ∀ r, x r ≤ 1)
    (ih : ∀ r, Dealt (Fine w) r.1.2 → x r ≤ owed cut ε r.1.2 + gained gain G r.1.2 ^ α⁻¹ * y r ^ (1 - α⁻¹)) :
    mean (lazyT ro (planAnswer w pl c σ) T) x ≤ owed cut ε σ + gained gain G σ ^ α⁻¹ * mean (lazyT ro (planAnswer w pl' c σ) T) y ^ (1 - α⁻¹) := by
  have i0 : 0 < α⁻¹ := inv_pos.2 (by linarith)
  have i1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have stay (a : c.Reply) : mean (lazyT ro (pure (a, σ)) T) x ≤
      owed cut ε σ + gained gain G σ ^ α⁻¹ * mean (lazyT ro (pure (a, σ)) T) y ^ (1 - α⁻¹) := by
    rw [lazyT_pure, mean_pure, mean_pure]; exact ih _ i
  have drawn {γ : Type} (q : PMF γ) (f : γ → c.Reply × Core.Sim.State (model Γ τ)) (z : (c.Reply × Core.Sim.State (model Γ τ)) × Lazy → ℝ≥0∞) :
      mean (lazyT ro (f <$> sample q) T) z = mean q fun b => z (f b, T) := by
    show mean (q.bind fun b => PMF.pure (f b, T)) z = _
    simp only [mean_bind, mean_pure]
  cases c with
  | hash b =>
    simp only [planAnswer, lazyT_map, mean_map]
    exact mean_power i0 i1 _ (fun r _ => ih _ i) (le_of_eq_of_le (by rfl) (mean_const ..).le)
      (le_of_eq_of_le (by rfl) (mean_const ..).le)
  | deal r =>
    simp only [planAnswer]
    rcases hk : σ.key with _ | k
    · simp only [Option.isSome_none, Bool.false_eq_true, if_false, lazyT_pure, mean_pure]
      have e := i.1 hk
      refine (ih _ ⟨fun h => e, fun r' hr => ?_⟩).trans_eq ?_
      · cases hr; exact fair.resolve_left (by simp [hk])
      · simp only [owed, gained, e, List.map_nil]
    · simp only [Option.isSome_some, if_true]; exact stay none
  | toss k =>
    simp only [planAnswer]
    split_ifs with h
    swap
    · exact stay none
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.1 h.1
    obtain ⟨hc, hg, -⟩ := st r.1 k (i.2 r hr)
    have e : Γ.Qa - σ.attempts.length = Γ.Qa - (σ.attempts.length + 1) + 1 := by omega
    rw [drawn, drawn]
    refine mean_power i0 i1 _ (fun b _ => ih _ ⟨fun n => ?_, i.2⟩) ?_ ?_
    · exact absurd (hr.symm.trans n) (by simp)
    · simp only [owed, hr, List.map_append, List.sum_append, List.length_append, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, List.length_singleton, held, add_zero, mean_add, mean_const]
      rw [e, Nat.cast_succ, add_mul, one_mul, add_assoc, add_comm _ ε]
      gcongr
    · simp only [gained, hr, List.map_append, List.prod_append, List.length_append, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, List.length_singleton, held, mul_one, mean_mul_const, mean_mul]
      rw [e, pow_succ, mul_assoc, mul_comm _ G]
      gcongr
  | complete j off mu =>
    simp only [planAnswer]
    split
    swap
    · exact stay none
    rename_i r star k b hr hj
    split_ifs
    swap
    · exact stay none
    rw [drawn, drawn]
    have eo : owed cut ε { σ with attempts := σ.attempts.set j (k, b, .placed none) } + cut r k b = owed cut ε σ := by
      have := sum_set_le hj (held cut 0 σ.key) (k, b, .placed none)
      rw [held_placed, add_zero] at this
      simp only [owed, List.length_set]; rw [← this, hr, add_right_comm]; rfl
    have eg : gained gain G { σ with attempts := σ.attempts.set j (k, b, .placed none) } * gain r k b = gained gain G σ := by
      have := prod_set hj (held gain 1 σ.key) (k, b, .placed none)
      rw [held_placed, mul_one] at this
      simp only [gained, List.length_set]; rw [← this, hr, mul_right_comm]; rfl
    rw [← eo, ← eg]
    refine ((st r k (i.2 (r, star) hr)).2.2 b off).power hα (fin r k b) (fun _ => one _) fun p =>
      ?_
    have := ih ((some (p.1.v, p.1.pick, p.2), settled w.a.2 σ j mu k b p.1), T) ⟨fun n => absurd (hr.symm.trans n) (by simp), i.2⟩
    rwa [owed_settled, gained_settled] at this
  | release j => exact stay _

/-- The bound for two laws of plans with stakes. -/
theorem planned_power {α εc G : ℝ} (hα : 1 < α) (ε0 : 0 ≤ εc) (G1 : 1 ≤ G) (χ : PMF Pair) (pl pl' : Start → Plans Γ τ)
    (st : ∀ (w : Start) r k, Fine w r → ∃ (cut : Known Γ → ℝ≥0∞) (gain : Known Γ → ℝ), (∀ x, 1 ≤ gain x) ∧
      mean (coins Γ) cut ≤ .ofReal εc ∧ mean (coins Γ) (fun x => .ofReal (gain x)) ≤ .ofReal G ∧
      ∀ x off, Stake α (pl w r k x off) (pl' w r k x off) (cut x) (.ofReal (gain x))) (B : Caller Γ) :
    (planned χ B pl).toReal ≤ Γ.Qa * εc + G ^ (Γ.Qa / α : ℝ) * (planned χ B pl').toReal ^ (1 - 1 / α) := by
  have a0 : 0 < α := by linarith
  have i0 : 0 < α⁻¹ := inv_pos.2 a0
  have i1 : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
  have G0 : 0 < G := by linarith
  have main : planned χ B pl ≤ Γ.Qa * .ofReal εc + (.ofReal G ^ Γ.Qa) ^ α⁻¹ * planned χ B pl' ^ (1 - α⁻¹) := by
    refine mean_power i0 i1 _ (fun w _ => ?_) (mean_const ..).le (mean_const ..).le
    have pick (r : Γ.Party → Pair) (k : Kind Γ) : ∃ (cut : Known Γ → ℝ≥0∞) (gain : Known Γ → ℝ), (∀ x, 1 ≤ gain x) ∧
        (Fine w r → mean (coins Γ) cut ≤ .ofReal εc ∧ mean (coins Γ) (fun x => .ofReal (gain x)) ≤ .ofReal G ∧
          ∀ x off, Stake α (pl w r k x off) (pl' w r k x off) (cut x) (.ofReal (gain x))) := by
      by_cases h : Fine w r
      · obtain ⟨cut, gain, a, b⟩ := st w r k h
        exact ⟨cut, gain, a, fun _ => b⟩
      · exact ⟨0, 1, fun _ => le_rfl, fun h' => absurd h' h⟩
    choose cut gain g1 st using pick
    refine le_trans (run_power (w := w) i0 i1 (Dealt (M := model Γ τ) (Fine w)) (owed cut (.ofReal εc))
      (gained (fun r k x => .ofReal (gain r k x)) (.ofReal G))
      (fun s _ => one_le_gained (fun r k x => ENNReal.one_le_ofReal.2 (g1 r k x)) (ENNReal.one_le_ofReal.2 G1) s)
      (host' := planAnswer w (pl' w)) (fun c s T x y i f => ?_) (B w.a) Core.Sim.start _ ⟨fun _ => rfl, fun r hr => by cases hr⟩) (le_of_eq ?_)
    · exact plan_step hα (pl := pl w) (pl' := pl' w) (fun _ _ _ => ENNReal.ofReal_ne_top) st c s T x y i f
    simp only [owed, gained, Core.Sim.start, List.map_nil, List.sum_nil, List.prod_nil, List.length_nil, Nat.sub_zero, zero_add, one_mul]
  rw [← ENNReal.ofReal_toReal (planned_ne_top χ B pl), ← ENNReal.ofReal_toReal (planned_ne_top χ B pl')] at main
  have n : 0 ≤ (planned χ B pl').toReal := ENNReal.toReal_nonneg
  generalize (planned χ B pl).toReal = x, (planned χ B pl').toReal = y at main n ⊢
  rwa [← ENNReal.ofReal_le_ofReal_iff (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (p := G ^ _) (by positivity), ← ENNReal.ofReal_rpow_of_nonneg n (by rw [one_div]; linarith),
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, div_eq_mul_inv (Γ.Qa : ℝ), Real.rpow_mul G0.le,
    ← ENNReal.ofReal_rpow_of_pos (by positivity), Real.rpow_natCast, ENNReal.ofReal_pow G0.le, one_div]
end Glaze.Committees
