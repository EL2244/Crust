import Pingo.Statement.Written
import Pingo.Game.Sized
import Pingo.Game.Looped
import Pingo.Game.Ramp.Continuous
/-! The figures for the forger with the loop, for any chances `φ` and `ψ`. -/
noncomputable section
namespace Pingo.Game.Written
open Finset Real
open Common Common.Threshold Coin JointTest Pingo.Looped

theorem price_le {k n : ℕ} (h : 64 * (2 ^ k + 1) ≤ n) : price k n ≤ 1 + 1.26 * 2⁻¹ ^ 90 := by
  refine (div_le_iff₀ (Looped.one_le_price k (n := n) (lt_of_lt_of_le (by positivity) h)).1).2 ?_
  have a : exp (-n / (2 ^ k + 1) : ℝ) ≤ exp (-1) ^ 64 := by
    rw [← exp_nat_mul, exp_le_exp, div_le_iff₀ (by positivity)]
    have : (64 : ℝ) * (2 ^ k + 1) ≤ n := by exact_mod_cast h
    push_cast; linarith
  have b : exp (-1 : ℝ) ^ 64 ≤ 0.3678794412 ^ 64 := pow_le_pow_left₀ (exp_pos _).le exp_neg_one_lt_d9.le _
  have c : (0.3678794412 : ℝ) ^ 64 ≤ 2⁻¹ ^ 92 := by norm_num
  linarith [a.trans (b.trans c)]

theorem loopedLack : LoopedLack := by
  refine fun x hx k n h => ⟨price_le h, ?_⟩
  obtain ⟨A, c⟩ := Bound.Proof.rows_checked x hx
  have a := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (Bound.Size.check_sound c)
  have l : (x.2.lack3 : ℝ) ≤ 261 := by exact_mod_cast (show ∀ x ∈ Bound.lines, x.2.lack3 ≤ 261 by decide) x hx
  have p := ENNReal.toReal_nonneg (a := Scores.worst x.1 Scores.lackMean)
  simp only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ENNReal.toReal_natCast] at a
  push_cast at a
  have := mul_le_mul_of_nonneg_left (price_le h) (show 0 ≤ Scores.rowZ x.1 + 2⁻¹ ^ 118 by rw [Scores.rowZ]; positivity)
  rw [Scores.rowZ] at this ⊢
  linarith

theorem keptRate : KeptRate := by
  intro Γ C Z k hr hZ lacks A e c hc
  rw [← ENNReal.tsum_mul_left]
  refine ⟨le_trans (le_of_eq ?_) (ENNReal.tsum_le_tsum fun y => (Looped.covers Γ C A e c k y.1 y.2 hr).1),
    (ENNReal.tsum_le_tsum (g := tilt C A e c) fun ⟨ω, v⟩ => (Looped.covers Γ C A e c k ω v hr).2.1).trans ?_⟩
  · simp only [ENNReal.tsum_prod', ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
  · rw [Scores.Proof.tsum_tilt, show Z = 1 + (Z - 1) by ring, ENNReal.ofReal_add zero_le_one (sub_nonneg.2 hZ), ENNReal.ofReal_one]
    exact add_le_add_right (lacks A e c hc) 1

theorem row_of {ρ k n} (h : Ample ρ k n) : ρ ∈ rows := h.1.elim fun _ d => (List.of_mem_zip d.2).1
theorem deep_of {ρ k n} (h : Ample ρ k n) : Deep ρ k := h.1.elim fun _ d => (Looped.depthsHold.2.1 _ d.2).2 k d.1

theorem one_le_rate {α : Type} {deal : PMF α} {pass : α → Prop} {R : ℝ} (hR : (deal.toOuterMeasure {d | pass d}).toReal * R = 1) :
    1 ≤ R := by
  have a : (deal.toOuterMeasure {d | pass d}).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by
    rw [ENNReal.ofReal_one, PMF.toOuterMeasure_apply]
    exact (ENNReal.tsum_le_tsum fun d => Set.indicator_le_self _ _ d).trans_eq deal.tsum_coe)
  have b := ENNReal.toReal_nonneg (a := deal.toOuterMeasure {d | pass d})
  have R0 : 0 ≤ R := by
    by_contra n
    linarith [mul_nonpos_of_nonneg_of_nonpos b (not_le.1 n).le]
  linarith [mul_le_of_le_one_left R0 a]

theorem sizedLoopedAt_of {φ} (u : Contents.ToKeyOnlyLoopedAt φ) : Contents.SizedLoopedAt φ := by
  intro Γ C h some deal pass R A N k n hp hr hR hN ample y hy
  obtain ⟨x, hx, e⟩ := List.mem_map.1 (Bound.ranges.2.1 ▸ hp.row : Γ.row ∈ Bound.lines.map Prod.fst)
  obtain ⟨ρ, x⟩ := x
  obtain rfl : ρ = Γ.row := e
  obtain ⟨hl, ht⟩ := Scores.fromRotations Γ C hp.row hp.few hr
  have z1 : 1 ≤ Scores.rowZ Γ.row + 2⁻¹ ^ 118 := le_add_of_le_of_nonneg (Bound.rowLack _ hx).1 (by positivity)
  have z2 := (loopedLack _ hx k n ample.2).2
  have hn : 0 < n := lt_of_lt_of_le (by positivity) ample.2
  have z3 := one_le_mul_of_one_le_of_one_le z1 (Looped.one_le_price k hn).2
  have t1 := Bound.rowTail _ hp.row
  have t0 : 0 ≤ Scores.rowTail Γ.row + Γ.row.f * 2 ^ (-169.9 : ℝ) := by unfold Scores.rowTail; positivity
  have b352 : Glaze.Terms.bits 352 ≤ 1 / 2 ^ 350 := by
    unfold Glaze.Terms.bits
    rw [show (1 : ℝ) / 2 ^ 350 = 2 ^ (-350 : ℝ) by rw [Real.rpow_neg zero_le_two, one_div]; norm_cast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  have within {a b : ℕ} (c : N.Capped a b) : N.Within (Γ.row, x) a b ((Scores.rowZ Γ.row + 2⁻¹ ^ 118) * price k n)
      (Scores.rowTail Γ.row + Γ.row.f * 2 ^ (-169.9 : ℝ)) := by
    obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := c
    refine ⟨c1, c2, c3, c4, c5, c6, c7, ⟨z3, le_trans (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.2 z3)) z2⟩,
      t0, add_le_add (t1.trans b352) le_rfl⟩
    exact_mod_cast c4
  have R1 := one_le_rate hR
  obtain ⟨-, -, -, o1, o2⟩ := sizes _ hx
  have hy' : 1 / 2 ^ 192 ≤ max y (1 / 2 ^ 192) := le_max_right _ _
  have key := u Γ C h some deal pass R _ _ x.order 12000 A N (2 ^ 18) k n hp hR hN (by exact_mod_cast o1) (by exact_mod_cast o2)
    (by norm_num) (by norm_num) (by norm_num) z1 t0 hl ht (deep_of ample) hn _ (hy.trans (le_max_left _ (1 / 2 ^ 192)))
  refine ⟨fun c => key.trans ((wholeBound _ hx).2 N R _ _ _ (within c) R1 hy'), fun c => key.trans ?_⟩
  obtain ⟨b1, b2, -⟩ := wideBound _ hx N R _ _ (within c) R1
  exact (parts_at hx (within c) R1 (le_trans (by positivity) hy')).trans (add_le_add b1 (b2 _ hy'))

theorem wholeLoopedAt_of {φ ψ} (u : Contents.WithEngineAt φ ψ) (s : Contents.SizedLoopedAt φ) : Contents.WholeLoopedAt ψ :=
  fun Γ κ C h some deal pass R A N k n hp hr fit hR hN ample y hy => figures_wholeAt u hp.row hp.few fit hN
    (s Γ C h some deal pass R (relay C A) N.relayed k n hp hr hR (Engine.relayCounts Γ κ C A N hN) ample y hy)

theorem rampLoopedAt_of {ψ} (s : Contents.WholeLoopedAt ψ) (p : Scores.Printed) : Contents.RampLoopedAt ψ := by
  intro _ ρ h shape C U some R N k n K ample ramp hC hU rate Γ κ A fit hN B
  have row := row_of ample
  have pos : (K.deal ρ shape).toOuterMeasure {d | AllPass ρ d} ≠ 0 := fun z => by simp [z] at rate
  obtain ⟨proper, key⟩ := (Ramp.rampKey ρ h Scores.printed K shape C (7.2, 1.475) row
    ((Ramp.rampRows.1 ρ row ramp).2.2.1 _ (by norm_num) le_rfl (by norm_num) le_rfl)).2 U hC hU
  have hp := proper p.2.1 ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  have := s Γ κ C (K.handed shape U C) some (K.deal ρ shape) (AllPass ρ) R A N k n hp p.2.2 fit rate hN ample _ (key B).1
  have e : ((K.deal ρ shape).map fun d => (K.seen U d.1, d.2)).map (·.1) = (K.deal ρ shape).map fun d => K.seen U d.1 :=
    PMF.map_comp _ _ _
  exact e ▸ this

theorem continuousLoopedAt_of {ψ} (s : Contents.WholeLoopedAt ψ) (p : Scores.Printed) : Contents.ContinuousLoopedAt ψ := by
  intro _ ρ h shape C U a some R N k n K ample ramp hC hU a1 a2 a3 a4 rate Γ κ A fit hN B
  have row := row_of ample
  have pos : (K.deal ρ shape).toOuterMeasure {d | AllPass ρ d} ≠ 0 := fun z => by simp [z] at rate
  have keep := (Ramp.rampRows.1 ρ row ramp).2.2.1 a a1 a2 a3 a4
  have hp := ((Ramp.rampKey ρ h Scores.printed K shape C a row keep).2 U hC hU).1 p.2.1
    ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  have := s Γ κ C (K.handed shape U C) some (K.deal ρ shape) (AllPass ρ) R A N k n hp p.2.2 fit rate hN ample _
    (Ramp.rampKeyContinuous ρ K shape U a row keep hU B).1
  have e : ((K.deal ρ shape).map fun d => (K.seen U d.1, d.2)).map (·.1) = (K.deal ρ shape).map fun d => K.seen U d.1 :=
    PMF.map_comp _ _ _
  exact e ▸ this

theorem stockLoopedSizedAt_of {ψ} (s : Contents.WholeLoopedAt ψ) (p : Scores.Printed) : Contents.StockLoopedSizedAt ψ := by
  intro _ ρ h K C x some R N k n ample few meet apart rate Γ κ A fit hN B
  have pos : K.deal.toOuterMeasure {d | AllPass ρ d} ≠ 0 := fun z => by simp [z] at rate
  obtain ⟨hp, same⟩ := stockKey.1 ρ h Scores.printed K C x (row_of ample) few p.2.1 meet apart
    ((event_ne_zero_iff.1 pos).imp fun _ h => h.symm)
  refine Eq.mp (congrArg _ ?_) (s Γ κ C (ownParts Γ C ()) some K.deal (AllPass ρ) R A N k n hp p.2.2 fit rate hN ample _
    ((JointTest.ends _ B).1 _))
  exact congrArg₂ _ (same _) (congrArg (World.rom.stmsis65 <| solving · B) (PMF.map_comp _ _ _))

/-! At the chances that count at approval. -/
theorem sizedLooped_of (u : ToKeyOnlyLooped) : SizedLooped := sizedLoopedAt_of (φ := forgery) u
theorem wholeLooped_of (s : SizedLooped) : WholeLooped := wholeLoopedAt_of atApproval s
theorem rampLooped_of (s : WholeLooped) (p : Scores.Printed) : RampLooped := rampLoopedAt_of (ψ := fun _ κ => κ.forgery) s p
theorem continuousLooped_of (s : WholeLooped) (p : Scores.Printed) : ContinuousLooped :=
  continuousLoopedAt_of (ψ := fun _ κ => κ.forgery) s p
theorem stockLoopedSized_of (s : WholeLooped) (p : Scores.Printed) : StockLoopedSized :=
  stockLoopedSizedAt_of (ψ := fun _ κ => κ.forgery) s p
end Pingo.Game.Written
