import NunatakCores.Proof.Base
/-! # One settled attempt: true against simulated, through the sample -/
noncomputable section
namespace NunatakCores.Swap
open Classical Function Common Common.KeyOnly
open scoped ENNReal
variable {p : Profile}

theorem mean_failing_succ (n : ℕ) (φ : View → ℝ≥0∞) : mean (p.failing (n + 1)) φ =
    mean (unif View) fun v => if p.Test v then mean (p.failing n) φ else φ v := by
  show mean ((unif View).bind fun v => if p.Test v then p.failing n else pure v) φ = _
  rw [mean_bind]
  refine congrArg _ (funext fun v => ?_)
  split_ifs
  · rfl
  · exact mean_pure _ _
/-- One more draw changes the first failing view only if all earlier draws pass. -/
theorem failing_le (rare : Rare) (φ : View → ℝ≥0∞) (one : ∀ v, φ v ≤ 1) (n : ℕ) :
    mean (p.failing (n + 1)) φ ≤ mean (p.failing n) φ + (1 / 5) ^ n := by
  induction n with
  | zero => rw [pow_zero]; exact (mean_le_one _ one).trans le_add_self
  | succ n ih =>
    rw [mean_failing_succ (n + 1), mean_failing_succ n]
    calc _ ≤ mean (unif View) fun v => (if p.Test v then mean (p.failing n) φ else φ v) + ind (p.Test v) * (1 / 5) ^ n :=
          mean_mono _ fun v _ => by
            by_cases h : p.Test v
            · rw [if_pos h, if_pos h, ind_pos h, one_mul, ← mean_failing_succ n]; exact ih
            · rw [if_neg h, if_neg h]; exact le_self_add
      _ ≤ _ := by
          rw [mean_add, mean_mul_const, mean_ind, pow_succ']
          gcongr
          exact (rare p).le
set_option exponentiation.threshold 600 in
theorem cap_le : ((1 : ℝ≥0∞) / 5) ^ 299 ≤ .ofReal (1 / 2 ^ 300) := by
  rw [show ((1 : ℝ≥0∞) / 5) = .ofReal (1 / 5) by
    rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp, ← ENNReal.ofReal_pow (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

variable (key : Key) (j : ℕ) (t : Try p) (c : Chal) (φ : Outcome → ℝ≥0∞)
theorem mean_probe (b : Vec 6 Fq) : mean (probeSettle key b j t c) φ =
    mean (t.setting.probe key.1.2 (t.own.getD 0) b) fun x => if p.Test (x.view key.2 t.setting t.round c) then
      mean (p.failing 299) (fun v => φ (v, none)) else φ (x.view key.2 t.setting t.round c, none) := by
  show mean (((t.setting.probe key.1.2 (t.own.getD 0) b).map _).bind _) φ = _
  rw [mean_bind, mean_map]
  refine congrArg _ (funext fun x => ?_)
  split_ifs
  · exact mean_map _ _ _
  · exact mean_pure _ _
theorem mean_sim (k : Public) : mean (simSettle k j t c) φ =
    mean (t.setting.pass k.1.2 k.2 (t.own.getD 0) t.round c) fun y => if p.Test y.1 then φ (y.1, some y.2) else
      mean (p.failing 300) fun v => φ (v, none) := by
  show mean ((t.setting.pass k.1.2 k.2 (t.own.getD 0) t.round c).bind _) φ = _
  rw [mean_bind]
  refine congrArg _ (funext fun y => ?_)
  split_ifs
  · exact mean_pure _ _
  · exact mean_map _ _ _

/-- The gap between the true and the simulated outcome is the gap between the two samples, up to the cap. -/
theorem settle_le (law : OneLaw) (views : UniformViews) (rare : Rare) (ok : p.Ok) (short : Short key.2) (grid : p.OnGrid t.round.J)
    (o : Out) (one : ∀ y, φ y ≤ 1) :
    mean (trueSettle key j t (sampleInBall o)) φ + mean ((unif _).bind fun b => probeSettle key b j t (sampleInBall o)) φ ≤
      mean (simSettle key.pub j t (sampleInBall o)) φ +
        mean (p.mask.bind fun e => probeSettle key (image key.1.2 e) j t (sampleInBall o)) φ + .ofReal (1 / 2 ^ 300) := by
  obtain ⟨v1, -, v3⟩ := views p t.setting key.1.2 (t.own.getD 0)
  have l := law p t.setting key.1.2 key.2 (t.own.getD 0) t.round o ok short grid
  generalize sampleInBall o = c at *
  let F : ℕ → ℝ≥0∞ := fun n => mean (p.failing n) fun v => φ (v, none)
  let real := t.setting.real key.1.2 (t.own.getD 0)
  let view : Draw p → View := fun x => x.view key.2 t.setting t.round c
  have e1 : mean (trueSettle key j t c) φ =
      mean real fun x => if p.Test (view x) then φ (view x, some x.release) else φ (view x, none) := by
    refine (mean_map _ _ _).trans (congrArg _ (funext fun x => ?_))
    simp only [Draw.outcome, view]
    split_ifs <;> rfl
  have e2 : mean ((unif _).bind fun b => probeSettle key b j t c) φ = F 300 := by
    have := congrArg (mean · fun v => if p.Test v then F 299 else φ (v, none)) (v3 key.2 t.round c)
    simp only [mean_map, mean_bind] at this
    simp only [mean_bind, mean_probe]
    exact this.trans (mean_failing_succ 299 _).symm
  have e3 : mean (simSettle key.pub j t c) φ = mean real fun x => if p.Test (view x) then φ (view x, some x.release) else F 300 := by
    have := congrArg (mean · fun y : Option (View × Vec 5 ℤ) => y.elim (F 300) fun y => φ (y.1, some y.2)) l
    simp only [mean_map] at this
    rw [mean_sim]
    refine Eq.trans (congrArg _ (funext fun y => ?_)) (this.symm.trans (congrArg _ (funext fun x => ?_)))
    · split_ifs <;> rfl
    · by_cases h : p.Test (view x)
      · rw [if_pos h, if_pos h]; rfl
      · rw [if_neg h, if_neg h]; rfl
  have e4 : mean (p.mask.bind fun e => probeSettle key (image key.1.2 e) j t c) φ =
      mean real fun x => if p.Test (view x) then F 299 else φ (view x, none) := by
    have := congrArg (mean · fun x => if p.Test (view x) then F 299 else φ (view x, none)) v1
    simp only [mean_map, mean_bind] at this
    simp only [mean_bind, mean_probe]
    exact this
  have cap : F 300 ≤ F 299 + .ofReal (1 / 2 ^ 300) :=
    (failing_le rare _ (fun v => one _) 299).trans (add_le_add le_rfl cap_le)
  rw [e1, e2, e3, e4, ← mean_add_const, ← mean_add, ← mean_add_const]
  refine mean_mono _ fun x _ => ?_
  split_ifs
  · rw [add_assoc]; exact add_le_add le_rfl cap
  · rw [add_comm]; exact le_self_add
end NunatakCores.Swap
