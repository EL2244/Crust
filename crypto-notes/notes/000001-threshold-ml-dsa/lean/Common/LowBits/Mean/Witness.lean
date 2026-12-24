import Common.LowBits.Mean.Main
/-! # The tables are uniform, their mean is the random oracle game, and the limits of the claims are real -/
noncomputable section
namespace Common.LowBits.Mean.Witness
open Classical MeasureTheory Common.Threshold.Witness

theorem mass : tables Set.univ = 1 := measure_univ
/-- Each value of a table is uniform. -/
theorem marginal (x : Bytes) : tables.map (fun H => H x) = (unif Out).toMeasure :=
  (measurePreserving_eval_infinitePi _ x).map_eq
/-- For a program that reads `H` by calls, the random oracle game is the mean over tables. -/
theorem tie (p : Prog Bytes (fun _ => Out) Prop) :
    ENNReal.ofReal (World.rom.Pr p) = ∫⁻ H, .ofReal ((Env.fixed (R := fun _ => Out) H).Pr p) ∂tables := by
  have fill0 : ∀ g : Bytes → Out, fill (V := fun _ => Out) (fun _ => none) g = g := fun _ => rfl
  have := lazy_eq_lintegral (fun _ : Bytes => unif Out) p True fun _ => none
  simp only [fill0] at this
  have e (H : Bytes → Out) : ENNReal.ofReal ((Env.fixed (R := fun _ => Out) H).Pr p) = fixed H p True := by
    rw [Env.Pr, Env.law_fixed, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  simp only [e]
  simp only [World.Pr, Env.Pr, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  exact (congrFun (congrArg DFunLike.coe (Env.law_random _ p)) True).trans this
/-- A program that depends on the table prints a collision of `H` with chance 1 and makes no call. -/
theorem collide : ∃ 𝒜 : (H : Bytes → Out) → (E : Rho → Mat) → (World.plain H E).Prog (Bytes × Bytes),
    ∀ H E, (𝒜 H E).Calls (fun _ => true) 0 ∧
      (World.plain H E).Pr ((fun x => x.1 ≠ x.2 ∧ H x.1 = H x.2) <$> 𝒜 H E) = 1 := by
  have c (H : Bytes → Out) := Finite.exists_ne_map_eq_of_infinite H
  choose x y h using c
  refine ⟨fun H _ => pure (x H, y H), fun H E => ⟨trivial, ?_⟩⟩
  have e : (x H ≠ y H ∧ H (x H) = H (y H)) = True := eq_true (h H)
  show ((Env.fixed (Q := Empty) (R := fun _ => Unit) fun _ => ()).law (Prog.ret (x H ≠ y H ∧ H (x H) = H (y H))) True).toReal = 1
  rw [e, Env.law_fixed]
  simp [fixed, lawWith]
/-- A signer with no pass gives up on every message, so every key is atypical under every hash. -/
theorem no_pass (pre : Bytes) (H : Bytes → Out) : ENNReal.ofReal (share pre 0 H) = 1 := by
  have bad (a k) : oneIf (Bad pre 0 H a k) = 1 := by
    refine if_pos (.inl ?_)
    have e : ENNReal.ofReal (failAt H pre 0 a k) = 1 := by
      rw [failAt, ← mean_oneIf, probeLaw, mean_bind, ← mean_const (message pre) 1]
      refine congrArg _ (funext fun m => ?_)
      rw [mean_map, show signLaw H 0 a k m = .pure none from rfl, mean_pure]
      exact if_pos (by simp)
    rw [ENNReal.ofReal_eq_one.1 e]
    norm_num
  simp only [share_mean, bad, mean_const]
end Common.LowBits.Mean.Witness
