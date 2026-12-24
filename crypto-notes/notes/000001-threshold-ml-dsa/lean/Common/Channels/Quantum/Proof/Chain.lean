import Common.Channels.Quantum.Proof.Plan
/-! # The claim from the steps -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Common.Hop
open scoped ENNReal

/-- The premise of `CoreQ` on the adversary's steps. -/
def Hears : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id) (P : Protocol τ O RO ρ)
  (Γ : Suite ρ) (M : Model P.onBoard) (C : Finset τ.Id) (win : LogGoal P α) (A : Adversary (Real P Γ) α) (n b : ℕ),
  Within A n b → (around M C win A).Calls isHear n

/-- One step in root form after an additive one. -/
theorem near_one {y z w u X E T : ℝ} (h : Near y z X E) (hz : z ≤ u + T) (hw : w ≤ y) : Near w u X (T + E) := by
  unfold Near at *
  have b : √(z + E) ≤ √(u + (T + E)) := Real.sqrt_le_sqrt (by linarith)
  have c : √w ≤ √y := Real.sqrt_le_sqrt hw
  linarith

/-- The two ends of the chain, on either side of the step that makes the pad a function of the fingerprint. -/
def Ends : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) (ν : (x : O) → PMF (RO x)) (C : Finset τ.Id)
  (win : LogGoal P α) (A : Adversary (Real P Γ) α) (v : Gains) (n b : ℕ) (v₀ : Γ.View), v.Bounds quantumMove A → Within A n b →
  let E := Env.random ν; let D := openGame M C win A; let c := gameCalls ρ n b; let ε : ℝ := 1 / Fintype.card Γ.Rnd
  Near ((wired M).adv E C win.onWire A - prfMany E Γ.F (toPrf D) - collision E (fun v => pure (Γ.digest v)) (toCollision D v₀))
    (chanF M C win ν false n A) (v.hideX 1 c ε) (v.hideE 1 c ε) ∧
  chanF M C win ν true n A ≤ M.adv E C win.onBoard (simulator b A) + n * ρ.N / Fintype.card Γ.Tag
theorem ends_of
    (jA : ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id), JoinA τ O α RO ρ)
    (jHF : ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id), JoinHF τ O α RO ρ)
    (jFD : ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id), JoinFD τ O α RO ρ)
    (pass : ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id), Passing τ O α RO ρ)
    (ok : ∀ (τ : Types) [LinearOrder τ.Id] (ρ : Rounds τ.Id), HostOk ρ)
    (core : ∀ (τ : Types) [LinearOrder τ.Id] (O : Type) (RO : O → Type) (ρ : Rounds τ.Id) (Γ : Suite ρ),
      CoreQ (τ := τ) (O := O) (RO := RO) (Γ := Γ))
    (glue : ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id) (Γ : Suite ρ),
      GlueIdealQ (τ := τ) (O := O) (α := α) (RO := RO) (Γ := Γ))
    (hears : Hears) : Ends := by
  intro τ _ O α RO ρ P Γ M ν C win A u n b v₀ hc W E D c ε
  have acts := W.2
  have f := front M E C win A v₀
  obtain ⟨pH, -, lk⟩ := pass τ O α RO ρ P Γ M C win ν A u n b hc acts
  have hh := Hop.hides (HMsg Γ) (Pt Γ) HMsg.Ans (fun _ => Γ.Com) ((layH M C win ν n).run A)
    (u.under (max · 1) (gameCalls ρ n b)) 0 (1 / Fintype.card Γ.Rnd) (by positivity)
    (by convert pH using 2 with x; cases x <;> rfl) (by convert lk using 2 with x; cases x <;> rfl)
    _ _ hideHost (fun v _ => pure v) (ok τ ρ Γ).1 (ok τ ρ Γ).2
  have cq := (core τ O RO ρ Γ E (· ∈ C) (around M C win A) n (hears τ O α RO ρ P Γ M C win A n b W)).trans
    (add_le_add (glue τ O α RO ρ Γ P M E C win A b acts) le_rfl)
  have fin : E.law (M.game C win.onBoard (simulator b A)) True + (n * ρ.N / Fintype.card Γ.Tag : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, ENNReal.div_ne_top (by finiteness) (by simp)⟩
  have hD : chanD M C win ν A ≤ M.adv E C win.onBoard (simulator b A) + n * ρ.N / Fintype.card Γ.Tag := by
    have := ENNReal.toReal_mono fin cq
    rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (ENNReal.div_ne_top (by finiteness) (by simp))] at this
    simpa [chanD, Model.adv, Env.Pr, ENNReal.toReal_div] using this
  have c0 := jA τ O α RO ρ P Γ M C win ν A n b W
  have e2 := jHF τ O α RO ρ P Γ M C win ν A n
  have e3 := jFD τ O α RO ρ P Γ M C win ν A n b W
  have hh' : Near (chanH M C win ν true n A) (chanH M C win ν false n A) (u.hideX 1 c ε) (u.hideE 1 c ε) := by
    simp only [Gains.under, max_self, zero_add, one_mul] at hh
    exact hh
  have w0 : (wired M).adv E C win.onWire A - prfMany E Γ.F (toPrf D) -
      collision E (fun v => pure (Γ.digest v)) (toCollision D v₀) ≤ chanH M C win ν true n A := by
    unfold chanA at c0; linarith
  exact ⟨by simpa only [zero_add] using near_one (T := 0) hh' (by rwa [add_zero]) w0, e3.trans hD⟩
theorem gained_of_ends (ends : Ends)
    (pass : ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id), Passing τ O α RO ρ) : Gained := by
  intro τ _ O α RO ρ P Γ M ν C win A u n b v₀ hc steps acts E D c ε
  obtain ⟨l, r⟩ := ends τ O α RO ρ P Γ M ν C win A u n b v₀ hc ⟨by convert steps using 3, acts⟩
  have ff : chanF M C win ν false n A ≤ chanF M C win ν true n A + u.factor 1 c (Fintype.card Γ.Fp) := by
    have k := Hop.factors (Pt Γ) (ρ.Cx × τ.Id) Γ.Fp (fun _ => Γ.W) stem
      ((layF M C win ν n).run A) (u.under (max · 1) c) (Fintype.card Γ.Fp) false Fintype.card_pos le_rfl
      (pass τ O α RO ρ P Γ M C win ν A u n b hc acts).2.1
    simp only [Gains.under, max_self, zero_add, one_mul] at k
    exact k
  exact near_one l (by linarith) le_rfl
theorem realizes_of_gained (g : Gained) : Realizes := fun τ _ O α RO ρ P Γ M ν C win 𝒜 n q d h b v₀ hc hb =>
  g τ O α RO ρ P Γ M ν C win 𝒜.shadow _ n b v₀ ((meets _ _ _ _ quantumMove).2 𝒜 q d h hc)
    hb.steps hb.acts
theorem counted_of_gained (g : Gained) : Counted := by
  intro τ _ O α RO ρ P Γ M ν C win A n q b v₀ hq steps acts E D t
  have k := g τ O α RO ρ P Γ M ν C win A _ n b v₀ ((meets _ _ _ _ quantumMove).1 A q hq)
    steps acts
  simp only [Near, Gains.counted, Nat.cast_one, one_mul, add_zero, mul_one_div] at k
  have t1 : 0 ≤ t * (t - 1) := by
    have e : t = ((q + gameCalls ρ n b : ℕ) : ℝ) := by push_cast; rfl
    rw [e]
    rcases Nat.eq_zero_or_pos (q + gameCalls ρ n b) with z | z
    · simp [z]
    · exact mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.2 (by exact_mod_cast z))
  have r0 : 0 ≤ M.adv E C win.onBoard (simulator b A) := ENNReal.toReal_nonneg
  have t0 : 0 ≤ t := by positivity
  have := (Real.sqrt_le_sqrt_iff (add_nonneg r0 (by positivity))).1 k
  linarith
end Common.Channels.Quantum
