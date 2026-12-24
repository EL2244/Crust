import Common.Channels.Quantum.Proof.Relabel
import Common.Channels.Quantum.Proof.HostOk
import Common.Channels.Quantum.Proof.PassMain
import Common.Channels.Quantum.Proof.CoreMain
/-! # The claim from the joins on hosts -/
noncomputable section
namespace Common.Channels.Quantum
open Classical Finset Function Common.Threshold Suite Common.Hop
open scoped ENNReal
variable {τ : Types} [LinearOrder τ.Id] {O α σ σ' : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}

theorem chance_ne_top (E : Env O RO) (h : (x : Core Γ) → σ → Draws (x.Ans × σ)) (s : σ) (Z : Around O RO Γ Prop) :
    chance E h s Z ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((mean_mono _ fun _ _ => (mean_mono _ fun _ _ => ind_le_one _).trans_eq
    (mean_const _ 1)).trans_eq (mean_const _ 1))
/-- A bound between two hosts for each program holds with the oracles beside them. -/
theorem chance_le (E : Env O RO) {h : (x : Core Γ) → σ → Draws (x.Ans × σ)} {h' : (x : Core Γ) → σ' → Draws (x.Ans × σ')} {s s'}
    (k : ∀ Z, win (lawOf h) Z s ≤ win (lawOf h') Z s') (Z : Around O RO Γ Prop) :
    (chance E h s Z).toReal ≤ (chance E h' s' Z).toReal := by
  refine ENNReal.toReal_mono (chance_ne_top E h' s' Z) (mean_mono _ fun e _ => ?_)
  change win (beside E h) Z _ ≤ win (beside E h') Z _
  rw [win_inside, win_inside]
  exact k _
variable (M : Model P.onBoard) (C : Finset τ.Id) (w : LogGoal P α) (ν : (x : O) → PMF (RO x)) (n : ℕ) (A : Adversary (Real P Γ) α)
theorem chanH_eq (b : Bool) : chanH M C w ν b n A = (chance (Env.random ν) (inlineCore meetsH (hideBox Γ b) (· ∈ C))
    (WSt.init (), (hideBox Γ b).b₀, fun _ => none) (aroundCap M C w n A)).toReal :=
  congrArg ENNReal.toReal (g1 meetsH (hideBox Γ b) ν M C n w () A)
theorem chanF_eq (b : Bool) : chanF M C w ν b n A = (chance (Env.random ν) (inlineCore meetsF (pairBox Γ b) (· ∈ C))
    (WSt.init .init, (pairBox Γ b).b₀, fun _ => none) (aroundCap M C w n A)).toReal := by
  rw [← g1 meetsF (pairBox Γ b) ν M C n w .init A]
  cases b <;> refine (Hop.fixes _ _ _ _ _ _ _ _ _ _ _ _).2.1.trans ?_ <;> simp only [decide_true, Bool.and_true]
  · rfl
  · congr 3
    funext z
    cases z <;> rfl

theorem ends_of_sims (a1 : ∀ (τ : Types) [LinearOrder τ.Id] (ρ : Rounds τ.Id) (Γ : Suite ρ), SimA1 Γ)
    (hf : ∀ (τ : Types) [LinearOrder τ.Id] (ρ : Rounds τ.Id) (Γ : Suite ρ), SimHF Γ)
    (fd : ∀ (τ : Types) [LinearOrder τ.Id] (ρ : Rounds τ.Id) (Γ : Suite ρ), SimFD Γ)
    (cap : ∀ (τ : Types) [LinearOrder τ.Id] (ρ : Rounds τ.Id) (Γ : Suite ρ), Capped Γ) : Ends := by
  refine ends_of (fun τ _ O α RO ρ P Γ M C w ν A n b W => ?_) (fun τ _ O α RO ρ P Γ M C w ν A n => ?_)
    (fun τ _ O α RO ρ P Γ M C w ν A n b W => ?_) passing (fun _ _ _ => host_ok_hidden)
    (fun _ _ _ _ _ _ => coreQ) (fun _ _ _ _ _ _ _ => glueIdealQ) hears
  · rw [chanA, chanH_eq, ← cap τ ρ Γ O α _ RO P M C w _ _ _ A n (by convert W.1 using 3 with w x; cases x <;> rfl)]
    exact chance_le _ (fun Z => (a1 τ ρ Γ _ Z).trans (simA2 _ Z)) _
  · rw [chanH_eq, chanF_eq]
    exact chance_le _ (hf τ ρ Γ _) _
  · rw [chanD, chanF_eq, ← cap τ ρ Γ O α _ RO P M C w _ _ _ A n (by convert W.1 using 3 with w x; cases x <;> rfl)]
    exact chance_le _ (fd τ ρ Γ _) _
end Common.Channels.Quantum
