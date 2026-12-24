import Common.Channels.Statement
/-! # The claim for forgeries

The notions of unforgeability read the log alone, so each passes from the board to real messages with the same terms. -/
noncomputable section
namespace Common.Channels
open Classical Common.Threshold
variable {τ : Types} [LinearOrder τ.Id] {O α : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ} {Γ : Suite ρ}
  (M : Model P.onBoard)

/-- A goal of the game over the board, read on a log. It is meant for goals that read nothing else. -/
def onLog (win : Goal P.onBoard α) (z : (τ.Id → P.State) × P.onBoard.Shared) : LogGoal P α := fun a w => win a ⟨w, z.1, z.2⟩
/-- What the step from the board to real messages costs, for the goal `win`. -/
def price (E : Env O RO) (C : Finset τ.Id) (win : LogGoal P α) (A : Adversary (Real P Γ) α) (n q b : ℕ) (v₀ : Γ.View) : ℝ :=
  let D := openGame M C win A
  prfMany E Γ.F (toPrf D) + collision E (fun v => pure (Γ.digest v)) (toCollision D v₀) + guesses Γ n q b
/-- The same marks of signatures, for the protocol on real messages. -/
def realMarks (K : Marking P.onBoard) : Marking (Real P Γ) := ⟨K.mark, K.same⟩
/-- **Forgeries on real messages.** At each level, counted at approval, at the last message, or at the last message for one
mark, and in the strong form. The value `z` only fills the parts of the state that these goals do not read. -/
def Forgeries : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O : Type) (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (M : Model P.onBoard) (E : Env O RO) (C : Finset τ.Id) (level : Fin 5)
  (n q b : ℕ) (v₀ : Γ.View) (z : (τ.Id → P.State) × P.onBoard.Shared),
  (∀ A : Adversary (Real P Γ) (Forgery τ), Budget P Γ A n q b →
    (wired M).adv E C ((wired M).unapproved level) A ≤
      M.adv E C (M.unapproved level) (simulator b A) + price M E C (onLog (M.unapproved level) z) A n q b v₀ ∧
    (wired M).adv E C ((wired M).unanswered level) A ≤
      M.adv E C (M.unanswered level) (simulator b A) + price M E C (onLog (M.unanswered level) z) A n q b v₀ ∧
    (wired M).adv E C ((wired M).unreleased level) A ≤
      M.adv E C (M.unreleased level) (simulator b A) + price M E C (onLog (M.unreleased level) z) A n q b v₀) ∧
  ∀ (K : Marking P.onBoard) (A : Adversary (Real P Γ) (Forgery τ × τ.Sig)), Budget P Γ A n q b →
    (wired M).adv E C ((wired M).strong (realMarks K) level) A ≤
      M.adv E C (M.strong K level) (simulator b A) + price M E C (onLog (M.strong K level) z) A n q b v₀
/-- A mark on the moves over the board that spares the adversary's looks, and the same mark on real moves. -/
def marks (o : O → Bool) (step : Bool) (a : P.Ask → Bool) : Move P.onBoard → Bool
  | .oracle x => o x | .step .. => step | .ideal _ (.inl y) => a y | _ => false
def realMoves (o : O → Bool) (step : Bool) (a : P.Ask → Bool) : Move (Real P Γ) → Bool
  | .oracle x => o x | .step .. => step | .ideal _ (.inl y) => a y | _ => false
/-- **The simulator is cheap.** It calls the oracles, the parties and the other resources as often as the adversary does,
and makes `b + 3` moves at most for each step or call of another resource. -/
def SameCalls : Prop := ∀ (τ : Types) [LinearOrder τ.Id] (O α : Type) (RO : O → Type) (ρ : Rounds τ.Id)
  (P : Protocol τ O RO ρ) (Γ : Suite ρ) (A : Adversary (Real P Γ) α) (b m : ℕ),
  (∀ o step a, (∀ w, (A w).Calls (realMoves o step a) m) → ∀ w, (simulator b A w).Calls (marks o step a) m) ∧
  ((∀ w, (A w).Calls (realMoves (fun _ => false) true fun _ => true) m) →
    ∀ w, (simulator b A w).Calls (!·.isOracle) ((b + 3) * m))
end Common.Channels
