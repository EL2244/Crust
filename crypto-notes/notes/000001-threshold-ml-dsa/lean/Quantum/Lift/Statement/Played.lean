import Quantum.Lift.Statement.Ladder
import Common.Threshold
/-! # The shared games are games of the quantum random oracle model

A bound at a shadow speaks of a quantum adversary only if the game answers oracle calls from tables (`Born`). This file says
so once for the games that designs share: the threshold game, for each scheme, model and goal, and the games of forgery
with chosen messages. Calls of a scheme's ideal resources are messages, so a hash that a scheme holds as such a resource is
called classically. The last claim gives the bound for stock ML-DSA-65 at the counts that the notes take for quantum figures. -/
noncomputable section
namespace Quantum
open Classical Common Common.Ladder Common.Threshold MeasureTheory
open scoped ENNReal
variable {I J Q G α : Type} {R : Q → Type} {RG : G → Type}

/-- The game is the code `c` around the adversary. Around `A` it is the circuit `A.inside c`, with the slots, layers and routines of
`A`, and in each mixture of tables the chance of a win is the weight that Born's rule gives it. -/
def PlayedBy (game : (I → Prog Q R α) → Prog G RG Prop) (o : Q → Bool) (c : Code I R α Unit RG Prop) : Prop :=
  (∀ p, game p = c.run p ()) ∧ Law.Pointwise o (fun _ => true) 1 c.host ∧
  ∀ (A : Attacker I Q R α) j q d h, A.Caps o j q d h → let B := A.inside c
    B.Meets (fun _ => false) (Law.Plain (fun _ => true) · j) q d 0 ∧
    ∀ (E : Env G RG) (M : Mixture E fun _ => true), E.law (game A.shadow) True = ∫⁻ ω, ∑' s, (M.part ω).start s *
      (B.tree ()).form (M.part ω).answer (value (M.part ω).answer) (fun r => if r.1 then 1 else 0) A.start s ∂M.μ
/-- The threshold game as code: the set-up, the answers to moves and the goal. -/
def thresholdCode {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S) (C : Finset τ.Id) (win : Goal S α) :
    Code (τ.Pub × (τ.Id → Option S.State)) (Move.Reply (S := S)) α Unit RO Prop :=
  ⟨Config S, fun _ => (fun x => ((x.1, fun i => if i ∈ C then some (x.2.1 i) else none),
    ⟨⟨x.1, C.toList.map .corrupt⟩, x.2.1, x.2.2⟩)) <$> S.setup, M.answer, win⟩
/-- **The threshold game.** -/
def ThresholdPlayed : Prop := ∀ (τ : Types) (O α : Type) (RO : O → Type) (S : Scheme τ O RO) (M : Model S) (C : Finset τ.Id)
  (win : Goal S α), PlayedBy (M.game C win) Move.isOracle (thresholdCode M C win)
/-- The game of forgery with chosen messages as code, where `fresh` tests the forgery against the log. -/
def forgeryCode (Γ : SigScheme Q R) (fresh : Bytes × Γ.Sig → List (Bytes × Option Γ.Sig) → Prop) :
    Code Γ.PK (Two R fun _ : Bytes => Option Γ.Sig) (Bytes × Γ.Sig) Unit R Prop :=
  ⟨(Γ.PK × Γ.SK) × List (Bytes × Option Γ.Sig), fun _ => (fun k => (k.1, k, [])) <$> Γ.keygen,
    fun x s => (fun r => (r.1, s.1, r.2)) <$> Γ.oracle s.1.2 x s.2,
    fun f s => (· ∧ fresh f s.2) <$> Γ.verify s.1.1 f.1 f.2⟩
/-- **EUF-CMA and SUF-CMA.** -/
def ForgeryPlayed : Prop := ∀ (Q : Type) (R : Q → Type) (Γ : SigScheme Q R),
  let c₁ := forgeryCode Γ fun f log => f.1 ∉ log.map Prod.fst; let c₂ := forgeryCode Γ fun f log => (f.1, some f.2) ∉ log
  PlayedBy (c₁.run · ()) Sum.isLeft c₁ ∧ PlayedBy (c₂.run · ()) Sum.isLeft c₂ ∧
    ∀ E B, Γ.euf E B = E.Pr (c₁.run B ()) ∧ Γ.suf E B = E.Pr (c₂.run B ())
/-- Each classical program with `h` oracle calls, and any messages, is a quantum adversary with no query. So a bound at shadows holds for it, and
a scheme that it breaks is broken in the quantum game too. -/
def ClassicalPlays : Prop := ∀ (I Q α : Type) (R : Q → Type) o (p : I → Prog Q R α) j h, (∀ i, Law.Calls o (p i) h) →
  ∃ A : Attacker I Q R α, A.Caps o j 0 0 h ∧ (∀ enc, A.Usual o enc 0 0 h) ∧ A.shadow = p
/-- A control: a host that logs oracle calls plays no such game. -/
def LoggedFails : Prop := let c : Code Unit (fun _ : Unit => Bool) Bool Unit (fun _ : Unit => Bool) Prop :=
    ⟨ℕ, fun _ => pure ((), 0), fun x n => (·, n + 1) <$> call x, fun _ n => pure (n = 0)⟩
  ¬ PlayedBy (c.run · ()) (fun _ => true) c
/-- **Stock ML-DSA-65 at `2^128` queries in `2^64` layers,** with `2^128` classical calls, `2^64` signatures and 1,000 passes. The solvers are
those of `StockQuantum`. The added term lies far under the search among challenges, which the term for SelfTargetMSIS holds and the
usual estimate puts at `d q / 2^225 = 2^-33`. -/
def StockAtDepth : Prop := ∀ (Z : Type) (V : Z → Type) [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z))
  (A : Attacker ((Rho × Mat) × Vec 6 Fq) ((Bytes ⊕ Z) ⊕ Bytes) (Two (Two (fun _ => Out) V) fun _ => Option Sig) (Bytes × Sig)) enc,
  A.Usual Sum.isLeft enc (2 ^ 128) (2 ^ 64) (2 ^ 128) → Sends Sum.isLeft A.shadow (2 ^ 64) →
  let F := toKeyOnly ν 1000 A.shadow; let W := World.romWith ν; let p := W.mlwe65 (toMlwe W true 55 F) + W.stmsis65 (toStmsis W true F)
  W.euf65 true 1000 A.shadow ≤ (1 + 1 / 2 ^ 100) * p + 1 / 2 ^ 185 ∧
  W.suf65 true 1000 A.shadow ≤ (1 + 1 / 2 ^ 100) * (p + W.msis65 (toMsisStrong ν Stock.key 1000 A.shadow)) + 1 / 2 ^ 185
end Quantum
