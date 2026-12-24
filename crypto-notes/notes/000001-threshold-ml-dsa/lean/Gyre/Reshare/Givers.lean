import Gyre.Reshare.Statement
/-! # Honest givers agree

In a resharing each old member sends one vector to each newcomer. The claims here say that the vectors of honest members lie on polynomials of the
old committee's degree. That a newcomer then has to leave out the vectors of corrupt members alone is a count, `Gyre.Records.Givers.AllBut`. The newcomer
takes its share by `pick`, and no claim here speaks of the code's decoder (`Gyre.Party.Many` does). The model and the limits are those of
`Gyre.Reshare.Statement`. The event reads all parties `j`, members of the new committee or not, and the new committee need not be fit.

The wider game here has no form for quantum queries to `G`, for strong forgery or for `t₁` alone: those extensions hold for the ordinary game.
The late game of `Gyre.Records.Late` has the same event, for the bounds on typed inputs against quantum queries.
The reduction `toOnline` is that of the ordinary claims, and `Gyre.Reshare.Realizes` counts the attempts that it starts. -/
noncomputable section
namespace Gyre.Reshare
open Common Classical Finset
open Gyre.Engine (Setup Party Poly View Members Coins Suite gyre)
open scoped BigOperators
variable {p : Setup} (Γ : Suite) (H : Bytes → Out) (E : Rho → Mat)

/-- In some resharing of a fit name, the slices for one party in the vectors that honest members have sent at one transcript lie on no
polynomials of the old committee's degree. -/
def State.Disagree (ω : Coins p) (s : State p) : Prop :=
  ∃ (old : Name p) (new : Committee p) (r : ℕ) (M : Members p) (V : View p) (j : Party p),
    let sid : Sid p := (⟨.reshare old new, r⟩, M)
    old.Fit ∧ ¬ ∃ P : Fin (5 * 256) → Poly p, ∀ k, old.com.cut (P k) = P k ∧
      ∀ i, (i, sid, .shares V []) ∈ s.said → old.com.at (P k) i = (slice (node Γ H E ω s sid i V).1.sent j).getD k 0
namespace Givers
/-- The run of `Gyre.Reshare.game`, with its coins. -/
def run (𝒜 : Adversary p) : (World.plain H E).Prog (Coins p × (Name p × Bytes × Sig) × State p) := do
  let ω ← sample (unif (Coins p))
  let (y, s, _) ← aside Ask.law (𝒜.serve (answer (σ := Unit) Γ H E (fun _ _ _ _ _ v z => pure (v, z)) ω) (⟨[], [], [], [], []⟩, ()))
  pure (ω, y, s)
/-- The adversary wins by the rule of `Gyre.Reshare.game`, or when honest givers disagree. -/
def game (NG N : ℕ) (𝒜 : Adversary p) : (World.plain H E).Prog Prop := do
  let (ω, (name, m, σ), s) ← run Γ H E 𝒜
  pure (((← accepts (World.plain H E).hash 55 (.of (name.key.1, E name.key.1) name.key.2) m σ) ∧ (∃ i, (s.stored i name).isSome) ∧
    name.Fit ∧ s.Protects name.root ∧ ¬ s.Excused name.root m ∧ s.born.length ≤ NG ∧ (s.first.map (·.2.2)).sum ≤ N) ∨ s.Disagree Γ H E ω)

/-- At the end of any run with the circuit `Γ`, honest givers agree but for luck. -/
def Agree (Γ : Suite) : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (qG a : ℕ), Bounded 𝒜 qG a →
  (World.plain H E).Pr ((fun y => y.2.2.Disagree Γ H E y.1) <$> run Γ H E 𝒜) ≤ (qG + p.T * a) * luck p
/-- Each adversary wins this game at least as often as the ordinary one. -/
def Wider (Γ : Suite) : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N : ℕ),
  (World.plain H E).Pr (Reshare.game Γ H E NG N 𝒜) ≤ (World.plain H E).Pr (game Γ H E NG N 𝒜)
/-- The bound of `Gyre.Reshare.Realizes` holds for this game, with luck counted once. -/
def Realizes : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a : ℕ), Bounded 𝒜 qG a →
  let W := World.plain H E
  W.Pr (game gyre H E NG N 𝒜) ≤ ∑ g ∈ range NG, W.Pr (Online.game W false (toOnline H E g N 𝒜)) + (qG + p.T * a) * luck p
/-- So does the bound of `Gyre.Reshare.Unforgeable`. -/
def Unforgeable : Prop := ∀ (p : Setup) H E (𝒜 : Adversary p) (NG N qG a L : ℕ), Bounded 𝒜 qG a → 6 ≤ L →
  let W := World.plain H E
  W.Pr (game gyre H E NG N 𝒜) ≤ ∑ g ∈ range NG, (W.euf65 true L (Online.toStock W L (toOnline H E g N 𝒜)) +
      ∑ τ ∈ range N, W.mlwe65 (Online.toMlwe W false L (toOnline H E g N 𝒜) τ)) +
    NG * (N * (𝔼 rho, min 1 (7 / 4 * Common.Regularity.fine (E rho))) + N / 2 ^ 299) + (qG + p.T * a) * luck p
end Givers
end Gyre.Reshare
