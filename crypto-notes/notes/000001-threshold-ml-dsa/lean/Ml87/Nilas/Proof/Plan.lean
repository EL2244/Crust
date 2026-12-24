import Ml87.Nilas.Statement.Bound
import Ml87.ShortLived.Proof.Plan
-- A copy of `Nilas.Proof.Plan` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The game's run and the events that the proof follows

`Nilas.Proof.Steps.Plan` has the steps. -/
noncomputable section
namespace Nilas.Plan
open Common ShortLived Classical Finset Function
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

/-- The game's run, up to its output and last state. -/
def run (n : ℕ) (𝒜 : Adversary P I) : Code I.PK P.b ((Rho × Mat) × Output I × State P I) := do
  let a ← sample (unif (Rho × Mat))
  let keys := List.ofFn (← each n fun _ => onH P I I.keygen)
  let r ← ((𝒜 (a, keys.map (·.1))).serve (host P I a) ⟨keys, [], fun _ => none, 0, []⟩).via (signing P I keys)
  pure (a, r.1, r.2)

/-! ## Worlds -/
/-- How the protocol's points are answered, and the laws of the oracles below. -/
structure World where (Z : Type) (V : Z → Type) (ν : (z : Z) → PMF (V z)) (ans : (x : Point I.PK P.b) → Prog Z V x.Ans)
variable {P I} in
def World.prob (w : World P I) (p : Code I.PK P.b Prop) : ℝ := (lazy w.ν (p.via w.ans) (fun _ => none) True).toReal
/-- The real world. -/
def real : World P I := ⟨Point I.PK P.b, Point.Ans, Point.law, fun x => call x⟩

/-! ## Events -/
/-- The certified vouch of an output. -/
def certVouch (a : Rho × Mat) (out : Output I) : Code I.PK P.b Vouch := do
  let h ← G (.list out.L); pure ⟨h, out.c.S, out.c.pk a, out.c.terms⟩
variable {P I}
/-- Party `p` wins: never corrupted, named at a place of the signer set, with fewer approvals than signatures. -/
def Winner (out : Output I) (g : State P I) (v : Vouch) (p : ℕ) : Prop :=
  ∃ j ∈ out.c.S, ∃ k, g.keys[p]? = some k ∧ p ∉ g.corrupt ∧ out.L.key j = some k.1 ∧
    g.approvals p v (formatted out.ctx out.M) < out.sigs.length
/-- Run `ℓ`, of party `p`, finished on `v`. -/
def FinishedOn (a : Rho × Mat) (g : State P I) (p : ℕ) (v : Vouch) (ℓ : ℕ) : Prop :=
  ∃ r, g.runs ℓ = some r ∧ r.p = p ∧ r.vouch a = some v
/-- Run `ℓ` finished on `v`, and its party wins. -/
def WinningRun (a : Rho × Mat) (out : Output I) (g : State P I) (v : Vouch) (ℓ : ℕ) : Prop :=
  ∃ p, Winner out g v p ∧ FinishedOn a g p v ℓ
variable (P I)
/-- An honest win: the points are distinct, and some run finished on the certified vouch whose party wins. -/
def honest : (Rho × Mat) → Output I → State P I → Vouch → List (Vec 8 (ZMod 16)) → Code I.PK P.b Prop :=
  fun a out g v pts => pure (pts.Nodup ∧ ∃ ℓ, WinningRun a out g v ℓ)
/-- No other message that a Reveal of a run on the certified vouch took has the digest of the output's message. -/
def apart (a : Rho × Mat) (out : Output I) (g : State P I) (v : Vouch) : Code I.PK P.b Prop := do
  let pk := out.c.pk a; let msg := formatted out.ctx out.M
  let mu ← digest hashH pk msg
  let others ← ((g.log.filter fun e => e.2.1 = v ∧ e.2.2 ≠ msg).map (·.2.2)).mapM (digest hashH pk)
  pure (mu ∉ others)
/-- An honest win with distinct digests. -/
def honestApart : (Rho × Mat) → Output I → State P I → Vouch → List (Vec 8 (ZMod 16)) → Code I.PK P.b Prop :=
  fun a out g v pts => do let d ← apart P I a out g v; pure (d ∧ pts.Nodup ∧ ∃ ℓ, WinningRun a out g v ℓ)

/-! ## The steps
Steps 2, 3 and 5 hold under the rules on oracles, so that one proof serves classical and quantum adversaries. -/
/-- The bounds on the identity scheme and on the adversary's moves that the steps take. -/
def Given (qS U w qI : ℕ) (𝒜 : Adversary P I) : Prop := Bounded I qI ∧ Moves P I 𝒜 qS U w
end Nilas.Plan
