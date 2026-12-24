import Rime.BoundSessions.Proof.Game.Base.Spec
import Rime.BoundSessions.Statement.IdentityStep
import Rime.Proof.IdentityClaims
/-! # Bound sessions: the terms of key generation with hedged identity keys

The terms of the inner game with the price of the hedged forger in place of euf, and the rows of the forgers that
stand behind other layers. -/
namespace Rime.BoundSessions.Identity
export Rime.Identity (hedged price strip)
end Rime.BoundSessions.Identity
namespace Rime.BoundSessions.Keygen
export Rime.Keygen (Fit alone calls width work)
end Rime.BoundSessions.Keygen
namespace Rime.BoundSessions.Model
export Rime.Model (setting Output claim)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Closed
export Rime.Model.Closed (side)
end Rime.BoundSessions.Model.Closed
namespace Rime.BoundSessions.Model.Identity
export Rime.Model.Identity (added headed)
end Rime.BoundSessions.Model.Identity
namespace Rime.BoundSessions.Bound
export Rime.Bound (Choice Fit mark)
export Common.Hop (Solver)
end Rime.BoundSessions.Bound
namespace Rime.BoundSessions.Wide
export Rime.Wide (of)
end Rime.BoundSessions.Wide
noncomputable section
namespace Rime.BoundSessions.Model.Identity
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.BoundSessions.Bound Rime.BoundSessions.Keygen Rime.BoundSessions.Identity

section
variable {G : Setting} (T : Signer G)
/-- The terms of key generation, with e for the identity keys and x r for what follows run r. -/
def keyed (c : Win) (C' : PieceSet G) (ld : Party G) (w : ℕ) (A : Attacker T) (v : Gains) (N : ℕ) (x : ℕ → ℝ) (e : ℝ) : ℝ :=
  let M := calls G w N
  (√(v.collide 1 M (1 / 2 ^ 512) + e
      + ∑ r ∈ range G.W.qG, solvers.run T c C' ld A (v.under id M) M (calls G w M) r (x r)
      + (√((G.W.qRun * M : ℕ) / 2 ^ 256 + G.W.qRun ^ 2 / 2 ^ 257 + (v.under id M).hideE 1 (calls G w M) (G.W.qRun / 2 ^ 512)
        + G.W.qRun ^ 2 / (2 * 2 ^ 512)) + (v.under id M).hideX 1 (calls G w M) (G.W.qRun / 2 ^ 512)) ^ 2
      + (v.hideE 1 M (G.n / 2 ^ 256) + G.n ^ 2 / (2 * 2 ^ 256))) + v.hideX 1 M (G.n / 2 ^ 256)) ^ 2
variable (δ : ℝ) (d : G.W.identity.Sig) (w : ℕ)
/-- The sum over the honest parties of the price at the hedged advantage of the forger of that party's key. -/
def identity (A : Attacker T) (v : Gains) (N : ℕ) : ℝ := ∑ i, price G w v N δ (hedged G.W.identity (forger T i d A))
/-- The price of inputs of FIPS 204's hash that begin like a head, with the hedged forger behind toRec. -/
def heading (A : Attacker T) (v : Gains) (N : ℕ) : ℝ :=
  headed G v (2 * calls G w N) (identity T δ d w ((Whole.toRec T).run A) v N)
/-- The terms on typed oracles, with rest for the sessions and, for the strong win, one term of MSIS in each counted run. -/
def whole (c : Win) (C' : PieceSet G) (ld : Party G) (A : Attacker T) (v : Gains) (N : ℕ)
    (rest : (weak : Bool) → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ) : ℝ :=
  keyed T c C' ld w A v N (fun r => let B := (toDealt T C' ld r).run A
    rest (c = .weak) B (v.under (max · (width G)) ((w + 1) * (N + 2))) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis T C').run B) else 0) (identity T δ d w A v N)
/-- The same with SHAKE128 under ExpandA. -/
def wide (C' : PieceSet G) (ld : Party G)
    (rest : Bool → (Dealt.Input G → Prog (Dealt.Call T) Dealt.Call.Reply Dealt.Output) → Gains → ℕ → ℝ)
    (c : Win) (A : Wide.Attacker T) (v : Gains) (N : ℕ) : ℝ :=
  keyed T c C' ld w ((Wide.toMat T).run A) (v.under (· + 1) 0) N (fun r => let B := (Wide.planted T C' ld r).run A
    rest (c = .weak) B (v.under (max · (width G)) ((w + 1) * (N + 2))) (N + 2) +
      if c = .strong then Strong.msis ((Sess.toMsis T C').run B) else 0)
    (identity T δ d w ((Wide.toMat T).run A) (v.under (· + 1) 0) N)
end

/-- The forgers behind toRec, behind toMat and behind both, as quantum programs that make no call of an oracle of the
problem in superposition. -/
def Rows : Prop := ∀ G (T : Signer G) C' ld w i d, Keygen.Fit T C' ld w →
  let F := (toRedraw T).comp ((toSigner G.W.identity i).comp (strip G.W.identity d)); let M := Wide.toMat T; let R := Whole.toRec T
  Solver (R.comp F) Call.isOra (fun _ => false) (fun A => forger T i d (R.run A)) (fun _ => ((), (), (), ())) (fun _ => True) 1
    (2 * work G w) False ∧
  Solver (M.comp F) Wide.mark (fun _ => false) (fun A => forger T i d (M.run A)) (fun _ => ((), (), (), ())) (fun _ => True) 2
    (2 * work G w + 1) False ∧
  Solver (M.comp (R.comp F)) Wide.mark (fun _ => false) (fun A => forger T i d (R.run (M.run A))) (fun _ => ((), (), (), (), ()))
    (fun _ => True) 2 (4 * work G w + 1) False
end Rime.BoundSessions.Model.Identity
