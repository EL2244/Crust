import Graupel.Statement.Reductions.Rows
import Graupel.Statement.Reductions.SignLock
import Graupel.Turns.Whole.Statement.Signer
/-! # Graupel with tokens: the solvers below the ideal signer, for the count at the opening

These are the solvers of Graupel/Statement/Claim, with a last step that also counts the flag of the layer toTokens as a
win. -/
noncomputable section
namespace Graupel.Proof.Sign.Tokens.Listed
open Classical Finset Function Common
variable (C : Caps) (E : Two.Sign.Engine)
variable {Q Z β γ ρ σ : Type} {R : Q → Type} {V : Z → Type}
/-- The last step: the output is the flag, or a valid signature on a message whose μ is not listed. -/
def wins (c : Code R V β γ ρ σ) (pk : PK) (o : Output) (s : Tries β × σ) : Prog Q R Bool :=
  if o = flag then pure true else c.forges pk o s
/-- Graupel's game with one ideal signer, with this last step. Used in the proof alone. -/
def sign : Game (Public E) (Reply E) Output :=
  .on (Top.dist E) ((fun r => (r.1, r.2, Tries.start, ())) <$> Two.Sign.start E) (hosting C (signing C E) (·.1.pk))
    fun o s => wins (signing C E s.1) s.1.1.pk o s.2
/-- The ideal signer on the table that rows gives. -/
def tabled (rows : Holder → Prog Q R (Rowed E)) : Layer (Public E) (Reply E) Output Unit R Bool :=
  { Reductions.tabled C E rows with last := fun o s => wins (planted C E s.1) s.1.2.1.pk o s.2 }
/-- The ideal signer on the blocks that make gives. -/
def labelled (make : GeneratorSeed → Prog Q R (Streams × E.Block)) : Layer Given MidReply Output Unit R Bool :=
  { Reductions.labelled C E make with last := fun o s => wins (marking C E make s.1) s.1.1.pk o s.2 }
/-- The solver of the generator takes one sample a block. -/
def toBlocks := labelled C E (R := fun _ : Unit => Streams × E.Block) fun _ => call ()
/-- The real steps on fresh blocks, over the lock's game. -/
def toLock : Layer Given InReply Output Unit (Lock.Call.Reply (setup C E)) Bool :=
  { Reductions.toLock C E with last := fun o s => wins (locking C E s.1) s.1.pk o s.2 }
/-- The reduction to ring-LWE under the opening key, which builds the rows of Graupel.toOpening. -/
def toOpening := tabled caps engine (R := fun _ : Unit => openingRows.R × openingRows.R) fun k => do
  let x ← sample rowsSk.secret
  let rows ← sample (rowsSk.samples true x (payloadSk x k.s k.γ))
  let y ← call ()
  pure (seedOf x, rows, arrangeOk y.1 + payloadOkMoved k.D, arrangeOk y.2 + (payloadOkKey x k.s.1 + payloadOkLock k.D))
/-- The reduction to circular security, which builds the rows of Graupel.toCircular. -/
def toCircular := tabled caps engine (R := fun _ : Unit => circularRows.R × circularRows.R) fun k => do
  let v ← sample seedRest
  let y ← call ()
  let rows ← sample (unif (rowsOk.R × rowsOk.R))
  pure (seedOf (0, v), (y.1, y.2 + payloadSk (0, v) k.s k.γ), rows)
end Graupel.Proof.Sign.Tokens.Listed
