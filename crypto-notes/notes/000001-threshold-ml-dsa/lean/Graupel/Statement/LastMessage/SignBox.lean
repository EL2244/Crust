import Graupel.Statement.LastMessage.Base
open Graupel.Proof.Sign
/-! # Graupel: the game with one ideal party, won by any valid signature, and its solvers

The game and the solvers are those of the claim that counts at the first online round, but their last step reads no
list of signed messages: it returns whether the output is a valid signature. The layer `watch` above them has dropped
the outputs on finished messages. -/
namespace Graupel.Proof.Two.Sign.Blind
export Graupel.Proof.Sign (blank)
end Graupel.Proof.Two.Sign.Blind
noncomputable section
namespace Graupel.Proof.Two.Sign.Blind
open Classical Finset Function Graupel.Proof.Games Common
open Graupel (Key)
open Common (Game Layer Nothing)
variable {Q : Type} {R : Q → Type} (C : Caps) (E : Engine)

/-- One ideal party answers for all honest parties, and any valid signature wins. Used in the proof alone. -/
def sign : Game (Public E) (Reply E) Output :=
  .on (Top.dist E) ((fun r => (r.1, r.2, Sign.Tries.start, ())) <$> start E) (hosting C (Sign.signing C E) (·.1.pk))
    fun o s => (Sign.signing C E s.1).forges s.1.1.pk o (blank s.2)
/-- `Reductions.tabled` with a last step that reads no list: it plays the ideal signer on the table from `rows`. -/
def tabled (rows : Holder → Prog Q R (Rowed E)) : Layer (Public E) (Reply E) Output Unit R Bool where
  σ := (Plant E × Holder × GeneratorSeed) × Tries E.Block × Unit
  Z := Top
  V := Sign.Top.Ans E
  ν := Top.dist E
  first _ := do
    let (rho, seed, A) ← sample (unif (Key × Key × Mat)); let k ← sample (holder E rho A)
    let r ← (rows k).via fun x => call (Sum.inl x)
    pure (⟨rho, k.T, seed, r.2.1.2, r.2.2.2⟩, (⟨rho, seed, A, r.2.1.1, r.2.2.1⟩, k, r.1), .start, ())
  host := hosting C (planted C E) (·.2.1.pk)
  last o s := (planted C E s.1).forges s.1.2.1.pk o (blank s.2)
/-- `Reductions.labelled` with a last step that reads no list: it plays the ideal signer, and `make` gives the streams
and the block of each new block. -/
def labelled (make : GeneratorSeed → Prog Q R (Streams × E.Block)) : Layer Given MidReply Output Unit R Bool where
  σ := (Holder × GeneratorSeed) × Tries E.Block × Marks
  Z := Mid
  V := Sign.Mid.Ans
  ν := Mid.dist
  first _ := do
    let k ← sample (holders E); let K ← sample (unif GeneratorSeed); pure (k.given, (k, K), .start, fun _ => none)
  host := hosting C (marking C E make) (·.1.pk)
  last o s := (marking C E make s.1).forges s.1.1.pk o (blank s.2)
/-- The solver of the generator takes one sample a block: the streams and the block. -/
def toBlocks := labelled C E (R := fun _ : Unit => Streams × E.Block) fun _ => call ()
/-- `Reductions.toLock` with a last step that reads no list: the real steps on fresh blocks, over the lock's game. -/
def toLock : Layer Given InReply Output Unit (Lock.Call.Reply (setup C E)) Bool where
  σ := Holder × Tries E.Block × Cover
  Z := Empty
  V := Nothing
  ν e := e.elim
  first _ := (fun k => (k.given, k, .start, fun _ => none)) <$> sample (holders E)
  host := hosting C (locking C E) (·.pk)
  last o s := (locking C E s.1).forges s.1.pk o (blank s.2)
end Graupel.Proof.Two.Sign.Blind
