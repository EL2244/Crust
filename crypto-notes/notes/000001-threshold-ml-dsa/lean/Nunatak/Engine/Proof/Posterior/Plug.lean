import Nunatak.Engine.Proof.Posterior.Alike
import Nunatak.Engine.Proof.Toward.EagerProof
import Nunatak.Engine.Proof.Toward.Via
/-! # The engine toward a corrupt signer, over the box

The host in which both proofs toward a corrupt signer are simulated reads the hidden values of its table of seeds in three
plug-ins alone. This file writes these plug-ins as questions to the box (`plugBox`, `hookBox`), and states the two claims of
this part of the proof.

* `RedrawHop`: that host agrees on live runs, over a uniform table, whether a batch joins signing with the hidden seed's own
  signing fields or with fields drawn afresh.
* `PiecesUnread`: that host does not read the piece of the key that the fixed party lacks, apart from signing itself. -/
noncomputable section
namespace Nunatak.Engine.Posterior
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Laws
open scoped ENNReal

/-- **The signing fields may be drawn afresh.** With both proofs toward a corrupt signer simulated, and for all pieces of the
honest dealer that are the true ones apart from the piece that the fixed party lacks: the host in which a batch joins signing
with the hidden seed's own signing fields agrees on live runs, in the mean over a uniform table of seeds, with the host in which
these fields are drawn afresh given what a corrupt signer saw of them. It says nothing of runs with a slip. -/
def RedrawHop : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey) (pc : Party → ModPair), (∀ p, p ≠ c.party → pc p = truePiece c s named p) →
  SameMix (hostSeven H E Fpr c a s named keys (keepFields c) pc) startStage seenStage
    (hostSeven H E Fpr c a s named keys (redrawFields c a.2 (truePiece c s named)) pc) startStage seenStage

/-- **The hidden piece of the key is not read.** With both proofs toward a corrupt signer simulated, the host is the same for any
two families of pieces of the honest dealer that agree apart from the piece that the fixed party lacks. Signing itself keeps the
true pieces in both. -/
def PiecesUnread : Prop := ∀ [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (F : Field₂) (M : EtaMac)
    (Fpr : PairKey → Sid → Seed F M) (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair)
    (keys : Party → PairKey) (κ : FieldKernel F M) (pc pc' : Party → ModPair), (∀ p, p ≠ c.party → pc p = pc' p) →
  hostSeven H E Fpr c a s named keys κ pc = hostSeven H E Fpr c a s named keys κ pc'

section Plug
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- A seed with its hidden values set to `ω`. -/
def setOmega (v : Seed F M) (ω : Omega M) : Seed F M := { v.withFields ω.1 with halves := ω.2.1, halvesB := ω.2.2 }
/-- The hidden values of a seed. -/
def getOmega (v : Seed F M) : Omega M := (v.fields, v.halves, v.halvesB)

variable (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey) (piece : Party → ModPair) (A : Mat)
/-- The table of seeds with the hidden values of the seeds that `c.party` lacks set to those of `T`. -/
def withTable (Θ : SeedTable F M) (T : Sid → Omega M) : SeedTable F M :=
  fun n => if n.1 = c.party then setOmega (Θ n) (T n.2) else Θ n
/-- The seeds of a piece whose key the forger named, as a read for a request gives them. -/
def namedSeeds (rq : Request) (sd : Sid) (K : Piece) : Sid → Seed F M := cutAt rq sd (Fpr (keys (rq.plan.roles (lacking K))))
/-- What the corrupt signer `i` knows of the batch of a request. -/
def known (rq : Request) (sd : Sid) (i : Signer) : Known F M :=
  ⟨rq, sd, i, namedSeeds Fpr keys rq sd (pieceOf i), namedSeeds Fpr keys rq sd 2, keyPieceAt piece rq.plan.roles (pieceOf i)⟩
/-- The pieces `J` of nonces that signing holds, by the name of their batch and their slot. -/
def heldAt (J : Piece) (z : RState F M) (st : Protocol.State M) (s : Sid) (n : Fin cap) : Option NoncePiece :=
  (z.indexOf (s, n.val)).map fun k => (st.nonces.getD k ⟨1, 0, 0, fun _ => none, fun _ => false⟩).X J
/-- The first run under a name. -/
def runAt (z : RState F M) (sd : Sid) : Option (Run F M) := z.runs.find? (·.sid = some sd)
/-- The question with which a batch with the corrupt signer `i` joins signing. -/
def joinOf (rq : Request) (sd : Sid) (i : Signer) (z : RState F M) (st : Protocol.State M) : Question F M :=
  .join (known Fpr keys piece rq sd i) (((runAt z sd).map (·.gOld)).getD 0)
    (((runAt z sd).map fun r => Inputs.halvesOf r.st true).getD []) (((runAt z sd).map fun r => Inputs.halvesOf r.st false).getD [])
    (heldAt (pieceOf (1 - i)) z st)

variable {Q : Type} {R : Q → Type}
/-- One question to the box. -/
def askBox (x : Question F M) : Prog (Q ⊕ Question F M) (Two R Question.Reply) x.Reply :=
  call (R := Two R Question.Reply) (Sum.inr x)
/-- One call beside the box. -/
def beyond (y : Q) : Prog (Q ⊕ Question F M) (Two R Question.Reply) (R y) := call (R := Two R Question.Reply) (Sum.inl y)
/-- The signing fields with which a batch joins signing, from the box. -/
def askFields (rq : Request) (sd : Sid) (z : RState F M) (st : Protocol.State M) :
    Prog (Q ⊕ Question F M) (Two R Question.Reply) (Fields M) :=
  match (if c.active then signerOf c rq.plan.roles else none) with
  | none => askBox (.free sd)
  | some i => askBox (joinOf Fpr keys piece rq sd i z st)
variable (Θ : SeedTable F M)
/-- A batch joins signing with the signing fields from the box. -/
def settleBox (rq : Request) (sd : Sid) (z : RState F M) (st : EagerState F M) :
    Prog (Q ⊕ Question F M) (Two R Question.Reply) (EagerState F M × List ℕ) := do
  let ω ← askFields c Fpr keys piece rq sd z st.proto
  pure (let r := ideal c A piece (seedsWith c rq.plan.roles sd (fetched c Fpr keys Θ rq sd) ω) rq sd z st.proto
    ({ st with proto := r.1 }, r.2))
/-- What a corrupt signer sees of the dealer's values, from the box. -/
def viewBox (rq : Request) (sd : Sid) (i : Signer) (key : ModPair) :
    Prog (Q ⊕ Question F M) (Two R Question.Reply) (Dealt × Tags M) :=
  if c.At rq.plan.roles (roleOf i) ∧ key = keyPieceAt piece rq.plan.roles (pieceOf i) then
    (fun y => (y.2, y.1)) <$> askBox (.first (known Fpr keys piece rq sd i))
  else (fun T => viewOf A rq sd (fetched c Fpr keys (withTable c Θ T) rq sd) i key) <$> askBox .peek
/-- The honest signer's half toward a corrupt signer, from the box. -/
def halfBox (rq : Request) (sd : Sid) (me : Signer) (g : ℕ → Vec 5 (ZMod 8)) (m t : List (Opening .commit)) (o : ℕ) :
    Prog (Q ⊕ Question F M) (Two R Question.Reply) (Opening .commit) :=
  if c.At rq.plan.roles (roleOf (1 - me)) then askBox (.half (known Fpr keys piece rq sd (1 - me)) g m t o)
  else (fun T => halfOf A rq sd (fetched c Fpr keys (withTable c Θ T) rq sd) me g m t o) <$> askBox .peek
end Plug

section Hosts
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M)
  (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair) (keys : Party → PairKey) (Θ : SeedTable F M)
/-- The calls of the engine over the box: the world's oracles, the engine's oracles and the questions to the box. -/
abbrev BoxCall (W : World) (F : Field₂) (M : EtaMac) := (W.Q ⊕ Call F M) ⊕ Question F M
/-- The answers to the calls of the engine over the box. -/
abbrev BoxReply (W : World) (F : Field₂) (M : EtaMac) : BoxCall W F M → Type := Two (Two W.R (Call.Reply F M)) Question.Reply
/-- The hook whose batches join signing with the fields from the box. -/
def hookBox : Hook F M (EW H E) (BoxCall (EW H E) F M) (BoxReply (EW H E) F M) (EagerState F M) :=
  { (hookStay H E Fpr c a s named keys (keepFields c) Θ).via beyond with
    settle := fun _ => settleBox c Fpr keys (truePiece c s named) a.2 Θ }
/-- The plug-ins that ask the box. -/
def plugBox : Plug F M (BoxCall (EW H E) F M) (BoxReply (EW H E) F M) (EagerState F M) :=
  { (plugSeven H E Fpr c a s named keys (keepFields c) Θ).via beyond with
    settle := settleBox c Fpr keys (truePiece c s named) a.2 Θ
    view := viewBox c Fpr keys (truePiece c s named) a.2 Θ
    half := halfBox c Fpr keys (truePiece c s named) a.2 Θ }
/-- **The engine's operations over the box.** -/
def opsBox (pc : Party → ModPair) :
    Ops F M (EW H E) (BoxCall (EW H E) F M) (BoxReply (EW H E) F M) (EagerState F M × Store F M) :=
  Ops.stage (plugBox H E Fpr c a s named keys Θ) a.2 (Ops.honest (hookBox H E Fpr c a s named keys Θ) a.2 c pc) c pc
end Hosts
end Nunatak.Engine.Posterior
