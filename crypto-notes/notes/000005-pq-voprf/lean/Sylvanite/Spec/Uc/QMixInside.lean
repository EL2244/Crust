import Sylvanite.Spec.Uc.QMix
import Sylvanite.Spec.Final.Sylvanite
import Sylvanite.Spec.Math.Quantum.ZkDefs
import Sylvanite.Spec.Lemmas.Math.Quantum.ClosureMore
/-!
The client that runs inside, Blind with simulated proofs on the true inputs and the real Finalize, and the start of an
all-dummy session, which uses only the lengths of the inputs. Also helpers that carry typed entries over to strings
and mark as foreign the hash strings whose key is not listed.
-/
namespace Sylvanite.Final.Uc
open Function (partialInv)
open Quantum Suite Seeding Bridge

section Typed
variable {S : Suite} {X : S.cl.Sim} (code : X.Code) (ck : S.ClientKey) (tag : S.H.Tag)
  (h : Fin S.P.e → S.P.F)

/-- A simulated proof for a view drawn from `p`. -/
noncomputable def simAttempt (p : PMF (Option (S.View X))) :
    Comp (AP S.cl.R) APR (Option (S.Request × (S.P.Slot → S.P.F))) :=
  Comp.coin p >>= fun
  | none => pure none
  | some v => Option.map (fun π => (⟨v.1, π⟩, v.2.2.2)) <$> code ⟨ck.kid, tag, h, v.1⟩ ck.K v.2.1 v.2.2.1

/-- An attempt of Blind on the points `x`, without the norm test. -/
noncomputable def oneAttempt (inputs : S.Inputs) (x : Fin S.P.nMain → S.P.F) :
    Comp (AP S.cl.R) APR (Option (S.Request × S.ClientState)) := do
  let sel ← Comp.coin S.Dsel
  Option.map (fun r => (r.1, ⟨ck.kid, tag, inputs, r.1.ct, sel, S.blindOf (S.slotX x sel) r.2⟩)) <$>
    simAttempt code ck tag h (S.view X ck tag h (S.slotX x sel) fun c => S.P.slots c.w)

/-- All attempts, and the entries that they program. -/
noncomputable def attemptsOf {α} (c : Comp (AP S.cl.R) APR (Option α)) :
    S.M ((ℕ × Option α) × S.cl.L) :=
  letI := S.cl.decQ
  liftCl ((retryN c S.P.blindTries).sim patch [])

noncomputable def oneBlind (inputs : S.Inputs) :
    S.M ((ℕ × Option (S.Request × S.ClientState)) × S.cl.L) := do
  let some h := S.H.toH (← Suite.hash (.ht ck.kid tag)) | pure ((0, none), [])
  let x ← forFin fun i => S.H.toX <$> Suite.hash (.h1 ck.kid tag (inputs i))
  if ∃ i, x i = 0 then pure ((0, none), []) else attemptsOf (oneAttempt code ck tag h inputs x)

noncomputable def blankBlind :
    S.M ((ℕ × Option (S.Request × (S.P.Slot → S.P.F))) × S.cl.L) := do
  let some h := S.H.toH (← Suite.hash (.ht ck.kid tag)) | pure ((0, none), [])
  attemptsOf (simAttempt code ck tag h (S.dummyView X ck tag h))
end Typed

/-- The part of the strings of `q` that the typed answer does not use. -/
noncomputable def restOf {Bq A Q : Type} {R : Q → Type} [Nonempty A] (β : Bridge Bq A Q R) (q : Q) :
    Comp Bq (RB Bq A) (β.Rest q) :=
  open Classical in
  if Subsingleton (β.Rest q) then pure (Classical.arbitrary _) else
  (fun w => (β.split q w).2) <$> β.readList q Finset.univ.toList

/-- Typed entries as entries for their strings. -/
noncomputable def lowerLog {Bq A Q : Type} {R : Q → Type} [Nonempty A] (β : Bridge Bq A Q R) :
    Log Q R → Comp Bq (RB Bq A) (Log Bq (RB Bq A))
  | [] => pure []
  | e :: E => do
    let t ← restOf β e.1
    (Finset.univ.toList.map (fun i => ⟨β.enc ⟨e.1, i⟩, (β.split e.1).symm (e.2, t) i⟩) ++ ·) <$>
      lowerLog β E

variable {P : Params} {C : Consts P} {N : Proofs P C.hashes} (W : (C.suite N).Codec)
  (Good : P.PkWit → Prop) (β : Bridge Bytes Block (C.seeding N).Q (C.seeding N).R)
  (ι : ∀ q, Comp Bytes (RB Bytes Block) (TR C N q))
  {X : (C.suite N).cl.Sim} (code : X.Code) (foreign : List Bytes → Bytes → Bool)

/-- Entries of the client proof's oracle among all typed queries. -/
def clLog (E : (C.suite N).cl.L) : Log (C.seeding N).Q (C.seeding N).R :=
  E.map fun e => ⟨.inl (.inr (.inl e.1)), e.2⟩

/-- A typed program that returns entries, on strings. -/
noncomputable def onStrings {α} (c : (C.suite N).M (α × (C.suite N).cl.L)) :
    Comp Bytes (RB Bytes Block) (α × Log Bytes (RB Bytes Block)) := do
  let o ← (liftR ((C.seeding N).lift c) : Comp (TQ C N) (TR C N) _).subst ι
  (o.1, ·) <$> lowerLog β (clLog o.2)

/-- The scheme, read from strings by `ι`. -/
noncomputable abbrev lowered : Scheme Bytes (RB Bytes Block) ℕ := (typed W (attempts W) Good).lower ι

/-- Blind on the true inputs with simulated proofs, and the real Finalize. -/
noncomputable def one : Inside (lowered W Good ι) where
  St := Option (C.suite N).ClientState
  foreign := foreign
  start ck info inputs := match partialInv W.tag info, partialInv W.inputs inputs with
    | some t, some xs => Prod.map (Prod.map id (Option.map (Prod.map W.req some))) id <$>
        onStrings β ι (oneBlind code ck t xs)
    | _, _ => pure ((0, none), [])
  finish := (lowered W Good ι).finalize

/-- The start of an all-dummy session. It uses the lengths of the inputs only. -/
noncomputable def dummyStart (ck : (C.suite N).ClientKey) (info : Bytes) (lens : List ℕ) :
    Comp Bytes (RB Bytes Block) ((ℕ × Option (Bytes × Option (Dummy P))) × Log Bytes (RB Bytes Block)) :=
  match partialInv W.tag info with
  | some t => if lens.length ≠ P.nMain ∨ ∃ n ∈ lens, 65535 ≤ n then pure ((0, none), []) else
    Prod.map (Prod.map id (Option.map fun o => (W.req o.1, some (ck.kid, t, o.1.ct, o.2)))) id <$>
      onStrings β ι (blankBlind code ck t)
  | none => pure ((0, none), [])

/-- The key id in a query of H1, the tag hash, H2 or the check hash. -/
def kidOf : (C.seeding N).Q → Option Digest
  | .inl (.inl (.h1 kid ..)) | .inl (.inl (.ht kid _)) | .inl (.inl (.h2 kid ..))
  | .inl (.inl (.hc kid ..)) => some kid
  | _ => none

/-- Strings of these hashes whose key is not listed. -/
noncomputable def fgn (refs : List Bytes) (b : Bytes) : Bool :=
  ((β.dec b).bind fun x => kidOf x.1).any fun kid => kref C kid ∉ refs

end Sylvanite.Final.Uc
