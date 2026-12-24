import Refine.Nunatak.Proof.Whole.Sem
import Refine.Nunatak.Proof.Game.Act
/-! # A delivery: the statement that the proof of exchange calls -/
noncomputable section
namespace Refine.Nunatak.Whole
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function
open _root_.Nunatak.Engine (Call Plan Request Sid B32 PairKey RState RandState Seed Part toCap records)
open Refine.Nunatak.Engine Refine.Nunatak.Engine.Exchange Refine.Nunatak.Wire Refine.Nunatak.Batch
open Refine.Nunatak.Code (Honest)
open nunatak (Abort)

variable (Y : Scene)
/-- The books after a change of party p's note. -/
def Books.noted (B : Books) (p : Party) (f : Note → Note) : Books :=
  { B with notes := { B.notes with party := update B.notes.party p (f (B.notes.party p)) } }
/-- The books once the stage of p is cleared (enter p none). -/
def Books.cleared (B : Books) (p : Party) : Books :=
  Books.noted { B with stage := update B.stage p none } p ({ · with working := none })
/-- The books once the batch has joined signing and p counts as having finished it. -/
def Books.joined (B : Books) (p : Party) (plan : nunatak.engine.Plan) (rq : Request) (sid : Sid) : Books :=
  let B₁ : Books := if b64Bytes sid ∈ B.notes.names.batches then B else { B with notes := { B.notes with
    names := joinNames B.notes.names rq.plan.roles (b64Bytes sid) plan
    link := update B.notes.link (b64Bytes sid) (b32Bytes (Y.seed rq.plan.roles 2 sid).onlineMac) } }
  { B₁ with notes := { B₁.notes with kept := (b64Bytes sid, p) :: B₁.notes.kept } }
/-- The result and the books at the end of a call of exchange that finishes, from the books B at its start. -/
def finished (B : Books) (p : Party) (plan : nunatak.engine.Plan) (rq : Request) (sid : Sid) : Except Abort Unit × Books :=
  let B₂ := Books.joined Y (Books.cleared B p) p plan rq sid
  match keep (b64Bytes sid) plan (B₂.notes.party p) with
  | .ok n => (.ok (), Books.noted B₂ p fun _ => n.forget)
  | .error e => (.error e, Books.noted B₂ p (Note.forget ∘ dropPlan plan))
/-- **The finish.** The signer e' has taken the body that delivers its run. -/
def Finish : Prop := ∀ n s B u p x plan e run rq sid r (e' : nunatak.engine.Signer) P st' (u' : U),
  n < 2 ^ 20 - 1 → Joint Y n s B u → Honest Y.c p → s.party p = some x → x.preparing = some (.Running plan e) →
  B.stage p = some (.running run plan rq sid) → u.1.1.runs[run]? = some r →
  SignerAt (Y.setup rq r.me) (Y.inputs r rq sid) P st' e' → HoldsTags (Y.inputs r rq sid) P (bytes e'.tags.val) →
  e'.plan = plan → r.st.part = some P → st'.delivered → r.st.mine <+: st'.mine → r.st.theirs <+: st'.theirs →
  st'.mine.length ≤ r.st.mine.length + 1 →
  Runs Y (u.1.1.setRun run { r with st := st' }) →
  (let d := Y.delivery u.1.1 u.1.2.proto run { r with st := st', done := true } rq sid; Sees u' d.1 d.2) →
  ∃ y a x₁ x₂ x₃, nunatak.engine.Signer.prepared e' = ok (.Ok y) ∧
    nunatak.party.Party.keep { x with preparing := none } y = ok (a, x₁) ∧
    (match a with | .Ok _ => x₂ = x₁ | .Err _ => nunatak.party.Party.drop_plan x₁ plan = ok x₂) ∧
    nunatak.party.Party.forget x₂ = ok x₃ ∧ Code.said id a = (finished Y B p plan rq sid).1 ∧
    (Reached Y.calling x₃ → Joint Y (n + 1)
      { counted Y.C.O Y.K (Code.after s p [] [] x x₃ (s.approvals p) s.signs) rq.plan.roles plan (b64Bytes sid) with
        kept := (b64Bytes sid, p) :: s.kept } (finished Y B p plan rq sid).2 u')

end Refine.Nunatak.Whole
