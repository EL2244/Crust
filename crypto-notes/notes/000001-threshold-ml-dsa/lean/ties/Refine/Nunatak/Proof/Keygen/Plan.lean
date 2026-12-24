import Refine.Nunatak.Proof.Keygen.Run
/-! # The three parts of a round -/
noncomputable section
namespace Refine.Nunatak.Keygen
open Classical Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol _root_.Nunatak.Engine.Keygen
open nunatak (Abort)

variable [nunatak.Ext] {H : Hashes} {own : Bytes} {x x' : nunatak.keygen.Keygen} {st : State H}
/-- The parts of a round that the files of this folder prove. -/
def Receives (H : Hashes) : Prop := ∀ own x (st : State H) (incoming : Slice U8), Holds H own x st →
  nunatak.keygen.Keygen.receive x incoming ⦃ r x' =>
    Gives r (opened H own st (bytes incoming.val)) fun parts P => Parts H st parts P ∧ Took H st P x x' ⦄
/-- The heads of each message are what link_tag reads before the body. -/
def Heading (H : Hashes) (x : nunatak.keygen.Keygen) (st : State H) (r : ℕ) (box : Outbox field (kem H)) : Prop :=
  2 ≤ r → ∀ j, ∀ m ∈ box j, headBytes H m = (if st.role = 0 then [] else bytes (x.held.val[st.me.val]!).val) ++
    (finalOf r st.role (st.roles.symm j)).elim [] fun p => bytes (x.work.chains.val[p.val]!).val
def Sends (H : Hashes) : Prop := ∀ own x (st : State H) out box, x.step.val ≤ 8 → After H own x st → st.stage = x.step.val + 1 →
  Outs H st x.step.val out box → Heading H x st x.step.val box →
  nunatak.keygen.Keygen.send x out ⦃ reply _ => bytes reply.val = sealed H st x.step.val box ⦄
/-- act at the stage s. -/
def Acts (H : Hashes) (s : ℕ) : Prop := ∀ own x x' (st : State H) parts P, st.stage = s → Holds H own x st →
  Parts H st parts P → Took H st P x x' → nunatak.keygen.Keygen.act x' parts ⦃ r x'' =>
    match run H own (st.step noExt expandA (inbox H own st P)) with
    | some o => ∃ out, r = .Ok out ∧ x''.step = x.step ∧ o.2.stage = st.stage + 1 ∧ o.2.me = st.me ∧ After H own x'' o.2 ∧
        Outs H o.2 st.stage out o.1 ∧ Heading H x'' o.2 st.stage o.1
    | none => r = .Err (refusal H own st (early H x st) P) ⦄

end Refine.Nunatak.Keygen
