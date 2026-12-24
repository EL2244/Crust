import Refine.Nunatak.Proof.Sem
import Refine.Nunatak.Proof.Wire
import Refine.Nunatak.Proof.Fill
/-! # The party's marks and items, read as notes -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Function Wire
open nunatak (Abort)

/-- An item of the crate as an item of Statement.Wire. -/
def itemOf (i : nunatak.party.Item) : Item :=
  ⟨i.kind.val, i.pos.val, i.name.map fun x => (bytes x.1.val, x.2.val), bytes i.body.val⟩
/-- The party's marks as a note with no session. -/
def noteOf (x : nunatak.party.Party) : Note := ⟨(marks x).1, (marks x).2.1, (marks x).2.2, none, x.made.val, working x⟩
/-- Each attempt names a batch and a nonce that the party holds. -/
def Ranges (x : nunatak.party.Party) : Prop :=
  ∀ m ∈ x.attempts.val, m.batch.val < x.batches.val.length ∧ m.nonce.val < x.nonces.val.length
/-- The place of the nonce of attempt t. -/
def nonceAt (x : nunatak.party.Party) (t : ℕ) : ℕ := (x.attempts.val[t]?).elim 0 (·.nonce.val)
/-- The attempt of a step in flight. -/
def Step.attempt : nunatak.party.Step → Option ℕ
  | .Started t _ | .Opened t _ | .Answered t _ => some t.val
  | .Done => none
/-- The steps of the party's session. -/
def stepsOf (x : nunatak.party.Party) : List nunatak.party.Step := x.signing.elim [] (·.steps.val)
/-- Drops the nonce of attempt t from the list of marks. -/
def dropIn (x : nunatak.party.Party) (l : List nunatak.party.NonceMark) (t : ℕ) : List nunatak.party.NonceMark :=
  l.modify (nonceAt x t) fun m => { m with spent := true, busy := false }
/-- The last attempt of this name in a batch where the party is E₂. -/
def lastAttempt (x : nunatak.party.Party) (id : Name) : Option ℕ :=
  ((List.range x.attempts.val.length).filter fun t =>
    (noteOf x).id t = id ∧ ∃ r ∈ (noteOf x).roles t, r.second = x.number).getLast?

theorem room64 (w : Words64) : Usize.max = 2 ^ 64 - 1 := by
  have := Usize.max_def; unfold Words64 at w; simp_all [Usize.numBits]
@[simp] theorem res_branch_ok {T E : Type} (v : T) :
    core.result.Result.Insts.CoreOpsTry.branch (.Ok v : core.result.Result T E) = ok (.Continue v) := rfl
@[simp] theorem res_branch_err {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTry.branch (.Err e : core.result.Result T E) = ok (.Break (.Err e)) := rfl
@[simp] theorem res_back {T E : Type} (e : E) :
    core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual T (core.convert.FromSame E)
      (.Err e) = ok (.Err e) := by
  simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
theorem vec_ext {T : Type} {a b : alloc.vec.Vec T} (h : a.val = b.val) : a = b := alloc.vec.Vec.ext a b h

end Refine.Nunatak
