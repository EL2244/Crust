import Refine.MoulinMajorityFull.Proof.ClaimEvents
import Refine.MoulinMajorityFull.Proof.FipsPure
import Refine.MoulinMajorityFull.Proof.PartyState
import Refine.MoulinMajorityFull.Proof.RelayBase
/-! # A model of the approvals and withdrawals of Signer

The model answers each operator's call of the game on code on plain data, after it has formed the typed values from
the call's bytes, and it refuses with no change where a value cannot be formed. It leaves out the tests on values that
an operator names, since the program forms these values rightly; Proof.CallsSpec states them. A withdrawal takes back
a set of approvals at once, where the code loops over names. -/
open Common Rust MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Shared.Games
open Aeneas.Std (Result)

namespace Words
variable (X : Tables) {B W : Type}

/-- The largest 64-bit number. -/
def top : ℕ := 2 ^ 64 - 1
/-- The tests of Committee::from_bytes: the committee fits its form, and each host key passes the KEM's test. -/
def committeeTakes (r : Bytes) : Prop := CommitteeFits r ∧ ∀ p < committeeSize r, X.valid (hostAt r p) = true
/-- The hash of a committee's bytes. -/
def committeeHash (r : Bytes) : Bytes := X.hashed "cohort" [r]
/-- The label of a committee, as the game reads it. -/
def labelOf (r : Bytes) : Bytes := MoulinMajority.Approvals.labelOf r
/-- The title of a committee, as the game reads it. -/
def titleOf (r : Bytes) : Bytes := MoulinMajority.Approvals.titleOf r
/-- The ML-DSA public key of a report: ρ, its matrix, and the high bits of t. -/
def pkOf (x : Report) : PK := ⟨x.rho, X.ora (.a x.rho), high x.t⟩
/-- The bytes c decode as a signature, and the game's verifier accepts it on m under the key of the report x. -/
def verifies (x : Report) (m c : Bytes) : Prop := ∃ σ ∈ readSig c, Verifies X (pkOf X x) m σ
/-- What GroupKey::from_stored reads from a key file: the committee's bytes, the report and its bytes. It gives none
unless the committee passes its tests, the report reads on it and the certificate verifies. -/
def fromStored (d : Bytes) : Option (Bytes × Report × Bytes) := match fileParts d with
  | some (r, rep, c) => if committeeTakes X r then (match reportOn X r rep with
      | some x => if verifies X x (X.holding rep) c then some (r, x, rep) else none
      | none => none) else none
  | none => none
/-- The hash under which a message is approved for the stored share of this name. -/
def approval (nm : Dig) (m : Bytes) : Dig := X.hashOf "approval" [List.ofFn nm, m]
/-- The key of a report as bytes: ρ, then the packed vector t. -/
def keyBytes (x : Report) : Bytes := List.ofFn x.rho ++ packT x.t

variable (q : SignerQ B W)
/-- The stored share is no other party's: if the host key has a place in the share's committee, the share is that party's. -/
def owns (rec : Saved) : Prop := match partyOf rec.committee (q.party.host.ek X) with
  | some s => s = rec.party
  | none => True
/-- The stored share on the host's disk that has the committee and name of the given report and that the host owns, with
the bytes of its own report. -/
def ownKeyShare (given : Bytes) : Option (Saved × Bytes) := match reportIn given with
  | none => none
  | some rd => match q.party.host.files (fix 64 rd.committee) with
    | none => none
    | some b => match savedIn X rd.name b with
      | some rec => if owns X q rec then some (rec, (rec.report X).write) else none
      | none => none
/-- The host's own stored share has exactly this report. -/
def holds (rep : Bytes) : Prop := ∃ x ∈ ownKeyShare X q rep, x.2 = rep
/-- Notes the approval of the message m for the stored share nm, with what a certificate signs if vouch gave it. -/
def enter (nm : Dig) (m : Bytes) (holding : Option Bytes) : SignerQ B W :=
  let a := approval X nm m
  { q with party := { q.party with messages := Function.update q.party.messages a true },
           messages := Function.update q.messages a (some (nm, holding)) }
def takeBack (A : Dig → Prop) : SignerQ B W :=
  let kept (a : Dig) : Bool := q.party.messages a && !decide (A a)
  let live (r : ℕ) : Option (ℕ × ℕ × Chain (DutyQ B W)) := match q.party.phases r with
    | some a => if A a then none else q.party.waiting r
    | none => q.party.waiting r
  let held (a : Dig) : Option (Dig × Option Bytes) := if A a then none else q.messages a
  { q with party := { q.party with messages := kept, waiting := live }, messages := held }

/-- approve_key_generation. It is refused unless the disk says that no share stands under the process's committee, and it
panics if a count is at the largest 64-bit number. -/
def approveKey : Result (Shown × SignerQ B W) :=
  if q.party.host.lacks (fix 64 (committeeHash X q.party.committee)) then
    if q.party.keyGens < top ∧ q.keyGens < top then
      .ok (.word true, { q with party := { q.party with keyGens := q.party.keyGens + 1 }, keyGens := q.keyGens + 1 })
    else .fail .panic
  else .ok (.word false, q)

/-- approve, on the key file d, the context c and the message m. It passes if the file reads, the context has at most 255
bytes, the formatted message does not start as a certificate's does, and the host holds the file's report. -/
def approve (d c m : Bytes) : Result (Shown × SignerQ B W) := match fromStored X d with
  | none => .ok (.word false, q)
  | some (_, x, rep) =>
    if 255 < c.length then .ok (.word false, q)
    else if (formatted c m).head? = some 255 then .ok (.word false, q)
    else if holds X q rep then .ok (.word true, enter X q (fix 64 x.name) (formatted c m) none)
    else .ok (.word false, q)

/-- vouch, on the bytes of a report. It passes if the host's own stored share has this report and the disk says that the
mark stands, and it approves the message that certifies the report. -/
def vouch (rb : Bytes) : Result (Shown × SignerQ B W) := match ownKeyShare X q rb with
  | some (rec, reported) =>
    if reported = rb ∧ q.party.host.fault 2 = true then .ok (.word true, enter X q (fix 64 rec.called) (X.holding rb) (some (X.holding rb)))
    else .ok (.word false, q)
  | none => .ok (.word false, q)

def withdraw (c m : Bytes) : Result (Shown × SignerQ B W) :=
  if 255 < c.length then .ok (.word false, q)
  else .ok (.word true, takeBack q fun a => ∃ n a' v, q.messages a' = some (n, v) ∧ a = approval X n (formatted c m))

def withdrawVouches : Result (Shown × SignerQ B W) :=
  .ok (.word true, takeBack q fun a => ∃ n a' h, q.messages a' = some (n, some h) ∧ a = approval X n h)

def unvouch (rb : Bytes) : Result (Shown × SignerQ B W) :=
  .ok (.word true, takeBack q fun a => ∃ n a' v, q.messages a' = some (n, v) ∧ a = approval X n (X.holding rb))

/-- Both committees have one parameter set and one title, the new one has the higher order number, and no host key stands
in both. Committee::may_reshare_to tests the last three, and the first holds of all committees that fit. -/
def mayReshare (old new : Bytes) : Prop :=
  committeeClass old = committeeClass new ∧ orderNo (labelOf old) < orderNo (labelOf new) ∧ titleOf old = titleOf new ∧
    ∀ j < committeeSize new, ∀ i < committeeSize old, hostAt old i ≠ hostAt new j

/-- approve_resharing, at a party of the old committee. It passes if the key file and the new committee read, the host
holds the file's report, the committees fit and the count of runs is above 0. The runs add to those left, up to the
largest 64-bit number. -/
def resharing (d new : Bytes) (runs : ℕ) : Result (Shown × SignerQ B W) := match fromStored X d with
  | none => .ok (.word false, q)
  | some (old, x, rep) =>
    if ¬ (committeeTakes X new ∧ runs ≤ top) then .ok (.word false, q)
    else if ¬ holds X q rep then .ok (.word false, q)
    else if ¬ mayReshare old new then .ok (.word false, q)
    else if runs = 0 then .ok (.word false, q)
    else
      let pair := (fix 64 x.name, fix 64 (committeeHash X new))
      let left := ((q.party.approvals.old pair).map (·.2)).getD 0
      let ap := { q.party.approvals with old := Function.update q.party.approvals.old pair (some (new, min top (left + runs))) }
      .ok (.word true, { q with party := { q.party with approvals := ap } })

/-- approve_joining, at a party of the new committee. Beside the tests on the file, the committees and the count, the disk
must say that no share stands under the new committee. An earlier approval of that pair with runs left must name the
same old committee and key. -/
def joining (d new : Bytes) (runs : ℕ) : Result (Shown × SignerQ B W) := match fromStored X d with
  | none => .ok (.word false, q)
  | some (old, _, rep) =>
    if ¬ (committeeTakes X new ∧ runs ≤ top) then .ok (.word false, q)
    else if ¬ mayReshare old new then .ok (.word false, q)
    else if runs = 0 then .ok (.word false, q)
    else if ¬ q.party.host.lacks (fix 64 (committeeHash X new)) then .ok (.word false, q)
    else match reportOn X old rep with
      | none => .ok (.word false, q)
      | some y =>
        let pair := (fix 64 y.name, fix 64 (committeeHash X new))
        let same (j : JoinQ) : Prop := committeeHash X j.old = committeeHash X old ∧
          (∃ z : Report, keyBytes z = j.key ∧ X.keyHash z.rho z.t = X.keyHash y.rho y.t)
        match q.party.approvals.new pair with
        | some (first, left) =>
          if ¬ (left = 0 ∨ same first) then .ok (.word false, q)
          else
            let ap : ApprovalsQ := { q.party.approvals with
              new := Function.update q.party.approvals.new pair (some (⟨old, new, keyBytes y⟩, min top (left + runs))) }
            .ok (.word true, { q with party := { q.party with approvals := ap } })
        | none =>
          let ap : ApprovalsQ := { q.party.approvals with
            new := Function.update q.party.approvals.new pair (some (⟨old, new, keyBytes y⟩, runs)) }
          .ok (.word true, { q with party := { q.party with approvals := ap } })

def certServes (d : Bytes) : Prop :=
  ∀ z, fileParts d = some z → z.2.2.length = 3309 → Fips.Full (X.H (z.2.2.take 48))

def word : Public → Result (Shown × SignerQ B W)
  | .approveKey => approveKey X q
  | .approve d c m => if certServes X d then approve X q d c m else .fail .panic
  | .vouch rb => vouch X q rb
  | .withdraw c m => withdraw X q c m
  | .withdrawVouches => withdrawVouches X q
  | .withdrawVouch rb => unvouch X q rb
  | .approveResharing d new runs => if certServes X d then resharing X q d new runs else .fail .panic
  | .approveJoining d new runs => if certServes X d then joining X q d new runs else .fail .panic
  | _ => .ok (.word false, q)
end Words
end Refine.MoulinMajorityFull
