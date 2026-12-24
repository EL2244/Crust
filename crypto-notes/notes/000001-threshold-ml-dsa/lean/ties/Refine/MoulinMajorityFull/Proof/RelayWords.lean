import Refine.MoulinMajorityFull.Proof.ClaimEvents
import Refine.MoulinMajorityFull.Proof.RelayBase
import Refine.MoulinMajorityFull.Proof.RelayState
/-! # The relay's answers to the operators' calls

The relay first makes the code's tests on public bytes: the key file reads, the certificate decodes, the committees
fit, and the disk's fault lets the call pass. It then sends the call below, to the layer of approvals. The layer
refuses where the code refuses: on a false certificate, a stored share that the host does not hold, or a second key
file while an approval to join has runs left. The answer says whether the call passed. These calls pass also after the
source has failed, since none of them reads it.

*Reads below.* A point is an input of an oracle. A stop (Proof.ClaimFollow) sees only the points that a move reads
below. So the relay reads there each point at which code and game could part, before any refusal that follows it in
the code.
- H at the first 48 bytes of a certificate of 3,309 bytes, where SampleInBall can run out (certRead).
- The hash at "approval" of a name and a message M'. The code keys its approvals by this hash, and the layer keeps the
pairs. approve and vouch read it for the approved pair, and withdraw and withdrawVouch for each name among the
process's approvals. withdrawVouches hashes only pairs that were read when they were approved.
- The hash of the key in a file on which a party joins (keyHashing). The code and the layer form it only if an earlier
approval for that name and new committee has runs left. The relay reads it at each approval to join whose file reads
and whose disk is free, so that it stands among the points read.

*Not read.* The code's other hashes in these calls need no read below.
- Bad marks H only on inputs of 48 bytes, so tr, the hash of the public key, is never a stop.
- Code and layer key committees, the messages of certificates and the approvals of resharing by the same hashes.
- The word that operators compare before a resharing is formed rightly (Proof.SignerProgram), so its test passes.
- Where the code compares the bytes of a report, the layer compares hashes of keys. It reads them in the same move, so
a collision is a stop.
- KeyShare::read forms again the hashes at "record" and "image" of a file that a run of the host wrote, so they agree
at each table (Proof.KeyShareBytes). -/
open MoulinMajority MoulinMajority.Approvals
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup}

/-- The committee's bytes, the report and the decoded certificate of a key file, if they pass the tests of
GroupKey::from_stored on bytes and the report names the hash y. It does not verify the certificate, which the layer of
approvals does. -/
def fileAt (k : Kit G) (d y : Bytes) : Option (Bytes × File) := (fileParts d).bind fun (r, rep, c) =>
  match reportIn rep, readSig c with
  | some x, some σ => if KeysOk k r ∧ x.committee = y ∧ x.Reads ∧ rep = x.write then some (r, (x, σ)) else none
  | _, _ => none
/-- Reads a key file, and hashes its committee by a call below. It gives the committee's bytes, their hash, and the report
with its certificate. -/
def fileIn (k : Kit G) (d : Bytes) : Dn G (Option (Bytes × Bytes × File)) :=
  match fileParts d with
  | some (r, _, _) => (fun y => (fileAt k d y).map fun x => (x.1, y, x.2)) <$> hashing "cohort" [r]
  | none => pure none
/-- Reads H below at the first 48 bytes of a key file's certificate, if that has 3,309 bytes. Where the code would refuse
sooner, the read only adds a point to those of the move. -/
def certRead (d : Bytes) : Dn G Unit := match fileParts d with
  | some (_, _, c) => if c.length = 3309 then (fun _ => ()) <$> real (G := G) (.ora (.h (c.take 48))) else pure ()
  | none => pure ()
/-- Reads below the hash by which the code keys the approval of the message m under the name nm. -/
def approvalRead (nm m : Bytes) : Dn G Unit := (fun _ => ()) <$> hashing (G := G) "approval" [nm, m]
/-- The names under which the process holds approvals, each once and at most 2^39 of them. These are all, since each
approval took a call and World.Passes allows a process 2^39 calls. -/
def Proc.names (p : Proc G) : List Bytes := ((p.approved.map (·.1)).dedup).take (2 ^ 39)
/-- Reads the points that a withdrawal hashes: the message under each name of the process's approvals. -/
def Proc.withdrawReads (p : Proc G) (m : Bytes) : Dn G Unit :=
  (fun _ => ()) <$> p.names.mapM fun n => approvalRead (G := G) n m
/-- The test of Message::new: the context has at most 255 bytes. -/
def Formed' (c : Bytes) : Prop := c.length ≤ 255
/-- The tests on bytes before an approval of resharing. The new committee reads, both committees have one parameter set
and one title, the new one has the higher order number, no host key stands in both, and the count of runs is above 0. The
game asks only that the labels differ, so no verdict reads the order or the test on host keys. -/
def Moves (k : Kit G) (old new : Bytes) (runs : ℕ) : Prop :=
  KeysOk k new ∧ committeeClass old = committeeClass new ∧ orderNo (labelOf old) < orderNo (labelOf new) ∧
    titleOf old = titleOf new ∧ (∀ j < committeeSize new, ∀ i < committeeSize old, hostAt old i ≠ hostAt new j) ∧ 0 < runs
/-- The largest count of approved resharings, at which the code's sum saturates. Approvals of key generation add up with
no such cap, and the premise Reach keeps their count below it. -/
def most : ℕ := 2 ^ 64 - 1
/-- If the call passed below, the answer is true and f changes the process. Otherwise the answer is false and nothing
changes. -/
def passing (p : Proc G) (f : Proc G → Dn G (Proc G)) (r : Option Unit) : Dn G (Bool × Proc G) :=
  if r.isSome then (true, ·) <$> f p else pure (false, p)
/-- Approves one key generation on the committee on which the process started. -/
def Proc.approveKey (h : Party G) (p : Proc G) : Dn G (Bool × Proc G) :=
  saying (.key h p.committee) >>= passing p fun p => pure { p with keygens := p.keygens + 1 }
/-- Approves the message m with the context c, under the name in the key file d. -/
def Proc.approve (k : Kit G) (h : Party G) (p : Proc G) (d c m : Bytes) : Dn G (Bool × Proc G) :=
  fileIn k d >>= fun
    | some (_, _, x) => saying (.approve h x (formatted c m)) >>= passing p fun p => do
        approvalRead x.1.name (formatted c m)
        pure { p with approved := (x.1.name, formatted c m) :: p.approved }
    | none => pure (false, p)
/-- Approves the certificate of a report. The approved message is the byte 255 and then the hash of the report at "holds". -/
def Proc.vouch (h : Party G) (p : Proc G) (rb : Bytes) : Dn G (Bool × Proc G) := match reportIn rb with
  | some x => if rb = x.write then saying (.vouch h x) >>= passing p fun p => do
      let y ← hashing "holds" [rb]
      approvalRead x.name (255 :: y)
      pure { p with approved := (x.name, 255 :: y) :: p.approved }
    else pure (false, p)
  | none => pure (false, p)
/-- Approves n resharings of the key in the file d to the committee new, at a new party if joins is set and else at an old
one. The runs add to those left for the pair of name and new committee. An approval to join also keeps the old
committee's hash and the report. -/
def Proc.reshare (k : Kit G) (h : Party G) (p : Proc G) (joins : Bool) (d new : Bytes) (n : ℕ) : Dn G (Bool × Proc G) :=
  fileIn k d >>= fun
    | some (old, y₀, x) => (if joins then (fun _ => ()) <$> keyHashing (G := G) x.1.rho x.1.t else pure ()) >>= fun _ =>
      if Moves k old new n then saying (.reshare h joins x old new n) >>= passing p fun p =>
        (fun y => let key := (x.1.name, y)
          if joins then { p with joining := assoc p.joining key (min most ((p.joining.lookup key).elim 0 (·.1) + n), y₀, x.1) }
          else { p with resharing := assoc p.resharing key (min most ((p.resharing.lookup key).getD 0 + n)) }) <$> hashing "cohort" [new]
      else pure (false, p)
    | none => pure (false, p)
/-- The answer to an operator's call at host h under the fault f. If the disk says that the name is taken, an approval of
key generation or of joining is refused, and so is vouch unless the disk says that the mark stands. withdrawVouch takes any bytes, withdraws the message that a certificate on
them would sign, and reads no report. -/
def Proc.word (k : Kit G) (h : Party G) (p : Proc G) (f : Fault) : Public → Dn G (Bool × Proc G)
  | .approveKey => if f.taken then pure (false, p) else p.approveKey h
  | .approve d c m => do certRead d; if Formed' c then p.approve k h d c m else pure (false, p)
  | .vouch rb => if f.confirms then p.vouch h rb else pure (false, p)
  | .withdraw c m => if Formed' c then do
      p.withdrawReads (formatted c m)
      (fun _ => (true, p.takeBack (· = formatted c m))) <$> saying (.withdraw h (formatted c m))
    else pure (false, p)
  | .withdrawVouch rb => do
      let y ← hashing "holds" [rb]
      p.withdrawReads (255 :: y)
      let _ ← saying (.withdraw h (255 :: y))
      pure (true, p.takeBack (· = 255 :: y))
  | .withdrawVouches => (fun _ => (true, p.takeBack fun m => m.take 1 = [255])) <$> saying (.withdraw h [255])
  | .approveResharing d new n => do certRead d; p.reshare k h false d new n
  | .approveJoining d new n => do certRead d; if f.taken then pure (false, p) else p.reshare k h true d new n
  | _ => pure (false, p)
