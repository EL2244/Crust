import Refine.MoulinMajorityFull.Proof.ClaimGame
/-! # The verdicts on the game on code

The verdicts read the hosts' disks, parsed as key_share.rs writes a stored share, and a ledger that is folded from the
log in time order. The ledger follows what the layer of approvals keeps: the approvals that stand in each process,
those that starts spent, the openings of signing sessions that found their approval, the sessions that started, the
vouches, and the run that wrote each file. A new process has a new number, so no approval of an earlier one stands in
it. Only hosts run code, so each stored share on a disk is an honest party's. Each verdict names an event that the
attacker wants: Won is a forgery against approvals, a key or a share, Broken is a failure of key consistency,
Certified and Trusted are false files, and Granted is a stored share with a missing approval. Keeps
(Proof.ClaimFollow) asks that a verdict imply the event of the game beside the code.

*Narrower than the game's events.*
- Won counts a forgery against approvals alone. Proof.ClaimUnsigned adds a forgery on a message that no session
signed.
- An opening is noted on any run that its process started or joined, where the layer asks for a live run that is no
join. So the ledger notes at least the layer's openings, and each one can excuse a forgery.
- Certified and Trusted compare keys and reports, and do not read the number of the key, which the game's events
carry.
- Broken links reports only through reports that hosts gave, where the game groups them by the number of the key.
- Granted reads the stored shares that reached a disk, where the game reads each run past its commit point. It misses
a run that committed and wrote nothing, and a share with an origin that no step of a resharing wrote.
- A signature that FIPS 204 accepts only because SampleInBall reads past 256 bytes does not win here. An answer of H
is that short with chance at most 2^-310, and the claims in the folder Stock pay for this case.

A second signature on a signed message does not win, here or in the game. -/
open Moulin.Proof.Box MoulinMajority MoulinMajority.Approvals
open Shared.Games
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open Moulin.Engine (nth)
variable {G : Setup} {P : Program G} {g : Tables}

/-- The ML-DSA public key of a stored share: ρ, its matrix, and the high bits of t. -/
def Saved.pk (g : Tables) (r : Saved) : PK := ⟨r.rho, g.ora (.a r.rho), high r.t⟩
/-- The disk of host h holds the stored share r under a, the hash of its committee. -/
def World.HoldsShare (k : Kit G) (w : World P g) (h : Party G) (a : Dig) (r : Saved) : Prop :=
  k.host h = h ∧ List.ofFn a = hashOf g r.committee ∧ ∃ b, w.disk h a = some b ∧ savedIn g r.called b = some r
/-- The three parts of a key file, as GroupKey::to_stored writes it: the bytes of the committee, of the report and of the
certificate. -/
def fileParts (d : Bytes) : Option (Bytes × Bytes × Bytes) := (decodeParts d).bind fun p => match p with
  | [r, rep, c] => some (r, rep, c)
  | _ => none
/-- The report in a key file, if it reads. -/
def fileReport (d : Bytes) : Option Report := (fileParts d).bind fun x => reportIn x.2.1
/-- The game's verifier accepts σ on the formatted message m, at the tables. Where 256 bytes of H serve SampleInBall, it
is Verify_internal of FIPS 204 on a decoded signature, less the limit on the weight of the hint (Fips204.Main.agrees).
The missing limit only helps the attacker. -/
def Verifies (g : Tables) (pk : PK) (m : Bytes) (σ : Sig) : Prop :=
  fixed g.ora (verify (fun y => (call (Ora.h y) : X Common.Out)) pk m σ) True = 1

/-- The formatted message of a context c and a message m, as Message::new forms it. -/
def formatted (c m : Bytes) : Bytes := [0, .ofNat 256 c.length] ++ c ++ m
/-- The task d lists party j of the committee that it names. In a packed batch only the first w listed parties count,
where w is the second byte of part 6, since these signers alone run its signing sessions. -/
def World.SignsIn (w : World P g) (d : Bytes) (j : Party G) : Prop :=
  ∃ p ∈ decodeParts d, ∃ x ∈ w.committees, hashOf g x.2 = p.getD 3 [] ∧ G.committee j = x.1 ∧
    (.ofNat 256 (G.point j) : Fin 256) ∈
      (if p.getD 1 [] = [4] then (p.getD 4 []).tail.take ((p.getD 6 []).getD 1 0).val else (p.getD 4 []).tail)
/-- The formatted message in the opening of a signing session, which is its third part. -/
def openingOf (d : Bytes) : Bytes := ((decodeParts d).getD []).getD 2 []

/-- One approved key generation or resharing at a host, as the layer of approvals reads it. -/
structure Grant' where
  /-- Set if the host takes a share: in a key generation, and at a new party of a resharing. -/
  (joins : Bool)
  /-- called is the name of the stored share to be reshared and old the hash of its committee, both empty for a key
  generation. new is the hash of the committee that gets the key. -/
  (called old new : Bytes)
  /-- The seed ρ of the key, 0 for a key generation. -/
  (rho : Shared.Gauss.Key)
  /-- The vector t of the key, 0 for a key generation. -/
  (t : Vec 6 Fq)
/-- What the calls in the log have done so far. -/
structure Ledger (G : Setup) where
  /-- The approvals of messages, those of vouches among them, each with its host, the number of the process, the name of
  the stored share and the formatted message. -/
  (approved : List (Party G × ℕ × Bytes × Bytes) := [])
  /-- The approved runs that no start has spent, each with its host and the number of the process. -/
  (grants : List (Party G × ℕ × Grant') := [])
  /-- Each run that a start or join gave, with its host, process, handle and task. -/
  (runs : List (Party G × ℕ × Handle × Bytes) := [])
  /-- The approved runs that starts and joins spent, by host. -/
  (spent : List (Party G × Grant') := [])
  /-- Each opening that found its approval, with its host, the hash of the run's committee and the message. -/
  (opened : List (Party G × Bytes × Bytes) := [])
  /-- Each signing session that started, with its host, process, the handle of its batch and the message. -/
  (sessions : List (Party G × ℕ × Handle × Bytes) := [])
  /-- Each vouch that passed, with its host and report. -/
  (vouched : List (Party G × Report) := [])
  /-- The disk of each host after its last call. -/
  (disks : Party G → Dig → Option Bytes := fun _ _ => none)
  /-- For each file, the process whose call wrote it, and the run if that call was a step. -/
  (wrote : Party G → Dig → Option (ℕ × Option Handle) := fun _ _ => none)
namespace Ledger
variable (g : Tables) (L : Ledger G)
/-- Spends the first approved run of process p at host h with this side, name and new committee. Nothing changes if there
is none. -/
def spend (h : Party G) (p : ℕ) (joins : Bool) (nm new : Bytes) : Ledger G :=
  match L.grants.find? fun x => x.1 = h ∧ x.2.1 = p ∧ x.2.2.joins = joins ∧ x.2.2.called = nm ∧ x.2.2.new = new with
  | some x => { L with grants := L.grants.erase x, spent := (h, x.2.2) :: L.spent }
  | none => L
/-- Notes the disk after the call e, and who wrote each file that is new. -/
def files (e : Logged G) : Ledger G :=
  let y : Option Handle := match e.call with | .step r _ _ _ => some r | _ => none
  { L with
    disks := update L.disks e.host e.disk
    wrote := update L.wrote e.host fun a => if (L.disks e.host a).isNone ∧ (e.disk a).isSome then some (e.proc, y) else L.wrote e.host a }
/-- Drops the approvals in process p at host h whose message the test marks. -/
def drop (h : Party G) (p : ℕ) (marks : Bytes → Prop) : Ledger G :=
  { L with approved := L.approved.filter fun x => ¬ (x.1 = h ∧ x.2.1 = p ∧ marks x.2.2.2) }
/-- Takes one entry of the log. An approval or vouch that passed is added, a withdrawal drops approvals, a start or join
that showed a handle notes its run and spends its approval, and open_signing on a noted run notes the opening if it
finds its approval and the session if it shows a handle. An approval of a key generation also drops the host's
approvals of key generations on other committees. -/
def step (e : Logged G) : Ledger G :=
  let L := L.files e; let h := e.host; let p := e.proc; let ok := decide (e.shown = .word true)
  match e.call with
  | .approveKey => if ok then
      let y := hashOf g e.committee
      { L with grants := (h, p, ⟨true, [], [], y, 0, 0⟩) :: L.grants.filter fun x => ¬ (x.1 = h ∧ x.2.2.called = [] ∧ x.2.2.new ≠ y) }
    else L
  | .approve f c y => match ok, fileReport f with
    | true, some rep => { L with approved := (h, p, rep.name, formatted c y) :: L.approved }
    | _, _ => L
  | .vouch rb => match ok, reportIn rb with
    | true, some rep => { L with approved := (h, p, rep.name, g.holding rep.write) :: L.approved, vouched := (h, rep) :: L.vouched }
    | _, _ => L
  | .withdraw c y => if c.length ≤ 255 then L.drop h p (· = formatted c y) else L
  | .withdrawVouch rb => L.drop h p (· = g.holding rb)
  | .withdrawVouches => L.drop h p fun m => m.take 1 = [255]
  | .approveResharing f new n => match ok, fileReport f with
    | true, some rep => { L with grants := .replicate n (h, p, ⟨false, rep.name, rep.committee, hashOf g new, rep.rho, rep.t⟩) ++ L.grants }
    | _, _ => L
  | .approveJoining f new n => match ok, fileReport f with
    | true, some rep => { L with grants := .replicate n (h, p, ⟨true, rep.name, rep.committee, hashOf g new, rep.rho, rep.t⟩) ++ L.grants }
    | _, _ => L
  | .start d => match e.shown, decodeParts d with
    | .started (some r) _, some q => let L := { L with runs := (h, p, r, d) :: L.runs }
      if q.getD 1 [] = [1] then L.spend h p true [] (q.getD 3 [])
      else if q.getD 1 [] = [3] then L.spend h p false (q.getD 5 []) (q.getD 6 []) else L
    | _, _ => L
  | .join d => match e.shown, decodeParts d with
    | .started (some r) _, some q => ({ L with runs := (h, p, r, d) :: L.runs } : Ledger G).spend h p true (q.getD 5 []) (q.getD 6 [])
    | _, _ => L
  | .openSigning b o => match L.runs.find? fun x => x.1 = h ∧ x.2.1 = p ∧ x.2.2.1 = b with
    | some x => let q := (decodeParts x.2.2.2).getD []; let m := openingOf o
      let L := if (h, p, q.getD 5 [], m) ∈ L.approved then { L with opened := (h, q.getD 3 [], m) :: L.opened } else L
      match e.shown with
      | .started (some _) _ => { L with sessions := (h, p, b, m) :: L.sessions }
      | _ => L
    | none => L
  | _ => L
end Ledger
/-- The ledger of a world: its log, folded from the oldest entry on. -/
def World.ledger (w : World P g) : Ledger G := w.log.reverse.foldl (Ledger.step g) {}

/-- What the attacker names at the end, under the stored share that host h holds under a: a forgery, a secret key, or the
share mod P or mod q. -/
inductive Out (G : Setup)
  | forged (h : Party G) (a : Dig) (m : Bytes) (σ : Sig) | found (h : Party G) (a : Dig) (s : Pair)
  | modP (h : Party G) (a : Dig) (x : Both Moulin.Fp) | modQ (h : Party G) (a : Dig) (y : Vec 5 Fq)
/-- Host h holds the named stored share, and the output wins under it. A forgery wins if it verifies and each signing
session that started on m, in a batch on a stored share of the same key, has an honest signer at whose host no opening
on m for its committee found an approval. A key wins if it is in range with the image t, and a share if it equals the
first 2,816 values mod P or the 1,280 values mod q. -/
def Won (k : Kit G) (g : Tables) (o : Out G) (w : World P g) : Prop := match o with
  | .forged h a m σ => ∃ r, w.HoldsShare k h a r ∧ Verifies g (r.pk g) m σ ∧
      ∀ x ∈ w.ledger.sessions, x.2.2.2 = m → ∀ d, (x.1, x.2.1, x.2.2.1, d) ∈ w.ledger.runs →
        (∃ a' rec, w.HoldsShare k x.1 a' rec ∧ rec.rho = r.rho ∧ rec.t = r.t ∧ ∃ q ∈ decodeParts d, List.ofFn a' = q.getD 3 [] ∧
          rec.called = q.getD 5 []) →
        ∃ j, w.SignsIn d j ∧ j ∉ G.corrupt ∧ ∀ y ∈ w.committees, y.1 = G.committee j → (k.host j, hashOf g y.2, m) ∉ w.ledger.opened
  | .found h a s => ∃ r, w.HoldsShare k h a r ∧ Finds (g.ora (.a r.rho)) r.t s
  | .modP h a x => ∃ r, w.HoldsShare k h a r ∧ x = both fun i => (r.share i).1
  | .modQ h a y => ∃ r, w.HoldsShare k h a r ∧ ∀ i, y i = (r.share i).2
/-- Some host gave the report rep. -/
def World.Reported (w : World P g) (rep : Report) : Prop :=
  ∃ e ∈ w.log, ∃ rb, e.shown = .report rb ∧ reportIn rb = some rep
/-- The origin of one report is the name of the other, as after a resharing. -/
def Linked (a b : Report) : Prop := a.origin = b.name ∨ b.origin = a.name
/-- The key s is consistent with the report: it is in range, passes the key test and has the image t. The host of each
honest party of the report's committee holds a stored share with this report at the party's index, and these shares
lie on polynomials of degree at most f through s, its autocorrelation mod P, and s1 mod q. -/
def World.Whole (k : Kit G) (w : World P g) (rep : Report) (s : Pair) : Prop :=
  ∃ x ∈ w.committees, hashOf g x.2 = rep.committee ∧ let ρ := x.1; let row := (G.params ρ).row
    InRange s ∧ Moulin.Proof.Passes row s ∧ Common.image (g.ora (.a rep.rho)) s = rep.t ∧ ∃ c, c 0 = keyAndGram row s ∧
      ∀ j ∈ G.members ρ \ G.corrupt, ∃ a r, w.HoldsShare k (k.host j) a r ∧ r.report g = rep ∧ r.party = G.point j ∧
        r.share = curve (G.f ρ) c (G.point j)
/-- For some report that a host gave, no single key is consistent with it and with all reports that are linked to it
through reports that hosts gave. -/
def Broken (k : Kit G) (g : Tables) (_ : Unit) (w : World P g) : Prop := ∃ rep, w.Reported rep ∧
  ¬ ∃ s, ∀ rep', Relation.ReflTransGen (fun a b => w.Reported a ∧ w.Reported b ∧ Linked a b) rep rep' → w.Whole k rep' s
/-- The hashes in the report have their lengths, and σ verifies under the report's own key on the message that certifies
it. -/
def Certifies (g : Tables) (rep : Report) (σ : Sig) : Prop :=
  rep.Reads ∧ Verifies g ⟨rep.rho, g.ora (.a rep.rho), high rep.t⟩ (g.holding rep.write) σ
/-- The attacker names a certified report under the public key of a stored share, and no host that vouched for this report
holds a stored share with it. -/
def Certified (k : Kit G) (g : Tables) (o : Bytes × Sig) (w : World P g) : Prop :=
  ∃ rep, reportIn o.1 = some rep ∧ Certifies g rep o.2 ∧ (∃ h a r, w.HoldsShare k h a r ∧ r.rho = rep.rho ∧ high r.t = high rep.t) ∧
    ∀ h, (h, rep) ∈ w.ledger.vouched → ¬ ∃ a r, w.HoldsShare k h a r ∧ r.report g = rep
/-- The attacker names the report of a stored share, and a certified report with the same key hash whose origin is that
share's name. No host holds a stored share with the second report. -/
def Trusted (k : Kit G) (g : Tables) (o : Bytes × Bytes × Sig) (w : World P g) : Prop :=
  ∃ old new, reportIn o.1 = some old ∧ reportIn o.2.1 = some new ∧ Certifies g new o.2.2 ∧ new.origin = old.name ∧
    g.keyHash new.rho new.t = g.keyHash old.rho old.t ∧ (∃ h a r, w.HoldsShare k h a r ∧ r.report g = old) ∧
    ∀ h a r, w.HoldsShare k h a r → r.report g ≠ new
/-- Some stored share lacks an approval. With no origin, its committee has an honest party whose host spent no approval of
a key generation on it. With an origin, a step of a resharing of that origin and key to that committee wrote it, and
for each name some honest old or new party's host spent no approval with that name, side, pair of committees and key. -/
def Granted (k : Kit G) (g : Tables) (_ : Unit) (w : World P g) : Prop := ∃ h a r x, w.HoldsShare k h a r ∧ x ∈ w.committees ∧ x.2 = r.committee ∧
  if r.origin = [] then ∃ j ∈ G.members x.1 \ G.corrupt,
    ∀ gr, (k.host j, gr) ∈ w.ledger.spent → ¬ (gr.joins = true ∧ gr.called = [] ∧ gr.new = hashOf g x.2)
  else ∃ p y d, w.ledger.wrote h a = some (p, some y) ∧ (h, p, y, d) ∈ w.ledger.runs ∧
    ∃ q ∈ decodeParts d, q.getD 1 [] = [3] ∧ q.getD 5 [] = r.origin ∧ q.getD 6 [] = hashOf g r.committee ∧
      q.getD 7 [] = g.keyHash r.rho r.t ∧ ∀ nm, ∃ j, (w.SignsIn d j ∨ j ∈ G.members x.1) ∧ j ∉ G.corrupt ∧
        ∀ gr, (k.host j, gr) ∈ w.ledger.spent → ¬ (gr.called = nm ∧ (gr.joins = true ↔ ¬ w.SignsIn d j) ∧
          gr.new = q.getD 6 [] ∧ gr.old = q.getD 3 [] ∧ gr.rho = r.rho ∧ gr.t = r.t)
end Refine.MoulinMajorityFull
