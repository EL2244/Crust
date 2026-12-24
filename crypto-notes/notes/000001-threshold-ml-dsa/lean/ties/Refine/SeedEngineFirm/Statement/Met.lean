import Refine.SeedEngineFirm.Statement.HonestSearch
import Refine.SeedEngineFirm.Statement.HonestBatch
import Refine.SeedEngineFirm.Statement.HonestCheck
import Refine.SeedEngineFirm.Statement.HonestDesk
import Refine.SeedEngineFirm.Statement.HonestHands
import Refine.SeedEngineFirm.Statement.HonestRows
import Refine.SeedEngineFirm.Statement.Audit
/-! # The premises can be met -/
noncomputable section
namespace Refine.SeedEngineFirm.Met
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Honest Builder Dispute

/-- **Keys and crews.** On all firm terms there are keys of one set-up, with a crew for each preparer. Some crew has keys for covers. -/
def CrewsMet : Prop := (∀ t P, Staffed t P → ∃ setup seed k, OneSetup t setup seed (everyone t) k ∧ (∀ j < t.n.val, Either (k j)) ∧
  ∀ kid : Array U8 64#usize, ∀ j ∈ members P, ∃ c, IsCrew (k j) (bytes kid.val) P c ∧ Manned t c) ∧ ∃ t P, Staffed t P ∧ crewSets t P ≠ []
/-- A roster of one distinct and well-formed key for each holder. -/
def Enrolled (t : keys.Terms) (b : Board) : Prop := Valid t ∧ t.n.val = 3 * t.f.val + 1 ∧ b.keys.length = t.n.val ∧ b.keys.Nodup ∧
  (∀ pk ∈ b.keys, WellFormed pk) ∧ b.context = firmContext ∧ ∃ r, IsRoster r b
/-- **Keys for claims.** A roster lists the key of a signer, and a use of this signer gives a signature. -/
def SigningMet : Prop := ∃ t b seed pk s p tag on values n sig, Enrolled t b ∧
  Fips204.keyGen Fips204.ml87 Fips204.real Mldsa.used seed = some (pk, p.key) ∧ b.keys[p.me]? = some pk ∧ p.context = b.context ∧
  IsSigner s p ∧ p.Gives (claimText b.kid tag p.me on values) n sig
/-- **Certificates.** A judge names one holder on a certificate on an account, and on one on a key. -/
def CertificatesMet : Prop := ∀ form ∈ [0, 1], ∃ t setup b x j, Enrolled t b ∧ judged t setup b (form :: x) = .ok (2 ^ j)

/-- P is the plan of a built batch, or of a built run or audit. -/
def Finished (P : Plan) : Prop := FirmOk P ∧ ∃ c n, Built c n ∧ n + 2 ^ 24 < 2 ^ 31 ∧ finish c = some P
def Grew (P : Plan) : Prop := FirmOk P ∧ ∃ c, May c (.old .grow) ∧ (grow c).1 = some P
/-- The plan has a test with a line that multiplies, and with levels or with none. -/
def Tests (P : Plan) (levels : Bool) : Prop := ∃ c ∈ tallies P, ∃ t ∈ c.tests.val, (t.blocks.val ≠ [] ↔ levels) ∧
  ∃ i ∈ Slots.order t, Slots.Multiplies (line P i)
/-- A line of this ring under a check reads a given reply. -/
def Opens (P : Plan) (ring : Ring) : Prop := ∃ c < (tallies P).length, ∃ i ∈ under P c, (line P i).ring = ring ∧ ∃ u ∈ (line P i).public, (shown P u.val).given
/-- **Built plans.** A batch with a packed place and no level, a batch with levels, a run with a check and a bare place, and an audit on
open lines of this run modulo q and modulo p. -/
def PlansMet : Prop := (∃ P, Finished P ∧ Tests P false ∧ ∃ s ∈ P.steps.val, s.packed.isSome) ∧ (∃ P, Finished P ∧ Tests P true) ∧
  ∃ P Q, Grew P ∧ Tests P true ∧ (∃ p, IsBare P p) ∧ Grew Q ∧ IsAudit Q ∧ Opens Q .Residue ∧ Opens Q .Short ∧ ∃ y n, Drafted y [P] n ∧
    let c := (tally 0#usize 0#usize y.program).2; n + 2 ^ 19 + (Call.old .grow).cost c < 2 ^ 31 ∧ (grow c).1 = some Q
/-- **Rows hold.** On a built batch with levels, the points of the senders share values on which the rows of a test in K hold, with a product
of factors that are not zero. The senders outnumber the degree of a blind times a part. -/
def ChecksMet : Prop := ∃ P x v, Finished P ∧ ∃ c ∈ tallies P, ∃ t ∈ c.tests.val, t.ring = .K ∧ t.blocks.val ≠ [] ∧
  Honest.RowsOn fieldK (pointE (deg P)) (slotE P.terms) P t x v ∧ RowsHold fieldK P t v ∧ P.terms.f.val + degreeZ P t < (members (preparers P)).card ∧
  ∃ i ∈ Slots.order t, ∃ p ∈ (line P i).form.products.val, ∀ w ∈ [p.1, p.2], (v.points w.val).ks.getD 0 0 ≠ 0

/-- Outside calls that keep the laws on AES and on alignment. -/
def Lawful (aes : Cipher) : Prop := ∃ X : Ext, Aes X aes ∧ Aligns X
/-- **A batch is played.** A party of a built batch passes Join beside the coordinator, sends round 1 and takes the reply. -/
def PlaysMet : Prop := ∃ aes k x D, Lawful aes ∧ Either k ∧ Finished x.plan ∧ Beside aes k x D none ∧ x.now = .Working ∧ x.done = 1
/-- **Mirrors on a batch.** After round 1 of a built batch with no given wire the party, the mirror of its holder and the shadow hold a kept wire. -/
def PartsMet : Prop := Words64 → ∃ aes k x g h, Lawful aes ∧ Either k ∧ Finished x.plan ∧ Batched aes k x ∧ Entered x.plan ∧
  Reflects aes k x g ∧ Reflects aes k x h ∧ g.shadow = false ∧ h.shadow = true ∧ (∃ M, IsMirror M g) ∧ (∃ M, IsMirror M h) ∧
  (∀ w < x.plan.nodes.val.length, (node x.plan w).op ≠ .Given) ∧ ∃ w < x.plan.nodes.val.length, (keptAs x.plan w).isSome ∧
    (g.mem.points w).There ∧ (h.mem.points w).There ∧ (x.mem.points w).There
/-- **An audit is played.** A party fills a built audit with open lines modulo q and p, sends two messages (in the witness its commit and its reveal), and closes. It has
also played and closed a built run, from which pour fills a part on the plan of this audit. -/
def AuditsMet : Prop := ∃ aes k x, Lawful aes ∧ Either k ∧ Grew x.plan ∧ IsAudit x.plan ∧ Opens x.plan .Residue ∧ Opens x.plan .Short ∧
  Ran aes k x ∧ Member.Reached aes x ∧ x.Supplied ∧ x.now = .Closed ∧ x.sent.length = 3 ∧
  ∃ z t y, Ran aes k z ∧ z.plan = x.plan ∧ Ran aes k y ∧ Grew y.plan ∧ t.wires.val ≠ [] ∧ Alike y.plan z.plan t ∧ (z.pourFrom t y).1 = .ok ()
/-- The sheet of a party and its shadow take the rows of these lines and of this check, on a built run that has closed. -/
def BothRead (aes : Cipher) (k : keys.Keys) (x : Member) (d : ℕ) (lines : List ℕ) (check : Option ℕ) : Prop :=
  Lawful aes ∧ Either k ∧ Grew x.plan ∧ Ran aes k x ∧ Once x ∧ Rowed x.plan ∧ ∃ u s : Reading, ∃ p o p' o' : Page, ∃ g h,
    ReadsRun k x d u s ∧ u.closed = true ∧ p.j = x.me ∧ o.j = x.me ∧ u.rows aes p lines check = some (.ok (), p', g) ∧
    s.rows aes o lines check = some (.ok (), o', h) ∧ p'.Room 0 ∧ o'.Room 0 ∧ Clear p.book o.book ∧ entries p.book < entries p'.book
/-- **Statements have rows.** Both sheets take rows on a closed attempt and on the tally of an audit, and the sheets of four holders take rows of lines, with no check,
from their mirrors. Four holders have sheets with a star and rows that are not zero, on which the prover sends its message under good weights. -/
def StatementsMet : Prop := (∃ aes k x d, ∃ e ≤ d, BothRead aes k x d (audited x.plan e 0) none) ∧
  (∃ aes k x d, IsAudit x.plan ∧ ∃ c < (tallies x.plan).length, BothRead aes k x d (under x.plan c) (some c)) ∧
  (∃ aes P setup seed k, ∃ (u : ℕ → Reading) (p p' : ℕ → Page) (g : ℕ → Glass) (ids : Slice (Array U8 64#usize)) (lines : List ℕ),
    let A := everyone P.terms
    Lawful aes ∧ Grew P ∧ Rowed P ∧ (∀ L ∈ P.lines.val, ∀ n, L.ring = .Z n → n.val = 17) ∧ OneSetup P.terms setup seed A k ∧
    Mirroring P A (u · |>.g) ∧ Hands P.terms A p ∧ (∀ i ∈ lines, i < P.lines.val.length) ∧ ∀ l ∈ members A, (u l).keys = some (k l) ∧
      (u l).names = ids.val.map (bytes ·.val) ∧ (p' l).Room 0 ∧ (u l).rows aes (p l) lines none = some (.ok (), p' l, g l) ∧
      entries (p l).book < entries (p' l).book ∧ ∀ i ∈ members A, (u l).record = (u i).record ∧ (p l).j = (p i).j) ∧
  ∃ aes t setup seed k kid case p shadow j z, Lawful aes ∧ Staffed t (everyone t) ∧ OneSetup t setup seed (everyone t) k ∧ j < t.n.val ∧
    Hands t (everyone t) p ∧ (∀ l < t.n.val, (p l).owner = ownerOf (some (k l)) ∧ (p l).j = j ∧ (p l).named = shadow.named ∧
      OnKeys (k l) (p l) ∧ ∃ a, IsSheet a (p l)) ∧ OnKeys (k j) shadow ∧ (∃ a, IsSheet a shadow) ∧ Clear (p j).book shadow.book ∧
    ¬ shadow.book.Zero ∧ shadow.book.stars ≠ [] ∧ (proved aes (k j) kid case (p j) shadow).run = some (.ok z) ∧ StarUnits kid case shadow z.1
/-- **A search takes a step.** After a failed tally of a built batch the answers to the first question lead to a second question. A party
that has stood beside the coordinator up to a failed tally opens its batch, is faithful and answers a question. -/
def SearchesMet : Prop := (∃ (v : View K) (y : relay.Relay) (board : Board) (setup : Bytes) (answers : List (Option Bytes)) (U : ℕ) (q : Bytes),
    let C := deadK (deg v.P); let log := Dispute.logOf y.desk.log
    Finished v.P ∧ Rules v.toSeen y.desk.views.val.length ∧ Dispute.Shown v.toSeen ∧ Tested C v ∧ y.desk.passed = some false ∧ y.plan = v.P ∧
    Full v.P y.desk.log ∧ (∀ r < y.desk.views.val.length, Slots.view y.desk.views.deref r = v.views r) ∧ v.rid = v.views 0 ∧
    Shows v.P y.publics.val v.x.publics ∧ failed v.P log = some v.test ∧ (take C v (begin C v).2 log board setup (preparers v.P) answers).1 = .ask U q) ∧
  (Words64 → ∃ aes, ∃ d : Dying, ∃ E r y q, ∃ H : Type, ∃ J : firm.dispute.Held H, ∃ held, let m := deg d.b.P
    Lawful aes ∧ Finished d.b.P ∧ OwnWires d.b.P ∧ OwnLate d.b.P ∧ LinesAt d.b.P ∧ Seeded d.k ∧ Failed aes d E ∧ Owed d ∧
    d.x.asked = some 0 ∧ Member.Reached aes d.x ∧ GivenOnce aes d.x ∧ d.Ok ∧ HoldsAll d J held y ∧ Acts r d.x ∧ (∀ a ∈ r.dead, IsDead aes d a) ∧
    Passes (deadK m) d ∧ Passes deadF d ∧ Passes deadP d ∧ Passes (deadL m) d ∧ (respond aes d y q).isSome ∧ ringsOf d.b.P 0 = [.K] ∧
    Faithful (deadK m) (viewIn (deadK m) d.b 0) (ownIn (deadK m) aes d y.k 0) fun r j => (E.log.getD r []).getD j [])

end Refine.SeedEngineFirm.Met
