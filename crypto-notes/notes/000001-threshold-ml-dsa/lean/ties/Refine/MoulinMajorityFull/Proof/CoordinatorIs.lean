import Refine.MoulinMajorityFull.Proof.CoordinatorBase
import Refine.MoulinMajorityFull.Proof.CoordinatorIsBase
import Refine.MoulinMajorityFull.Proof.DrawDist
import Refine.MoulinMajorityFull.Proof.FieldRead
import Refine.MoulinMajorityFull.Proof.PackedShapeIs
import Refine.MoulinMajorityFull.Proof.PackedShowGame
import Refine.MoulinMajorityFull.Proof.Task
import Rust.MoulinMajorityFull.Funs.CoordinatorRun
/-! # How the values of coordinator.rs and replay.rs stand for the model's

Ref says that a call of the code gives what a call of the model gives, unless the model asks an oracle at a point at
which code and game part (Bad) or claims nothing of the call. The other definitions relate the code's findings,
rounds, logs and sessions to those of Proof.CoordinatorInquiry and Proof.CoordinatorModel. Two relations on the values
of batch.rs and signing.rs are parameters here (Rels). Courses and Replays state what the proofs need of the
coordinator's steps and of the replay, and Proof.BatchCoordinator proves them under HeldLaws. Below, k is the number
of slots of a packed batch, and c = ⌈256 / k⌉ the number of polynomials that hold 256 values. -/
open Common Refine.MoulinMajorityFull.Packed MoulinMajority MoulinMajority.Packed moulin_majority_full.coordinator
open _root_.Rust moulin_majority_full.coordinator moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull.Coordinator
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games Moulin.Proof moulin_majority_full
variable {G : Setup} {α β γ δ : Type}

/-- No point of the list is one at which code and game part. -/
def Clean (X : Tables) (l : List Point) : Prop := ∀ z ∈ l, ¬ Bad X z
/-- Whenever the model p gives a value at the tables X and has asked clean points alone, the code c returns a value
related to it by R. -/
def Ref (X : Tables) (c : Result α) (p : Mo β) (R : α → β → Prop) : Prop :=
  ∀ l b, Runs X p.run l (some b) → Clean X l → c ⦃ a => R a b ⦄

/-- A column as numbers, with a mark that is set for values mod q. -/
def columnOf : identify.Column → Bool × List ℕ | .P v => (false, nats v.val) | .Q v => (true, nats v.val)
/-- The code's finding as the model's. -/
def toldOf (y : plan.Finding) : Told := ⟨nats y.cheaters.val, y.pairs.val.map fun e => (e.1.val, e.2.val), nats y.silent.val,
  y.misfit.map fun m => (nats m.parties.val, m.degree.val, m.values.val.map columnOf)⟩
/-- An inbound round as a cargo, byte for byte. -/
def cargoOf (c : Inbound) : Cargo := ⟨bytes c.common.val.val, c.held.val.map fun h => owned h.val⟩
/-- Vectors of values mod P, which the code holds reveal by reveal, joined into one vector. -/
def joined (held : List Bytes) : List Bytes := let v := held.flatMap fun y => (List.range (8 * y.length / 44)).map fun x => (MoulinMajority.unpack [(false, 8 * y.length / 44)] y x).1
  [MoulinMajority.pack [(false, v.length)] (ofP (v.getD · 0))]
/-- The cargo of round n + 1 of the task t. In the rounds 3 to 11 of a packed batch the held values of the packed field
(the second field in round 7, else the first) are joined into one vector. In round 6 each of the first held entries,
one for each four attempts, must encode 44 c k values mod P. Otherwise the held values are dropped, and the result is
a cargo that no whole round brings. -/
def cargoAt (t : MoulinMajority.Task G) (n : ℕ) (c : Inbound) : Cargo := let y := cargoOf c
  let form := [(false, t.slots * (44 * polysPerUnit t))]
  if t.slots ≠ 0 ∧ n = 5 ∧ ¬ ∀ b < t.attempts / 4, ∃ e ∈ (y.held.getD 0 [])[b]?, e = MoulinMajority.pack form (MoulinMajority.unpack form e) then { y with held := [] } else
  if t.slots ≠ 0 ∧ 2 ≤ n ∧ n ≤ 10 then { y with held := y.held.modify (if n = 6 then 1 else 0) joined } else y
/-- The cargos of a list of inbound rounds, from round 1 on. -/
def cargosOf (t : MoulinMajority.Task G) (l : List Inbound) : List Cargo := l.zipIdx.map fun x => cargoAt t x.2 x.1
/-- The board is round 3 of a batch, whose values for the coordinator are kept as one sum. -/
def Board.summed (b : Board G) : Bool := b.logged ∧ b.n = 2
def Added : MoulinMajority.Field G → Prop | .word _ | .image _ => True | _ => False
/-- The reveals l of round n list the kind and the cover of each opened value as the game does, where r is reply 3. No
reveal is empty, and a mixed one covers whole units of c values. Round 3 has one reveal, and round 6 begins with one
of 44 c values for each four attempts. -/
structure Shows (t : MoulinMajority.Task G) (r : Broadcast G) (n : ℕ) (l : List packed.reveal.Reveal) : Prop where
  flat : (l.flatMap fun s => s.covers.val.map fun v => (s.kind, v.val)) = Packed.opensIn t r n
  each : ∀ x ∈ l, 0 < x.covers.val.length ∧ (x.kind = .Mixed → polysPerUnit t ∣ x.covers.val.length)
  three : n = 3 → l.length = 1
  six : n = 6 → (l.take (t.attempts / 4)).map (·.covers.val.length) = List.replicate (t.attempts / 4) (44 * polysPerUnit t)
/-- The code's field c for a packed field has at most four vectors in an entry. In round 2 it holds the deals of the task,
and later the count of slots, the tables that Gives::new forms from the task's shape, and reveals that meet Shows and
have the listed covers. Nothing is asked of other fields. -/
def Tabled (t : MoulinMajority.Task G) (covers : List ℕ) (c : wire.Field) : MoulinMajority.Field G → Prop
  | .packed m => (c.entry.val.length ≤ 4 ∧ c.other_entry.val.length ≤ 4) ∧
      if m = 2 then ∃ x ∈ c.packing.val.deals, DealsIs x.val t else c.packing.val.k.val = t.slots ∧
      (∃ g ∈ c.packing.val.gives, ∃ s, ShapeIs s t ∧ packed.given.Gives.new s = ok g.val) ∧
      ∃ r, Shows t r m c.packing.val.reveals.val ∧ covers = (Packed.opensIn t r m).map (·.2)
  | _ => True
structure BoardIs (t : MoulinMajority.Task G) (n : ℕ) (c : Outbound) (b : Board G) : Prop where
  (n : b.n = n) (last : c.last = b.last) (logged : c.logged = b.logged) (kept : c.kept = b.kept)
  (fields : List.Forall₂ (FieldIs (if b.kept then t.afterCommit else t) b.n b.summed) c.fields.val (codeFields b.fields))
  (word : ∀ k f, (codeFields b.fields)[k]? = some f → Added f → (owned c.data.val).getD k [] = b.word)
  (none : (∀ f ∈ b.fields, ¬ Added f) → b.word = if Field.packed 11 ∈ b.fields then MoulinMajority.pack [(false, t.slots * openedIn t 11)] 0 else [])
  (clear : b.fields = if t.slots ≠ 0 ∧ b.n < 18 then t.rounds.getD b.n [] else codeFields b.fields)
  (reads : Read (if b.kept then t.afterCommit else t) c.fields.val b.fields)
  (late : b.kept = decide (t.slots ≠ 0 ∧ 18 ≤ b.n) ∧ (b.kept = true → b.logged = false))
  (packs : List.Forall₂ (Tabled t b.covers) c.fields.val (codeFields b.fields))
  (sums : (∀ k m, (codeFields b.fields)[k]? = some (.packed m) → m ≠ 2 → (owned c.data.val).getD k [] = b.sums) ∧
    ((∀ m ≠ 2, Field.packed m ∉ b.fields) → b.sums = [] ∧ b.covers = []))

/-- One list of words for each vector of the form, which holds that vector's values of v. -/
def SumsAre : List (alloc.vec.Vec U64) → Form → Vals → Prop
  | [], [], _ => True
  | w :: ws, x :: l, v => Out.WordsAre w.val x v ∧ SumsAre ws l (skip (span x) v)
  | _, _, _ => False
/-- d holds, dealer by dealer, the corrections for the plain deal, for the kept deal in both fields and for the covers,
all reduced. They come from the message B i if it has come, and else are 0. -/
structure Decodes (d : packed.deal.Decoded) (t : MoulinMajority.Task G) (B : Party G → Option (Message G)) : Prop where
  (plain : d.plain.val.map fpOf = (t.partyList.flatMap fun i => (toldAt t i (false, false, (count t false).1)).map fun y => (B i).elim 0 fun b => b.deal false y.1 y.2).map (·.1))
  (kept : d.kept.val.map fpOf = (t.partyList.flatMap fun i => (toldAt t i (true, false, (count t true).1)).map fun y => (B i).elim 0 fun b => b.deal true y.1 y.2).map (·.1))
  (kept_q : d.kept_q.val.map fqOf = (t.partyList.flatMap fun i => (toldAt t i (true, true, (count t true).2)).map fun y => (B i).elim 0 fun b => b.deal true y.1 y.2).map (·.2))
  (told : d.told.val.map fpOf = t.partyList.flatMap fun i => (List.range ((t.slots - 1) * coverDealings t)).map fun n => (B i).elim 0 fun b => (b.toCoordinator n).1)
  (ok : (∀ w ∈ d.plain.val, FpOk w) ∧ (∀ w ∈ d.kept.val, FpOk w) ∧ (∀ w ∈ d.kept_q.val, FqOk w) ∧ ∀ w ∈ d.told.val, FpOk w)
/-- What the code has gathered of field number k of the round M: sums for a field that is summed or kept as a sum, the
coordinator's own entry, or each party's bytes. For the packed deal it is the decoded corrections, and for a packed
opening the slots read from the shares so far, before the covers' sums are added, beside these sums. -/
def GatheredIs (t : MoulinMajority.Task G) (M : Round G) (k : ℕ) (g : Gathered) (f : MoulinMajority.Field G) : Prop :=
  let sums (s : List (Party G)) (x : Form) := ∃ v, g = .Sums v ∧ SumsAre v.val x (s.map fun j => MoulinMajority.unpack x ((pieceAt M.m j k).headD [])).sum
  let entries := ∃ v, g = .Entries v ∧ owned v.val = t.partyList.map fun j => (pieceAt M.m j k).flatten
  match f with
  | .sum s x => sums s x
  | .toCoordinator s x => if M.b.summed then sums s x else entries
  | .word _ | .image _ => ∃ v, g = .Entries v ∧ owned v.val = [M.b.word]
  | .packed e => if e = 2 then ∃ d, g = .Decoded d ∧ Decodes d t fun j => (M.got j).map (·.body t j) else
      ∃ v own, g = .Read v own ∧ bytes own.val = M.b.sums ∧ (∀ w ∈ v.val, FpOk w) ∧ v.val.map fpOf = (List.range (t.slots * openedIn t e)).map fun x =>
        (through G.point t.parties (fun i => ((M.m i).body t i).covered) (slotAt (x % t.slots)) (x / t.slots)).1
  | _ => entries
/-- The code's round F on the quorum c holds M, field for field, with at most four fields and at most one packed field.
Each message in M is parsed from bytes of a party that has answered, and a party of the task has a field. -/
structure RoundAt (c : quorum.Quorum) (t : MoulinMajority.Task G) (F : coordinator.Round) (M : Round G) : Prop where
  (group : F.quorum.val = c) (fields : List.Forall₂ (Stands t M.b.n M.b.summed) F.fields.val M.b.fields) (few : M.b.fields.length ≤ 4)
  (taken : F.taken.val = t.partyList.map M.taken) (count : F.gathered.val.length = M.b.fields.length)
  (gathered : ∀ k g f, F.gathered.val[k]? = some g → M.b.fields[k]? = some f → GatheredIs t M k g f)
  (got : ∀ j, ∀ p ∈ M.got j, j ∈ t.parties ∧ M.taken j = true ∧ ∃ d, M.b.parts t j d = some p)
  (speaks : ∃ j ∈ t.parties, M.b.Awaits t j)
  (tabled : List.Forall₂ (Tabled t M.b.covers) F.fields.val M.b.fields) (reads : Read t F.fields.val M.b.fields)
  (once : ∀ (k k' : ℕ) m m', M.b.fields[k]? = some (.packed m) → M.b.fields[k']? = some (.packed m') → k = k')
/-- The round without the field clear, which the code does not have. -/
def Round.code (M : Round G) : Round G :=
  ⟨{ M.b with fields := codeFields M.b.fields }, fun j => (M.got j).map (·.filter fun x => !(x.1 matches .clear _)), M.taken⟩
/-- The code's round F holds M less the field clear. The fields of M are those of its round if the task is packed, and
else hold no clear. -/
structure RoundIs (c : quorum.Quorum) (t : MoulinMajority.Task G) (F : coordinator.Round) (M : Round G) : Prop where
  (code : RoundAt c t F M.code) (shape : M.b.fields = if t.slots ≠ 0 then t.rounds.getD M.b.n [] else codeFields M.b.fields)
  (got : ∀ j, ∀ p ∈ M.got j, j ∈ t.parties ∧ M.taken j = true ∧ ∃ d, M.b.parts t j d = some p)
def Round.Full (t : MoulinMajority.Task G) (M : Round G) : Prop := ∀ j ∈ t.parties, (M.got j).isSome
/-- The coordinator's own entry and its sums have the forms of their fields, and a batched opening stands alone in its
round. -/
def Board.Worded (b : Board G) (t : MoulinMajority.Task G) : Prop := (∀ n, Field.word n ∈ b.fields → b.word.length = n) ∧
  (∀ n, Field.image n ∈ b.fields → ∃ v, b.word = MoulinMajority.pack [(true, n)] v) ∧ (∀ w x, Field.batched w x ∈ b.fields → b.fields = [.batched w x]) ∧
  ∀ m ≠ 2, Field.packed m ∈ b.fields → ∃ v, b.sums = MoulinMajority.pack [(false, t.slots * coverCount t)] v
/-- A reply as its broadcast part, its private part and the number of its round. -/
def replyOf (r : link.Reply) : Bytes × Bytes × ℕ := (bytes r.common.val.val, bytes r.private.val, r.round.val)

/-- What a part of the log gives the place p: the bytes that it keeps, or the shares that the code forms again from the
held values. -/
def PartGives (p : Usize) : replay.Part → Bytes → Prop
  | .Bytes v, y => v.val[p.val]?.map (bytes ·.val) = some y
  | .Given g s h, y => ∃ z u w, packed.given.given_sides g.val s.deref h.deref = ok (z, u) ∧ packed.given.given_part g.val z p = ok w ∧ bytes w.val = y
/-- Either the log keeps nothing of a reply, or it keeps at most four parts, which joined give each party's private part
y, of at most 2^44 bytes. The code keeps a private part whole if its length differs from what the fields give, and
here no part does. -/
def KeptIs (t : MoulinMajority.Task G) (x : replay.Kept) (y : Party G → Option Bytes) : Prop := (x.places.val = 0 ∧ x.parts.val = [] ∧ y = fun _ => none) ∨
  x.places.val = t.partyList.length ∧ x.odd.val = t.partyList.map (fun _ => none) ∧ x.parts.val.length ≤ 4 ∧ (∀ j ∉ t.parties, y j = none) ∧
    ∀ p j, At t p j → ∃ l, List.Forall₂ (PartGives p) x.parts.val l ∧ y j = some l.flatten ∧ l.flatten.length ≤ 2 ^ 44
/-- The code's log A on the quorum c holds the task t and the model's log L. It has at most 32 rounds, broadcast parts of
at most 2^44 bytes and no private parts of the first two replies, and the committee has the one parameter set that a
valid setup allows. The caps hold of each log that the calls form, and cut no run. -/
structure LogIs (c : quorum.Quorum) (t : MoulinMajority.Task G) (A : replay.Log) (L : Log G) : Prop where
  (group : A.quorum.val = c) (parts : (MoulinMajorityFull.asked A.task).parts = L.parts) (parties : A.task.parties = c.old) (attempts : A.task.attempts.val = t.attempts)
  (kind : A.task.kind = kindOf t) (cls : A.params.val = Draw.classNo (G.params t.committee))
  (sent : List.Forall₂ (fun v y => v.val.map (Option.map (bytes ·.val)) = t.partyList.map y) A.sent.val L.sent)
  (commons : A.commons.val.map (bytes ·.val.val) = L.commons) (told : A.told.val.map (owned ·.val) = L.told)
  (deal : 2 ≤ L.sent.length → List.Forall₂ (Stands t 1 false) A.deal.val L.deal ∧ List.Forall₂ (Tabled t []) A.deal.val L.deal)
  (short : L.sent.length ≤ 32 ∧ L.commons.length ≤ 32)
  (brief : ∀ y ∈ L.commons, y.length ≤ 2 ^ 44)
  (size : A.task.k.val = max t.slots 1 ∧ A.task.w.val = t.signers.card) (privates : List.Forall₂ (KeptIs t) A.privates.val L.privates)
  (first : ∀ y ∈ L.privates.take 2, y = fun _ => none) (count : L.privates.length = L.commons.length)
  (c32 : G.params t.committee = .c32)
/-- The code's inquiry A holds I, on a log that is whole. Each disclosure is empty or has its length, the finding has no
silent party and at most one entry for each answer, and the returned values are those that the kept parts give. -/
structure InquiryIs (c : quorum.Quorum) (t : MoulinMajority.Task G) (A : replay.Inquiry) (I : Inquiry G) : Prop where
  (log : LogIs c t A.log I.log) (whole : I.log.Whole t) (answered : A.answered.val = t.partyList.map I.answered)
  (shows : owned A.disclosures.val = t.partyList.map I.disclosures) (found : toldOf A.found = I.found)
  (long : ∀ j ∈ t.parties, I.disclosures j = [] ∨ (I.disclosures j).length = disclosureLength t j)
  (few : I.found.blamed.length + I.found.disputes.length ≤ t.partyList.countP I.answered) (silent : I.found.silent = [])
  (given : List.Forall₂ (fun (v : alloc.vec.Vec _) (x : replay.Kept) => List.Forall₂ (fun o y => match y with
    | .Given g s h => ∃ z u, o = some z ∧ packed.given.given_sides g.val s.deref h.deref = ok (z, u) | .Bytes _ => o = none) v.val x.parts.val)
    A.given.val A.log.privates.val)
structure ReplayIs (t : MoulinMajority.Task G) (A : replay.Log) (I : Inquiry G) (i : Party G) (r : channel.Replay) (tape : List Got) : Prop where
  (task : r.task = A.task) (group : r.group = A.quorum) (cls : r.class = A.params) (place : At t r.place i)
  (nonce : bytes r.nonce.val = I.log.nonce t i) (seeds : bytes (show alloc.vec.Vec U8 from r.seeds).val = (I.disclosures i).take (64 * many t i))
  (keys : bytes r.keys.val = (I.disclosures i).drop (64 * many t i)) (tape : r.tape = tape)
  (deals : if t.slots = 0 then r.deals = none else ∃ x ∈ r.deals, DealsIs x.val t)
  (brief : ∀ y p n, some (y, p, n) ∈ r.tape → y.length ≤ 2 ^ 44 ∧ p.length ≤ 2 ^ 44 ∧ n ≤ 32)
variable (X : MoulinMajority.Rust.Ext)
def Replays (K : Kem) : Prop := ∀ (G : Setup) (c : quorum.Quorum) (t : MoulinMajority.Task G) A (I : Inquiry G) i r tape, QuorumFits c t → LogIs c t A I.log →
  (I.disclosures i).length = disclosureLength t i → (I.log.nonce t i).length = 64 → ReplayIs t A I i r tape →
  Meets X.toTables (fun l : link.Link => (l.line : Line)) (fun y _ => ∃ e, y = .Err e)
    (do let l ← link.Link.replaying (taped tape) r.group r.place (alloc.vec.Vec.deref r.keys) r.deals
        batch.replayed_on l r.task r.class r.nonce r.seeds)
    (I.steps t K i) (taped tape) fun y _ _ => y = .Ok ()

/-- Two relations on the values of batch.rs and signing.rs, which Proof.BatchRels supplies. -/
structure Rels where
  /-- The code's attempts are those of the ready batch, with what the run state keeps for signing sessions. -/
  (attempts : ∀ {G : Setup}, signing.Attempts → RunState G → ReadyBatch → Prop)
  /-- The code's job, started from this run identifier and transcript hash, is the model's job. -/
  (job : ∀ {G : Setup}, Array (Array U8 64#usize) 2#usize → coordinator.Job → Job G → Prop)
variable (ρ : Rels)
/-- A ready batch of the code has the run identifier and transcript hash of the run state, and its attempts are related. -/
def ReadyIs (r : coordinator.Ready) (y : RunState G × ReadyBatch) : Prop := bytes r.rid.val = y.1.l.sid ∧ bytes r.digest.val = y.1.l.digest ∧ ρ.attempts r.attempts y.1 y.2
def DoneIs : Finished → Ended G → Prop
  | .Batch sid digest attempts, .ready D p => ReadyIs ρ ⟨sid, digest, attempts⟩ (D, p)
  | .Signing s, .signed s' => owned s.val = s'
  | _, _ => False
/-- Both ends say that the batch is ready, or both give the same signatures. The code's Round and Stored stand for no end. -/
def TurnIs : coordinator.Turn → Turn → Prop | .Ready, .ready => True | .Signed s, .signed s' => owned s.val = s' | _, _ => False
def boardOf (t : MoulinMajority.Task G) (n : ℕ) (c : Outbound) : Option (Board G) := if h : ∃ b, BoardIs t n c b then some h.choose else none
def leftOf (d : coordinator.Relay) : Told := ((d.channel.left ++ [d.found]).map toldOf).foldl Told.join {}
def runStateLine (t : MoulinMajority.Task G) (d : coordinator.Relay) : Line where
  past := (d.channel.past.zipIdx d.channel.taken).map fun x => .got (cargoAt t x.2 x.1).got
  host := none
  out := d.channel.out.map fun b => some (stow (boardOf t d.channel.taken b))
  left := if leftOf d = {} then none else some (some (stow (leftOf d)))
  stopped := d.channel.stopped
structure RunStateIs (d : coordinator.Relay) (D : RunState G) : Prop where
  (group : QuorumFits d.quorum.val D.l.task) (sid : D.l.n ≠ 0 → bytes d.rid.val = D.l.sid) (digest : D.l.n ≠ 0 → bytes d.digest.val = D.l.digest)
  (logged : D.l.n ≠ 0 → d.logged = decide (D.l.attempts = 0 ∧ D.l.n ≤ if D.l.task.slots = 0 then 16 else 17)) (kept : d.kept = D.kept)
  (staged : d.channel.taken = D.l.n - D.l.start + if D.kept ∧ D.l.attempts = 0 then 1 else 0)
  (clear : d.channel.left = [] ∧ toldOf d.found = {} ∧ d.channel.out = none ∧ d.channel.stopped = false)
abbrev Failed {T : Type} (y : core.result.Result T End) (_ : Halt) : Prop := ∃ e, y = .Err e
/-- The task of the job's run state. -/
def Job.task : Job G → MoulinMajority.Task G | .batch D | .session D .. => D.l.task
def Courses : Prop := ∀ (G : Setup) (c : alloc.sync.Arc quorum.Quorum) (t : MoulinMajority.Task G) start work (job : Job G) (tape : List Inbound),
  QuorumFits c.val t → job.task = t → ρ.job start work job →
  Meets X.toTables (runStateLine t) Failed
    (do let d ← Relay.new { past := tape } c start.val[0]! start.val[1]!
        carry d work)
    job.run (taped ((cargosOf t tape).map Cargo.got)) fun y d e => ∃ o, y = .Ok o ∧ DoneIs ρ o e ∧ (∀ D p, e = .ready D p → D.l.task = t.afterCommit) ∧ leftOf d = {}
/-- The code's Coordinator A stands for the model's session h: its quorums, steps, open round, end, ready batch, log,
inquiry, finding, noted parties and flags, with at most 32 rounds opened. While the steps run they have had one cargo
for each round before the open one, nothing is found or noted, and a packed batch is among its signers from round 19
on. The name of a stored share and the range of readers are not related. -/
structure CoordinatorIs (A : coordinator.Coordinator) (h : Session G) : Prop where
  (group : QuorumFits A.quorum.val h.t) (whole : QuorumFits A.whole.val h.whole ∧ (h.t = h.whole ∨ h.t = h.whole.afterCommit))
  (steps : match A.steps with
    | some s => h.live = true ∧ QuorumFits s.group.val h.job.task ∧ h.t = (if h.job.task.slots ≠ 0 ∧ 19 ≤ h.opened then h.job.task.afterCommit else h.job.task) ∧
        ρ.job s.start s.job h.job ∧ cargosOf h.job.task s.tape = h.tape ∧ s.held = [] ∧ h.noted = [] ∧ h.inquiry = none ∧
        h.tape.length = h.opened - 1 ∧ h.ready = none
    | none => h.live = false)
  (round : Option.Rel (RoundIs A.quorum.val h.t) A.round h.round) (done : Option.Rel TurnIs A.done h.done)
  (ready : Option.Rel (fun r y => ReadyIs ρ r y ∧ y.1.l.task = h.t) A.ready h.ready) (last : A.last = h.last) (opened : A.opened.val = h.opened)
  (log : Option.Rel (LogIs A.quorum.val h.t) A.log h.log) (inquiry : Option.Rel (InquiryIs A.quorum.val h.t) A.inquiry h.inquiry)
  (found : toldOf A.found = h.found) (noted : nats A.noted.val = h.noted.map h.t.partyList.idxOf) (failed : A.failed.up = h.failed)
  (parties : h.noted ⊆ h.t.partyList ∧ h.noted.Nodup) (small : h.opened ≤ 32 ∧ h.found.blamed.length + h.found.disputes.length ≤ 128 + h.noted.length)
  (silent : h.found.silent = []) (fresh : h.live = true → h.found = {}) (begun : h.round.isSome → h.opened ≠ 0)
  (open' : ∀ F ∈ h.round, h.live = true → F.b.Worded h.t ∧ F.b.n + 1 = h.opened ∧ ∀ j ∈ h.t.parties, F.taken j = true → (F.got j).isSome)
  (logs : ∀ L ∈ h.log, L.sent.length = h.opened ∧ L.commons.length + (if h.round.isSome then 1 else 0) ≤ h.opened ∧
    (h.round.isSome → L.commons.length + 1 = h.opened))
  (fields : h.t.slots ≠ 0 → ∀ L ∈ A.log, ∀ F ∈ A.round, L.fields = F.fields)
end Refine.MoulinMajorityFull.Coordinator
