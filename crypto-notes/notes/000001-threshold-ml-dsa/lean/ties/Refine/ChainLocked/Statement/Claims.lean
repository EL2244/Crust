import Refine.ChainLocked.Statement.Holds
/-! # The claims on the code

One claim for each translated call that the rest of the crate makes. In f x ⦃ r => P r ⦄ the call f x returns some r for which
P r holds, so it does not panic, overflow or read out of range. Incoming bytes are any strings of under 2^60 bytes. Each claim
gives the whole result: the reply, the next state with its invariant, and what goes to the rest of the node. The models of Rust's
library never fail to allocate. Bounds on times hold for each clock and each setting short of some 290 million years, and the crate
does not test them. Views lie below 2^61 since a recorded card begins at view 1 (Cards). -/
noncomputable section
namespace Refine.ChainLocked
open Aeneas Aeneas.Std Result Common Rust chain_locked Spec Classical
open _root_.Consensus (Suite Committee Digest ascii quorum epochOf)
open Refine.Chain (dig num toHeader toCommittee toProposal Formed)
open Refine.Freshet hiding Runs
open Refine.Freshet.Spec (Oracles Setting)
open Refine.RangeKeys (Wide A64)
open Refine.Maps
abbrev A48 := Std.Array U8 48#usize
variable (S : Suite) (O : Oracles) (R : Relay)

/-- Votes, certificates and short votes. -/
def Forms : Prop := Wide →
  forms.VOTE ⦃ r => r.val = 5756 ⦄ ∧ [forms.PLAIN, forms.SALTED, forms.SIGNED].map (·.val) = [0, 1, 2] ∧
  (∀ (k : U8) (a b : Slice U8), 1 + a.val.length + b.val.length ≤ 5756 →
    forms.Vote.of k a b ⦃ v => bytesOf v = vote k.val (bytesOf a ++ bytesOf b) ⦄) ∧
  (∀ x : Slice U8, forms.Vote.trimmed x ⦃ v => bytesOf v = trim (bytesOf x) ⦄) ∧
  (∀ v, forms.Vote.form v ⦃ k => k.val = form (bytesOf v) ⦄ ∧
    ∀ n, forms.Vote.content v n ⦃ r => r.map ownedOf = content (bytesOf v) n.val ⦄) ∧
  (∀ c, CertGood c → c.bytes ⦃ r => ownedOf r = (certOf c).bytes ⦄) ∧
  (∀ n : Usize, 1 ≤ n.val → n.val < 2 ^ 32 → forms.opened_size n ⦃ r => r.val = openedSize n.val ⦄ ∧ ∀ x : Slice U8,
    x.val.length = 3309 → forms.unpadded n x ⦃ r => r.map (·.val) = unpadded n.val (bytesOf x) ⦄) ∧
  ∀ x : Slice U8, Small x.val → cut.shorten x ⦃ r => ownedOf r = shorten (bytesOf x) ⦄ ∧
    cut.restore x ⦃ r => r.map ownedOf = restore (bytesOf x) ⦄ ∧ cut.part x ⦃ r => r.map bytesOf = part (bytesOf x) ⦄
/-- The cut of certificates for the relay. -/
def Cuts : Prop := ∀ [X : Ext], Runs X S O R → ∀ (n : Usize) (x : Slice U8), 1 ≤ n.val → n.val < 2 ^ 32 →
  cut.frame n x ⦃ r => r.map ownedOf = R.frameOf n.val (bytesOf x) ⦄ ∧ cut.shape n x ⦃ r => r.map cutOf = R.shapeOf n.val (bytesOf x) ⦄

/-- Notes, messages, cards, boards and the client, on any bytes. An epoch has two heights or more. -/
def Boards : Prop := ∀ [X : Ext], Runs X S O R → ∀ (d : A48) (e : U64) (x : Slice U8), Small x.val →
  session.note d e ⦃ r => ownedOf r = note (dig d) e.val ⦄ ∧
  (∀ p, Small p.payload.val → session.message d p ⦃ r => ownedOf r = message (dig d) (toProposal p) ⦄) ∧
  record.tab_of x ⦃ r => r.map (bytes ·.val) = tabOf (bytesOf x) ⦄ ∧ record.served x ⦃ r => r.map (·.val) = served (bytesOf x) ⦄ ∧
  (∀ n, record.recorded n d e x ⦃ r => r.map (cardedOf ·.2) = recorded n.val (dig d) e.val (bytesOf x) ∧
    ∀ y ∈ r, SettingIs y.1 ⟨n.val⟩ ∧ CardedGood ⟨n.val⟩ y.2 ⦄) ∧
  (∀ n : Usize, 1 ≤ n.val → n.val ≤ 1024 →
    record.max_record n ⦃ r => r.val = 136 + 16 * 1952 + Setting.listLen ⟨n.val⟩ (quorum n.val) ⦄) ∧
  (∀ (k : client.Keys) s (L : U64) h view parent, CardedGood s k.carded → k.is_final L h view parent x ⦃ b => b = true ↔
    IsFinal S L.val (dig k.domain) (num k.epoch) (cardedOf k.carded) (toHeader h) (num view) (num parent) (bytesOf x) ⦄) ∧
  ∀ K, Formed K.members.val →
    (∀ y s, SettingIs y s → session.members y K d ⦃ r => r.map membersOf = members O s (toCommittee K) (dig d) ⦄) ∧
    (∀ c : Usize, c.val ≤ K.members.val.length → record.vouched K d e c x ⦃ r =>
      r.map (fun y => (y.1.val, y.2.val)) = vouched S O (toCommittee K) (dig d) e.val c.val (bytesOf x) ⦄) ∧
    client.Keys.new K d e x ⦃ r => r.map (cardedOf ·.carded) = keys S O (toCommittee K) (dig d) e.val (bytesOf x) ∧
      ∀ k ∈ r, k.domain = d ∧ k.epoch = e ∧ CardedGood ⟨K.members.val.length⟩ k.carded ⦄ ∧
    ∀ b : record.Board,
      (e.val + 1 < 2 ^ 64 → b.apply K d e x ⦃ r => r.map boardOf = (boardOf b).apply S O (toCommittee K) (dig d) e.val (bytesOf x) ⦄) ∧
      ∀ (L : U64) h, 2 ≤ L.val → b.after L K h x ⦃ r =>
        r.map (fun y => (boardOf y.1, y.2)) = (boardOf b).after S O L.val (toCommittee K) (toHeader h) (bytesOf x) ⦄

/-- What a node knows of the records. Heights lie below 2^64 - 1, a map has under 2^60 entries, and an offer for a record under 2^59 bytes. -/
def Keeps : Prop := ∀ [X : Ext], Runs X S O R →
  (∀ stored, record.Records.new stored ⦃ r => recordsOf r = .new (stored.map storedOf) ∧ RecordsGood r ⦄) ∧
  (∀ L height a : U64, 2 ≤ L.val → height.val + 1 < 2 ^ 64 → a.val + 1 < 2 ^ 64 →
    record.fits L height a ⦃ b => b = true ↔ Fits L.val height.val a.val ⦄) ∧
  (∀ height stored, record.found height stored ⦃ r => (r.1.val, boardOf r.2) = found height.val (stored.map storedOf) ⦄) ∧
  (∀ (e : U64) signs served, e.val + 1 < 2 ^ 64 → record.below e signs served ⦃ r => r.val = below e.val signs served ⦄) ∧
  (∀ (kept : Slice _) (tab : A64), record.find kept tab ⦃ r => r.map (·.val) = kept.val.findIdx? (·.1.val.tab = tab) ⦄) ∧
  ∀ r, RecordsGood r → let y := recordsOf r
    r.forget ⦃ z => recordsOf z = { y with cards := fun _ => none } ∧ RecordsGood z ⦄ ∧
    record.Records.open r ⦃ b => b = true ↔ y.stored.2.next = [] ⦄ ∧
    (∀ e, r.card e ⦃ c => c.map bytesOf = y.cards e.val ⦄ ∧
      r.stalled e ⦃ b z => (b, recordsOf z) = y.stalled e.val ∧ RecordsGood z ⦄) ∧
    (∀ x : Slice U8, r.locked x ⦃ b => b = true ↔ y.Locked (bytesOf x) ⦄) ∧
    (∀ (L : U64) parent retirements cards, 2 ≤ L.val → parent.height.val + 1 < 2 ^ 64 → Rises retirements.items → Rises cards.items →
      (∀ z ∈ retirements.items ++ cards.items, z.2.val.length < 2 ^ 59) → r.build L parent retirements cards ⦃ z =>
        z.map ownedOf = y.build S O L.val (toHeader parent) (funOf bytesOf retirements) (funOf bytesOf cards) ⦄) ∧
    ∀ x : A48, r.tested x ⦃ b => b = (y.blocks (dig x).1).isSome ⦄ ∧
      r.board x ⦃ b => b.map boardOf = (y.blocks (dig x).1).map (·.board) ⦄ ∧
      (∀ height b locked, r.note x height b locked ⦃ z =>
        recordsOf z = y.note (dig x).1 ⟨height.val, boardOf b, locked⟩ ∧ RecordsGood z ⦄) ∧
      ∀ K, Formed K.members.val → r.blocks.items.length < 2 ^ 60 → r.cards.items.length < 2 ^ 60 →
        (∀ height e found, r.resume x height e found K ⦃ z =>
          recordsOf z = y.resume (dig x).1 height.val e.val (found.1.val, boardOf found.2) (toCommittee K) ∧ RecordsGood z ⦄) ∧
        ∀ (L : U64) h, 2 ≤ L.val → h.height.val + 1 < 2 ^ 64 → ∀ a ∈ y.blocks (dig x).1, r.finalized L h x K ⦃ w z =>
          (settledOf w, recordsOf z) = y.finalized L.val (toHeader h) (dig x).1 (toCommittee K) a.board ∧ RecordsGood z ⦄

/-- What the voter reads, among n members. The count for a retirement takes any m from 1 on and any f below 2^32. -/
def Reads : Prop := ∀ [Ext], Wide → ∀ n : ℕ,
  notes.Notes.new ⦃ x => notesOf x = ⟨fun _ => none, []⟩ ∧ NotesGood n x ⦄ ∧ ∀ x (view : U64), NotesGood n x →
    notes.Notes.impl.opened x view ⦃ r => r.map knownOf = (notesOf x).opened view.val ∧ ∀ k ∈ r, OpenedGood n k.opened ⦄ ∧
    (∀ M : Slice U8, x.opened_on view M ⦃ r =>
      r.map pairOf = (notesOf x).openedOn view.val (bytesOf M) ∧ ∀ k ∈ r, OpenedGood n k.2 ⦄) ∧
    (view.val < 2 ^ 61 →
      (∀ k, OpenedGood n k.opened → notes.Notes.open x view k ⦃ y => notesOf y = (notesOf x).open view.val (knownOf k) ∧ NotesGood n y ⦄) ∧
      ∀ now, Soon now → x.settle view now ⦃ y => notesOf y = (notesOf x).settle view.val now.nanos ∧ NotesGood n y ⦄ ∧
        ∀ (m f : Usize) skips patience, 1 ≤ m.val → f.val < 2 ^ 32 → Soon patience → x.votes_in m f view skips now patience ⦃ b y =>
          (b, notesOf y) = (notesOf x).votesIn m.val f.val view.val skips now.nanos patience.nanos ∧ NotesGood n y ⦄)

section
variable [Lock]
/-- The session, and the node's own row and share, if a table with the digest of the card has the setting of the card, which the code does not test. -/
def Casts : Prop := ∀ [X : Ext], Runs X S O R →
  (∀ y s k table (stored : Option (Usize × zeroize.Zeroizing (alloc.vec.Vec U8))), SettingIs y s → CardedGood s k →
    (∀ T ∈ table, TableGood T.val ∧ (T.val.tab = k.tab → (tableOf T.val).s = s)) → (∀ b ∈ stored, b.1.val < 2 ^ 32 ∧ Small b.2.val.val) →
    session.Session.new y k table stored ⦃ x => SessionGood x ∧
      sessionOf x = .new O s (cardedOf k) (table.map (tableOf ·.val)) (stored.map fun b => (b.1.val, ownedOf b.2.val)) ⦄) ∧
  ∀ x, SessionGood x → x.holds ⦃ b => b = (sessionOf x).holding.isSome ⦄ ∧ x.tab ⦃ r => bytes r.val = (sessionOf x).card.tab ⦄ ∧
    (∀ d e coins forms, held.Scope.new ⟨x⟩ d e coins forms ⦃ r =>
      r = if (sessionOf x).card.terms.note = note (dig d) e.val then some ⟨⟨x⟩, d, e, coins, forms⟩ else none ⦄) ∧
    ∀ T ∈ x.table, ∀ h (i : Usize) view (M : Slice U8), Own T.val h → i.val < 2 ^ 32 → Short M.val →
      (∀ locked, session.row h T.val i locked view M ⦃ r z =>
        madeOf r z = row O (holdingOf h) (tableOf T.val) i.val locked view.val (bytesOf M) ∧ Own T.val z ⦄) ∧
      ∀ known, (∀ k ∈ known, OpenedGood (sessionOf x).s.n k.2) → x.share h T.val i view M known ⦃ r z => Own T.val z ∧
        madeOf r z = share O (sessionOf x).s (holdingOf h) (tableOf T.val) i.val view.val (bytesOf M) (known.map pairOf) ⦄

/-- Votes and certificates, for all vote keys that meet their laws. A vote has any bytes. -/
def Judges : Prop := ∀ [X : Ext], Runs X S O R → ∀ (K : Committee) (body : Slice U8), Short body.val →
  (∀ v, judge.unsigned v ⦃ r => r.map bytesOf = unsigned (bytesOf v) ⦄) ∧
  (∀ κ (i : ext.Keys κ) k d sign, KeysAre i k S K d sign →
    judge.sign i k body ⦃ r => r.map (fun y => (bytesOf y.1, heldOf y.2)) =
      (sign (bytesOf body)).map fun σ => (vote 0 σ, .plain σ) ⦄ ∧ ∀ (m : Usize) v, m.val < 2 ^ 32 →
    judge.plain i k m body v ⦃ r => r.map heldOf = plain S K d m.val (bytesOf body) (bytesOf v) ⦄) ∧
  (∀ κ (i : ext.Checks κ) k d c, ChecksAre i k S K d → judge.listed i k body c ⦃ b => b = true ↔
    ∃ l, certOf c = .list l ∧ Signs S K d (bytesOf body) (quorum K.length) l ⦄) ∧
  ∀ x (M : Slice U8) finalize, ScopeGood K x → Small M.val → let C := scopeOf K x
    (∀ e view, x.covers e view ⦃ b => b = true ↔ C.Covers e.val view.val ⦄) ∧
    (∀ p, Small p.payload.val → x.message p ⦃ r => ownedOf r = message C.d (toProposal p) ⦄) ∧
    (∀ κ (i : ext.Keys κ) k sign, KeysAre i k S K C.d sign →
      (∀ (m : Usize) v, m.val < 2 ^ 32 → judge.Scope.test i x k finalize M m body v ⦃ r =>
        r.map heldOf = C.test S finalize (bytesOf M) m.val (bytesOf body) (bytesOf v) ∧ ∀ h ∈ r, HeldGood h ∧ m.val < C.s.n ⦄) ∧
      ∀ made : Option (alloc.vec.Vec U8), (∀ y ∈ made, y.val.length = if finalize then C.s.secondLen else C.s.firstLen) →
        judge.Scope.cast i x k finalize M body made ⦃ r => (∀ y ∈ r, HeldGood y.2) ∧
          r.map (fun y => (bytesOf y.1, heldOf y.2)) = C.cast sign finalize (bytesOf M) (bytesOf body) (made.map ownedOf) ⦄) ∧
    ∀ κ (i : ext.Checks κ) k c, ChecksAre i k S K C.d → CertGood c → judge.Scope.accepts i x k finalize M body c ⦃ b o =>
      (b = true ↔ C.Accepts S O finalize (bytesOf M) (bytesOf body) (certOf c)) ∧
        o.map pairOf = C.opens S O finalize (bytesOf M) (certOf c) ∧ ∀ y ∈ o, OpenedGood C.s.n y.2 ⦄

/-- The holder of votes, in a view below 2^61, on the node that host plays. -/
def Holds : Prop := ∀ [X : Ext], Runs X S O R → ∀ (K : Committee) x, ScopeGood K x → let C := scopeOf K x
  held.State.new x.session.val.setting.n ⦃ y => stateOf y = .new C.s.n ∧ StateGood O C.s y ∧ Calm y ⦄ ∧
  ∀ y (e : Node), StateGood O C.s y → NodeGood C.s.n e →
    held.State.again host y e ⦃ e' => envOf e' = (stateOf y).again (envOf e) ∧ NodeGood C.s.n e' ⦄ ∧
    (∀ view (M : Slice U8) k c, y.knows view M k c ⦃ b z =>
      (b, stateOf z) = (stateOf y).knows view.val (bytesOf M) k (certOf c) ∧ StateGood O C.s z ⦄) ∧
    ∀ κ (i : ext.Keys κ) keys sign p (head : Slice U8) k, KeysAre i keys S K C.d sign → Calm y → p.view.val < 2 ^ 61 →
      Small p.payload.val → Small head.val →
      (∀ votes : Slice (Usize × held.Held), (∀ v ∈ votes.val, v.1.val < C.s.n ∧ HeldGood v.2) →
        held.Scope.hold i host x y keys e p head k votes ⦃ r z e' => StateGood O C.s z ∧ NodeGood C.s.n e' ∧
          (nats r.val, stateOf z, envOf e') = (stateOf y).hold S O C (envOf e) (toProposal p) (bytesOf head) k
            (votes.val.map fun v => (v.1.val, heldOf v.2)) ⦄) ∧
      ∀ c opened, CertGood c → (∀ o ∈ opened, OpenedGood C.s.n o.2) →
        held.Scope.passed i host x y keys e p head k c opened ⦃ z e' => StateGood O C.s z ∧ NodeGood C.s.n e' ∧
          (stateOf z, envOf e') =
            (stateOf y).passed S O C (envOf e) (toProposal p) (bytesOf head) k (certOf c) (opened.map pairOf) ⦄
end

open prepare
/-- Pieces, their bounds and their joining. -/
def Pieces : Prop := ∀ [Ext], Wide →
  wire.MAX_MESSAGE ⦃ r => r.val = 32795 ⦄ ∧ bytesOf wire.FRONT = ascii "freshet/front" ∧
  [wire.INVITE, wire.JOIN, wire.DEAL, wire.LIST, wire.CHECK, wire.ECHO, wire.SPARES, wire.SHOW, wire.PLAN, wire.OPEN, wire.TABLE,
    wire.FETCH, wire.RELAY, wire.REPLY, wire.PARCEL, wire.COLUMN, wire.CARD, wire.RETIRE].map (·.val) =
    List.range 13 ++ [16, 32, 33, 34, 35] ∧
  (∀ m : Slice U8, wire.Head.read m ⦃ r => r.map pieceOf = readPiece (bytesOf m) ⦄) ∧
  (∀ grp g (sh : freshet.prepare.shape.Shape) kind, Prepare.GroupIs grp g → (Prepare.shapeOf sh).Fits g →
    wire.longest grp sh kind ⦃ r => r.val = longest g (Prepare.shapeOf sh) kind.val ⦄) ∧
  wire.Arrivals.Insts.CoreDefaultDefault.default ⦃ a => arrivalsOf a = (fun _ => none) ∧ ArrivalsGood a ⦄ ∧
  ∀ a x, ArrivalsGood a → (pieceOf x).Whole → x.2.1.val < 2 ^ 32 → wire.Arrivals.take a x.1 x.2.1 x.2.2.1 x.2.2.2 ⦃ r b =>
    (r.map ownedOf, arrivalsOf b) = (arrivalsOf a).take (pieceOf x) ∧ ArrivalsGood b ⦄
/-- The pipe, for each test of heads that returns and each network that returns on pieces of up to 32,795 bytes, so no
longer piece reaches it. Commonware's sender panics above the limit of its channel, which the host must set to this
length or more. No code tests this. Queues and the backlog lie under 2^60. -/
def Sends : Prop := ∀ [Ext], Wide →
  wire.Pipe.Insts.CoreDefaultDefault.default ⦃ p => pipeOf p = ⟨[], 0, 0, 0⟩ ∧ PipeGood p ⦄ ∧ ∀ p, PipeGood p →
    (∀ (i : Usize) h (body : Slice U8), i.val < 2 ^ 32 → Small body.val →
      p.put i h body ⦃ q => pipeOf q = (pipeOf p).put i.val (headOf h) (bytesOf body) ∧ PipeGood q ⦄) ∧
    p.is_empty ⦃ b => b = true ↔ (pipeOf p).IsEmpty ⦄ ∧
    ((∀ q ∈ p.out.val, q.items.length < 2 ^ 60) →
      ((pipeOf p).backlog < 2 ^ 60 → p.backlog ⦃ r => r.val = (pipeOf p).backlog ⦄) ∧
      ∀ κ (i : core.ops.function.Fn κ wire.Head Bool) k (keep : Head → Bool), (∀ h, i.call k h = ok (keep (headOf h))) →
        wire.Pipe.retain i p k ⦃ q => pipeOf q = (pipeOf p).retain keep ∧ PipeGood q ⦄) ∧
    ∀ σ (i : core.ops.function.FnMut σ (Usize × alloc.vec.Vec U8) Bool) (send : Pipe.Net σ) s (now rate wait : U64),
      (∀ s x, x.2.val.length ≤ 32795 → i.call_mut s x = ok (send s x.1.val (ownedOf x.2))) → now.val < 2 ^ 63 →
      wait.val < 2 ^ 63 →
      wire.Pipe.drive i p now rate wait s ⦃ q t => PipeGood q ∧ wire.Pipe.pump i p now rate wait s = ok q ∧
        Pipe.Turns send now.val wait.val 0 ((pipeOf p).gain now.val rate.val, s) (pipeOf q, t) ⦄

/-- The routes of pieces, cards and calls to retire. Members have places below 2^32. -/
def Routes : Prop := ∀ [X : Ext], Runs X S O R →
  (∀ e (a n : Usize), 1 ≤ n.val → n.val < 2 ^ 32 → a.val < 2 ^ 32 → rules.coordinator e a n ⦃ r => r.val = coordinator e.val a.val n.val ⦄) ∧
  (∀ h c, rules.Gate.new h c ⦃ x => gateOf x = ⟨headOf h, c.val, ∅, ∅⟩ ∧ GateGood x ⦄) ∧
  (∀ x, GateGood x → (∀ (i : Usize) h, i.val < 2 ^ 32 → x.see i h ⦃ y => gateOf y = (gateOf x).see i.val (headOf h) ∧ GateGood y ⦄) ∧
    ∀ (l : Slice Usize) (kind : U8) (body : Slice U8), (∀ i ∈ l.val, i.val < 2 ^ 32) → (kind.val = 11 ∨ kind.val = 19 → l.val ≠ []) →
      x.ask l kind body ⦃ y => gateOf y = (gateOf x).ask (nats l.val) kind.val (bytesOf body) ∧ GateGood y ⦄) ∧
  (∀ κ (i : ext.Keys κ) k K d sign (x : rules.Calls) (m : Usize) (σ : Slice U8), KeysAre i k S K d sign → Rises x.calls.items →
    m.val < 2 ^ 32 → rules.Calls.take i x k m σ ⦃ r y => y.tab = x.tab ∧ Rises y.calls.items ∧
      (r, funOf bytesOf y.calls) = call S K d (bytes x.tab.val) (funOf bytesOf x.calls) m.val (bytesOf σ) ⦄) ∧
  ∀ g,
    (∀ (plan : Option rules.Plan) (gate : Option rules.Gate) (sender : Option Usize) (peers : Usize) h total carded now patience,
      (∀ x ∈ plan, PlanGood g x) → (∀ x ∈ gate, GateGood x) → (∀ i ∈ sender, i.val < peers.val) → peers.val < 2 ^ 32 →
      rules.route plan gate (sender, peers) h total carded (now, patience) ⦃ r => routeOf r = route (plan.map (planOf g))
        (gate.map gateOf) (sender.map (·.val)) peers.val (headOf h) total.val carded now.val patience.val ⦄) ∧
    ∀ x, PlanGood g x → let y := planOf g x
      (∀ now patience, x.due now patience ⦃ r => r.val = y.due now.val patience.val ⦄) ∧
      (∀ tab, x.keeps tab ⦃ b => b = true ↔ y.Keeps (bytes tab.val) ⦄ ∧ x.record tab ⦃ z =>
        planOf g z = { y with recorded := some (bytes tab.val), tried := Usize.max } ∧ PlanGood g z ⦄) ∧
      ∀ κ (i : ext.Checks κ) k K d m (card : Slice U8), ChecksAre i k S K d → Small card.val → rules.Plan.card i x k m card ⦃ b z =>
        (b = true ↔ m.val ∉ y.carded ∧ y.Takes S K d (bytesOf card)) ∧
          planOf g z = { y with carded := insert m.val y.carded } ∧ PlanGood g z ⦄
/-- Files, erasure and the repair of parcels. -/
def Files : Prop := ∀ [X : Ext], Runs X S O R → let D := fun x => (S.hash (ascii "freshet/file") x).1
  (∀ a b : Slice U8, Small a.val → Small b.val → rules.file a b ⦃ r => ownedOf r.val = file D (bytesOf a) (bytesOf b) ⦄ ∧
    ∀ n, rules.read n a b ⦃ r => r.map (fun y => (y.1.val, tableOf y.2.1, ownedOf y.2.2.val)) =
      loadFile O D n.val (bytesOf a) (bytesOf b) ∧ ∀ y ∈ r, TableGood y.2.1 ⦄) ∧
  (∀ (kept : Slice _) card, (∀ c ∈ card, 64 ≤ c.val.length) → rules.surplus kept card ⦃ r =>
    r.map (·.val) = surplus (kept.val.map fun y => bytes y.1.val.tab.val) (card.map bytesOf) ⦄) ∧
  (∀ (e : U64) (tab : A64) (x : Slice U8), let spared := fileName e.val (bytes tab.val)
    rules.name e tab ⦃ r => ownedOf r = spared ⦄ ∧ (rules.Erasure.all >>= (·.takes x)) ⦃ b => b = true ⦄ ∧
    (rules.Erasure.below e >>= (·.takes x)) ⦃ b => b = true ↔ Takes (fun k _ => k < e.val) (bytesOf x) ⦄ ∧
    (rules.Erasure.above e >>= (·.takes x)) ⦃ b => b = true ↔ Takes (fun k _ => e.val < k) (bytesOf x) ⦄ ∧
    (rules.Erasure.recorded e tab >>= (·.takes x)) ⦃ b => b = true ↔ Takes (fun k y => k = e.val ∧ y ≠ spared) (bytesOf x) ⦄ ∧
    (rules.Erasure.running e tab >>= (·.takes x)) ⦃ b => b = true ↔ Takes (fun k y => k ≤ e.val ∧ y ≠ spared) (bytesOf x) ⦄ ∧
    (∀ runs : Option (U64 × A64), (rules.Erasure.begin e runs >>= (·.takes x)) ⦃ b => b = true ↔
      Takes (fun k y => k < e.val ∧ ∀ r ∈ runs, y ≠ fileName r.1.val (bytes r.2.val)) (bytesOf x) ⦄) ∧
    ∀ one, (rules.Erasure.One one).takes x ⦃ b => b = true ↔ Takes (fun _ y => y = ownedOf one) (bytesOf x) ⦄) ∧
  (∀ (x : Slice U8) f, rules.fair x f ⦃ b => b = true ↔ Fair (bytesOf x) f.val ⦄) ∧
  ∀ g x y (lacks : Slice (alloc.vec.Vec U8)), SettingIs y g.s → (Prepare.checkingOf x).Ok g → lacks.val.length = g.s.n →
    rules.fetches x y lacks ⦃ r z => (Prepare.checkingOf z).Ok g ∧
      (r.val.map (nats ·.val), Prepare.checkingOf z) = fetches (Prepare.checkingOf x) g.s (owned lacks.val) ⦄

end Refine.ChainLocked
