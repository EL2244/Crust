import Refine.MoulinMajorityFull.Proof.AuditBase
import Refine.MoulinMajorityFull.Proof.LocalCode
import Refine.MoulinMajorityFull.Proof.PackedCheckReady
import Refine.MoulinMajorityFull.Proof.PackedProgIs
import Refine.MoulinMajorityFull.Proof.WireField
import Rust.MoulinMajorityFull.Funs.Batch
open Common Refine.MoulinMajorityFull.Packed _root_.Rust Moulin MoulinMajority MoulinMajority.Packed
open moulin_majority_full.field.Fp.Insts moulin_majority_full.link.received moulin_majority_full.packed.reveal moulin_majority_full.params
noncomputable section
namespace Refine.MoulinMajorityFull.PackedRun
open Aeneas Aeneas.Std Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
open Classical
open Moulin.Engine (nth)
open Refine.MoulinMajorityFull.Audit (Tab IsP IsQ)
variable {G : Setup} {Self S : Type}

structure Views (G : Setup) (S : Type) where
  (sid nu : S → Bytes) (r3 : S → Broadcast G) (word : S → Vals) (seeds : S → Bytes)
  (dr told : S → Bytes) (dy : S → ℕ → Fq) (read : S → ℕ → ℕ → Fp)
structure Views.Keeps (R : Views G S) (n : ℕ) (s s' : S) : Prop where
  (sid : R.sid s' = R.sid s) (nu : n ≠ 2 → R.nu s' = R.nu s) (r3 : n ≠ 3 → R.r3 s' = R.r3 s) (word : n ≠ 7 → R.word s' = R.word s)
  (told : n ≠ 2 → R.told s' = R.told s) (dy : n ≠ 3 → R.dy s' = R.dy s) (read : n ≠ 6 → R.read s' = R.read s)

def valsOf (member : Bool) (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) : Dealt := if member then vals t i o else 0
def valsQ (t : MoulinMajority.Task G) (i : Party G) (o : PartyState G) (n : ℕ) : Fq := (Packed.points t i o true n).2
def shownOf (t : MoulinMajority.Task G) (ρ : ℕ → ℕ → Fp) (τ g : ℕ) : Fp :=
  ρ (polysPerUnit t * (11 * τ + g / 256) + g % 256 % polysPerUnit t) (g % 256 / polysPerUnit t)
def coordinatorWord (t : MoulinMajority.Task G) (A : Mat) (r : Broadcast G) (dy : ℕ → Fq) (ρ : ℕ → ℕ → Fp) : Vals := ofQ fun x => let τ := x / 1536
  nth (imageOf A (after (2816 * candidateOf t r τ) dy) + image A (rounded t (shownOf t ρ τ) 0)) (x % 1536)
def entryAt (member : Bool) (t : MoulinMajority.Task G) (i : Party G) (A : Mat) (R : Views G S) (s : S) (b : Message G) (f : MoulinMajority.Field G) : Bytes :=
  if member then (if i ∈ f.senders t then match f with
      | .sum _ x => MoulinMajority.pack x b.sum | .toCoordinator _ x => MoulinMajority.pack x b.toCoordinator | .packed n => MoulinMajority.pack [(false, openedIn t n)] b.covered
      | .octets _ => R.seeds s | _ => [] else [])
  else match f with
    | .packed _ => R.told s | .word _ => R.dr s | .image n => MoulinMajority.pack [(true, n)] (coordinatorWord t A (R.r3 s) (R.dy s) (R.read s)) | _ => []

structure ShowsAre (t : MoulinMajority.Task G) (r : Broadcast G) (n : ℕ) (shows : List Reveal) : Prop where
  flat : Packed.flat shows = Packed.opensIn t r n
  each : ∀ x ∈ shows, 0 < x.covers.val.length ∧ (x.kind = .Mixed → polysPerUnit t ∣ x.covers.val.length)
  three : n = 3 → shows.length = 1
  six : n = 6 → (shows.take (t.attempts / 4)).map (·.covers.val.length) = List.replicate (t.attempts / 4) (44 * polysPerUnit t)
structure GroundIs (member : Bool) (t : MoulinMajority.Task G) (told : Bytes) (g : packed.prepare.Ground) : Prop where
  shape : ShapeIs g.shape t
  party : member = true → g.tables = none
  coord : member = false → bytes g.own.val = told ∧ ∃ x, g.tables = some x ∧ packed.given.Gives.new g.shape = ok x.val
def giveAt (n : ℕ) : ℕ := if n = 7 then 1 else 0
def Thin (c : wire.Field) : Prop := c.entry.val.length ≤ 4 ∧ c.other_entry.val.length ≤ 4 ∧ c.to ≠ .Signers
structure FieldsAre (t : MoulinMajority.Task G) (n : ℕ) (g : packed.prepare.Ground) (shows : List Reveal) (fs : List wire.Field) : Prop where
  game : List.Forall₂ (FieldIs t (n - 1) (decide (n = 3))) fs (codeFields (t.rounds.getD (n - 1) []))
  thin : ∀ c ∈ fs, Thin c
  give : ∃ c, fs[giveAt n]? = some c ∧ c.packing.val.reveals.val = shows ∧ c.packing.val.gives = g.tables ∧ c.packing.val.k.val = t.slots
def rowsAt (t : MoulinMajority.Task G) (a : MoulinMajority.Stream) (g n : ℕ) : Bool :=
  (nth a ((audited a t.audits (List.range t.candidates) 0).2 + (2816 * t.audits * g + n) / 8)).val.testBit (n % 8)
def heldOf (t : MoulinMajority.Task G) (ρ : ℕ → ℕ → Fp) (b : ℕ) : Bytes :=
  MoulinMajority.pack [(false, t.slots * (44 * polysPerUnit t))] (ofP fun x => ρ (44 * polysPerUnit t * b + x / t.slots) (x % t.slots))

variable [X : MoulinMajority.Rust.Ext]
structure LandsAt (member : Bool) (t : MoulinMajority.Task G) (i : Party G) (R : Views G S) (n : ℕ)
    (ld : Received) (r : Broadcast G) (o o' : PartyState G) (s' : S) : Prop where
  given : member = true → ∀ a : Usize, a.val = giveAt n → ∃ y, Received.«private» ld a = ok y ∧
    (cutBy [Field.pieceAt t i (.packed n)] (bytes y.val)).isSome ∧
    o' = { o with received := t.receives (n - 1) o.received fun b _ => MoulinMajority.placed t i n (bytes y.val) b }
  same : member = false → o' = o
  clear : ∀ a : Usize, a.val = giveAt n → Received.values Moulin_majority_fullFieldScalar ld a
    ⦃ w => Audit.Tab IsP w.val (if n = 11 then t.slots * openedIn t 11 else 0) fun j => (r.word j).1 ⦄
  held : ∀ a : Usize, a.val = giveAt n → ∃ h, Received.impl.held ld a = ok h ∧ (member = true → h.val = []) ∧
    (∀ e ∈ h.val, e.val.length < 2 ^ 32) ∧
    (member = false → n = 6 → ∀ b < t.attempts / 4, (owned h.val)[b]? = some (heldOf t (R.read s') b))
  three : n = 3 → r = R.r3 s' ∧ (∃ dr : Slice U8, Received.common ld 3#usize = ok dr ∧
      Audit.Served (X.gOf "audit" [R.sid s', bytes dr.val]) t.audits t.candidates 0 ∧
      r.audited = (audited (X.gOf "audit" [R.sid s', bytes dr.val]) t.audits (List.range t.candidates) 0).1 ∧
      r.rows = rowsAt t (X.gOf "audit" [R.sid s', bytes dr.val])) ∧
    ∃ h, Received.impl.held ld 2#usize = ok h ∧
      owned h.val = if member then [] else [MoulinMajority.pack [(true, 2816 * t.candidates)] (ofQ (R.dy s'))]
  seven : n = 7 → r.word = R.word s' ∧
    Received.values Moulin_majority_fullFieldScalar ld 0#usize ⦃ w => Audit.Tab IsP w.val (256 * t.attempts) fun j => (r.sum j).1 ⦄ ∧
    Received.values field.Fq.Insts.Moulin_majority_fullFieldScalar ld 2#usize ⦃ w => Audit.Tab IsQ w.val (1536 * t.attempts) fun j => (r.word j).2 ⦄

def sendOn (p : Role G S) (whole : Bool) (m : Outgoing G (PartyState G)) : StateT S Prg (Last (Broadcast G × (Party G → Vals))) := do
  match ← p.oneRound (m.body (p.own (← get))) m.echo m.lists m.spread m.step with
  | .last x => pure (.last x)
  | .done r => do (if whole then p.after m.echo m.lists m.spread else pure ()); pure (.done r)
def RoundsOn (t : MoulinMajority.Task G) (R : Views G S) (cls : Params) (s : S) (on : audit.Rounding) : Prop :=
  on.params = cls ∧ on.f.val = t.f ∧ bytes on.rid.val = R.sid s ∧ bytes on.first_salt.val = R.nu s

structure Laws (I : batch.Preparing Self) (line : Self → Line) (p : Role G S) (At : ℕ → Self → S → Prop)
    (Mid : Received → Self → S → Prop) (t : MoulinMajority.Task G) (i : Party G) (cls : Params) (hub : Option batch.CoordinatorPart)
    (member : Bool) (A : Mat) (R : Views G S) : Prop where
  quorumFits : ∀ x s, At 2 x s → ∃ c, I.openOpenerInst.prepRunningInst.quorum x = ok c ∧ QuorumIs c.val t
  sid : ∀ x s, At 3 x s → ∃ r, I.openOpenerInst.prepRunningInst.rid x = ok r ∧ bytes r.val = R.sid s
  linked : ∀ x s, (∃ n, At n x s) ∨ (∃ ld, Mid ld x s) → ∃ o, I.openOpenerInst.prepRunningInst.link x = ok o ∧ o.isSome = member ∧
    ∀ L ∈ o, t.partyList[L.place.val]? = some i
  hashes : ∀ x s, At 2 x s → ∃ o v, I.openOpenerInst.prepRunningInst.link x = ok o ∧ batch.key_hashes_of o = ok v
  fresh : ∀ x s v, At 3 x s → batch.fresh_of hub 1#usize = ok v → bytes v.val = if member then [] else R.dr s
  deal : ∀ x s γ (tries : Usize) (more : alloc.vec.Vec wire.Field) (data : alloc.vec.Vec (alloc.vec.Vec U8)) o v v', At 2 x s →
    tries.val = t.attempts → List.Forall₂ (FieldIs t 1 false) more.val [.octets t.partyList, .word 64] →
    (∀ c ∈ more.val, Thin c) → data.val = [v, v'] →
    I.openOpenerInst.prepRunningInst.link x = ok o → batch.key_hashes_of o = ok v → batch.fresh_of hub 0#usize = ok v' →
    Meets X.toTables line endKind (packed.deal.exchange_packed_deal I.openOpenerInst.prepRunningInst x tries more data)
      ((sendOn p true (sentAt t γ i 2)).run s) (line x) fun r x' w => At 3 x' w.2 ∧ R.Keeps 2 s w.2 ∧ ∃ pts ld y,
        r = .Ok (pts, ld) ∧ w.1 = .done y ∧ LayoutIs pts.layout t ∧
        Holds t member member (valsOf member t i (p.own w.2)) (valsQ t i (p.own w.2)) (covers t i (p.own w.2))
          pts.plain pts.kept pts.kept_q pts.covers ∧
        (∃ nu : Std.Array U8 64#usize, Received.common ld 2#usize = ok (Std.Array.to_slice nu) ∧ bytes nu.val = R.nu w.2) ∧
        (member = false → ∃ h, Received.impl.held ld 0#usize = ok h ∧ (owned h.val).flatten = R.told w.2 ∧
          (R.told w.2).length ≤ Usize.max)
  rounded : ∀ x s L on (cx : Slice field.Fp) (mq : Slice field.Fq), At 3 x s → I.openOpenerInst.prepRunningInst.link x = ok (some L) →
    RoundsOn t R cls s on → (i ∈ t.signers → Audit.Tab IsP cx.val (2816 * t.candidates) (fun j => (nonceMask t i (p.own s) j).1) ∧
      Audit.Tab IsQ mq.val (2816 * t.candidates) fun j => (nonceMask t i (p.own s) j).2) →
    on.field L cx mq ⦃ v => bytes v.val = if i ∈ t.rounders then MoulinMajority.pack [(true, 2816 * t.candidates)] (t.plan.roundingMessage t i (p.own s)) else [] ⦄
  entries : ∀ x s L (d : audit.Drawn) (pts : dealt.Points), At 4 x s → I.openOpenerInst.prepRunningInst.link x = ok (some L) →
    i ∈ t.signers → Audit.DrawnIs d t (R.r3 s).audited (R.r3 s).rows →
    Audit.Tab IsP (show alloc.vec.Vec field.Fp from pts.kept).val (2816 * t.candidates) (fun j => (nonceMask t i (p.own s) j).1) →
    Audit.Tab IsQ (show alloc.vec.Vec field.Fq from pts.kept_q).val (2816 * t.candidates) (fun j => (nonceMask t i (p.own s) j).2) →
    d.entries L cls pts ⦃ v => owned v.val = [if i ∈ t.rounders then R.seeds s else [],
      MoulinMajority.pack [(false, 40), (true, 40)] (t.plan.audit t i (p.own s) (R.r3 s)).toCoordinator] ⦄
  shown : ∀ x s q m, At 7 x s → Prog.Is q m → (member = true → i ∈ t.dealers → m.follows = false) → m.landed = m.values.length →
    m.waiting = 256 * t.attempts → I.openOpenerInst.prepRunningInst.revealed x q ⦃ v => bytes v.val =
      if member = true ∧ i ∈ t.dealers then MoulinMajority.pack [(false, 256 * t.attempts)]
        ((p.own s).padded t i 7 (256 * t.attempts) fun j => (m.boarding (m.path 0)).getD j 0) else [] ⦄
  carry : ∀ n x s γ g shows (fs : alloc.vec.Vec wire.Field) (dt : alloc.vec.Vec (alloc.vec.Vec U8)), At n x s → 3 ≤ n → n ≤ 11 →
    (4 ≤ n → γ 3 = R.r3 s) → GroundIs member t (R.told s) g → ShowsAre t (γ 3) n shows → FieldsAre t n g shows fs.val →
    owned dt.val = (codeFields (t.rounds.getD (n - 1) [])).map (entryAt member t i A R s ((sentAt t γ i n).body (p.own s))) →
    Meets X.toTables line endKind (I.openOpenerInst.prepRunningInst.carry x fs dt)
      ((sendOn p (decide (n ≠ 4)) (sentAt t γ i n)).run s) (line x) fun r x' w => ∃ ld y, r = .Ok ld ∧ w.1 = .done y ∧
        (if n = 4 then Mid ld x' w.2 else At (n + 1) x' w.2) ∧ R.Keeps n s w.2 ∧
        LandsAt member t i R n ld y.1 (p.own s) (p.own w.2) w.2
  audits : ∀ x s ld on (d : audit.Drawn) (dy : Slice field.Fq), Mid ld x s → RoundsOn t R cls s on →
    Audit.DrawnIs d t (R.r3 s).audited (R.r3 s).rows → Audit.Tab IsQ dy.val (if member then 0 else 2816 * t.candidates) (R.dy s) →
    Meets X.toTables line endKind (batch.audited I x hub d on dy ld) ((p.after ∅ false false).run s) (line x)
      fun r x' w => r = .Ok () ∧ At 5 x' w.2 ∧ R.Keeps 4 s w.2 ∧ p.own w.2 = p.own s
  checks : ∀ x s γ (c : packed.program.Packed), At 12 x s → Packed.Test t γ 3 →
    ReadyCheck c t (valsOf member t i (p.own s)) (valsQ t i (p.own s)) (checked t γ) (spent t γ) member
      (member && decide (i ∈ t.signers)) →
    Meets X.toTables (fun z : Self × packed.program.Packed => line z.1) endKind
      (packed.check.check_packed I.openOpenerInst.prepRunningInst x c)
      ((earlyP p (Packed.check t i (checked t γ) (spent t γ))).run s) (line x)
      fun r z w => r = .Ok () ∧ w.1 = .done () ∧ At 18 z.1 w.2 ∧ R.Keeps 12 s w.2 ∧ p.own w.2 = p.own s
end Refine.MoulinMajorityFull.PackedRun
