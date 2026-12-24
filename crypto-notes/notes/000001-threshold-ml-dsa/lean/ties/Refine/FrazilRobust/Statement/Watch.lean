import Refine.FrazilRobust.Statement.Ahead
import Rust.FrazilRobust.Funs.Watch
/-! # The coordinator in a batch

The paragraph on the coordinator in section 5 and the rules on a batch in section 8 of specs/frazil-robust.md. The calls on relays and on the
search are taken as they return. A missing answer counts as an empty one outside a search. -/
noncomputable section
namespace Refine.FrazilRobust
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes Vec)
open Refine.SeedEngine.Large (P)
open frazil_robust.watch (Watch Next Inquiry Kept Stored)
open frazil_robust.batch (Layout Opening)
open seed_engine.relay (Relay)
open seed_engine.firm (Fault)
open seed_engine.firm.claims (Roster)
open seed_engine.firm.dispute (Search)
open seed_engine.firm.account.sheet (Sheet)
open Refine.SeedEngineFirm (Lie through)
open Refine.Frazil.Script (word vec)

abbrev Strings := alloc.vec.Vec (alloc.vec.Vec U8)
def strings (l : List Bytes) : Strings := vec (l.map bytesOf)
def numbers16 (l : List ℕ) : alloc.vec.Vec U16 := vec (l.map fun x => ⟨.ofNat 16 x⟩)
/-- The first size distinct numbers under count that a stream gives, one from each byte, rising. -/
def audit' (t : Tape) (count size : ℕ) : Option (List ℕ) :=
  let l (n : ℕ) := (((List.range n).map fun i => (t i).val % 2 ^ Nat.clog 2 count).filter (· < count)).eraseDups
  if h : ∃ n, (l n).length = size then some ((l h.choose).mergeSort (· ≤ ·)) else none
def ends (named late : ℕ) : Next := .End (Script.set named) (Script.set late)
def endOf : Fault → Next
  | .Named U => .End U 0#u32
  | .Late U => .End 0#u32 U
  | .Order => .End 0#u32 0#u32
/-- The end of a script as a value. -/
def ending {σ α : Type} (x : Calling α) : Acts σ (Except Abort α) := inside ⟨thenMap x.run .ok⟩
deriving instance Nonempty for audit.Opening
/-- The holders among these of which a test holds. -/
def those (l : List ℕ) (f : ℕ → Prop) : ℕ := setOf (l.filter (f ·))
/-- A call for accounts with the case and the public rows of each prover, unless the rows of one are refused. -/
def inquiryOf (provers : ℕ) (ask beside : Bytes) (made : List (Calling (Bytes × Sheet))) : Calling (Option Inquiry) :=
  ⟨thenMap (made.mapM id).run fun x => .ok (x.toOption.map fun l =>
    ⟨Script.set provers, bytesOf ask, bytesOf (l.getLast?.elim [] (·.1)), bytesOf beside, vec (l.map (·.2)), none⟩)⟩

namespace Watching
variable (g : Group) (w : Watch)
def all : List ℕ := rising (crew w.source)
def audited : List ℕ := nats w.audited.val
def count : ℕ := w.source.order.attempts.val
def site (y : ℕ) : Site := siteOf g.profile w.source y
def openings (i : ℕ) : List Shown := (w.opened.val[i]!).val.map shownIn
def sendAll (kind : U8) (bodies : Strings) : Next := .Send kind w.source.birth.preparers bodies
/-- The bytes that j sends for attempt y at its pass, and where they start. -/
def share (j y : ℕ) : ℕ := if (site g w y).members.testBit j then
  (if y ∈ audited w then openingSize g.profile (site g w y) j else 32 + (site g w y).size g.profile j) else 0
def start (j y : ℕ) : ℕ := ((List.range y).map (share g w j)).sum
/-- The leaf of member j with its opening or its terms, unless its part is short or malformed. An opening gives the Commit again. -/
def partIn (j y : ℕ) (message : Bytes) : Calling (Option (Bytes × (Shown ⊕ List ℕ × List ℕ))) :=
  let a := site g w y; let b := (message.drop (start g w j y)).take (share g w j y)
  if message.length < start g w j y + share g w j y then pure none
  else if y ∈ audited w then (shownOf g.profile a j b).elim (pure none) fun o =>
    (fun c => some (a.leaf j o.salt c, .inl o)) <$> rich (a.commit g j o.first o.second o.mask o.keys)
  else pure ((a.read g.profile j (b.drop 32)).map fun x => (a.leaf j (b.take 32) (b.drop 32), .inr x))
/-- The items, and the commitments of the attempts outside the audited set. -/
def done : Next :=
  let kept := w.sums.val.mapIdx fun y s => s.map fun x =>
    Kept.mk x.1 x.2 (digestOf (attemptDigest (bytes w.digest.val, y) (pack 14 (nats x.2.val)))) w.shown.val[y]!
  .Done ⟨w.digest, w.source, vec kept, w.kits⟩ (bytesOf (kept.reduceOption.flatMap fun k => pack 14 (nats k.w.val)))
/-- The sums of a message on audited attempt number i. -/
def totalsAt (message : Bytes) (i : ℕ) : Option Totals := let n := totalsSize g.profile
  if message.length = n * (audited w).length then totalsOf (deg g.profile) ((message.drop (n * i)).take n) else none
/-- Accounts on sums (on the bytes v) or on single keys (no bytes) that do not fit. -/
def misfit (v : Bytes) (messages : List Bytes) : Calling Next :=
  let K := audited w; let texts := if v = [] then [] else K.flatMap fun y => (owned w.described.val).getD y []
  (·.elim (ends 0 0) (.Accounts (vec []))) <$> inquiryOf (crew w.source) [if v = [] then 4 else 3] texts (((all w).zip messages).map fun x =>
    if v = [] then keysShadow g w.terms x.1 w.source K (elementsIn x.2)
    else sumsShadow g w.terms x.1 w.source (bytes w.last.val) v K texts ((List.range K.length).filterMap (totalsAt g w x.2)))
/-- The lengths and ranges that each stage reads. -/
def Summed : Prop := w.sums.val.length = count w ∧ w.shown.val.length = count w ∧ (∀ s ∈ w.shown.val, Sized 256 (2 ^ 17) s.val) ∧
  (∀ x, some x ∈ w.sums.val → Sized 1280 q x.1.val ∧ Sized 1536 (2 ^ 14) x.2.val) ∧ audited w ≠ [] ∧ w.opened.val.length = (audited w).length ∧
  ∀ y ∈ (audited w).zipIdx, List.Forall₂ (fun j (o : Shown) => o.Fits g.profile (site g w y.1) j) (rising (site g w y.1).members) (openings w y.2)
def Locked : Prop := w.roots.val.length = (all w).length ∧ w.described.val.length = count w ∧ (∀ d ∈ w.described.val, d.val.length = 30752) ∧
  w.kits.val.length = w.source.order.kits.val ∧ ∀ k ∈ w.kits.val, k.shown.val < 2 ^ 22
end Watching
open Watching
structure FitWatch (g : Group) (w : Watch) : Prop where
  source : IsSource g w.source ∧ Valid w.terms ∧ Serves w.terms g.profile
  audited : (audited w).Pairwise (· < ·) ∧ (audited w).length ≤ min 8 (count w - 1) ∧ ∀ y ∈ audited w, y < count w
  stage : match w.stage with
    | .Batch _ L _ => Shaped w.source L ∧ w.roots.val = [] ∧ w.described.val = [] ∧ w.kits.val = [] ∧ w.shown.val = [] ∧ w.sums.val = [] ∧ w.opened.val = []
    | .Run _ O => Locked w ∧ O.rows.val.length = min w.source.slots.val (count w) ∧ w.shown.val = [] ∧ w.sums.val = [] ∧ w.opened.val = []
    | .Passed => Locked w ∧ w.shown.val.length = count w ∧ (∀ s ∈ w.shown.val, Sized 256 (2 ^ 17) s.val) ∧ w.sums.val = [] ∧ w.opened.val = []
    | .Sums _ | .Keys => Locked w ∧ Summed g w
    | _ => True

variable [X : Ext] (g : Group)
/-- **The request,** from the salts of the preparers and the key k for the late bytes, the audited set and v. The first attempts keep the size of the set. -/
def requests (t : Terms) (U : U32) (salts : Slice Digest) (o : items.Order) (size : ℕ) (k : Array U8 32#usize) : Calling (Watch × Bytes) := do
  test ((if o.attempts.val = 0 then size = 0 else 0 < size ∧ size < o.attempts.val) ∧ size ≤ 8 ∧ salts.val.length = card U.val ∧ InBounds o) .Order
  let body := bodyOf { o with late := salted (short (bytes k.val) "frazil-robust/late" [0]) }
  let r : seed_engine.name.Request := ⟨g.kid, g.setup, U, 0#u32, bytesOf body, vec salts.val⟩
  let birth ← ask (seed_engine.firm.tally.Birth.of r (sliceOf (vec [])))
  demand (birth.body.val.length < 2 ^ 60)
  let s ← plainly (sourceOf g birth)
  let (L, G) ← call (Layout.new g.profile t s)
  let relay ← ask (Relay.new G s.rid)
  pure (⟨s, t, .Batch relay L false, ⟨k⟩, digestOf (zeros 64), digestOf (zeros 64), vec [], vec [], vec [], vec [], vec ((List.range size).map word), vec [], vec [], 0#u64⟩,
    requestBytes r)

/-- The next step of the search, after these parts. -/
def searching (s : Search) (aid : dead.Aid) (next : seed_engine.firm.dispute.Next) (active : U32) (before : alloc.vec.Vec (U8 × Strings)) : Acts Watch Next := do
  let w ← get
  match next with
  | .Ask U x => do becomes { w with stage := .Dead s aid U }; pure (.After before 20#u8 U (vec [x]))
  | .Key x => do becomes { w with stage := .Dead s aid active }; pure (.After before 21#u8 active (vec [x]))
  | .End fault => pure (endOf fault)
  | .Accounts row claims =>
    let view ← inside (ask (Search.view s))
    let last ← inside (beforeCommit view.1 view.2.val)
    inside (demand ((all w).length ≤ claims.val.length))
    match ← ending (rowIn w.source view.1 (askBytes row)) with
    | .error _ => pure (ends 0 0)
    | .ok row' => (·.elim (ends 0 0) (.Accounts before)) <$> inside (inquiryOf (crew w.source) (le 1 6 ++ askBytes row) []
        (((all w).zip claims.val).map fun x => basicShadow w.terms x.1 w.source view.1 (digestOf last) row' x.2))
/-- A round of the batch. After the last tally the preimages come with the roots. -/
def inBatch' (r : Relay) (L : Layout) (locked : Bool) (messages : List Bytes) : Acts Watch Next := do
  let w ← get
  let s := w.source; let len := if 0 < count w then 96 else 32
  let bad := if locked then setOf ((((all w).zip messages).filter (·.2.length ≠ len)).map (·.1)) else 0
  let whole := messages.map fun m => if m.length = len then m else zeros len
  let w := if locked then { w with roots := vec (whole.map fun m => digestOf (if 0 < count w then m.drop 32 else zeros 64)) } else w
  let x ← inside (ask (seed_engine.relay.firm.Relay.round_firm r (sliceOf (strings (if locked then whole.map (·.take 32) else messages)))))
  match x.1 with
  | .Err (.Named U) => pure (ends (U.val ||| bad) 0)
  | .Err fault => pure (if bad ≠ 0 then ends bad 0 else endOf fault)
  | .Ok replies =>
    if bad ≠ 0 then pure (ends bad 0) else
    let passed ← inside (ask (seed_engine.relay.firm.Relay.passed x.2))
    let h := heardIn x.2.publics; let views := x.2.desk.views.val.length
    if passed = some false then
      inside (demand (views = 1 ∨ Replied s L x.2.publics.val.length h))
      let y ← inside (ask (Search.new x.2 g.setup))
      becomes w
      searching y.1 (if views = 1 then ⟨0#usize, vec []⟩ else epsilon (IsAid h s L)) y.2 0#u32 (vec [(2#u8, replies)])
    else if ¬ locked then
      becomes { w with stage := .Batch x.2 L (passed = some true ∧ 1 < views) }
      pure (sendAll w 2#u8 replies)
    else
      inside (demand (Replied s L x.2.publics.val.length h ∧ ∀ y < s.order.kits.val, (toldOf h s L y).1 < 2 ^ 22))
      let stage ← if count w = 0 then pure .Passed else do
        let y ← inside (ask (Opening.new w.terms s))
        let .Ok (O, G) := y | inside (rich none)
        (.Run · O) <$> inside (ask (Relay.open G (digestOf (runName g s (bytes x.2.g.val)))))
      becomes { w with
        digest := x.2.g, stage, described := strings ((List.range (count w)).map (description h s L))
        kits := vec ((List.range s.order.kits.val).map fun y => let t := toldOf h s L y; ⟨⟨.ofNat 32 t.1⟩, ⟨.ofNat 128 t.2⟩⟩) }
      pure (sendAll w 2#u8 replies)
/-- The audited set is drawn in the first round of the run, before its messages are tested. Key and name fix its value, so replies do not show the
moment. FitWatch does not tie the set to the key, and no claim says that a batch at its pass holds the drawn set, which follows from these steps
since a run opens with no digest. -/
def drawnAt (r : Relay) (w : Watch) : Option Watch := if r.desk.views.val.length < 2 then
  (audit' (prf (bytes w.coins.val.val) "frazil-robust/audited" (bytes w.source.rid.val)) (count w) (audited w).length).map fun K =>
    { w with audited := vec (K.map word) } else some w
/-- A round of the run for u. The first reply ends with the audited set, and a failed check calls for accounts. -/
def inRun' (r : Relay) (O : Opening) (messages : List Bytes) : Acts Watch Next := do
  let w ← inside (rich (drawnAt r (← get)))
  becomes w
  let s := w.source; let m := sliceOf (strings messages)
  let x ← inside (ask (if r.desk.views.val.length < 2 then seed_engine.relay.firm.Relay.round_with r m (sliceOf (bytesOf (setBytes (count w) (audited w))))
    else seed_engine.relay.firm.Relay.round_firm r m))
  match x.1 with
  | .Err fault => pure (endOf fault)
  | .Ok replies =>
    let passed ← inside (ask (seed_engine.relay.firm.Relay.passed x.2))
    let h := heardIn x.2.publics; let texts := (owned w.described.val).flatten
    if passed = some false then
      match ← ending (checkShadow seed_engine.relay.Relay.Insts.Seed_engineFirmAccountRecordSent w.terms s (bytes w.digest.val) texts x.2) with
      | .error _ => pure (ends 0 0)
      | .ok c => pure (.Accounts (vec [(2#u8, replies)]) ⟨s.birth.preparers, bytesOf [5], bytesOf c.1, bytesOf texts, vec [], some (x.2, c.2)⟩)
    else if passed = some true then
      inside (demand (x.2.desk.views.val ≠ [] ∧ ∀ a ∈ O.rows.val.zipIdx, a.1.shown.val < x.2.publics.val.length ∧
        Sized (256 * inSlotOf (count w) s.slots.val a.2) (2 ^ 17) (h.wide a.1.shown.val)))
      becomes { w with stage := .Passed, last := x.2.desk.views.val.getLast!, shown := vec ((List.range (count w)).map fun y => numbers32 (openedU h s O y)) }
      pure (sendAll w 2#u8 replies)
    else
      becomes { w with stage := .Run x.2 O }
      pure (sendAll w 2#u8 replies)
/-- Commit and (A1). A sender is named if its message has another form, or if its leaves miss its root. -/
def committed (messages : List Bytes) : Acts Watch Next := do
  let w ← get
  let ys := List.range (count w)
  let parts ← inside (((all w).zip messages).mapM fun x => (ys.filter fun y => (site g w y).members.testBit x.1).mapM fun y => (y, ·) <$> partIn g w x.1 y x.2)
  let bad := setOf ((((all w).zip (messages.zip (parts.zip w.roots.val))).filter fun x => ¬ (x.2.1.length = start g w x.1 (count w) ∧
    ∃ l ∈ x.2.2.1.mapM (·.2), count w = 0 ∨ rootOf (bytes w.source.rid.val) x.1 (l.map (·.1)) = bytes x.2.2.2.val)).map (·.1))
  if bad ≠ 0 then pure (ends bad 0) else
  let of (y : ℕ) := parts.flatten.filterMap fun a => if a.1 = y then a.2.map (·.2) else none
  let w := { w with
    sums := vec (ys.map fun y => if y ∈ audited w then none else let x := added g ((of y).filterMap Sum.getRight?)
      some (numbers32 (asList x.1), numbers16 (List.ofFn fun i => (x.2 i).val)))
    opened := vec ((audited w).map fun y => vec (((of y).filterMap Sum.getLeft?).map fun o => epsilon (shownIn · = o))) }
  if audited w = [] then pure (done w) else
  let v := short (bytes w.coins.val.val) "frazil-robust/late" [1]
  becomes { w with stage := .Sums (salted v) }
  pure (sendAll w 3#u8 (strings [v]))
/-- (A2). Members whose openings miss their sums are named. Then the sums must fit, and the claimed keys must meet them. -/
def summed (v : Bytes) (messages : List Bytes) : Acts Watch Next := do
  let w ← get
  let p := g.profile; let S := crew w.source
  let blends ← inside (rich ((audited w).mapM (blend p (bytes w.last.val) · v)))
  let each := ((audited w).zip blends).zipIdx
  let bad := setOf ((((all w).zip messages).filter fun x => ¬ ∀ a ∈ each, ∃ s ∈ totalsAt g w x.2 a.2, let u := site g w a.1.1
    u.members.testBit x.1 → Meets p u a.1.2 x.1 (openings w a.2)[rankIn u.members x.1]! s).map (·.1))
  let sum (i : ℕ) := fittedSum w.terms S (messages.filterMap (totalsAt g w · i))
  if bad ≠ 0 then pure (ends bad 0)
  else if ∃ a ∈ each, sum a.2 = none then inside (misfit g w v messages)
  else if ∀ a ∈ each, ∃ k ∈ claimedKeys (openings w a.2), sum a.2 = some (a.1.2.onKeys k) then pure (done w)
  else do becomes { w with stage := .Keys }; pure (sendAll w 4#u8 (strings [[]]))
/-- Single keys. False claims are named if T or more have answered, more than f answers are well formed and their points fit. -/
def single (messages : List Bytes) (late : ℕ) : Acts Watch Next := do
  let w ← get
  let p := g.profile; let S := crew w.source; let each := p.t.val * (p.t.val + 1) / 2; let n := each * (audited w).length
  let message (j : ℕ) := messages[rankIn S j]!
  let U := those (all w) fun j => (message j).length = 32 * n
  let y (j : ℕ) : Batch.Vec := .k (elementsIn (message j))
  let bad := (S.ldiff U).ldiff late
  if U = S ∧ ¬ Lie w.terms .K n U y then inside (misfit g w [] messages)
  else if ¬ Lie w.terms .K n U y ∨ card (U ||| bad) < p.t.val ∨ card U ≤ p.f.val then pure (ends bad late) else
  let keys := (through w.terms .K n U y (SeedEngineFirm.slotAt w.terms 0)).ks
  let named := (audited w).zipIdx.foldl (fun a x => a ||| falseClaims (site g w x.1) (openings w x.2) ((keys.drop (each * x.2)).take each)) bad
  pure (ends named (late.ldiff named))
/-- What follows if these holders are late. -/
def besideLate (late : ℕ) : Next → Next
  | .End named more => ends (named.val.ldiff late) (more.val ||| late)
  | next => if late ≠ 0 then ends 0 late else next
/-- **A round,** on the answers by holder. active are the holders that are not named. -/
def watches (R : Roster) (active : U32) (got : List (Option (alloc.vec.Vec U8))) : Acts Watch Next := do
  let w ← get
  let messages := (all w).map fun j => got[j]?.join.elim [] (bytes ·.val)
  let late := those (all w) fun j => got[j]?.join = none
  becomes { w with stage := .Over }
  match w.stage with
  | .Dead s aid asked =>
    inside (demand (∀ j ∈ rising asked.val, j < got.length))
    let x ← inside (ask (Search.take dead.Aid.Insts.Seed_engineFirmDisputeOuter s R aid asked (sliceOf (vec ((rising asked.val).map (got[·]!))))))
    searching x.2 aid x.1 active (vec [])
  | .Keys => single g messages late
  | .Batch r L locked => besideLate late <$> inBatch' g r L locked messages
  | .Run r O => besideLate late <$> inRun' r O messages
  | .Passed => besideLate late <$> committed g messages
  | .Sums v => besideLate late <$> summed g (bytes v.val) messages
  | .Over => pure (ends 0 late)

/-! ## Claims -/
/-- The items of a batch have their lengths and ranges. -/
def FitStored (s : Stored) : Prop := IsSource g s.source ∧ s.attempts.val.length = s.source.order.attempts.val ∧
  (∀ k, some k ∈ s.attempts.val → Sized 1280 q k.e.val ∧ Sized 1536 (2 ^ 14) k.w.val ∧ Sized 256 (2 ^ 17) k.shown.val) ∧
  s.kits.val.length = s.source.order.kits.val ∧ ∀ k ∈ s.kits.val, k.shown.val < 2 ^ 22
/-- **The request and each round,** on all answers. While the batch goes on the whole state is fixed, and after it its source and last digest. -/
def Watches : Prop := ∀ aes, Sound aes → ∀ g, FirmGroup g →
  (∀ t U salts o (size : Usize) k, Valid t → Serves t g.profile → Runs (fun a y => (a.1, bytes a.2.val) = y ∧ FitWatch g y.1)
    (Watch.new (g, t) (U, salts) (o, size) k) (requests g t U salts o size.val k)) ∧
  (∀ (I : Inquiry) j, Inquiry.last I j = match I.run with
    | some (r, R) => thenMap (rowsSheet seed_engine.relay.Relay.Insts.Seed_engineFirmAccountRecordSent R j none r) fun x => (x.1, { I with run := some (r, x.2) })
    | none => .ok (I.shadows.val.getLast?.elim (.Err .Order) .Ok, { I with shadows := vec I.shadows.val.dropLast })) ∧
  ∀ w R active (got : Slice (Option (alloc.vec.Vec U8))) x y, FitWatch g w → (watches g R active got.val).run w = .ok (.ok x, y) →
    Watch.round w (g, R) active got ⦃ r w' => r = x ∧ (w'.source, w'.digest) = (y.source, y.digest) ∧ match x with
      | .Send .. | .After .. => w' = y ∧ FitWatch g y
      | .Done s _ => FitStored g s
      | _ => True ⦄

end Refine.FrazilRobust
