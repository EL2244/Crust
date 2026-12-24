import Refine.Freshet.Statement.Prepare.Coordinator
import Refine.Freshet.Statement.Claims
/-!
# Rust values of the preparation as values of the specification

Each Rust state is read by a function, and keeps an invariant: the lengths and ranges that its steps rely on (Ok, on the value
read), and that words which stand for values mod q lie below q.
-/
noncomputable section
namespace Refine.Freshet.Prepare
open Aeneas Aeneas.Std Result Common Rust freshet Spec Classical
open Refine.Nilas (Within modQ IsMat)
open Refine.RangeKeys (fq Red arrays rowsOf AllRed Wide)
open Refine.RangeKeys.Spec (Vals lagrange packedLen Fault)
open freshet.prepare

/-- The Rust group holds g. -/
structure GroupIs (x : shape.Group) (g : Group) : Prop where
  (setting : SettingIs x.setting g.s) (members : membersOf x.members = g.m) (rho : fixed 32 x.basis.rho.val = g.a.1)
  (a : IsMat x.basis.a g.a.2)
/-- Words have 64 bits, the outside calls answer as O, and the Rust group holds g. -/
structure At (X : Ext) (O : Oracles) (x : shape.Group) (g : Group) : Prop where
  (wide : Wide) (runs : Runs X O) (group : GroupIs x g)
/-- The same, and the members of g fit its setting. -/
structure On (X : Ext) (O : Oracles) (x : shape.Group) (g : Group) : Prop where
  (wide : Wide) (runs : Runs X O) (group : GroupIs x g) (fit : g.m.Fit g.s)

/-! ## A party's states -/

def shapeOf (x : shape.Shape) : Shape :=
  ⟨bytes x.note.val, x.first.val, x.views.val, x.span.val, x.spare_nonces.val, x.spare_keys.val, x.attempt.val⟩
def linksOf (x : echo.Links) : Links := ⟨x.me.val, arrays x.out.val, arrays x.back.val, x.heard.val⟩
def sortedOf (x : lot.Sorted) : Sorted := ⟨nats x.keys.val, nats x.spare.val, nats x.kept.val⟩
def dealingOf (x : deal.Dealing) : Dealing := ⟨rowsOf x.low.val.val, rowsOf x.high.val.val, bytes x.digests.val, bytes x.back.val⟩
def sessionOf (x : party.Session) : Session := ⟨bytes x.group.val, x.me.val, shapeOf x.shape, bytes x.sid.val⟩
def greetedOf (x : party.Greeted) : Greeted := ⟨bytes x.group.val, x.me.val, bytes x.life.val, bytes x.once.val.val⟩
def joinedOf (x : party.Joined) : Joined :=
  ⟨sessionOf x.session, bytes x.lives.val, bytes x.once.val.val, arrays x.seeds.val.val, bytes x.keys.val⟩
def keysOf (x : party.Keys) : Keys := ⟨arrays x.digests.val, owned x.ciphertexts.val, arrays x.secrets.val.val⟩
def drawnOf (x : party.Drawn) : Drawn :=
  ⟨joinedOf x.joined, nats x.present.val, keysOf x.keys, bytes x.rnd.val.val, dealingOf x.dealing⟩
def heldOf (x : party.Held) : Held := ⟨rowsOf x.low.val.val, rowsOf x.high.val.val, owned x.digests.val, arrays x.headers.val,
  linksOf x.links, arrays x.sieves.val.val, rowsOf x.rows.val.val⟩
def dealOf (x : party.Deal) : Deal := ⟨bytes x.front.val, bytes x.back.val, owned x.parcels.val⟩
def dealtOf (x : party.Dealt) : Dealt := ⟨sessionOf x.session, arrays x.seeds.val.val, bytes x.keys.val, arrays x.lives.val,
  heldOf x.held, bytes x.verdicts.val, owned x.complaints.val⟩
def checkedOf (x : party.Checked) : Checked := ⟨sessionOf x.session, heldOf x.held⟩
def echoedOf (x : party.DealEchoed) : DealEchoed := ⟨sessionOf x.session, heldOf x.held, nats x.counted.val, bytes x.deal.val⟩
def sparedOf (x : party.Spared) : Spared := ⟨echoedOf x.earlier, x.sorted.val.map sortedOf, nats x.base.val⟩
def planOf (x : party.Plan) : Plan := ⟨nats x.passing.val, nats x.makers.val, x.sums.val.map fun v => modQ 6 v.val⟩
def plannedOf (x : party.PlanEchoed) : PlanEchoed := ⟨sparedOf x.earlier, planOf x.plan, bytes x.digest.val⟩
def openedOf (x : party.Opened) : Opened := ⟨sessionOf x.session, linksOf x.links, owned x.digests.val, x.sorted.val.map sortedOf,
  nats x.base.val, planOf x.plan, bytes x.digest.val, fq x.keys.val.val, rowsOf x.nonces.val.val, rowsOf x.columns.val.val,
  rowsOf x.rows.val.val⟩
def finishedOf (x : party.Finished) : Finished := ⟨tableOf x.table, bytes x.holding.val.val, bytes x.body.val⟩

variable (g : Group)
/-- The list holds n rows of len values. -/
def Sized {α : Type} (rows : List (List α)) (n len : ℕ) : Prop := rows.length = n ∧ ∀ r ∈ rows, r.length = len
def Session.Ok (s : Session) : Prop := s.me ∈ g.s.parties ∧ s.shape.Fits g
def Links.Ok (k : Links) (me : ℕ) : Prop := k.me = me ∧ k.out.length = g.s.n ∧ k.back.length = g.s.n ∧ k.heard.length = g.s.n
/-- One key lot for each key, the spare key lots before the spare nonce lots, and the kept nonce lots. -/
def Sorted.Ok (t : Sorted) (sh : Shape) : Prop :=
  t.keys.length = sh.keys ∧ t.spare.length = sh.spares ∧ t.kept.length = sh.kept g ∧ (∀ a ∈ t.keys, a < sh.keyLots) ∧
    (∀ a ∈ t.spare.take (sh.keys * sh.spareKeys), a < sh.keyLots) ∧
    ∀ a ∈ t.spare.drop (sh.keys * sh.spareKeys) ++ t.kept, sh.keyLots ≤ a ∧ a < sh.lots g
/-- The lots of the dealers S are sorted. -/
def SortedFor (sorted : List Sorted) (sh : Shape) (S : List ℕ) : Prop := sorted.length = g.s.n ∧ ∀ i ∈ S, sorted[i - 1]!.Ok g sh
def Joined.Ok (x : Joined) : Prop := x.session.Ok g ∧ x.lives.length = 64 * g.s.n ∧ x.once.length = 32 ∧
  x.seeds.length = g.s.n ∧ x.keys.length = 64 * g.s.n
def Keys.Ok (k : Keys) : Prop := k.digests.length = g.s.n ∧ k.ciphertexts.length = g.s.n ∧ k.secrets.length = g.s.n ∧
  ∀ c ∈ k.ciphertexts, c = [] ∨ c.length = 1568
def Dealing.Ok (d : Dealing) (sh : Shape) : Prop := Sized d.low (g.s.f + 1) (sh.low g) ∧ Sized d.high (g.s.degree + 1) (sh.high g) ∧
  d.digests.length = 64 * sh.keyLots ∧ d.back.length = sh.listedAt g (sh.lots g)
def Drawn.Ok (x : Drawn) : Prop := x.joined.Ok g ∧ x.present ⊆ g.s.parties ∧ x.keys.Ok g ∧ x.rnd.length = 32 ∧
  x.dealing.Ok g x.joined.session.shape
def Held.Ok (h : Held) (s : Session) : Prop :=
  h.low.length = g.s.n ∧ h.high.length = g.s.n ∧ h.digests.length = g.s.n ∧ h.headers.length = g.s.n ∧
    h.sieves.length = g.s.n ∧ h.links.Ok g s.me ∧ Sized h.rows (g.s.f + 1) (36 * s.shape.views) ∧ ∀ i : ℕ, h.low[i]! ≠ [] →
      h.low[i]!.length = s.shape.low g ∧ h.high[i]!.length = s.shape.high g ∧ h.digests[i]!.length = 64 * s.shape.keyLots
def Dealt.Ok (x : Dealt) : Prop := x.session.Ok g ∧ x.held.Ok g x.session ∧ x.seeds.length = g.s.n ∧ x.keys.length = 64 * g.s.n ∧
  x.lives.length = g.s.n ∧ x.verdicts.length = g.s.n ∧ x.complaints.length = g.s.n ∧
    ∀ c ∈ x.complaints, c.length ≤ 1568 + packedLen (x.session.shape.low g + x.session.shape.high g)
def DealEchoed.Ok (x : DealEchoed) : Prop := x.session.Ok g ∧ x.held.Ok g x.session ∧ g.s.Rising x.counted ∧
  g.s.t ≤ x.counted.length ∧ ∀ i ∈ x.counted, x.held.low[i - 1]! ≠ []
def Spared.Ok (x : Spared) : Prop :=
  x.earlier.Ok g ∧ SortedFor g x.sorted x.earlier.session.shape x.earlier.counted ∧ x.base = x.earlier.counted.take g.s.t
def Plan.Ok (π : Plan) (sh : Shape) (counted : List ℕ) : Prop := π.makers.length = g.s.f + 1 ∧ g.s.Rising π.makers ∧
  π.passing.Nodup ∧ π.makers ⊆ π.passing ∧ π.passing ⊆ counted ∧ π.sums.length = sh.keys
def Opened.Ok (x : Opened) : Prop :=
  let sh := x.session.shape
  x.session.Ok g ∧ x.links.Ok g x.session.me ∧ x.plan.Ok g sh g.s.parties ∧ SortedFor g x.sorted sh x.plan.makers ∧
    x.digests.length = g.s.n ∧ (∀ i ∈ x.plan.makers, x.digests[i - 1]!.length = 64 * sh.keyLots) ∧ g.s.Rising x.base ∧
    x.base.length = g.s.t ∧ x.keys.length = g.s.width * sh.keys ∧ (∀ v ∈ x.nonces, v.length = g.s.width) ∧
    x.columns.length = g.s.n ∧ (∀ i ∈ x.base, x.columns[i - 1]!.length = 36 * sh.views) ∧
    Sized x.rows (if x.columns[x.session.me - 1]! = [] then 1 else g.s.f + 1) (36 * sh.views)

def GreetedGood (x : party.Greeted) : Prop := x.me.val ∈ g.s.parties ∧ x.once.val.val.length = 32
def DealingRed (x : deal.Dealing) : Prop := AllRed x.low.val.val ∧ AllRed x.high.val.val
def DrawnGood (x : party.Drawn) : Prop := (drawnOf x).Ok g ∧ DealingRed x.dealing
def HeldRed (x : party.Held) : Prop := AllRed x.low.val.val ∧ AllRed x.high.val.val ∧ AllRed x.rows.val.val
def DealtGood (x : party.Dealt) : Prop := (dealtOf x).Ok g ∧ HeldRed x.held
def CheckedGood (x : party.Checked) : Prop := (sessionOf x.session).Ok g ∧ (heldOf x.held).Ok g (sessionOf x.session) ∧ HeldRed x.held
def EchoedGood (x : party.DealEchoed) : Prop := (echoedOf x).Ok g ∧ HeldRed x.held
def SparedGood (x : party.Spared) : Prop := (sparedOf x).Ok g ∧ HeldRed x.earlier.held
def PlanRed (x : party.Plan) : Prop := ∀ v ∈ x.sums.val, Within q 6 v.val
def PlanGood (sh : Shape) (counted : List ℕ) (x : party.Plan) : Prop := (planOf x).Ok g sh counted ∧ PlanRed x
def PlannedGood (x : party.PlanEchoed) : Prop :=
  SparedGood g x.earlier ∧ PlanGood g (shapeOf x.earlier.earlier.session.shape) (nats x.earlier.earlier.counted.val) x.plan
def OpenedGood (x : party.Opened) : Prop := (openedOf x).Ok g ∧ PlanRed x.plan ∧ Red x.keys.val.val ∧ AllRed x.nonces.val.val ∧
  AllRed x.columns.val.val ∧ AllRed x.rows.val.val

/-! ## The coordinator's states -/

def faultOf : coordinator.Fault → Fault | .TooFew => .tooFew | .BadLot i => .badLot i.val | .Request => .request
def stopOf (e : coordinator.Fault × alloc.vec.Vec U8) : Refine.RangeKeys.Spec.Stop := (faultOf e.1, nats e.2.val)
def checkingOf (x : coordinator.Checking) : Checking := ⟨shapeOf x.shape, bytes x.sid.val, bytes x.lives.val, owned x.keys.val,
  owned x.fronts.val, owned x.backs.val, x.out.val, nats x.named.val⟩
def countedOf (x : coordinator.Counted) : Counted :=
  ⟨checkingOf x.dealt, nats x.dealers.val, bytes x.deal.val, x.sorted.val.map sortedOf⟩
def judgingOf (x : coordinator.Judging) : Judging := ⟨countedOf x.counted, fq x.seeds.val, nats x.senders.val, rowsOf x.sums.val⟩
def examinedOf (x : coordinator.Examined) : Examined := ⟨x.dealer.val, x.passes, x.caught, bytes x.openings.val, nats x.misfits.val⟩
def coPlannedOf (x : coordinator.Planned) : Planned := ⟨countedOf x.counted, planOf x.plan, bytes x.digest.val, owned x.openings.val⟩
def tablingOf (x : coordinator.Tabling) : Tabling := ⟨coPlannedOf x.planned, bytes x.keys.val, bytes x.opened.val, owned x.masters.val⟩

def Checking.Ok (x : Checking) : Prop := x.shape.Fits g ∧ x.lives.length = 64 * g.s.n ∧ x.keys.length = g.s.n ∧
  (∀ k ∈ x.keys, k = [] ∨ k.length = 64 * g.s.n) ∧ x.fronts.length = g.s.n ∧ (x.backs.length = g.s.n ∧ x.out.length = g.s.n) ∧ x.named.Nodup ∧
    ∀ i : ℕ, x.fronts[i]! ≠ [] → x.fronts[i]!.length = x.shape.frontLen g ∧ x.backs[i]!.length = x.shape.listedAt g (x.shape.lots g)
/-- The session began on g: its identifier is the hash of the mark of g, the lives and the shape. -/
def Checking.Began (O : Oracles) (x : Checking) : Prop := x.sid = sessionId O g.mark x.lives x.shape
def Counted.Ok (x : Counted) : Prop := x.dealt.Ok g ∧ g.s.Rising x.dealers ∧ g.s.t ≤ x.dealers.length ∧
  (∀ i ∈ x.dealers, x.dealt.fronts[i - 1]! ≠ []) ∧ SortedFor g x.sorted x.dealt.shape x.dealers
def Judging.Ok (x : Judging) : Prop := x.counted.Ok g ∧ x.seeds.length = x.counted.dealt.shape.opened * x.counted.dealers.length ∧
  g.s.Rising x.senders ∧ Sized x.sums x.senders.length (2 * x.counted.dealers.length)
/-- For each party, the weights from the slots to its point, and the inverse of the product of its gaps to the slots. -/
def SlotsAre (x : spares.Slots) : Prop := AllRed x.weights.val ∧ Red x.scale.val ∧
  rowsOf x.weights.val = (g.s.parties.map fun l : ℕ => lagrange (slotPoints g.s) l) ∧
  fq x.scale.val = g.s.parties.map fun l : ℕ => (∏ u ∈ Finset.range g.s.slots, ((l : Fq) - slot u))⁻¹
def JudgingGood (x : coordinator.Judging) : Prop :=
  (judgingOf x).Ok g ∧ Red x.seeds.val ∧ AllRed x.sums.val ∧ SlotsAre g x.slots
def CoPlannedGood (x : coordinator.Planned) : Prop := (countedOf x.counted).Ok g ∧
  PlanGood g (shapeOf x.counted.dealt.shape) (nats x.counted.dealers.val) x.plan ∧ x.openings.val.length = g.s.n
def TablingGood (x : coordinator.Tabling) : Prop := CoPlannedGood g x.planned ∧
  x.keys.val.length = 1952 * (shapeOf x.planned.counted.dealt.shape).keys ∧ x.opened.val.length ≤ 51 * 16 * 43 ∧
  x.masters.val.length = g.s.n ∧ (∀ m ∈ x.masters.val, m.val.length ≤ 51) ∧ SteerIs x.steer g.a.2

end Refine.Freshet.Prepare
