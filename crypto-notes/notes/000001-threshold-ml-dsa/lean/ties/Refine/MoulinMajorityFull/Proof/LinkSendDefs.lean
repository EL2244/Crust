import Refine.MoulinMajorityFull.Proof.LinkFormStep
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result moulin_majority_full
variable [X : MoulinMajority.Rust.Ext] {G : Setup}

def Listed : MoulinMajority.Field G → Bool | .nonces => true | .list .. => true | .echo .. => true | _ => false
def ShortLine (l : Line) : Prop := ∀ c p n, Answer.got (some (c, p, n)) ∈ l.past →
  8 * c.length + 64 ≤ Usize.max ∧ 8 * p.length + 64 ≤ Usize.max ∧ n ≤ Usize.max
def Tagged : MoulinMajority.Field G → Bool | .echo .. => true | .batched .. => true | _ => false
def HasReply (H : Here G) : Prop :=
  (H.l.fields.any fun | .echo w _ to' .. => H.l.party ∉ to' ∧ (H.l.task.slots = 0 ∨ w = "locked") | .toCoordinator .. => H.l.attempts ≠ 0 | _ => false) = false
def sentRun (H : Here G) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) : Here G :=
  { H.staged step with l := { (H.staged step).l with last := b }, echo := echo, lists := lists, spread := spread }
def ListsPass (X : Tables) (H : Here G) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) : Prop :=
  let H₀ := sentRun H b echo lists spread step
  ∀ common private' x, cutAt H₀.bare H₀.l common private' = some x →
    (∀ y, x.listed H₀.l.party = some y → Yields X (H₀.entry H₀.l.last y.1) y.2) →
    ∀ rid dg a, let l := { H₀.l with sid := rid, n := H₀.l.n + 1, digest := dg }
      let r := l.common x { pk := fun _ => [] } a common
      let l := { l with ditherSalt := (if H₀.l.n = 1 then x.word else l.ditherSalt), audited := (if H₀.l.n = 2 then r.audited else l.audited) }
      ¬ (H₀.lists ∧ (if H₀.spread then l.received x false else r.list) l.party ≠ l.last.entry l.party)
structure RoundOk (H : Here G) (s : Stage) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step) : Prop where
  (reply : HasReply (H.staged step))
  (tagged : ((H.staged step).l.fields.filter Tagged).length ≤ 1)
  (listed : ((H.staged step).l.fields.filter fun f => Listed f && decide (H.l.party ∈ f.senders H.l.task)).length ≤ 1)
  (echoes : ∀ f ∈ (H.staged step).l.fields, Tagged f → ∀ j ∈ f.senders H.l.task, j ≠ H.l.party → j ∈ echo)
  (listsPass : ListsPass X.toTables H b echo lists spread step)
  (shows : (s = .shows ∧ H.bare = false) ↔
    (H.l.task.attempts ≠ 0 ∧ H.l.n ≠ 0 ∧ H.l.runBelow.isLeft ∧ ¬ (step matches .commit) ∧ H.bare = false))

structure HeadFrame (H H' : Here G) (spread : Bool) (y : Landing G) : Prop where
  (n : y.n = H.l.n)
  (next : H'.l.n = y.n + 1)
  (t : H'.l.task = H.l.task)
  (party : H'.l.party = H.l.party)
  (attempts : H'.l.attempts = H.l.attempts)
  (start : H'.l.start = H.l.start)
  (bare : H'.bare = H.bare)
  (keys : H'.keys = H.keys)
  (runs : H'.runs = H.runs)
  (seeds : H'.seeds = H.seeds)
  (named : H'.streams = H.streams)
  (received : H'.received = H.received)
  (dither : H'.dither = H.dither)
  (common : ∃ w a c, y.r = H'.l.common y.x w a c)
  (list : spread = false → y.lst = y.r.list)
  (sid : H.l.n ≠ 0 → H'.l.sid = H.l.sid)
  (past : H'.past = H.past)
  (spreadList : spread = true → y.lst = H'.l.received y.x false)
  (sent : H'.sent = H.sent)
  (parts : H'.l.parts = H.l.parts)
  (report : H'.report = H.report)

def TagsPass (X : Tables) (H : Here G) (b : Message G) (echo : Finset (Party G)) (lists spread : Bool) (step : Step)
    (y : Landing G) : Prop :=
  H.bare = false → ∃ bad, Yields X ((sentRun H b echo lists spread step).spoiled y.x) bad ∧
    (echo.erase H.l.party).filter (· ∈ bad) = ∅

def replyFieldsOf (bare : Bool) (fs : List (MoulinMajority.Field G)) : List (MoulinMajority.Field G) :=
  if bare then fs.filter (fun f => !(f matches .echo ..)) else fs

structure TradeFits (fs : alloc.vec.Vec wire.Field) (H : Here G) (s : Stage) (step : Step) : Prop where
  (fromParty : ∃ c ∈ fs.val, c.from ≠ .Coordinator)
  (newRounders : (∃ c ∈ fs.val, c.from = .New) → ∀ c ∈ fs.val, c.from ≠ .Rounders)
  (pieces : ∀ bare : Bool, Loops.piecesCount ((H.staged step).l.fields.flatMap (·.common H.l.task)) ≤ Usize.max ∧
    Loops.piecesCount (formsOf (privateForms H.l.task H.l.party) (replyFieldsOf bare (H.staged step).l.fields)) ≤ Usize.max)
  (forms : ∀ bare : Bool, 8 * sizeOf' (formsOf (·.common H.l.task) (H.staged step).l.fields) + 64 ≤ Usize.max ∧
    8 * sizeOf' (formsOf (privateForms H.l.task H.l.party) (replyFieldsOf bare (H.staged step).l.fields)) + 64 ≤ Usize.max)
  (shows : (H.seeds.flatten ++ (H.l.task.partners H.l.party).flatMap H.runs).length ≤ Usize.max)
  (runs : s = .shows → ∀ j ∈ H.l.task.partners H.l.party, (H.runs j).length = 64)
  (first : ∀ (i : ℕ) (f : MoulinMajority.Field G), (H.staged step).l.fields[i]? = some f → Tagged f = true →
    ∀ i' < i, ∀ f' : MoulinMajority.Field G, (H.staged step).l.fields[i']? = some f' → Listed f' = false)
  (sorted : H.l.task.attempts ≠ 0 → ∀ f ∈ (H.staged step).l.fields, Tagged f = true → (f.sources H.l.task H.l.party).Pairwise (· < ·))
  (keys : H.bare = false → ∀ f ∈ (H.staged step).l.fields, Tagged f = true → ∀ j ∈ f.sources H.l.task H.l.party,
    (H.keys j).length = 64)
  (tagN : ∀ f ∈ (H.staged step).l.fields, Tagged f = true → H.l.n ≠ 0)

structure SendKept (x x' : link.Link) (H H' : Here G) (b : Message G) (step : Step) (y : Landing G) : Prop where
  (passed : x'.passed = x.passed)
  (last : H'.l.last = b)
  (fields : { H'.l with n := y.n }.fields = (H.staged step).l.fields)
  (at' : H'.l.runBelow = H.l.runBelow)
  (out : (show Line from x'.line).out = (show Line from x.line).out)
  (keys : x'.keys = x.keys)
  (deals : x'.deals = x.deals)

end Refine.MoulinMajorityFull
