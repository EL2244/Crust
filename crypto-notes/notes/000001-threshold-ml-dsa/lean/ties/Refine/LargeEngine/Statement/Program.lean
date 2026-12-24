import Refine.LargeEngine.Statement.Plan
import Rust.LargeEngineKeys.Funs.Program
/-! # How a program is built

Each call of the builder as a function on the program so far: sections 2, 3, 5, 7 and 8 of specs/large-engine.md. A call that breaks a rule marks
the program as refused. finish adds what the check draws. -/
noncomputable section
namespace Refine.LargeEngine.Build
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.program

abbrev Makes := StateM Program
/-- The program is refused unless p holds. -/
def rule (p : Prop) : Makes Unit := fun c => ((), { c with refused := c.refused || !decide p })
def addNode (ρ : Ring) (count : ℕ) (s : Shape) (op : Op) (ready : ℕ) : Makes Wire := fun c =>
  (word c.plan.nodes.val.length,
    { plan := { c.plan with nodes := snoc c.plan.nodes ⟨ρ, word count, s, op, word ready⟩ }, refused := c.refused || !decide (0 < count) })
/-- The next count words of the pool of a code, which opens at its first use. -/
def takeWords (code : Code) (count : ℕ) : Makes Words := fun c =>
  let all := c.plan.pools.val
  let k := all.findIdx (·.1 = code)
  let old := (poolAt c.plan k).2.val
  (⟨word k, word old⟩, { c with plan.pools := vec (if k < all.length then all.set k (code, word (old + count)) else all ++ [(code, word count)]) })
def addStep (round : ℕ) (kind : Kind) (ρ : Ring) (count : ℕ) (f : Form) (out : Wire) : Makes Unit := fun c =>
  ((), { c with plan.last := word (max c.plan.last.val round), plan.steps := snoc c.plan.steps ⟨word round, kind, ρ, word count, f, out⟩ })
def plan : Makes Plan := fun c => (c.plan, c)
def readyOf (P : Plan) (l : List Wire) : ℕ := most (l.map fun w => (nodeAt P w.val).ready.val)
/-- The first vector of a list, which gives ring, count and shape. -/
def firstOf (P : Plan) (l : List Wire) : Node := nodeAt P ((l.head?.map (·.val)).getD P.nodes.val.length)

/-! ## The calls -/
def new (t : points.Terms) : Program := ⟨⟨t, .new _, .new _, .new _, 2#usize, .new _, false, false⟩, !decide (Valid t)⟩
def onGroups (c : Program) : Program := { c with plan.groups := true }
def byValues (c : Program) : Program := { plan := { c.plan with values := true }, refused := c.refused || !decide (c.plan.steps.val = []) }
def source (ρ : Ring) (s : Shape) (count : ℕ) : Makes Wire := do
  rule (Admits (← plan).terms.slots.val ρ s)
  addNode ρ count s (.Drawn (← takeWords (.Source ρ s) count)) 1
def given (ρ : Ring) (s : Shape) (count : ℕ) : Makes Wire := do
  rule (Admits (← plan).terms.slots.val ρ s ∧ ρ ≠ .Huge)
  addNode ρ count s .Given 0
def chosen (ρ : Ring) (s : Shape) (count : ℕ) (run : Usize) : Makes Wire := do
  rule (Laned' s ∧ 0 < run.val ∧ 1 < (← plan).terms.slots.val ∧ ρ ≠ .Huge)
  addNode ρ count s (.Chosen run) 1
def sum (l : List (Wire × U64)) (a : U64) : Makes Wire := do
  let P ← plan; let n := firstOf P (l.map (·.1))
  rule (l ≠ [] ∧ Factor n.ring a ∧ ∀ x ∈ l, Open P x.1 ∧ Factor n.ring x.2 ∧ ∃ s, Laned' s ∧ Has P x.1 n.ring n.count.val s)
  addNode n.ring n.count.val (if ∀ x ∈ l, (nodeAt P x.1.val).shape = .Equal then .Equal else .Lanes) (.Sum (vec l) a) (readyOf P (l.map (·.1)))
def part (w : Wire) (a : Usize) (count : ℕ) : Makes Wire := do
  let P ← plan; let n := nodeAt P w.val
  rule (Open P w ∧ a.val + count ≤ n.count.val)
  addNode n.ring count n.shape (.Part w a) n.ready.val
def join (l : List Wire) : Makes Wire := do
  let P ← plan; let n := firstOf P l
  rule (l ≠ [] ∧ ∀ w ∈ l, Open P w ∧ Has P w n.ring (countAt P w) n.shape)
  addNode n.ring (l.map (countAt P)).sum n.shape (.Join (vec l)) (readyOf P l)
def pick (w : Wire) (l : alloc.vec.Vec (Usize × Bool)) : Makes Wire := do
  let P ← plan; let n := nodeAt P w.val
  rule (Open P w ∧ Laned' n.shape ∧ ∀ x ∈ l.val, x.1.val < n.count.val)
  addNode n.ring l.val.length n.shape (.Pick w l) n.ready.val
/-- The ring, the lanes and the round of a form. -/
def formRing (P : Plan) (f : Form) : Ring := (firstOf P (formWires f).reverse).ring
def formCount (P : Plan) (f : Form) : ℕ :=
  (f.star.map fun x => countAt P x.x / max x.runs.val 1).getD (firstOf P (formWires f).reverse).count.val
def formRound (P : Plan) (f : Form) : ℕ := max 1 (readyOf P (formWires f)) + 1
def Reads (P : Plan) (f : Form) (equal : Prop) : Prop :=
  (∀ w ∈ formWires f, Open P w) ∧ FormOk P f (formRing P f) (formCount P f) (formRound P f) equal
def keep (f : Form) : Makes Wire := do
  let P ← plan; let (ρ, count, round) := (formRing P f, formCount P f, formRound P f)
  rule (Reads P f False ∧ f.star = none)
  let x ← takeWords (if P.values then .Source ρ .Lanes else .Gate ρ) count
  let out ← addNode ρ count .Lanes (.Kept (word P.steps.val.length)) round
  addStep round (.Gate x) ρ count f out
  pure out
def cast (w : Wire) : Makes Wire := do
  let P ← plan; let n := nodeAt P w.val
  rule (Open P w ∧ (n.ring = .Wide ∨ n.ring = .Huge) ∧ (n.shape = .Whole ∨ n.shape = .Level))
  addNode (if n.ring = .Huge then .Wide else .Small) n.count.val n.shape (.Cast w) n.ready.val
/-- Ring, lanes and round of a place by values, and its rule. A load and the place level read one single wire. -/
def placed (P : Plan) (f : Form) (t : To) : (Ring × ℕ × ℕ) × Prop :=
  if t = .Load ∨ t = .Level then
    let n := firstOf P f.linear.toList
    ((n.ring, n.count.val, max n.ready.val 1 + 1), (∃ w ∈ f.linear, Open P w) ∧ f.products.val = [] ∧ f.star = none ∧
      n.shape = if n.ring = .Q ∨ t = .Level then .OnePlain else .OneLanes)
  else ((formRing P f, formCount P f, formRound P f), Reads P f (∃ s, t = .Same s))
def keepValues (f : Form) (t : To) : Makes Wire := do
  let P ← plan; let ((ρ, count, round), good) := placed P f t
  let y := gives t P.terms.slots.val ρ count
  rule (good ∧ Takes t ρ count)
  let x ← takeWords (.Source (heldIn t ρ) y.1) y.2
  let out ← addNode (heldIn t ρ) y.2 y.1 (.Kept (word P.steps.val.length)) round
  (if Widens t then discard (cast out) else pure ())
  addStep round (.Values t x) ρ count f out
  pure out
def lift (ρ : Ring) (m : Usize) (f : Option Form) (count : ℕ) : Makes Lifted := do
  let P ← plan; let (round, s) := ((f.map (formRound P)).getD 2, word P.steps.val.length)
  rule ((ρ = .Small ∨ ρ = .Wide) ∧ 1 ≤ m.val ∧ m.val ≤ bitsOf ρ ∧
    ∀ g ∈ f, Reads P g False ∧ formRing P g = .Bit ∧ formCount P g = count ∧ g.star = none)
  let x ← takeWords (if f.isSome ∧ ¬ P.values then .Lift ρ else .Source ρ .Lanes) count
  let rho ← addNode ρ count .Lanes (.Drawn x) 1
  let zero ← (if P.values then pure none else some <$> takeWords (.Zero ρ false) count)
  let root ← addNode ρ count .Lanes (.Root s) round
  let iota ← addNode ρ count .Lanes (.Iota s) round
  addStep round (.Lift m rho f.isSome x zero iota) ρ count (f.getD noForm) root
  let gap ← addNode ρ count .Lanes (.Sum (vec [(rho, 1#u64), (root, core.num.U64.MAX)]) 0#u64) round
  pure ⟨← addNode .Bit count .Lanes (.Parity gap) round, (iota, gap), word (min (bitsOf ρ - m.val) 63)⟩
/-- The factors of the lifted value times a, where 2^loose divides a. lift sets loose to n - m. -/
def weighed (x : Lifted) (a : U64) : Makes (Wire × Wire) := do
  rule (2 ^ x.loose.val ∣ a.val)
  (x.factors.1, ·) <$> sum [(x.factors.2, a)] 0#u64
def addTest (T : Test) : Makes Unit := fun c => ((), { c with plan.tests := snoc c.plan.tests T })
/-- What the check draws for the ring ρ, if it is in use. -/
def tested (ρ : Ring) : Makes Unit := do
  let P ← plan; let n := degreeOf ρ; let whole := n / coords ρ
  if ¬ ∃ x ∈ P.nodes.val, x.ring = ρ then pure ()
  else if ρ = .Huge ∨ ρ = .Wide ∧ MasksOnly P then addTest ⟨ρ, ← source ρ .Whole 32, none⟩
  else
    let blocks := (layout P.steps.val ρ).blocks
    let x0 ← source ρ .Whole n
    let y0 ← source ρ .Whole n
    let masks ← blocks.mapM fun b => source ρ .Whole (whole * upTo (2 * b - 2) P.terms.slots.val)
    let beta ← source ρ .Equal n
    let last ← source ρ .OneWhole whole
    let cover ← takeWords (.Zero ρ true) n
    addTest ⟨ρ, ← source ρ .Whole whole, some ⟨vec (blocks.map word), x0, y0, vec masks, beta, last, cover⟩⟩
/-- The plan, or none if a rule is broken or there is no place. -/
def finish (c : Program) : Option Plan :=
  if c.refused = false ∧ c.plan.steps.val ≠ [] then some ([Ring.Bit, .Small, .Wide, .Q, .Huge].forM tested c).2.plan else none

/-! ## Programs that callers build -/
inductive Call
  | onGroups | byValues | source (ρ : Ring) (s : Shape) (count : ℕ) | given (ρ : Ring) (s : Shape) (count : ℕ)
  | chosen (ρ : Ring) (s : Shape) (count : ℕ) (run : Usize) | sum (l : List (Wire × U64)) (a : U64) | part (w : Wire) (a : Usize) (count : ℕ)
  | join (l : List Wire) | pick (w : Wire) (l : alloc.vec.Vec (Usize × Bool)) | keep (f : Form) | keepValues (f : Form) (t : To)
  | cast (w : Wire) | lift (ρ : Ring) (m : Usize) (f : Option Form) (count : ℕ) | weighed (x : Lifted) (a : U64)
/-- The sizes that a star names. -/
def starSize (f : Form) (count : ℕ) : ℕ := (f.star.map fun x => x.period.val + (count + 1) * x.runs.val).getD 0
/-- A bound on what a call adds to the mass of a plan. -/
def Call.cost (P : Plan) : Call → ℕ
  | onGroups | byValues => 0
  | source _ _ count => 2 * (count + 1)
  | given _ _ count | chosen _ _ count _ | part _ _ count => count + 1
  | sum l _ => (firstOf P (l.map (·.1))).count.val + l.length + 1
  | join l => (l.map (countAt P)).sum + l.length + 1
  | pick _ l => l.val.length + 1
  | keep f => (f.products.val.length + 4) * (formCount P f + 1) + starSize f (formCount P f) + 1
  | keepValues f t => let x := (placed P f t).1
      (f.products.val.length + 2) * (x.2.1 + 1) + 3 * ((gives t P.terms.slots.val x.1 x.2.1).2 + 1) + starSize f x.2.1 + 1
  | cast w => countAt P w + 1
  | lift _ _ f count => ((f.getD noForm).products.val.length + 9) * (count + 1) + starSize (f.getD noForm) count + 3
  | weighed x _ => countAt P x.factors.2 + 2
/-- The program after a call. -/
def Call.next (c : Program) : Call → Program
  | onGroups => Build.onGroups c | byValues => Build.byValues c | source ρ s k => (Build.source ρ s k c).2
  | given ρ s k => (Build.given ρ s k c).2 | chosen ρ s k r => (Build.chosen ρ s k r c).2 | sum l a => (Build.sum l a c).2
  | part w a k => (Build.part w a k c).2 | join l => (Build.join l c).2 | pick w l => (Build.pick w l c).2 | keep f => (Build.keep f c).2
  | keepValues f t => (Build.keepValues f t c).2 | cast w => (Build.cast w c).2 | lift ρ m f k => (Build.lift ρ m f k c).2
  | weighed x a => (Build.weighed x a c).2
/-- The programs that calls build from an empty one on valid terms, with a bound under 2^34 on their mass. -/
inductive Built : Program → ℕ → Prop
  | new t m : Valid t → 2 ≤ m → m < 2 ^ 34 → Built (new t) m
  | call {c n m} (x : Call) : Built c n → n + x.cost c.plan ≤ m → m < 2 ^ 34 → Built (x.next c) m
/-- The call x may follow. -/
def May (c : Program) (x : Call) : Prop := ∃ n, Built c n ∧ n + x.cost c.plan < 2 ^ 34

/-- The same from terms that are not valid, with up to 256 slots. -/
inductive Marked : Program → ℕ → Prop
  | new t m : ¬ Valid t → t.slots.val ≤ 256 → 2 ≤ m → m < 2 ^ 34 → Marked (new t) m
  | call {c n m} (x : Call) : Marked c n → n + x.cost c.plan ≤ m → m < 2 ^ 34 → Marked (x.next c) m

/-- Each call that May admits returns with these results, on wires that exist and on others, and weighed on values with loose under 64, as lift
gives them. -/
def CallsUnder (May : Program → Call → Prop) : Prop := Words64 → (∀ t : points.Terms, t.base.val < 2 ^ 63 → Program.new t = .ok (new t)) ∧ ∀ c,
  Program.on_groups c = .ok (onGroups c) ∧ Program.by_values c = .ok (byValues c) ∧ (∀ w, Program.count c w ⦃ r => r.val = countAt c.plan w ⦄) ∧
  (∀ ρ s (k : Usize), (May c (.source ρ s k.val) → Program.source c ρ s k = .ok (source ρ s k.val c)) ∧
    (May c (.given ρ s k.val) → Program.given c ρ s k = .ok (given ρ s k.val c)) ∧
    ∀ r, May c (.chosen ρ s k.val r) → Program.chosen c ρ s k r = .ok (chosen ρ s k.val r c)) ∧
  (∀ (l : Slice _) a, May c (.sum l.val a) → Program.sum c l a = .ok (sum l.val a c)) ∧
  (∀ w a (k : Usize), May c (.part w a k.val) → Program.part c w a k = .ok (part w a k.val c)) ∧
  (∀ l : Slice _, May c (.join l.val) → Program.join c l = .ok (join l.val c)) ∧
  (∀ w l, May c (.pick w l) → Program.pick c w l = .ok (pick w l c)) ∧ (∀ f, May c (.keep f) → Program.keep c f = .ok (keep f c)) ∧
  (∀ f t, May c (.keepValues f t) → Program.keep_values c f t = .ok (keepValues f t c)) ∧
  (∀ w, May c (.cast w) → Program.cast c w = .ok (cast w c)) ∧
  (∀ ρ m f (k : Usize), May c (.lift ρ m f k.val) → Program.lift c ρ m f k = .ok (lift ρ m f k.val c)) ∧
  ∀ (x : Lifted) a, x.loose.val < 64 → May c (.weighed x a) → Program.weighed c x a = .ok (weighed x a c)

/-- **The calls.** -/
def Calls : Prop := CallsUnder May
/-- **Terms that are not valid end in Order,** with up to 256 slots, under 2^63 slots of the whole list and a bound under 2^34 on the mass. The calls return in
the same way, the program stays refused, and finish refuses it. -/
def Refusals : Prop := (CallsUnder fun c x => ∃ n, Marked c n ∧ n + x.cost c.plan < 2 ^ 34) ∧
  (Words64 → ∀ c n, Marked c n → c.refused = true ∧ Program.finish c = .ok (.Err .Order))

/-- P' keeps the terms, the vectors and the places of P, and what a caller may read. -/
def Extends (P P' : Plan) : Prop :=
  P'.terms = P.terms ∧ P.nodes.val <+: P'.nodes.val ∧ P.steps.val <+: P'.steps.val ∧ ∀ w, Open P w → Open P' w
/-- **A program keeps what stood, its mass lies under the bound, and it keeps the rules unless it is refused.** -/
def Keeps : Prop := Words64 → ∀ c n, Built c n → mass c.plan ≤ n ∧ Valid c.plan.terms ∧ c.plan.tests.val = [] ∧
  (c.refused = false → Shaped c.plan) ∧ ∀ x, May c x → Extends c.plan (x.next c).plan ∧ ((x.next c).refused = false → c.refused = false)
/-- **finish** refuses with Order, or gives a plan with all rules. -/
def Closes : Prop := Words64 → (∀ c : Program, c.refused = true → Program.finish c = .ok (.Err .Order)) ∧ ∀ c n, Built c n → Program.finish c = .ok ((finish c).elim (.Err .Order) .Ok) ∧
  ∀ P ∈ finish c, Formed P ∧ Extends c.plan P ∧ P.steps = c.plan.steps ∧ P.last = c.plan.last ∧ P.groups = c.plan.groups ∧ P.values = c.plan.values

/-- **The layout of the check**, for a plan that keeps the rules. Levels have 2 to 8 blocks, the first one 3 or more, and they fold all entries to one. -/
def Layouts : Prop := Words64 → ∀ P ρ, Shaped P → mass P < 2 ^ 35 → let L := layout P.steps.val ρ
  check.layout.Layout.of P ρ ⦃ r => r.width.val = L.width ∧ r.stars.val = L.stars ∧ r.stay.val = L.stay ∧ r.each.val = L.each ∧
    nats r.blocks.val = L.blocks ⦄ ∧ check.blocks P ρ ⦃ r => nats r.val = L.blocks ⦄ ∧
  (∀ b ∈ L.blocks, 2 ≤ b ∧ b ≤ 8) ∧ 3 ≤ L.blocks[0]! ∧ L.stay ≤ L.blocks.length ∧ L.blocks.length ≤ 20 ∧ L.width ≤ degreeOf ρ ∧
  groupsIn ρ P.steps.val ≤ (L.blocks.take L.stay).prod * L.each ∧ groupsIn ρ P.steps.val ≤ mass P ∧ L.stars ≤ mass P ∧ L.each ≤ mass P ∧ ∀ n, n ≤ (least n).prod

/-- **What runs read of a plan.** -/
def Reading : Prop := Words64 → (∀ P, Plan.impl.terms P = .ok P.terms ∧ (Formed P → Plan.digest P ⦃ r => bytes r.val = planDigest P ⦄ ∧
    Plan.levels P ⦃ r => r.val = levels P ⦄ ∧ Plan.rounds P ⦃ r => r.val = rounds P ⦄ ∧ 1 ≤ levels P ∧ levels P ≤ 20)) ∧
  (∀ t (run i j : Usize), Valid t → i.val < 2 ^ 40 → j.val < 2 ^ 40 → deals t run i j ⦃ r => (r = true ↔ Deals t run.val i.val j.val) ⦄) ∧
  (∀ s, Shape.single s ⦃ r => (r = true ↔ Single s) ⦄) ∧ (∀ t, To.wide t ⦃ r => (r = true ↔ Widens t) ⦄) ∧ SUMS.val = 32 ∧
  (∀ a b, Shape.Insts.CoreCmpPartialEqShape.eq a b = .ok (decide (a = b))) ∧ (∀ a b, To.Insts.CoreCmpPartialEqTo.eq a b = .ok (decide (a = b))) ∧
  (∀ a b, Code.Insts.CoreCmpPartialEqCode.eq a b = .ok (decide (a = b))) ∧ (∀ a b, Op.Insts.CoreCmpPartialEqOp.eq a b = .ok (decide (a = b))) ∧
  (∀ n, Node.Insts.CoreCloneClone.clone n = .ok n) ∧ (∀ P w, Plan.open P w = .ok (decide (Open P w))) ∧
  ∀ x, Lifted.impl.factors x = .ok (if x.loose.val = 0 then some x.factors else none)

end Refine.LargeEngine.Build
