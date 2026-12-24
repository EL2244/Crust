import Refine.SeedEngine.Statement.Follow
/-! # The builder of runs, and the programs that calls build

Section 11 of specs/seed-engine.md. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open seed_engine.program.runs (Checked Ahead)
open Build (word ruled vec snoc Makes most need wire bare told head upto)
deriving instance Inhabited for View, Dot, Ahead, Checked

/-- An empty run among the online parties U. It starts as after follow, with packing off, and it folds on one slot only. -/
def run (t : keys.Terms) (U : U32) (fixed folds : Bool) : Program :=
  let c := Build.new t ⟨U, 0#u32, U, U, folds⟩
  need { c with plan.run := true, growth.fixed := fixed, follows := true, packs := false } (t.slots.val = 1 ∨ folds = false)
/-- f on the items from number k on. -/
def later {α : Type} (k : ℕ) (f : α → α) (v : alloc.vec.Vec α) : alloc.vec.Vec α := vec (v.val.mapIdx fun i x => if k ≤ i then f x else x)
/-- New lines belong to the present attempt, and each has a place. -/
def settle (c : Program) : Program :=
  let k := c.growth.covered.val.length
  need { c with plan.lines := later k (fun L => { L with «name» := c.«name».1 }) c.plan.lines
                growth.covered := vec (c.growth.covered.val ++ List.replicate (c.plan.lines.val.length - k) false) }
    (∀ L ∈ c.plan.lines.val.drop k, L.wire.isSome ∨ L.public.isSome)
def named (i position : Usize) (c : Program) : Program :=
  { settle (need c (c.plan.run ∧ position.val < 2 ^ 16)) with «name» := (i, position) }
/-- Marks for tests, which no step reads in the library as it ships. -/
def tag (rule : U64) (c : Program) : Program :=
  { c with
    plan.lines := later c.growth.tagged.1.val (fun L => if L.rule.val.testBit 39 then L else { L with rule := L.rule ||| rule }) c.plan.lines
    plan.checks := later c.growth.tagged.2.1.val (fun k => { k with rule := k.rule ||| rule }) c.plan.checks
    growth.ahead := later c.growth.tagged.2.2.val (fun a => { a with rule := a.rule ||| rule }) c.growth.ahead
    growth.tagged := (word c.plan.lines.val.length, word c.plan.checks.val.length, word c.growth.ahead.val.length) }
/-- The open dot of the side L and the wire Y, with one row and column, where term b reads entry b of Y. -/
def outerDot (L : View) (ψ : Dot) (Y : Wire) : Dot := ⟨L, ⟨Y, 0#isize, 0#isize, 1#isize⟩, ψ.cols, 1#usize, 1#usize, ψ.rows⟩
def early (L : View) (ψ : Dot) (μ : Wire) (round : Usize) : Makes (Usize × Public) := fun c =>
  let d := outerDot L ψ μ
  let a := told { bare round .Open .Short ψ.cols c.plan.parties.preparers with
      form := some (lone (some μ)), slot := c.slot, dot := some d, inner := some ψ }
    (need c (c.plan.run ∧ c.plan.parties.folds = false ∧ ψ.outer.val = 1 ∧ Dotted c ψ none ∧ Dotted c d (some μ) ∧
      ∀ w ∈ [L.wire, ψ.left.wire, ψ.right.wire, μ], (wire c w).ring = .Short ∧ (wire c w).ready.val < round.val))
  ((word c.growth.ahead.val.length, a.1.2), { a.2 with growth.ahead := snoc c.growth.ahead ⟨a.1.1, d, ψ, μ, c.«name».1, false, 0#u64⟩ })
def late (e : Usize) (after : Usize) : Makes Wire := fun c =>
  let a := c.growth.ahead.val[e.val]!
  let s := step c.plan a.place.val
  let Y := keepDot a.inner c.plan.parties.preparers (word (max after.val s.round.val)) (need
    { c with slot := s.slot, growth.ahead := vec (c.growth.ahead.val.set e.val { a with kept := true }) } (a.kept = false ∧ a.«name» = c.«name».1))
  (Y.1, addRow ⟨.Short, a.dot.outer, lone (some a.linear), none, s.public, some s.slot, ruled 39 ||| a.rule,
    some { a.dot with right.wire := Y.1 }, vec [], 0#usize⟩ { Y.2 with slot := c.slot })

/-! ## A check -/
/-- Block counts whose product exceeds n, on l levels, but on no fewer than counts up to 8 need and no more than counts of 2 need. -/
def least (n l : ℕ) : List ℕ :=
  let k := max (Nat.clog 8 (n + 1)) (min l (Nat.clog 2 (n + 1)))
  (List.range k).foldl (init := List.replicate k (sInf {b | 2 ≤ b ∧ n < b ^ k})) fun out i =>
    if 2 < out[i]! ∧ n < (out.set i (out[i]! - 1)).prod then out.set i (out[i]! - 1) else out
/-- The wires that a line reads. -/
def lineWires (L : Line) : List ℕ :=
  formWires L.form ++ nats L.wire.toList ++ nats L.parts.val ++ L.dot.toList.flatMap fun d => [d.left.wire.val, d.right.wire.val]
section
variable (P : Plan) (among : List ℕ) (after : ℕ) (R : Ring × Ring × ℕ)
def linesOf : List ℕ := linesIn P among R.1 ++ linesIn P among R.2.1
/-- The last round after which a wire or reply of the lines of a ring stands, or after if this is later. -/
def stands : ℕ := max after (most ((linesOf P among R).map fun i =>
  most ((lineWires (line P i)).map (fun w => (node P w).ready.val) ++ (line P i).public.toList.map fun u => (shown P u.val).ready.val)))
/-- The ring has levels and whole products alone. -/
def Single : Prop := groups P among R = 0 ∧ eights P among R ≠ []
def fewest : List ℕ := if Single P among R then least (singles P among R) 0 else eights P among R
/-- The rounds of Open and of Verdict. -/
def openRound : ℕ := most (rings.map fun R => if fewest P among R = [] then 0 else stands P among after R + (fewest P among R).length + 1)
def verdictRound : ℕ := max (openRound P among after) (most ((rings.filter (linesOf P among · ≠ [])).map (stands P among after))) + 1
def counts : List ℕ :=
  if Single P among R then least (singles P among R) (openRound P among after - 1 - stands P among after R) else eights P among R
/-- A small line has a part in slot s. -/
def Uses (s : ℕ) : Prop := ∃ i ∈ linesIn P among R.1,
  (line P i).slot.elim 0 (·.val) = s ∨ ∃ w ∈ (line P i).parts.val, (node P w.val).slot.val = s
/-- The levels, x_0, Open and the blinds of one ring. -/
def folds : Makes Folds := fun c =>
  let l := counts P among after R
  let weighed := if l = [] then verdictRound P among after - 1 else openRound P among after - 1 - l.length
  let places := levels R.2.1 P.parties.preparers l weighed c
  let last := lastMask R.2.1 P.parties.preparers l (openRound P among after) places.2
  let tested := if l = [] then 1 else 2
  let count := word (tested * P.terms.n.val)
  let a := apart .Blind R.2.1 count 0#usize none last.2
  let b := (List.range' 1 (P.terms.slots.val - 1)).mapM (m := Makes) (fun s => if Uses P among R s then
    apart .Blind R.2.1 count (word s) (some (word last.2.plan.regions.val.length)) else pure a.1) a.2
  (⟨R.2.1, vec ((linesIn P among R.1).map word), vec ((linesIn P among R.2.1).map word), word weighed, vec (l.map word), vec places.1,
    decide (Splits P among R), last.1, word tested, a.1, vec b.1, vec [], false⟩, b.2)
end
/-- The lines of the present attempt that no check covers. -/
def uncovered (c : Program) : List ℕ :=
  (everyLine c.plan).filter fun i => c.growth.covered.val[i]! = false ∧ (line c.plan i).«name» = c.«name».1
/-- A Verdict is sent in round r. -/
def Judges (P : Plan) (r : ℕ) : Prop := ∃ k ∈ P.checks.val, k.verdict.val = r
def runCheck (after : Usize) : Makes Usize := fun c₀ =>
  let c := settle c₀
  let P := c.plan
  let among := uncovered c
  let v := verdictRound P among after.val
  let a := (rings.filter (linesOf P among · ≠ [])).mapM (m := Makes) (folds P among after.val) (need
    { c with slot := 0#usize, growth.covered := vec (c.growth.covered.val.mapIdx fun i b => b || decide (i ∈ among)) }
    (P.run ∧ among ≠ [] ∧ ¬ Judges P v))
  (word P.checks.val.length, { a.2 with
    slot := c.slot
    plan.checks := snoc P.checks ⟨c.«name».1, vec a.1, word v, (word P.regions.val.length, word a.2.plan.regions.val.length),
      (word P.nodes.val.length, word a.2.plan.nodes.val.length), ruled 36⟩ })

/-! ## Growth -/
/-- The rule on senders. -/
def Admitted (c : Program) (s : Step) : Prop :=
  let linear := s.kind = .Open ∧ s.dot = none ∧ ∃ f ∈ s.form, f.products.val = []
  let all := s.senders = c.plan.parties.preparers ∧ (s.packed = none ∨ s.kind = .Kept)
  (s.kind = .Kept ∨ s.kind = .Open) ∧ s.also.val = [] ∧
  if s.round.val = 1 then linear ∧ (all ∨ c.growth.fixed) else
    all ∨ linear ∧ Judges c.plan (s.round.val - 1) ∧ ∀ t ∈ c.plan.steps.val, t.kind = .Kept → t.round.val ≠ s.round.val - 1
/-- The range 4π + k of a region at position π. Its class k is 0 for bits, 1 for q, 2 for p and 3 for 2^n, each with its check ring. -/
def rangeOf (G : Region) : ℕ := 4 * G.«name».2.val + match G.unit with | .String => 1 | .Short => 2 | .Number _ => 3 | _ => 0
/-- A new region turns to the streams of runs and closes. It starts at 2^32 times its range, after the regions with its stream and name
that start in this range. A word holds 2^32 ranges, which only positions that named refuses exceed. -/
def turned (done : List Region) (G : Region) : Region :=
  let u : Use := if G.stream = .Mask then .RunMask else .RunBlind
  let k := rangeOf G % 2 ^ 32
  { G with
    stream := u, apart := true
    start := G.copy.elim (word (max (2 ^ 32 * k) (most ((done.filter fun H => H.stream = u ∧ H.«name» = G.«name» ∧ H.start.val / 2 ^ 32 = k).map
      fun H => H.start.val + blocksOf H.unit H.len.val)))) fun i => done[i.val]!.start }
def place (c : Program) : Program :=
  let new := c.plan.regions.val.drop c.growth.regions.val
  need { c with plan.regions := vec (new.foldl (fun done G => done ++ [turned done G]) (c.plan.regions.val.take c.growth.regions.val)) }
    (∀ G ∈ new, G.stream ≠ .Source ∧ G.family = .All ∧ G.also.val = 0)
/-- The last round with a place or a Verdict. -/
def lastRound (P : Plan) : ℕ := most (P.steps.val.map (·.round.val) ++ P.checks.val.map (·.verdict.val))
/-- The rules that grow tests. -/
def tested (c : Program) : Program := need c (c.plan.run ∧ c.plan.ties.val = [] ∧ c.plan.numbers.val = [] ∧
  (∀ x ∈ c.plan.nodes.val.drop c.growth.nodes.val, (∀ U, x.op ≠ .OfSet U) ∧ (x.op = .Given → x.known.val = 0) ∧ x.ready.val < 256) ∧
  (∀ s ∈ c.plan.steps.val, Admitted c s) ∧ lastRound c.plan < 256)
/-- The plan so far, or none if a rule is broken, and the program after the call. -/
def grow (c₀ : Program) : Option Plan × Program :=
  let c := tested (place (settle c₀))
  if c.refused then (none, c) else
  let P := { c.plan with rounds := filed c.plan (lastRound c.plan) }
  (some P, { c with
    plan := P, growth.steps := word P.steps.val.length, growth.nodes := word P.nodes.val.length
    growth.regions := word P.regions.val.length })

/-! ## Programs that callers build -/
/-- w is a wire that a call has returned: it exists, and is no mask that a reply uses up and no wire of a check. -/
def Has (c : Program) (w : ℕ) : Prop := Build.Has c w ∧ (∀ s ∈ c.plan.steps.val, ∀ x ∈ s.also.val, x.1.val ≠ w) ∧
  ∀ k ∈ c.plan.checks.val, w < k.wires.1.val ∨ k.wires.2.val ≤ w
def Named (c : Program) (f : Form) : Prop := f.star = none ∧ formWires f ≠ [] ∧ ∀ w ∈ formWires f, Has c w
def Sided (c : Program) (d : Dot) : Prop := Has c d.left.wire.val ∧ Has c d.right.wire.val
/-- A call of section 2, or one of sections 10 and 11. -/
inductive Call
  | first (x : Build.Call) | follow | pack (on : Bool) | picks (count ready : Usize) | pick (l : List Wire) (by' : Picks)
  | keepIn (f : Form) (U : U32) (after : Usize) (also : U32) | openParts (l : List Wire) (U : U32) (after : Usize) | tieParts (l : List Wire)
  | keepDot (d : Dot) (U : U32) (after : Usize) | openDot (d : Dot) (a : Option Wire) (U : U32) (after : Usize)
  | named (i position : Usize) | tag (rule : U64) | early (L : View) (ψ : Dot) (μ : Wire) (round : Usize) | late (e : Usize) (after : Usize)
  | check (after : Usize) | grow
/-- What a dot adds to the size of a program. -/
def dotCost (c : Program) (d : Dot) : ℕ :=
  let k := d.rows.val * d.cols.val * d.outer.val + 1
  2 * k + room (wire c d.left.wire).ring k + d.inner.val * d.outer.val + max d.rows.val d.cols.val * d.inner.val * d.outer.val + 9
namespace Call
/-- What a call names exists, picks come from the call picks, first lanes in concat lie under 2^32, and its ring is served. The calls on values modulo 2^n, P and the large prime are left out. -/
def Ok (c : Program) : Call → Prop
  | first (.output w) | first (.not w) | first (.tie w) => Has c w.val
  | first (.source _ ring _) | first (.given ring ..) | first (.input _ ring ..) | first (.loose ring ..) => Served ring
  | first (.xor a b) => Has c a.val ∧ Has c b.val
  | first (.and a p) | first (.flip a p) => Has c a.val ∧ p.val < c.plan.publics.val.length
  | first (.concat l) => ∀ x ∈ l, Has c x.1.val ∧ x.2.1.val < cap
  | first (.keep f ..) | first (.open f ..) | first (.claim f) | keepIn f .. => Named c f
  | first (.sumOf l _) | openParts l .. => l ≠ [] ∧ ∀ x ∈ l, Has c x.val
  | first (.numbers j bits by') => (∀ b ∈ bits, Has c b.1.val) ∧ (Build.Call.numbers j [] by').Ok c
  | first (.checkRing _) | first (.sourceUp _) | first (.sourceDown _) | first (.sourceSmall _) | first (.low _) | first (.keepUnder ..) => False
  | first x => x.Ok c
  | pick l by' => (∀ x ∈ l, Has c x.val) ∧ by'.val < c.plan.publics.val.length ∧ IsPicks (shown c.plan by'.val)
  | tieParts l => ∀ x ∈ l, Has c x.val
  | keepDot d .. => Sided c d
  | openDot d a .. => Sided c d ∧ ∀ w ∈ a, Has c w.val
  | early L ψ μ _ => Has c L.wire.val ∧ Sided c ψ ∧ Has c μ.val
  | late e _ => e.val < c.growth.ahead.val.length
  | _ => True
/-- What a call adds to the size of a program. -/
def cost (c : Program) : Call → ℕ
  | first x => x.cost c + match x with
    | .source _ ring count | .input _ ring count _ | .loose ring count .. => room ring count.val
    | .keep f .. => room (head c f).ring (head c f).count.val
    | _ => 0
  | picks count r => count.val + r.val + 1
  | pick l _ => l.length + (l.map fun w => (wire c w).count.val).sum + 1
  | tieParts l => l.length + (l.map fun w => (wire c w).count.val).sum + 1
  | keepIn f U r _ => (Build.Call.keep f U r).cost c + 33 * (room (head c f).ring (head c f).count.val + 3)
  | openParts l _ r => l.length + 2 * (wire c l[0]!).count.val + r.val + 5
  | keepDot d _ r | openDot d _ _ r => dotCost c d + r.val
  | named _ position => position.val + 1
  | early L ψ μ r => dotCost c ψ + dotCost c (outerDot L ψ μ) + r.val
  | late e r => dotCost c c.growth.ahead.val[e.val]!.inner + dotCost c c.growth.ahead.val[e.val]!.dot + r.val
  | check r => r.val + 2 ^ 18
  | _ => 1
/-- The part of the cost that adds up over calls. The rest bounds the lanes and rounds that the call names. -/
def adds (c : Program) : Call → ℕ
  | first (.given ..) | first (.ofSet ..) | first (.givenPublic ..) | first (.concat _) | first (.zeros _) | picks .. | pick .. => 1
  | first (.source _ ring count) => room ring count.val + 1
  | first (.input _ ring count _) => count.val + room ring count.val + 4
  | first (.keep f ..) => (f.products.val.length + 1) * ((head c f).count.val + 1) + room (head c f).ring (head c f).count.val + 3
  | first (.open f ..) => (f.products.val.length + 2) * ((head c f).count.val + 1) + 1
  | first (.sum _ count _) => count.val + 2
  | keepDot d .. | openDot d .. => dotCost c d
  | x => x.cost c
/-- The program after a call. -/
def next (c : Program) : Call → Program
  | first (.source family ring count) => (Full.source family ring count c).2
  | first (.paired count) => (Full.paired count c).2
  | first (.sourceInAll count) => (Full.sourceInAll count c).2
  | first (.given ring count r known) => (Full.given ring count r known c).2
  | first (.input j ring count r) => (Full.input j ring count r c).2
  | first (.keep f U r) => (Full.keep f U r c).2
  | first (.open f U r) => (Full.open f U r c).2
  | first (.loose ring count v U r) => (Full.loose ring count v U r c).2
  | first (.numbers j bits by') => Full.numbers j bits by' c
  | first x => x.next c
  | follow => Full.follow c
  | pack on => Full.pack on c
  | picks count r => (Full.picks count r c).2
  | pick l by' => (Full.pick l by' c).2
  | keepIn f U r also => (Full.keepIn f U r also c).2
  | openParts l U r => (Full.openParts l U r c).2
  | tieParts l => (Full.tieParts l c).2
  | keepDot d U r => (Full.keepDot d U r c).2
  | openDot d a U r => (Full.openDot d a U r c).2
  | named i position => Full.named i position c
  | tag rule => Full.tag rule c
  | early L ψ μ r => (Full.early L ψ μ r c).2
  | late e r => (Full.late e r c).2
  | check r => (Full.runCheck r c).2
  | grow => (Full.grow c).2
end Call
/-- The programs that calls build from an empty batch or run on valid terms, with a bound on their size under 2^31. A call adds its cost to the
bound, or only the part adds if the new bound is at least its cost and bound and cost stay under 2^31 together. The check of a batch folds on one slot only. -/
inductive Built : Program → ℕ → Prop
  | new t p m : Valid t → (t.slots.val = 1 ∨ p.folds = false) → m < 2 ^ 31 → Built (Build.new t p) m
  | run t U fixed folds m : Valid t → m < 2 ^ 31 → Built (run t U fixed folds) m
  | call {c n m} (x : Call) : Built c n → x.Ok c → n + x.cost c ≤ m → m < 2 ^ 31 → Built (x.next c) m
  | within {c n m} (x : Call) : Built c n → x.Ok c → n + x.cost c < 2 ^ 31 → x.cost c ≤ m → n + x.adds c ≤ m → m < 2 ^ 31 → Built (x.next c) m
/-- The call x may follow. -/
def May (c : Program) (x : Call) : Prop := ∃ n, Built c n ∧ x.Ok c ∧ n + x.cost c < 2 ^ 31

end Refine.SeedEngine.Batch.Full
