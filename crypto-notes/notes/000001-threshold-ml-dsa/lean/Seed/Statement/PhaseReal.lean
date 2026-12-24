import Seed.Statement.Phase
/-! # The keys phase as it runs, over any digests, KEM and tables

The real world of Seed.Statement.Phase once more, with no refusal: each round of an uncorrupted party runs. The host
gives the plan with its digests and KEM, the tables, and each party's seeds and tails. Seed.Statement.PhaseKem and
Seed.Statement.PhaseDigests draw hosts. Signatures and the chain are ideal, as in Seed.Statement.Phase, whose events
are stated here again for any host. -/
noncomputable section
namespace Seed.Phase
open Classical Finset
variable (F : Type) [Field F] (τ : Types)

/-- tables n J holds the tables for the batch n with the joins J. parses says which posts are well formed, and tail is
the value at 0 of the tails. -/
structure Host where
  plan : Plan F τ
  tables : τ.Name → (F → Option τ.EK) → Tables F τ
  env : F → Env F τ
  parses : Body F τ → Prop
  first : Finset F
  limit : ℕ
  tail : τ.Tl → F
inductive Act | corrupt (j : F) | erase (j : F) | round (j : F) (x : Inbox F τ) | fix (t : τ.Root)
variable {F τ} in
abbrev Act.Reply : Act F τ → Type | .round .. => Option (Option (Post F τ)) | _ => Unit
/-- As in Seed.Statement.Phase. jammed says that a replay met a ciphertext that fails. -/
structure Scene where
  corrupt : Finset F := ∅
  wiped : Finset F := ∅
  exposed : Finset F := ∅
  mem : F → Member F τ
  log : List (F × Ctx τ × Body F τ) := []
  board : τ.Name → Step → Option (F → Option (Body F τ)) := fun _ _ => none
  final : τ.Name → Option (Inbox F τ) := fun _ => none
  late : Bool := false
  jammed : Bool := false
  fixed : List (τ.Root × Bool) := []
  secret : Option (Option (τ.V → F)) := none

variable {F τ} in
/-- The state at the start, with the parties that are off the join list. -/
abbrev Scene.start (first : Finset F) : Scene F τ := { mem := fun _ => { out := first } }

namespace Host
variable {F τ} (g : Host F τ) (σ : Scene F τ)
def Counts (c : Ctx τ) (s : Step) (i : F) (b : Body F τ) : Prop :=
  b.step = s ∧ g.parses b ∧ (i ∈ σ.exposed ∨ (i, c, b) ∈ σ.log)
def filtered (x : Inbox F τ) : Inbox F τ := (fun s i => (x.1 s i).filter fun y => g.Counts σ y.1 s i y.2.1,
  fun s i => (x.2 s i).filter fun y => g.Counts σ y.1 s i y.2)
def heard (j : F) (x : Inbox F τ) : Step → F → Option (Got F τ) := (view g.plan (σ.mem j) (g.filtered σ x)).1
/-- The joins under which a round on the delivery y runs, and its tables. -/
def listed (m : Member F τ) (y : Inbox F τ) : F → Option τ.EK :=
  if m.last = some .join then joinsIn g.plan m (view g.plan m y).1
  else (frameOf g.plan (if m.last = some .reveal then catchUp g.plan m y else m)).joins
def tablesOf (m : Member F τ) (y : Inbox F τ) : Tables F τ := g.tables (nameOf g.plan m) (g.listed m y)
def out (j : F) (x : Inbox F τ) : Out F τ :=
  let m := σ.mem j; let y := g.filtered σ x
  if j ∈ g.plan.committee \ g.first ∧ j ∉ σ.corrupt ∧ (j ∉ σ.wiped ∨ m.last = some .gatherKeys) then
    round g.plan (g.tablesOf m y) (g.env j) m y else none
def signed (x : Inbox F τ) : Inbox F τ := (fun s i => (x.1 s i).map fun a => (a.1, a.2.1, none, none), x.2)
def Honest (j : F) : Prop := j ∈ g.plan.committee \ g.first ∧ j ∉ σ.corrupt
def Extends (n : τ.Name) (x : Inbox F τ) : Prop :=
  let v := under x (.name n); let two i := ∃ a ∈ v.1 .decide i, ∃ b ∈ v.2 .decide i, a.1 ≠ b
  ∀ j, g.Honest σ j → nameOf g.plan (σ.mem j) = n →
    (∀ i, ∀ y ∈ (σ.mem j).seen .decide i, (v.1 .decide i).map (·.1) = some y.2 ∨ two i) ∧
    ∀ l, g.Honest σ l → nameOf g.plan (σ.mem l) = n → ∀ i ∈ (σ.mem j).twice, i ∈ (σ.mem l).twice ∨ two i
def Timely (j : F) (x : Inbox F τ) : Prop := ∀ s ∈ (σ.mem j).last, s ≠ .decide →
  let m := σ.mem j; let y := g.heard σ j x s
  (∀ b ∈ σ.board (nameOf g.plan m) s, b = fun i => (y i).map (·.1)) ∧
  (∀ i ∈ active g.plan m \ σ.corrupt, (y i).isSome) ∧ (∀ i a, y i = some a →
    (∀ d, a.1 = .deal d → g.plan.part a.2.1 = d.1 j) ∧ ∀ c, a.1 = .spread c → g.plan.slice a.2.2 = c j) ∧
  (s = .reveal → (∀ u ∈ σ.final (nameOf g.plan m), u = signed (g.filtered σ x)) ∧
    g.Extends σ (nameOf g.plan m) (g.filtered σ x))
def Jammed (j : F) (x : Inbox F τ) : Prop :=
  let m := σ.mem j; let y := g.filtered σ x; let H := g.tablesOf m y; let n := catchUp g.plan m y
  let sd := seedsIn g.plan m (g.heard σ j x)
  m.last = some .reveal ∧ ∃ i i', ∃ s ∈ sd i, ∃ s' ∈ sd i', let p := keyPair g.plan H (nameOf g.plan m) i' s'
    let c := g.plan.kem.encaps p.1 (H.coins (runOf g.plan n) i s i')
    (frameOf g.plan n).joins i = some (keyPair g.plan H (nameOf g.plan m) i s).1 ∧
      (frameOf g.plan n).joins i' = some p.1 ∧ i ≠ i' ∧ g.plan.kem.decaps p.2 c.1 ≠ c.2
def Through (m : Member F τ) (W : F → τ.V → F) : Prop := Low τ.f W ∧
  ∀ j, ∀ y ∈ (σ.mem j).values, countedOf g.plan (σ.mem j) = countedOf g.plan m → y = W j
def family (m : Member F τ) : F → τ.V → F := through {j ∈ g.plan.committee | (σ.mem j).values.isSome ∧
  countedOf g.plan (σ.mem j) = countedOf g.plan m} fun j => (σ.mem j).values.getD 0
def Signed (j : F) (t : τ.Root) : Prop := j ∈ σ.corrupt ∨ (j, .sid, .show t) ∈ σ.log
def step : Act F τ → Scene F τ
  | .corrupt j => if j ∈ σ.wiped ∪ σ.exposed ∪ g.first then { σ with corrupt := insert j σ.corrupt }
    else if j ∈ g.plan.committee ∧ #σ.exposed < g.limit then
      { σ with corrupt := insert j σ.corrupt, exposed := insert j σ.exposed } else σ
  | .erase j => { σ with wiped := insert j σ.wiped }
  | .round j x => match g.out σ j x with
    | none => σ
    | some (m, y) => { σ with
        mem := Function.update σ.mem j m
        log := (y.map fun y => (j, y.1, y.2.1)).toList ++ σ.log
        late := σ.late || ¬ g.Timely σ j x || g.Jammed σ j x
        jammed := σ.jammed || g.Jammed σ j x
        board := fun n s => if n = nameOf g.plan (σ.mem j) ∧ (σ.mem j).last = some s then σ.board n s <|>
          some fun i => (g.heard σ j x s i).map (·.1) else σ.board n s
        final := fun n => if n = nameOf g.plan (σ.mem j) ∧ (σ.mem j).last = some .reveal then σ.final n <|>
          some (signed (g.filtered σ x)) else σ.final n
        secret := if m.went ∧ σ.secret = none then
          some (if τ.f < #(m.out ∪ σ.exposed) then none else some (g.family σ m 0)) else σ.secret }
  | .fix t => if g.plan.T ≤ #{j ∈ g.plan.committee | Signed σ j t} then { σ with fixed :=
      (t, ∀ j, #((σ.mem j).out ∪ {i ∈ g.plan.committee | i ∈ σ.corrupt}) ≤ τ.f) :: σ.fixed } else σ
def reply : (x : Act F τ) → x.Reply
  | .round j x => (g.out σ j x).map (·.2) | .corrupt _ => () | .erase _ => () | .fix _ => ()
/-- Party i's seed for the batch n has been read or shown. -/
def Read (n : τ.Name) (i : F) : Prop := i ∈ σ.exposed ∨ (i, .name n, .reveal ((g.env i).seed n)) ∈ σ.log

/-! ## The events -/
def squaresOf (a : τ.V → F) (s : Slot τ) : F := ((g.plan.square s).map fun v => a v ^ 2).getD 0
def TwoUses : Prop := ∃ j, (σ.mem j).went ∧ ∃ i,
  ((σ.mem i).went ∧ context g.plan (σ.mem i) .digits ≠ context g.plan (σ.mem j) .digits) ∨
  (σ.mem j).batch < (σ.mem i).batch ∨ ∃ X s, (i, .name (g.plan.name (σ.mem j).batch X), .reveal s) ∈ σ.log
def Framed : Prop := ∃ j, (∃ y ∈ (σ.mem j).found, ¬ y.1 ⊆ σ.exposed) ∨
  (¬ g.plan.timely ∧ ¬ (σ.mem j).out ⊆ g.first ∪ σ.exposed)
def Misblamed : Prop := g.plan.timely ∧ ¬ σ.late ∧ ∃ j, ∃ y ∈ (σ.mem j).found,
  ¬ y.2 ⊆ σ.corrupt ∨ (y = (∅, ∅) ∧ #(g.first ∪ σ.corrupt) ≤ τ.f)
def RanOut : Prop := g.plan.timely ∧ ¬ σ.late ∧ #(g.first ∪ σ.corrupt) ≤ τ.f ∧ ∃ j, τ.f < (σ.mem j).batch.val
def Apart : Prop := g.plan.timely ∧ ¬ σ.late ∧ ∃ i j, g.Honest σ i ∧ g.Honest σ j ∧
  (σ.mem i).batch = (σ.mem j).batch ∧ (σ.mem i).out ≠ (σ.mem j).out
def Disorder : Prop := g.TwoUses σ ∨ g.Framed σ ∨ g.Misblamed σ ∨ g.RanOut σ ∨ g.Apart σ
def FalseSquares : Prop := ∃ j, (σ.mem j).went ∧ #((σ.mem j).out ∪ σ.exposed) ≤ τ.f ∧
  ¬ ∃ W, g.Through σ (σ.mem j) W ∧ (σ.mem j).squares = some (g.squaresOf (W 0)) ∧
    (∀ i ∈ active g.plan (σ.mem j) \ σ.exposed, (σ.mem i).values = some (W i)) ∧ σ.secret = some (some (W 0))
def FalseRoot : Prop := ∃ t, (t, true) ∈ σ.fixed ∧ ¬ ∃ a, σ.secret = some (some a) ∧
  let y := g.squaresOf a; let ω l := a (g.plan.digit l)
  t = g.plan.root y ω (g.plan.lin y ω (a, g.tail) + g.plan.const y ω)
end Host
end Seed.Phase
