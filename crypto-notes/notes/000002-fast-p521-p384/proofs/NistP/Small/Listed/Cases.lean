import NistP.Small.Whole.Cases
import NistP.Small.Cpu.Lists
import NistP.Small.Text.Makes
/-! # The lists of sets, words and detected values: none is missing -/
namespace NistP.Small.Listed
open Lean Elab NistP.Small.Text NistP.Small.Cpu

/-- The fields with routines, and their numbers in curve.c -/
def fields : List (String × ℕ) := ["mulx384", "mulx521", "ifma384", "ifma521", "avx2384", "avx2521", "neon384", "neon521", "sve384", "sve521", "words384"].zipIdx 2
def meets (k : Sets) (cpu : ℕ) : Bool := k.fixed.all fun e => cpu >>> e.2.2.2 % 2 ^ e.2.1 == e.2.2.1
/-- The classes of field f whose set is not the plain one -/
def sets (f : String × ℕ) : List (ℕ × ℕ) := (routed f.2).filter fun x => (setsOf f.1).any fun k => meets k x.2 && k.want != 0

/-- STATUS: all values of cpu in a class of `routed` meet one case of `setsOf` (`c_chooses_set`, `choosers`), whose set is not the plain one just for the classes in `sets`; these have different sets. -/
theorem one_set : ∀ f ∈ fields, (∀ x ∈ routed f.2, ∃ k ∈ setsOf f.1, (k.want ≠ 0 ↔ x ∈ sets f) ∧ ∀ cpu, cpu &&& x.1 = x.2 → meets k cpu) ∧
    ((sets f).map fun x => ((setsOf f.1).find? (meets · x.2)).map (·.want)).Nodup := by
  have key : ∀ f ∈ fields, (∀ x ∈ routed f.2, ∃ k ∈ setsOf f.1, (k.want ≠ 0 ↔ x ∈ sets f) ∧ meets k x.2 ∧ ∀ e ∈ k.fixed, e.2.1 = 1 ∧ x.1.testBit e.2.2.2) ∧
    ((sets f).map fun x => ((setsOf f.1).find? (meets · x.2)).map (·.want)).Nodup := by decide +kernel
  refine fun f hf => ⟨fun x hx => ?_, (key f hf).2⟩
  obtain ⟨k, hk, a, b, c⟩ := (key f hf).1 x hx
  refine ⟨k, hk, a, fun cpu e => List.all_eq_true.2 fun y hy => ?_⟩
  have := List.all_eq_true.1 b y hy
  obtain ⟨one, bit⟩ := c y hy
  have t := congrArg (·.testBit y.2.2.2) e
  simp only [Nat.testBit_and, bit, Bool.and_true] at t
  simp only [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, decide_eq_decide] at t
  simp only [one, beq_iff_eq] at this ⊢
  omega

/-- For these classes, the value that names the class and the word CHOICE in its head -/
def words (f : String × ℕ) (head : ℕ → List ℕ) : List (ℕ × ℕ) := (sets f).map fun x => (x.2, (head x.2).getD 169 0)

def has (e : Lean.Expr) (p : Lean.Expr → Bool) : Bool := (e.find? p).isSome
def number (e : Lean.Expr) : Option ℕ := e.nat? <|> e.rawNatLit?
/-- The statement on all members of a list: the list, what is said, and the source of the text -/
def parts (name : Name) : Command.CommandElabM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let .forallE _ _ (.forallE _ m t _) _ := (← getConstInfo name).type | throwError "{name}"
  let env ← getEnv
  let some src := t.appArg!.getUsedConstants.findSome? fun c => (env.find? (c ++ `source)).bind (·.value?) | throwError "{name}"
  return (m.getAppArgs[3]!, t, src)

/-- `all_watched f`: for each set in `words_f` the theorems on time and the watcher in the crate are there, for all calls and places, on the build of this set, with its word, at a value of cpu of its class, and so are the listed cases on
the crate's results; for each curve that `Watch.coverF` names, those on the C. -/
elab "all_watched " f:str : command => do
  let (f, env) := (f.getString, ← getEnv)
  let (cap, w) := (f.capitalize, `NistP.Small.Watch)
  let some n := fields.lookup f | throwError f
  let size := if f.endsWith "384" then 48 else 66
  let (text, rust) := (`NistP.Small.Text ++ .mkSimple cap, `NistP.Small.Rust ++ .mkSimple cap)
  let some (_, l, r) := (← getConstInfo (`NistP.Small.Listed ++ .mkSimple s!"words_{f}")).type.eq? | throwError f
  unless l.isAppOf ``words && l.appArg!.isConstOf (text ++ `Tuned.head) && l.appFn!.appArg!.appFn!.appArg! == toExpr f && number l.appFn!.appArg!.appArg! == some n do throwError f
  let some (_, l) := r.listLit? | throwError f
  let pairs := l.filterMap fun x => return (← number x.appFn!.appArg!, ← number x.appArg!)
  unless pairs.length == l.length do throwError f
  let there (name what list : String) (word : Option ℕ) (on : Lean.Expr → Bool) (place : Option ℕ := none) (cpu : ℕ → Bool := fun _ => true) : Command.CommandElabM Unit := do
    let (l, t, src) ← parts (w ++ .mkSimple name)
    let bare := t.getAppArgs[0]!
    let dump := match word with
      | some word => has bare fun e => e.isAppOf ``Dump.chosen && number e.appArg! == some word && e.appFn!.appArg!.isAppOf (text ++ `dump)
      | none => has bare (·.isConstOf (text ++ `dump)) && !has bare (·.isConstOf ``Dump.chosen)
    let call := (src.find? on).map (·.getAppArgs.toList.filterMap number)
    let same ← Command.liftTermElabM do Meta.isDefEq l (← Term.elabTermAndSynthesize (← ofExcept (Parser.runParserCategory env `term list)) (← Meta.inferType l))
    unless t.getAppFn.constName?.any (·.lastComponentAsString == what) && dump && same && (number (t.getAppArgs[1]!)).all cpu &&
      call.any (fun c => place.all (c.getLast? == some ·) && (number (t.getAppArgs[1]!)).all (c.head? == some ·)) do throwError name
  let (v, any) := ("NistP.Small.Watch.", s!"NistP.Small.Watch.anySigns {size}")
  for (u, word) in pairs do
    let some x := (routed n).find? (·.2 == u) | throwError f
    let build (head : Name) (e : Lean.Expr) := (e.isAppOf (w ++ head) || e.isAppOf (`NistP.Small.Rust.Build ++ head)) && has e fun b => b.isAppOf (rust ++ `tuned) && number b.appArg! == some u
    let inside (cpu : ℕ) := cpu &&& x.1 == u
    let some r := number (← parts (w ++ .mkSimple s!"rust{cap}By{u}x0")).2.1.getAppArgs[1]! | throwError f
    for k in List.range 8 do
      there s!"rust{cap}By{u}x{k}" "AnyWatched" (v ++ "anyCalls") word (build `anyRust) k inside
      there s!"time{cap}By{u}x{k}" "AnySteady" "[(0, 0), (1, 0), (5, 0)]" word (build `anyTime) k inside
    there s!"rust{cap}By{u}Sign" "AnyWatched" any word (build `anyRust) none inside
    there s!"rust{cap}By{u}Peer" "AnyWatched" (v ++ "anyPeers") word (build `anyRust) none inside
    there s!"time{cap}By{u}Sign" "AnySteady" s!"({v}anyLengths {size}).map (2, ·)" word (build `anyTime) none inside
    there s!"routedRust{cap}By{u}" "Watched" s!"{v}routed {r} false" word (build `rust)
    there s!"routedTime{cap}By{u}" "Steady" s!"{v}six {r}" word (build `text)
    there s!"closedRust{cap}By{u}" "Closed" s!"{v}some' {r}" word (build `rust)
    for (a, m) in [(0, 0), (1, 0), (5, 0), (2, 32), (2, 128), (3, if size == 48 then 64 else 66), (4, 128)] do
      let name := rust ++ `Tuned ++ .mkSimple s!"function{a}_{r}_{m}"
      let t := (← getConstInfo name).type.getForallBody
      unless t.isAppOf ``AnswersOver && t.getAppArgs[2]!.isAppOf (rust ++ `Tuned.chosen) && number t.getAppArgs[2]!.appArg! == some r && number t.getAppArgs[6]! == some a do throwError "{name}"
    let some (_, l, q) := (← getConstInfo (`NistP.Small.Listed ++ .mkSimple s!"word_{f}_{u}")).type.eq? | throwError f
    unless l.isAppOf (rust ++ `Tuned.word) && number l.appArg! == some r && number q == some word do throwError f
  let some (_, heads) := ((← getConstInfo (w ++ .mkSimple s!"cover{cap}")).type.find? (·.isAppOf ``List.cons)).bind (·.listLit?) | throwError f
  for h in heads do
    let some u := number h.appArg! | throwError f
    let tuned := h.isAppOf (text ++ `Tuned.head)
    let (by', word) := if tuned then (s!"By{u}", pairs.lookup u) else ("", none)
    unless tuned == word.isSome do throwError f
    let on (e : Lean.Expr) := e.isAppOf (w ++ `anyC) && e.getAppArgs[1]! == h
    for k in List.range 8 do there s!"c{cap}{by'}x{k}" "AnyWatched" s!"{v}anyCalls ++ {any}" word on k (· == u)
    there s!"c{cap}{by'}Peer" "AnyWatched" (v ++ "anyPeers") word on none (· == u)
    if tuned then
      let on (e : Lean.Expr) := e.isAppOf (w ++ `c) && e.getAppArgs[1]!.isConstOf (text ++ `Tuned.head)
      there s!"routedC{cap}By{u}" "Watched" s!"{v}routed {u} true" word on
      there s!"closedC{cap}By{u}" "Closed" s!"{v}six {u}" word on

/-- `all_detected f`: for each value in `tunedX86` and `tunedA64` that chooses field f, the cases of Whole/Detected on the six functions are there, from the source and under the switches of clang, with init, on the dump of its class. -/
elab "all_detected " f:str : command => do
  let (f, env) := (f.getString, ← getEnv)
  let some n := fields.lookup f | throwError f
  let (b, size) := if f.endsWith "384" then (384, 48) else (521, 66)
  let space := `NistP.Small.Text ++ .mkSimple f.capitalize ++ `Detected
  for (values, by') in [(tunedX86, fieldsX86 b), (tunedA64, fieldsA64 b)] do for cpu in values do
    let some g := by'.find? (·.1.all fun x => cpu / 2 ^ x.1 % 2 == x.2) | throwError f
    unless (fields.lookup g.2).isSome do throwError f
    if g.2 != f then continue
    let some x := (routed n).find? (fun x => cpu &&& x.1 == x.2) | throwError f
    let numbers (e : Lean.Expr) := e.getAppArgs.toList.filterMap number
    for (kind, long) in [("function", 32), ("clang", size)] do for (a, m) in [(0, 0), (1, 0), (5, 0), (2, size), (3, long), (4, long)] do
      let name := space ++ .mkSimple s!"{kind}{a}_{cpu}_{m}"
      let t := (← getConstInfo name).type.getForallBody
      let some src := (t.getAppArgs[5]?.bind (·.constName?)).bind fun p => (env.find? (p ++ `source)).bind (·.value?) | throwError "{name}"
      unless t.isAppOf ``AnswersOver && t.getAppArgs[2]!.isAppOf (space ++ `dump) && numbers t.getAppArgs[2]! == [x.2, cpu] && number t.getAppArgs[6]! == some a && number t.appArg! == some m &&
        src.isAppOf (space ++ if kind == "clang" then `clang else `text) && (numbers src).eraseIdx 2 == [x.2, cpu, a, m] do throwError "{name}"
    let t := (← getConstInfo (space ++ .mkSimple s!"init{cpu}")).type
    unless t.isAppOf ``Makes && t.appArg!.isAppOf (space ++ `head) && numbers t.appArg! == [x.2, cpu] && numbers t == [b, cpu] do throwError f

end NistP.Small.Listed
