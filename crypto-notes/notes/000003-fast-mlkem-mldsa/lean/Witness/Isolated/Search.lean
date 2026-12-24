import Lean
/-!
# Statements on given calls, and a search for proofs

`P on [[a, b], [a', b']]` is the statement `P` with its universally quantified variables set to `a, b` and to `a', b'`. It is computed from the
definitions under `P`, so it follows any edit to them. The kernel checks that it follows from `P`, and `restrict h on …` derives it from `h : P`.

`Shown p` and `Denied p` are tests that imply `p` and `¬p`. Instances follow the form of `p` and try listed candidates for existential
quantifiers. Most controls in this folder are theorems `¬p` about a faulty program. After an edit to a definition, `check.sh mutants` proves the negation of a
control by `deny`.
-/
namespace PQ.Isolated
open Lean Meta Elab Term

/-- Values of another type than the next variable are skipped. `left` and `right` select a part of a conjunction; otherwise the
second part is restricted, as in a disjunction. Values may name the variables of existential quantifiers. -/
partial def restricted (h : Expr) (points : List (List Term)) : TermElabM Expr := do
  if points.all (·.isEmpty) then return h
  let heads := points.map (·.head?)
  let tails := points.map (·.tail)
  let marked (n : Name) := heads.all (·.any fun t => t.raw.isIdent && t.raw.getId == n)
  let t ← whnfD (← inferType h)
  match t with
  | .forallE n d _ _ =>
    if ← isProp d then withLocalDeclD n d fun x => do mkLambdaFVars #[x] (← restricted (mkApp h x) points)
    else if heads.all (·.map (·.raw) == heads[0]!.map (·.raw)) then
      let v ← observing? (withoutErrToSorry (withSynthesize (elabTermEnsuringType heads[0]!.get! d)))
      if let some v := v then restricted (mkApp h (← instantiateMVars v)) tails
      else discard (withoutErrToSorry (withSynthesize (elabTerm heads[0]!.get! none))); restricted h tails
    else
      let l ← points.mapM (restricted h [·])
      l.dropLast.foldrM (fun a b => mkAppM ``And.intro #[a, b]) l.getLast!
  | _ =>
    if let some (α, p) := t.app2? ``Exists then
      withLocalDeclD (if let .lam n .. := p then n else `x) α fun x => do withLocalDeclD (← mkFreshUserName `h) (p.beta #[x]) fun hx => do
        let r ← restricted hx points
        return mkApp5 (mkConst ``Exists.imp [← getLevel α]) α p (← mkLambdaFVars #[x] (← inferType r)) (← mkLambdaFVars #[x, hx] r) h
    else if t.isAppOfArity ``And 2 then
      let h ← mkExpectedTypeHint h t
      let (a, b) := (← mkAppM ``And.left #[h], ← mkAppM ``And.right #[h])
      if marked `left then restricted a tails else if marked `right then restricted b tails
      else mkAppM ``And.intro #[a, ← restricted b points]
    else if t.isAppOfArity ``Or 2 then
      withLocalDeclD (← mkFreshUserName `h) t.appArg! fun hb => do mkAppM ``Or.imp_right #[← mkLambdaFVars #[hb] (← restricted hb points), ← mkExpectedTypeHint h t]
    else return h

syntax point := "[" term,* "]"
def values (l : Array (TSyntax ``point)) : List (List Term) := l.toList.map fun p => p.raw[1].getSepArgs.toList.map (⟨·⟩)

elab:40 p:term:41 " on " "[" l:point,* "]" : term => do
  let p ← instantiateMVars (← withSynthesize (elabType p))
  withLocalDeclD (← mkFreshUserName `h) p fun h => do
    let r ← instantiateMVars (← restricted h (values l))
    let q ← zetaReduce (← Core.betaReduce (← instantiateMVars (← inferType r)))
    discard (mkAuxTheorem (← mkArrow p q) (← mkLambdaFVars #[h] r) (zetaDelta := true))
    return q

elab "restrict " h:term:max " on " "[" l:point,* "]" : term => do restricted (← withSynthesize (elabTerm h none)) (values l)

class Shown (p : Prop) where
  test : Bool
  sound : test = true → p

class Denied (p : Prop) where
  test : Bool
  sound : test = true → ¬p

/-- Leaves the evaluation of a test to the kernel. -/
elab "evaluated" : tactic => do
  let g ← Tactic.getMainGoal
  g.assign (← mkExpectedTypeHint (← mkEqRefl (mkConst ``true)) (← g.getType))

macro "shown" : tactic => `(tactic| set_option synthInstance.maxSize 100000 in set_option synthInstance.maxHeartbeats 400000 in
  exact Shown.sound (by evaluated))
macro "deny" : tactic => `(tactic| shown)

variable {p q c : Prop} {α : Type} {φ : α → Prop}

instance (priority := 10) Shown.never : Shown p := ⟨false, nofun⟩
instance (priority := 10) Denied.never : Denied p := ⟨false, nofun⟩
instance (priority := 100) [Decidable p] : Shown p := ⟨decide p, of_decide_eq_true⟩
instance (priority := 100) [Decidable p] : Denied p := ⟨!decide p, by simp⟩
instance [a : Denied p] : Shown (¬p) := ⟨a.test, a.sound⟩
instance [a : Shown p] : Denied (¬p) := ⟨a.test, fun h n => n (a.sound h)⟩
instance [a : Shown p] [b : Shown q] : Shown (p ∧ q) :=
  ⟨a.test && b.test, fun h => ⟨a.sound (Bool.and_eq_true_iff.1 h).1, b.sound (Bool.and_eq_true_iff.1 h).2⟩⟩
instance [a : Denied p] [b : Denied q] : Denied (p ∧ q) :=
  ⟨a.test || b.test, fun h k => (Bool.or_eq_true_iff.1 h).elim (a.sound · k.1) (b.sound · k.2)⟩
instance [a : Shown p] [b : Shown q] : Shown (p ∨ q) :=
  ⟨a.test || b.test, fun h => (Bool.or_eq_true_iff.1 h).imp a.sound b.sound⟩
instance [a : Denied p] [b : Denied q] : Denied (p ∨ q) :=
  ⟨a.test && b.test, fun h k => k.elim (a.sound (Bool.and_eq_true_iff.1 h).1) (b.sound (Bool.and_eq_true_iff.1 h).2)⟩
instance [a : Denied p] [b : Shown q] : Shown (p → q) :=
  ⟨a.test || b.test, fun h k => (Bool.or_eq_true_iff.1 h).elim (absurd k <| a.sound ·) b.sound⟩
instance [a : Shown p] [b : Denied q] : Denied (p → q) :=
  ⟨a.test && b.test, fun h k => b.sound (Bool.and_eq_true_iff.1 h).2 (k (a.sound (Bool.and_eq_true_iff.1 h).1))⟩
instance [Decidable c] [a : Shown p] [b : Shown q] : Shown (if c then p else q) :=
  ⟨if c then a.test else b.test, by split <;> first | exact a.sound | exact b.sound⟩
instance [Decidable c] [a : Denied p] [b : Denied q] : Denied (if c then p else q) :=
  ⟨if c then a.test else b.test, by split <;> first | exact a.sound | exact b.sound⟩
instance {l : List α} [a : ∀ x, Shown (φ x)] : Shown (∀ x ∈ l, φ x) :=
  ⟨l.all fun x => (a x).test, fun h x m => (a x).sound (List.all_eq_true.1 h x m)⟩
instance {l : List α} [a : ∀ x, Denied (φ x)] : Denied (∀ x ∈ l, φ x) :=
  ⟨l.any fun x => (a x).test, fun h k => let ⟨x, m, h⟩ := List.any_eq_true.1 h; (a x).sound h (k x m)⟩
instance {l : List α} [a : ∀ x, Shown (φ x)] : Shown (∃ x ∈ l, φ x) :=
  ⟨l.any fun x => (a x).test, fun h => let ⟨x, m, h⟩ := List.any_eq_true.1 h; ⟨x, m, (a x).sound h⟩⟩

/-- One of the candidates has the property. -/
@[reducible] def Shown.among (l : List α) [a : ∀ x, Shown (φ x)] : Shown (∃ x, φ x) :=
  ⟨l.any fun x => (a x).test, fun h => let ⟨x, _, h⟩ := List.any_eq_true.1 h; ⟨x, (a x).sound h⟩⟩

/-- One of the candidates lacks the property. -/
@[reducible] def Denied.among (l : List α) [a : ∀ x, Denied (φ x)] : Denied (∀ x, φ x) :=
  ⟨l.any fun x => (a x).test, fun h k => let ⟨x, _, h⟩ := List.any_eq_true.1 h; (a x).sound h (k x)⟩

@[reducible] def Shown.of [a : Shown p] (h : p → q) : Shown q := ⟨a.test, fun t => h (a.sound t)⟩
@[reducible] def Denied.of [a : Denied q] (h : p → q) : Denied p := ⟨a.test, fun t k => a.sound t (h k)⟩
@[reducible] def Shown.or (a b : Shown p) : Shown p := ⟨a.test || b.test, fun h => (Bool.or_eq_true_iff.1 h).elim a.sound b.sound⟩

end PQ.Isolated
