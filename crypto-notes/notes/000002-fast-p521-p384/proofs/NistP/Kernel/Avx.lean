import NistP.Kernel.Adx
import NistP.Kernel.Ifma
import NistP.Word.NormSound
import NistP.Cores.Glue.PreCheck
import NistP.Cores.P521Avx2.Look
import NistP.Cores.P521Avx2.Tower
/-! # Functions on words and arrays, in forms for the kernel -/
namespace NistP.Kernel
open Isa.Kernel
open Isa Isa.Sym
open NistP.Arith (lit lit_eq)

/-! ## The nodes of a function in a table -/

def nodeAt (t : Trie Nat) (i : Nat) : W := BitVec.ofNat 64 ((t.get i).getD 0)

noncomputable def putAll : List W → Trie Nat → Nat → Trie Nat
  | [], t, _ => t
  | w :: r, t, i => lit w.toNat fun n => lit (i + 1) fun j => putAll r (t.set i n) j

def made (fn : Nat → List W → List W) (σ : Nat → W) : Stmt → List W
  | .op o a b c => [o.eval (a.eval σ) (b.eval σ) (c.eval σ)]
  | .cat l => [catEval σ l]
  | .sel x alts => [(alts.getD (x.eval σ).toNat (.c 0)).eval σ]
  | .app f args k => let r := fn f (args.map (·.eval σ)); (List.range k).map (r.getD · 0)
  | .assert _ => []

noncomputable def runAll (fn : Nat → List W → List W) : List Stmt → Nat → Trie Nat → Trie Nat
  | [], _, t => t
  | s :: r, i, t => lit (i + s.width) fun j => runAll fn r j (putAll (made fn (nodeAt t) s) t i)

def padTo : Nat → List W → List W
  | 0, _ => []
  | n + 1, l => l.headD 0 :: padTo n l.tail

theorem padTo_eq : ∀ n l, padTo n l = (List.range n).map (l.getD · 0)
  | 0, _ => rfl
  | n + 1, l => by
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, padTo, padTo_eq n]
    cases l <;> simp [Function.comp_def]

noncomputable def nodesT (fn : Nat → List W → List W) (f : Fn) (x : List W) : Nat → W :=
  nodeAt (runAll fn f.body f.nIn (putAll (padTo f.nIn x) .nil 0))

theorem putAll_at : ∀ (l : List W) {t} {v : Array W}, (nodeAt t = fun i => v.getD i 0) →
    nodeAt (putAll l t v.size) = fun i => (v ++ l.toArray).getD i 0
  | [], _, _, h => by simpa [putAll] using h
  | w :: r, t, v, h => by
    have e : v ++ (w :: r).toArray = v.push w ++ r.toArray := by apply Array.ext'; simp
    rw [putAll, lit_eq, lit_eq, e, ← Array.size_push (xs := v) w]
    refine putAll_at r (funext fun i => ?_)
    have := congrFun h i
    simp only [nodeAt, Trie.get_set, Array.getD_eq_getD_getElem?, Array.getElem?_push] at this ⊢
    split
    · simp
    · exact this

theorem exec_made (fn : Nat → List W → List W) (v : Array W) (s : Stmt) :
    s.exec fn v = v ++ (made fn (fun i => v.getD i 0) s).toArray := by
  cases s <;> simp [Stmt.exec, made, append_list]

theorem runAll_at {fn} : ∀ (l : List Stmt) {t} {v : Array W}, (nodeAt t = fun i => v.getD i 0) →
    nodeAt (runAll fn l v.size t) = fun i => (l.foldl (Stmt.exec fn) v).getD i 0
  | [], _, _, h => h
  | s :: r, t, v, h => by
    rw [runAll, lit_eq, List.foldl_cons, ← Stmt.exec_size fn]
    exact runAll_at r (by rw [exec_made, h]; exact putAll_at _ h)

theorem nodesT_eq : nodesT = Fn.nodes := by
  funext fn f x
  have a := putAll_at ((List.range f.nIn).map (x.getD · 0)) (t := .nil) (v := #[]) (by funext i; simp [nodeAt])
  have b := runAll_at (fn := fn) f.body a
  simpa [nodesT, Fn.nodes, padTo_eq] using b

kernelize nodesT
noncomputable def _root_.Isa.Fn.nodes.k := nodesT.k
theorem _root_.Isa.Fn.nodes.k_eq : Fn.nodes.k = Fn.nodes := nodesT.k_eq.trans nodesT_eq

def putC : List W → Trie Nat → Nat → Trie Nat
  | [], t, _ => t
  | w :: r, t, i => putC r (t.set i w.toNat) (i + 1)

theorem putAll_eq : putAll = putC := by
  funext l
  induction l with
  | nil => rfl
  | cons w r ih => funext t i; simp only [putAll, putC, lit_eq, ih]

kernelize putAll
noncomputable def putC.k := putAll.k
theorem putC.k_eq : putC.k = putC := putAll.k_eq.trans putAll_eq

def nodeStep (fn : Nat → List W → List W) : List Stmt × Nat × Trie Nat → Option (List Stmt × Nat × Trie Nat)
  | ([], _) => none
  | (s :: r, i, t) => some (r, i + s.width, putC (made fn (nodeAt t) s) t i)

theorem iter_nodes {fn} : ∀ {l i t s}, iter (nodeStep fn) (List.length l) (l, i, t) = some s → runAll fn l i t = s.2.2
  | [], _, _, _, h => by cases h; rfl
  | x :: r, i, t, s, h => by rw [runAll, lit_eq, putAll_eq]; exact iter_nodes (l := r) h

kernelize nodeStep

/-! ## Arrays -/

noncomputable def _root_.Array.map.k.{u, v} {α : Type u} {β : Type v} (f : α → β) (a : Array α) : Array β :=
  ⟨List.rec [] (fun x _ r => f x :: r) a.toList⟩

theorem _root_.Array.map.k_eq.{u, v} : @Array.map.k.{u, v} = @Array.map.{u, v} := by
  funext α β f ⟨l⟩
  rw [List.map_toArray, Array.map.k]
  congr 1
  induction l with
  | nil => rfl
  | cons x l ih => exact congrArg (f x :: ·) ih
section
open NistP.Look

def runN (f : Fn) (x : List W) : List W := f.outs.map (·.eval (f.nodes noCall x))

def rowsN (P : Nat → List W → Bool) (σ : Nat → W) : Nat → List (List (List Slice)) → Bool
  | _, [] => true
  | j, s :: r => P j (s.map (signed σ)) && rowsN P σ (j + 1) r

theorem rowsN_eq {P} {v : Array W} : ∀ l j, rowsN P (v.getD · 0) j l = allRows P v j l
  | [], _ => rfl
  | _ :: r, j => by rw [rowsN, allRows, rowsN_eq r]

/-- The first test only gives the compiled code an effort like the kernel's, by which the work is divided. -/
def rowsAt (P : Nat → List W → Bool) (fn : Nat → List W → List W) (f : Fn) (x : List W) (sel : List (List (List Slice))) : Bool :=
  (List.range (30 * f.body.length)).length == 30 * f.body.length && allRows P (nodeArray fn f x) 0 sel

theorem rowsAt_eq {P fn f x sel} : rowsAt P fn f x sel = allRows P (nodeArray fn f x) 0 sel := by simp [rowsAt]

def rowsBy (P : Nat → List W → Bool) (fn : Nat → List W → List W) (f : Fn) (x : List W) (sel : List (List (List Slice))) : Bool :=
  rowsN P (f.nodes fn x) 0 sel

kernelize rowsBy
noncomputable def rowsAt.k := rowsBy.k
theorem rowsAt.k_eq : rowsAt.k = rowsAt := rowsBy.k_eq.trans (by funext P fn f x sel; exact (rowsN_eq ..).trans rowsAt_eq.symm)

@[kernel_rule] theorem rowsAt_rule {P fn f x sel s r}
    (h : iter (nodeStep fn) f.body.length (f.body, f.nIn, putC ((List.range f.nIn).map (x.getD · 0)) .nil 0) = some s)
    (e : rowsN P (nodeAt s.2.2) 0 sel = r) : rowsAt P fn f x sel = r := by
  rw [← e, ← iter_nodes h, ← putAll_eq, rowsAt_eq]
  have k := congrArg (rowsN P · 0 sel) (congrFun (congrFun (congrFun nodesT_eq fn) f) x).symm
  unfold nodesT at k
  rw [padTo_eq] at k
  exact (rowsN_eq ..).symm.trans k

def casesN (fn : Nat → List W → List W) (sm : Sums) (f : Fn) (places : List (List Nat)) (w : Nat) (sel : List (List (List Slice)))
    (P : Nat → List Bool → List W → Bool) : Bool :=
  let o := owners places 0 .nil
  wfBody f.nIn f.body && places.all (·.length ≤ w) && patternsOk o places f.nIn w &&
    tagged (ownOf o) f.nIn (tags (ownOf o) sm f.nIn f.body f.nIn .nil) 0 sel &&
    (List.range (2 ^ w)).all fun v =>
      rowsAt (fun j => P j (bitsOf v (places.getD j []).length)) fn f (pattern o f.nIn v) sel

theorem casesN_eq : casesN = cases := by funext fn sm f places w sel P; simp only [casesN, cases, rowsAt_eq]

@[kernel_rule] theorem cases_rule {fn sm f places w sel P r} (h : casesN fn sm f places w sel P = r) :
    cases fn sm f places w sel P = r := casesN_eq ▸ h

kernelize runN
kernelize casesN
noncomputable def _root_.NistP.Look.run.k := runN.k
theorem _root_.NistP.Look.run.k_eq : run.k = run := runN.k_eq
noncomputable def _root_.NistP.Look.cases.k := casesN.k
theorem _root_.NistP.Look.cases.k_eq : cases.k = cases := casesN.k_eq.trans casesN_eq
end

section
open NistP.Halves NistP.Arith

def itemStep (ks : Nat → Option Fn) (l : List Split) : List (Nat × Spec) × List Item → Option (List (Nat × Spec) × List Item)
  | (_, []) => none
  | (done, x :: r) => bif x.ok ks l done then some (done ++ [(x.g, x.spec)], r) else none

theorem iter_items {ks l} : ∀ {r done s}, iter (itemStep ks l) (List.length r) (done, r) = some s → itemsOk ks l done r = true
  | [], _, _, _ => rfl
  | x :: r, done, s, h => by
    simp only [List.length_cons, iter, itemStep, itemsOk] at h ⊢
    cases c : x.ok ks l done <;> rw [c] at h
    · cases h
    · exact iter_items h

@[kernel_rule] theorem itemsOk_rule {ks l done r s} (h : iter (itemStep ks l) (List.length r) (done, r) = some s) :
    itemsOk ks l done r = true := iter_items h
end

/-! ## Certificates, command by command -/

def cmdStep {C S : Type} (f : S → C → Option S) : List C × S → Option (List C × S)
  | ([], _) => none
  | (c :: r, s) => (f s c).map (r, ·)

theorem iter_cmds {C S : Type} {f : S → C → Option S} {run : List C → S → Option S} (nil : ∀ s, run [] s = some s)
    (cons : ∀ c r s, run (c :: r) s = (f s c).bind (run r)) :
    ∀ {l s t}, iter (cmdStep f) (List.length l) (l, s) = some t → run l s = some t.2
  | [], _, _, h => by cases h; exact nil _
  | c :: r, s, t, h => by
    simp only [List.length_cons, iter, cmdStep, cons] at h ⊢
    cases e : f s c <;> rw [e] at h
    · cases h
    · exact iter_cmds nil cons h

@[kernel_rule] theorem cmdStep_rule {C S : Type} {f : S → C → Option S} {x : List C × S} {c s s' r t} (a : x.1.head? = some c) (b : x.2 = s)
    (h : f s c = some s') (d : x.1.tail = r) (e : some (r, s') = t) : cmdStep f x = t := by
  obtain ⟨_ | ⟨y, l⟩, k⟩ := x
  · cases a
  · cases a; subst b d; simpa [cmdStep, h] using e

section
open NistP.Arith NistP.Arith.Glue

@[kernel_rule] theorem glueRun_rule {m gs fn l s t r} (h : iter (cmdStep (Glue.step m gs fn)) (List.length l) (l, s) = some t)
    (e : some t.2 = r) : Glue.run m gs fn l s = r := e ▸ iter_cmds (fun _ => rfl) (fun _ _ _ => rfl) h

def stepOk (m : Nat) (gs : List Stage) (fn : Sym.Trie Stmt) (s : Glue.St) (c : Glue.Cmd) : Option Glue.St :=
  bif (match c with | .walk n => walkOk fn n s | _ => true) then Glue.step m gs fn s c else none

def allOk (m : Nat) (gs : List Stage) (fn : Sym.Trie Stmt) : List Glue.Cmd → Glue.St → Option Glue.St
  | [], s => some s
  | c :: r, s => (stepOk m gs fn s c).bind (allOk m gs fn r)

theorem runOk_of {m gs fn} : ∀ {l s t}, allOk m gs fn l s = some t → t.body.isEmpty = true → runOk m gs fn l s = true
  | [], _, _, h, e => by cases h; exact e
  | c :: r, s, t, h, e => by
    have q : ∀ b : Bool, (bif b then Glue.step m gs fn s c else none).bind (allOk m gs fn r) = some t →
        b = true ∧ ∃ s', Glue.step m gs fn s c = some s' ∧ runOk m gs fn r s' = true := fun b h => by
      cases b
      · cases h
      · obtain ⟨s', k, h⟩ := Option.bind_eq_some_iff.1 h
        exact ⟨rfl, s', k, runOk_of h e⟩
    obtain ⟨a, s', k, o⟩ := q _ h
    cases c <;> simp_all only [runOk, Bool.and_self]

@[kernel_rule] theorem runOk_rule {m gs fn l s t} (h : iter (cmdStep (stepOk m gs fn)) (List.length l) (l, s) = some t)
    (e : t.2.body.isEmpty = true) : runOk m gs fn l s = true := runOk_of (iter_cmds (fun _ => rfl) (fun _ _ _ => rfl) h) e

kernelize cmdStep
kernelize stepOk
end

open Lean Meta in
/-- Functions whose copies work on tables are evaluated in one piece: their definitions search lists. -/
unsafe def inOnePiece : Handler := fun prove g e => do
  let some (ty, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  for a in e.getAppArgs do
    if ← isData (← inferType a) then
      unless (← isValue a) || plainTerm (← getEnv) a do
        if (← costOf (← inferType a) a).2 > 2000 then
          firstArg prove g ty v a (← abstractTerm e a)
          return true
  if (← planning.get).isSome then return false
  kernelRfl g
  return true

initialize handlers.modify fun m => (m.insert ``Arith.Glue.need (unsafe inOnePiece)).insert ``Arith.Glue.learn (unsafe inOnePiece)

/-! ## Statements about all numbers below a bound and all members of a list -/

theorem below_of {q : Nat → Prop} [∀ k, Decidable (q k)] {n : Nat} [Decidable (∀ k, k < n → q k)]
    (h : Word.allBelow (fun k => decide (q k)) n = true) : decide (∀ k, k < n → q k) = true :=
  decide_eq_true fun k hk => of_decide_eq_true (Word.allBelow_spec h k hk)

theorem members_of {α : Type} {q : α → Prop} [∀ k, Decidable (q k)] {l : List α} [Decidable (∀ k, k ∈ l → q k)]
    (h : l.all (fun k => decide (q k)) = true) : decide (∀ k, k ∈ l → q k) = true :=
  decide_eq_true fun k hk => of_decide_eq_true (List.all_eq_true.1 h k hk)

theorem bools_of {q : Bool → Prop} [Decidable (q false)] [Decidable (q true)] [Decidable (∀ b, q b)]
    (a : decide (q false) = true) (b : decide (q true) = true) : decide (∀ b, q b) = true :=
  decide_eq_true (forall_bool (of_decide_eq_true a) (of_decide_eq_true b))

open Lean Meta in
def forallHandler : Handler := fun prove g e => do
  let #[p, inst] := e.getAppArgs | return false
  let some (_, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  unless v.isConstOf ``true do return false
  let .forallE x α b _ := p | return false
  let sub (t : Lean.Expr) : M Lean.Expr := do
    let h ← mkFreshExprMVar (← mkEq t (mkConst ``true))
    prove h.mvarId!
    instantiateMVars h
  if α.isConstOf ``Bool then
    let q := Lean.Expr.lam x α b .default
    let (d₀, d₁) := (← mkDecide (q.beta #[mkConst ``false]), ← mkDecide (q.beta #[mkConst ``true]))
    g.assign (mkApp6 (mkConst ``bools_of) q d₀.appArg! d₁.appArg! inst (← sub d₀) (← sub d₁))
    return true
  let .forallE _ c q _ := b | return false
  if q.hasLooseBVar 0 then return false
  let q := Lean.Expr.lam x α (q.lowerLooseBVars 1 1) .default
  let some (i, f) ← (observing? (withLocalDeclD x α fun y => do
      let d ← mkDecide (q.beta #[y])
      return (← mkLambdaFVars #[y] d.appArg!, ← mkLambdaFVars #[y] d)) : MetaM _) | return false
  match c.getAppFnArgs with
  | (``LT.lt, #[.const ``Nat _, _, .bvar 0, n]) =>
    if n.hasLooseBVars then return false
    g.assign (mkApp5 (mkConst ``below_of) q i n inst (← sub (mkApp2 (mkConst ``Word.allBelow) f n)))
    return true
  | (``Membership.mem, #[_, t, _, l, .bvar 0]) =>
    unless t.isAppOf ``List && !l.hasLooseBVars && (← getDecLevel α).isZero do return false
    g.assign (mkApp6 (mkConst ``members_of) α q i l inst (← sub (mkApp3 (mkConst ``List.all [0]) α l f)))
    return true
  | _ => return false

initialize handlers.modify (·.insert ``Decidable.decide forallHandler)

-- long bodies are stored as numerals
initialize valueHeads.modify (·.insert `Isa.Word.unpackStmtsR)

/-! ## Maps over lists as loops -/

def mapStep {α β : Type} (f : α → β) : List α × List β → Option (List α × List β)
  | ([], _) => none
  | (x :: r, acc) => some (r, f x :: acc)

theorem iter_map {α β : Type} {f : α → β} : ∀ {l acc s}, iter (mapStep f) (List.length l) (l, acc) = some s → s.2.reverse = acc.reverse ++ l.map f
  | [], _, _, h => by cases h; simp
  | x :: r, acc, s, h => by rw [iter_map (l := r) (acc := f x :: acc) h]; simp

@[kernel_rule] theorem map_rule {α β : Type} {f : α → β} {l s r} (h : iter (mapStep f) (List.length l) (l, []) = some s)
    (k : s.2.reverse = r) : List.map f l = r := k ▸ by simpa using (iter_map h).symm

kernelize mapStep

/-! ## The places of contracts, by tables also in compiled code -/

@[kernel_rule] theorem tidy_rule {c : Contract} {nD n r} (h : c.tidyAll nD n = r) : c.tidy nD n = r := (c.tidy_eq nD n).trans h
@[kernel_rule] theorem abi_rule {g nD m r c1 c2 x} (h : abiByTables g nD m r c1 c2 = x) : abiCheck g nD m r c1 c2 = x := abi_eq ▸ h
@[kernel_rule] theorem public_rule {g nD m r c1 c2 x} (h : publicByTables g nD m r c1 c2 = x) : abiCheckP g nD m r c1 c2 = x := public_eq ▸ h
@[kernel_rule] theorem inPlaces_rule {c : Contract} {r} (h : c.inPlacesBy = r) : c.inPlaces = r := c.inPlaces_eq.trans h
@[kernel_rule] theorem outPlaces_rule {c : Contract} {n r} (h : c.outPlacesBy n = r) : c.outPlaces n = r := (c.outPlaces_eq n).trans h

/-! ## Well-formed functions, statement by statement -/
section
open NistP.Word Isa.Word

def bodyStep : Nat × List Stmt → Option (Nat × List Stmt)
  | (_, []) => none
  | (i, s :: r) => bif s.atoms.all (·.lt i) then some (i + s.width, r) else none

theorem wfBody_of : ∀ {l i s}, iter bodyStep (List.length l) (i, l) = some s → wfBody i l = true
  | [], _, _, _ => rfl
  | x :: r, i, s, h => by
    simp only [List.length_cons, iter, bodyStep, wfBody] at h ⊢
    cases c : x.atoms.all (·.lt i) <;> rw [c] at h
    · cases h
    · exact wfBody_of (l := r) h

kernelize bodyStep

open Lean Meta in
/-- Applies the theorem if the measure of the second argument is large: compiled code allocates nothing here, so its effort says nothing. -/
unsafe def byLength (thm : Name) (size : Lean.Expr → Lean.Expr) : Handler := fun prove g e => do
  let #[_, l] := e.getAppArgs | return false
  let some (ty, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  unless v.isConstOf ``true do return false
  unless (← isValue l) || plainTerm (← getEnv) l do
    firstArg prove g ty v l (.lam `x (← inferType l) (.app e.appFn! (.bvar 0)) .default)
    return true
  alignConsts l
  let n : Nat := unsafeCast (← evalObj (mkConst ``Nat) (size l))
  if n < 8000 then return false
  let (xs, _, t) ← forallMetaTelescope (← getConstInfo thm).type
  unless ← isDefEq t (← g.getType) do return false
  prove xs.back!.mvarId!
  g.assign (← instantiateMVars (mkAppN (mkConst thm) xs))
  return true

open Lean in
unsafe def bodyLength : Handler := byLength ``wfBody_of (mkApp2 (mkConst ``List.length [0]) (mkConst ``Stmt))

initialize handlers.modify (·.insert ``wfBody (unsafe bodyLength))
end

end NistP.Kernel
