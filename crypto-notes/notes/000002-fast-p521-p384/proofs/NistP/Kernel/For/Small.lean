import NistP.Kernel.All
import NistP.Small.Check.Net
import NistP.Small.Check.Plan
import NistP.Small.Check.Overlap
import NistP.Small.Check.Judge
import NistP.Small.Check.Refs
import NistP.Small.Check.Split
import NistP.Small.Check.X86Call
import NistP.Small.Check.Early
import NistP.Small.Check.Wipe
import NistP.Small.Check.Lag
import NistP.Kernel.Written
import Isa.A64.Sem
import NistP.Word.Covers
/-! # The checkers of the C and Rust implementations in the form of loops -/
namespace NistP.Kernel.Small
open Isa.Kernel
open NistP.Small NistP.SmallBase.Trace Isa

def bodyStep (look : SmallBase.Trace.Atom → Option Nat) (back : Nat → Option SmallBase.Trace.Atom) (le : Nat → Nat → Bool) (means : Nat → List Lane) (base : Nat → Nat) :
    List Stmt × Nat × Net → Option (List Stmt × Nat × Net)
  | ([], _, _) => none
  | (a :: r, i, s) => (s.stmt look back le means base i a).map fun t => (r, i + a.width, t)

theorem iter_body {look back le means base} : ∀ {l i s x}, iter (bodyStep look back le means base) l.length (l, i, s) = some x →
    Net.body look back le means base l i s = some x.2.2
  | [], _, _, _, h => by cases h; rfl
  | a :: r, i, s, x, h => by
    simp only [List.length_cons, iter, bodyStep, Net.body] at h ⊢
    cases e : s.stmt look back le means base i a <;> rw [e] at h
    · cases h
    · exact iter_body h

@[kernel_rule] theorem body_rule {look back le means base l i s x r} (h : iter (bodyStep look back le means base) l.length (l, i, s) = some x)
    (k : some x.2.2 = r) : Net.body (m := Option) look back le means base l i s = r := k ▸ iter_body h

def foldStep {α β : Type} (f : β → α → β) : List α × β → Option (List α × β)
  | ([], _) => none
  | (a :: r, b) => some (r, f b a)

theorem iter_fold {α β : Type} {f : β → α → β} : ∀ {l b x}, iter (foldStep f) l.length (l, b) = some x → l.foldl f b = x.2
  | [], _, _, h => by cases h; rfl
  | _ :: r, _, _, h => iter_fold (l := r) h

@[kernel_rule] theorem foldl_rule {α β : Type} {f : β → α → β} {l b x r} (h : iter (foldStep f) l.length (l, b) = some x) (k : x.2 = r) :
    l.foldl f b = r := k ▸ iter_fold h

open SmallBase in
def turnStep {α : Type} (A : Ops α) : Turn α × α × List (α × α) → Option (Turn α × α × List (α × α))
  | (s, m, t :: r) => some (A.turn s m t (A.nth r 0).1, t.2, r)
  | _ => none

theorem iter_turns {α : Type} {A : SmallBase.Ops α} : ∀ {l s m x}, iter (turnStep A) l.length (s, m, l) = some x → A.turns s m l = (x.1, x.2.1)
  | [], _, _, _, h => by cases h; rfl
  | _ :: r, _, _, _, h => iter_turns (l := r) h

@[kernel_rule] theorem turns_rule {α : Type} {A : SmallBase.Ops α} {l s m x r} (h : iter (turnStep A) l.length (s, m, l) = some x) (k : (x.1, x.2.1) = r) :
    A.turns s m l = r := k ▸ iter_turns h

def eachStep {α β : Type} (f : α → Option β) : List α × List β → Option (List α × List β)
  | ([], _) => none
  | (a :: r, b) => (f a).map fun y => (r, y :: b)

theorem iter_each {α β : Type} {f : α → Option β} : ∀ {l b x}, iter (eachStep f) l.length (l, b) = some x →
    ∃ y, each f l = some y ∧ x.2.reverse = b.reverse ++ y
  | [], _, _, h => by cases h; exact ⟨[], rfl, by simp⟩
  | a :: r, b, x, h => by
    simp only [List.length_cons, iter, eachStep, each] at h ⊢
    cases e : f a <;> rw [e] at h
    · cases h
    · rename_i v
      obtain ⟨y, h1, h2⟩ := iter_each h
      exact ⟨v :: y, by simp [h1], by simpa using h2⟩

@[kernel_rule] theorem each_rule {α β : Type} {f : α → Option β} {l x r} (h : iter (eachStep f) l.length (l, []) = some x) (k : some x.2.reverse = r) :
    each f l = r := by
  obtain ⟨y, h1, h2⟩ := iter_each h
  rw [h1, ← k, h2]; rfl

def unitStep {J : Type} (test : J → Sym.Trie Fn → Fn → Option (List Lane × Fn)) (p : Isa.Core.Program) :
    List (Sym.Job × List Nat × J) × Done → Option (List (Sym.Job × List Nat × J) × Done)
  | ([], _) => none
  | (u :: r, d) => (d.unit test p u).map (r, ·)

theorem iter_units {J : Type} {test : J → _} {p} : ∀ {l d x}, iter (unitStep test p) l.length (l, d) = some x → Done.units test p l d = some x.2
  | [], _, _, h => by cases h; rfl
  | u :: r, d, x, h => by
    simp only [List.length_cons, iter, unitStep, Done.units] at h ⊢
    cases e : d.unit test p u <;> rw [e] at h
    · cases h
    · exact iter_units h

@[kernel_rule] theorem units_rule {J : Type} {test : J → _} {p l d x r} (h : iter (unitStep test p) l.length (l, d) = some x) (k : some x.2 = r) :
    Done.units test p l d = r := k ▸ iter_units h

@[kernel_rule] theorem net_rule {look back le means base given f want gs s0 s vs ds r} (g : each (Given.fact look back) given = some gs)
    (a : gs.foldl Net.add ⟨.nil, []⟩ = s0) (b : Net.body (m := Option) look back le means base f.body f.nIn s0 = some s)
    (c : each (s.arg le base (nodesOf f.outs)) want = some vs) (d : each (asData look) vs = some ds) (k : some (RTree.ret s.needs ds) = r) :
    net (m := Option) look back le means base given f want = r := by
  subst a k
  simp only [net, g, b, c, d, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

@[kernel_rule] theorem bind_option {α β : Type} {x : Option α} {f : α → Option β} {r} (h : x.bind f = r) : (x >>= f) = r := h

structure NeedSt where
  l : List Stmt
  i : Nat
  e : Word.SEnv
  b : Sym.Bld
  n : List (Word.Need Sym.SV)

def needStep (call : Word.CallN) : NeedSt → Option NeedSt
  | ⟨[], _, _, _, _⟩ => none
  | ⟨s :: r, i, e, b, n⟩ => let t := Word.needStmt call s i e b n; some ⟨r, i + s.width, t.1, t.2.1, t.2.2⟩

theorem iter_need {call} : ∀ {l i e b n} {s : NeedSt}, iter (needStep call) l.length ⟨l, i, e, b, n⟩ = some s → Word.needBody call l i e b n = (s.e, s.b, s.n)
  | [], _, _, _, _, _, h => by cases h; rfl
  | _ :: _, _, _, _, _, _, h => by simp only [Word.needBody]; exact iter_need h

@[kernel_rule] theorem needBody_rule {call l i e b n s r} (h : iter (needStep call) l.length ⟨l, i, e, b, n⟩ = some s) (k : (s.e, s.b, s.n) = r) :
    Word.needBody call l i e b n = r := (iter_need h).trans k

/-! ## Runs over one state -/

def stepsOf (means : Nat → List Lane) (l : List (Fn × List Small.Arg)) : List Step := l.map fun x => ⟨x.1, means, x.2⟩

abbrev FlowSt := List (Fn × List Small.Arg) × Nat × List Fact × List (String × List DT) × List DT

def flowStep (A : Atoms) (le : Nat → Nat → Bool) (tag : Nat → Nat → Nat) (carry : List Small.Arg) (means : Nat → List Lane) : FlowSt → Option FlowSt
  | ([], _) => none
  | (a :: r, j, gs, needs, out) =>
    (Net.through A.look A.back le means (tag j) gs needs a.1).bind fun s =>
      let y := nodesOf (a.1.outs.drop 1)
      (each (s.arg le (tag j) y) a.2).bind fun vs => (each (asData A.look) vs).bind fun ds =>
        some (r, j + 1, carry.filterMap fun c => (s.arg le (tag j) y c).bind (carried c), s.needs, out ++ ds)

theorem iter_flow {A : Atoms} {le tag carry means} : ∀ {l j gs needs out x}, iter (flowStep A le tag carry means) l.length (l, j, gs, needs, out) = some x →
    ∃ t, flow A.look A.back le tag carry (stepsOf means l) j gs needs = some t ∧ x.2.2.2 = (t.1, out ++ t.2)
  | [], _, _, _, _, _, h => by cases h; exact ⟨_, rfl, by simp⟩
  | a :: r, j, gs, needs, out, x, h => by
    simp only [List.length_cons, iter] at h
    split at h
    case h_2 => cases h
    rename_i t e
    simp only [flowStep, Option.bind_eq_some_iff, Option.some.injEq] at e
    obtain ⟨s, es, vs, ev, ds, ed, rfl⟩ := e
    obtain ⟨t, et, k⟩ := iter_flow h
    refine ⟨(t.1, ds ++ t.2), ?_, by rw [k, List.append_assoc]⟩
    unfold stepsOf at et
    simp only [stepsOf, List.map_cons, flow, es, ev, ed, et, Option.bind_eq_bind, Option.bind_some, Option.pure_def]

@[kernel_rule] theorem flowCheck_rule {le base k given carry means l free expected A gs x}
    (_ : Hint (atomsOf fun look back => flowTree look back le base given carry (stepsOf means l)) A)
    (a : (l.all (fun a => wfBody a.1.nIn a.1.body && k ≤ a.1.nIn) && given.all (fun g => g.below k && g.input < base) && carry.all (·.under k) && A.ordered) = true)
    (g : each (Given.fact A.look A.back) given = some gs)
    (h : iter (flowStep A le (fun j i => base + (j + l.length * i)) carry means) l.length (l, 0, gs, [], []) = some x)
    (f : SmallBase.Trace.fits free [] (expected A.sig) (.ret x.2.2.2.1 x.2.2.2.2) = true) : flowCheck le base k given carry (stepsOf means l) free expected = true := by
  refine foundOk_of (a := A) ?_
  obtain ⟨t, et, r⟩ := iter_flow h
  rw [r] at f
  have n : (stepsOf means l).length = l.length := List.length_map ..
  simp only [Bool.and_eq_true] at a ⊢
  refine ⟨⟨⟨⟨by simpa [stepsOf] using a.1.1.1, a.1.1.2⟩, a.1.2⟩, a.2⟩, ?_⟩
  simp only [flowTree, g, n, et, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.any_some]
  simpa using f

theorem mapM_steps {α β : Type} {f : α → Option β} {g : β → Fn} {w : α → List Small.Arg} {means} : ∀ {l : List α} {r}, each (fun x => (f x).map fun y => (g y, w x)) l = some r →
    l.mapM (fun x => (f x).map fun y => (⟨g y, means, w x⟩ : Step)) = some (stepsOf means r)
  | [], _, h => by cases h; rfl
  | a :: l, r, h => by
    simp only [each, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, ⟨y, e, rfl⟩, t, et, rfl⟩ := h
    simp [e, mapM_steps et, stepsOf]

theorem take_steps {means l} : (stepsOf means l).take 1 = stepsOf means (l.take 1) := by simp [stepsOf, List.map_take]

/-! ## Runs in two parts -/
section
open Isa.Sym Isa.Core Isa.X86

/-- From the state `r0`, after `n` steps the state is `r`. -/
def From (code : Trie Instr) (p : Program) (j : Job) (r0 : Raw) (n : Nat) (r : Raw) : Prop :=
  ∃ h0 h, runG { j.cfg p with code } n (r0.st h0) r0.guard = some (r.st h, r.guard)

theorem From.ok {code p j r0 n r} (H : From code p j r0 n r) : r.Ok := H.2.1

theorem From.step {code ms p j r0 n m r r'} (hm : ms = Trie.meanings code) (H : From code p j r0 n r)
    (e : runTM.k.c code ms p j m r H.ok = some r') : From code p j r0 (n + m) r' := by
  rw [runTM.k.c_eq, runTM.k_eq, runTM_eq hm] at e
  obtain ⟨h0, h, H⟩ := H
  unfold runT at e
  split at e
  · rename_i S k
    cases e
    obtain ⟨h', hS⟩ := S.1.raw_st S.2
    exact ⟨h0, h', by rw [runG_add, H, ← hS]; exact k⟩
  · cases e

def first (j : Job) (out : Nat) : Job := { j with regions := apartFrom [out] j.regions, pre := j.pre.filter (!inBase [out] ·) }
def second (j : Job) (ins : List Nat) : Job := { j with regions := apartFrom ins j.regions }
def between (j : Job) (out : Nat) (r : Raw) : Option Raw :=
  if (r.mem.cells.get out).isNone then (declare j.nArg (j.pre.filter (inBase [out])) r.mem).map fun mem => { r with mem } else none
def last (p : Program) (j : Job) (out : Nat) (ins : List Nat) (r : Raw) (h : r.Ok) : Option (Contract × Fn) :=
  match j.finish (r.st h) (r.guard.hide (r.st h)) with
  | some x => if j.regions.all (fun r => Nat.ble p.data.length r.base && (!r.w || !ins.contains r.base)) && !ins.contains out &&
      small p x.1 && x.1.post.all (!inBase ins ·) then some x else none
  | none => none

kernelize between
kernelize last

theorem From.start {code data p j a out n r1 r0} (b : Job) (H : Sym.Reach code data p a n r1) (e : between.k j out r1 = some r0) : From code p b r0 0 r0 := by
  rw [between.k_eq] at e
  unfold between at e
  split at e
  · obtain ⟨mem, -, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨H.ok, H.ok, rfl⟩
  · cases e

theorem check2_of {code data p j out ins n m a b r1 r0 r2 x} (hc : code = Trie.ofList p.code) (hd : data = SMem.init p.data)
    (ha : first j out = a) (hb : second j ins = b) (H : Sym.Reach code data p a n r1) (e : between.k j out r1 = some r0) (K : From code p b r0 m r2)
    (f : last.k p j out ins r2 K.ok = some x) : check2 p j out ins n m = some x := by
  subst hc hd ha hb
  rw [between.k_eq] at e; rw [last.k_eq] at f
  obtain ⟨h1, H⟩ := H
  obtain ⟨h0, h2, K⟩ := K
  unfold between at e
  split at e
  case isFalse => cases e
  rename_i free
  obtain ⟨mem, em, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨S, s, H⟩ := Option.bind_eq_some_iff.1 H
  have s' : (first j out).init p = some S := by
    unfold startS at s
    split at s
    · exact s
    · cases s
  unfold last at f
  split at f
  case h_2 => cases f
  rename_i y ey
  split at f
  case isFalse => cases f
  rename_i k
  cases f
  simp only [Bool.and_eq_true] at k
  unfold first at s' H
  unfold second at K
  have em : declare j.nArg (j.pre.filter (inBase [out])) (r1.st h1).mem = some mem := em
  have free : ((r1.st h1).mem.cells.get out).isNone = true := free
  simp only [check2, s', Option.bind_eq_bind, Option.bind_some]
  erw [H]
  simp only [Option.bind_some, em]
  erw [K]
  simp only [Option.bind_some]
  erw [ey]
  simp only [Option.bind_some, k, free, Bool.and_self, ite_true]

open Lean Meta in
unsafe def twoHandler : Handler := fun prove g e => do
  let args := e.getAppArgs
  let #[p, j, out, ins, n, m] := args | return false
  let some (ty, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  let some pn := p.constName? | return false
  for i in [1:6] do
    unless ← isValue args[i]! do
      firstArg prove g ty v args[i]! (.lam `x (← inferType args[i]!) (mkAppN e.getAppFn (args.set! i (.bvar 0))) .default)
      return true
  let write (t : Name) (o : Obj) : M Lean.Expr := do addValue (← freshName "result") (mkConst t) (← quoteValue (mkConst t) o).1 o
  let (o, cost) ← costOf ty e
  let some (c, f) := (unsafeCast o : Option (Contract × Fn)) | return false
  if v.hasMVar then
    unless ← isDefEq v (← checkIs p j (← write ``Contract (unsafeCast c)) (← write ``Fn (unsafeCast f))).appArg! do return false
  let v ← instantiateMVars v
  if let some (_, leave) ← planning.get then g.assign (← leave (← mkEq e v) cost); return true
  programTables pn
  let (pv, code) ← programOf pn
  let nat (x : Lean.Expr) : M Nat := do return unsafeCast (← evalObj (mkConst ``Nat) x)
  let J ← jobOf j
  let (ov, nv, mv) := (← nat out, ← nat n, ← nat m)
  let iv : List Nat := unsafeCast (← evalObj (← inferType ins) ins)
  let (A, B) := (first J ov, second J iv)
  let (a, b) := (← write ``Job (unsafeCast A), ← write ``Job (unsafeCast B))
  let (tr, mem) := (mkConst (pn ++ `trie), mkConst (pn ++ `mem))
  let ctx := #[tr, mem, p, a]
  let some s := startT (unsafeCast (← constValue (pn ++ `mem))) pv A | return false
  let se ← rawState s
  let H ← addThm (reachE ctx 0 se) (mkAppN (mkConst ``Sym.Reach.startK) (ctx ++ #[se, reflRaw se]))
  let (r1, H) ← proveRun pn ctx A 0 se H s nv none
  let some r0v := between J ov (unsafeCast (← constValue r1.constName!)) | return false
  let r0 ← rawState r0v
  let mid ← addThm (← mkEq (mkApp3 (mkConst ``between.k) j out r1) (reflRaw r0).appArg!) (reflRaw r0)
  let from' (k : Nat) (r : Lean.Expr) := mkAppN (mkConst ``From) #[tr, p, b, r0, mkRawNatLit k, r]
  let mut K ← addThm (from' 0 r0) (mkAppN (mkConst ``From.start) #[tr, mem, p, j, a, out, mkRawNatLit nv, r1, r0, b, H, mid])
  let cfg : Cfg := { B.cfg pv with code }
  let mut (r, re, k, ratio) := (r0v, r0, 0, 400)
  while k < mv do
    let some (d, cost, r') ← stepsUpTo cfg (mv - k) (8000000 / ratio) r | throwError "a step after {k} fails"
    let re' ← rawState r'
    let piece := addThm (from' (k + d) re') (mkAppN (mkConst ``From.step) #[tr, mkConst (pn ++ `sems), p, b, r0, mkRawNatLit k, mkRawNatLit d, re, re',
      mkConst (pn ++ `sems_eq), K, reflRaw re'])
    let some t ← if d ≤ 1 then some <$> piece else bounded piece | ratio := max (4 * ratio) (16000000 / cost); continue
    K := t; r := r'; re := re'; k := k + d
    ratio := max (ratio / 4) ((← kernelCost.swap 0) / cost) + 1
  let (n', m') := (mkRawNatLit nv, mkRawNatLit mv)
  g.assign (← addThm (← mkEq e v) (mkAppN (mkConst ``check2_of) #[tr, mem, p, j, out, ins, n', m', a, b, r1, r0, re, v.appArg!, mkConst (pn ++ `trie_eq), mkConst (pn ++ `mem_eq),
    ← byRfl (mkApp2 (mkConst ``first) j out) a, ← byRfl (mkApp2 (mkConst ``second) j ins) b, H, mid, K, ← mkEqRefl v]))
  return true

initialize handlers.modify (·.insert ``check2 (unsafe twoHandler))
end

end NistP.Kernel.Small
