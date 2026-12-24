import NistP.Kernel.Runs
import NistP.Machine.Safe.ShortSound
import Mathlib.Data.Nat.ModEq
import Isa.Kernel.Rest
import NistP.Kernel.Ours
import NistP.Entries.Shape
/-! # The checker of safety, in pieces for the kernel -/
namespace NistP.Kernel
open Isa.Kernel
open Lean Meta Isa Isa.Sym Isa.Core Isa.X86

def mapT {α β : Type} (f : α → β) : Trie α → Trie β
  | .nil => .nil
  | .node v l r => .node (v.map f) (mapT f l) (mapT f r)

theorem mapT_path {α β : Type} (f : α → β) (x : Option α) : ∀ n k, mapT f (Trie.pathC x n k) = Trie.pathC (x.map f) n k
  | 0, _ => rfl
  | n + 1, k => by
    simp only [Trie.pathC]
    cases Nat.beq k 1 <;> cases Nat.beq (Nat.land k 1) 0 <;> simp [mapT, mapT_path f x n]

theorem mapT_set {α β : Type} (f : α → β) (x : Option α) : ∀ (t : Trie α) k, mapT f (Trie.setC x t k) = Trie.setC (x.map f) (mapT f t) k
  | .nil, k => mapT_path f x k k
  | .node v l r, k => by
    simp only [Trie.setC, mapT]
    cases Nat.beq k 1 <;> cases Nat.beq (Nat.land k 1) 0 <;> simp [mapT, mapT_set f x]

theorem mapT_list {α β : Type} (f : α → β) : ∀ (l : List α) (t : Trie α) k, mapT f (Trie.setList t k l) = Trie.setList (mapT f t) k (l.map f)
  | [], _, _ => rfl
  | a :: l, t, k => by
    simp only [Trie.setList, List.map, mapT_list f l, Trie.set, Trie.setR_eq, mapT_set]; rfl

/-- The meanings of the instructions `t`, read in the table `ms`. -/
def thunked : Trie Instr → Trie (Mn × Micro) → Trie (Thunk (Option Micro))
  | .nil, _ => .nil
  | .node v l r, ms => .node (v.map fun _ => Thunk.mk fun _ => ms.val.map (·.2)) (thunked l ms.left) (thunked r ms.right)

theorem thunked_eq : ∀ t : Trie Instr, thunked t t.meanings = mapT (fun i => Thunk.mk fun _ => sem i) t
  | .nil => rfl
  | .node v l r => by
    simp only [thunked, Trie.meanings, Trie.left, Trie.right, Trie.val, mapT, thunked_eq]
    cases v with
    | none => rfl
    | some i => simp only [Option.map_some, Option.bind_some, meaning]; cases sem i <;> rfl

theorem tables_eq {p : Program} {code ms c n d} (hc : code = Trie.ofList p.code) (hm : ms = code.meanings) (h0 : (default : Contract) = c)
    (hn : p.data.length = n) (hd : Trie.ofList (p.data.map fun d => (d.size, Trie.ofList d.words)) = d) :
    Safe.tables p = ⟨p, c, n, code, thunked code ms, d, [], [], .nil, []⟩ := by
  subst hm hc h0 hn hd
  rw [thunked_eq, Trie.ofList, mapT_list]; rfl

/-- The part of the checker's tables that depends on the program alone, from the program's tables. -/
unsafe def tablesHandler : Handler := fun prove g e => do
  let #[p] := e.getAppArgs | return false
  let some pn := p.constName? | return false
  unless (← getEnv).contains (pn ++ `sems_eq) do return false
  let some (ty, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  unless v.isMVar do return false
  let (xs, _, t) ← forallMetaTelescope (← getConstInfo ``tables_eq).type
  xs[0]!.mvarId!.assign p
  xs[1]!.mvarId!.assign (mkConst (pn ++ `trie)); xs[2]!.mvarId!.assign (mkConst (pn ++ `sems))
  xs[6]!.mvarId!.assign (mkConst (pn ++ `trie_eq)); xs[7]!.mvarId!.assign (mkConst (pn ++ `sems_eq))
  for i in [8, 9, 10] do prove xs[i]!.mvarId!
  let r ← instantiateMVars t.appArg!
  let c ← addValue (← freshName "tables") ty r (← unquote r)
  v.mvarId!.assign c
  g.assign (← addThm (← mkEq e c) (← instantiateMVars (mkAppN (mkConst ``tables_eq) xs)))
  return true

initialize
  handlers.modify (·.insert ``Safe.tables (unsafe tablesHandler))
  valueHeads.modify (·.insert ``thunked)

@[kernel_rule] theorem checkAll_rule {p done l t} (a : Safe.tables p = t) (h : Safe.checkAllWith t done l = true) :
    Safe.checkAll p done l = true := by subst a; exact h

@[kernel_rule] theorem safeCheck_rule {p j t} (a : Safe.tables p = t) (h : Safe.checkWith t j = true) :
    Safe.check p j = true := by subst a; exact h

def jobStep (t : Safe.Cfg) : List Safe.Sum × List Safe.Job → Option (List Safe.Sum × List Safe.Job)
  | (_, []) => none
  | (done, j :: r) => bif j.sums.all (done.contains ·) && Safe.checkWith t j then some (j.u :: done, r) else none

theorem iter_jobs {t} : ∀ {l done s}, iter (jobStep t) l.length (done, l) = some s → Safe.checkAllWith t done l = true
  | [], _, _, _ => rfl
  | j :: r, done, s, h => by
    simp only [List.length_cons, iter, jobStep, Safe.checkAllWith] at h ⊢
    cases c : j.sums.all (done.contains ·) && Safe.checkWith t j <;> rw [c] at h
    · cases h
    · exact iter_jobs h

@[kernel_rule] theorem checkAllWith_rule {t done l s} (h : iter (jobStep t) l.length (done, l) = some s) :
    Safe.checkAllWith t done l = true := iter_jobs h

theorem allFrom_of {α : Type} {f : Nat → α → Bool} : ∀ {l : List α} {i}, (∀ k x, l[k]? = some x → f (i + k) x = true) →
    Safe.allFrom f i l = true
  | [], _, _ => rfl
  | x :: l, i, h => by
    rw [Safe.allFrom, show f i x = true from h 0 x rfl, Bool.true_and]
    exact allFrom_of fun k y hy => by rw [Nat.add_right_comm i]; exact h (k + 1) y hy

@[kernel_rule] theorem allFrom_rule {α : Type} {f : Nat → α → Bool} {l i s} (h : iter (idxStep f) l.length (l, i) = some s) :
    Safe.allFrom f i l = true := allFrom_of (iter_idx h)

@[kernel_rule] theorem idxStep_rule {α : Type} {p : Nat → α → Bool} {s : List α × Nat} {x i r t} (a : s.1.head? = some x) (b : s.2 = i)
    (h : p i x = true) (c : s.1.tail = r) (e : some (r, Nat.succ i) = t) : idxStep p s = t := by
  obtain ⟨_ | ⟨y, l⟩, k⟩ := s
  · cases a
  · cases a; subst b c; simpa [idxStep, h] using e

theorem checkWith_short {t j j'} (e : Safe.Job.full j' = j) (h : Safe.checkShort t j' = true) : Safe.checkWith t j = true :=
  e ▸ Safe.checkWith_full h

/-- A job whose contracts list their cells in the order of `Job.full` is checked without these lists. -/
unsafe def shortHandler : Handler := fun prove g e => do
  let #[t, j] := e.getAppArgs | return false
  let some (_, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  unless v.isConstOf ``true && (← isValue j) do return false
  let ty := mkConst ``Safe.Job
  alignConsts j
  let J : Safe.Job := unsafeCast (← evalObj ty j)
  let J' := J.short
  unless J'.full.u == J.u && J'.full.sums == J.sums && (J'.u != J.u || J'.sums != J.sums) do return false
  let j' ← addValue (← freshName "job") ty (← quoteValue ty (unsafeCast J')).1 (unsafeCast J')
  let a ← addThm (← mkEq (mkApp (mkConst ``Safe.Job.full) j') j) (← mkEqRefl j)
  let h ← mkFreshExprMVar (← mkEq (mkApp2 (mkConst ``Safe.checkShort) t j') v)
  prove h.mvarId!
  g.assign (mkApp5 (mkConst ``checkWith_short) t j j' a (← instantiateMVars h))
  return true

initialize handlers.modify (·.insert ``Safe.checkWith (unsafe shortHandler))

def oneA (g : Safe.Cfg) (S : Safe.St) : Option Safe.St :=
  match Safe.stepA g S with
  | some [S'] => some S'
  | _ => none

theorem iter_oneA {g m} : ∀ {k S S'}, iter (oneA g) k S = some S' → Safe.runA g (m + k) S = Safe.runA g m S'
  | 0, _, _, h => by cases h; rfl
  | k + 1, S, S', h => by
    rw [iter] at h
    cases e : oneA g S with
    | none => rw [e] at h; cases h
    | some T =>
      rw [e] at h
      have f : Safe.stepA g S = some [T] := by
        unfold oneA at e
        split at e
        · rename_i U f; cases e; exact f
        · cases e
      rw [← Nat.add_assoc, Safe.runA, f]
      exact iter_oneA h

theorem runA_steps {g m k n S S' r} (e : m + k = n) (a : iter (oneA g) k S = some S') (b : Safe.runA g m S' = r) : Safe.runA g n S = r :=
  e ▸ (iter_oneA a).trans b

def singles (g : Safe.Cfg) : Nat → Safe.St → Nat → Nat
  | 0, _, k => k
  | n + 1, S, k => match oneA g S with | some S' => singles g n S' (k + 1) | none => k

/-- The steps with one outcome as a loop. -/
unsafe def runAHandler : Handler := fun prove g e => do
  let #[c, n, s] := e.getAppArgs | return false
  let nat := mkConst ``Nat
  let (o, cost) ← costOf nat (mkApp4 (mkConst ``singles) c n s (mkRawNatLit 0))
  let k : Nat := unsafeCast o
  if k < 2 || cost < kernel.budget.get (← getOptions) then return false
  let total : Nat := unsafeCast (← evalObj nat n)
  let some (_, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  let s' ← mkFreshExprMVar (mkConst ``Safe.St)
  let a ← mkFreshExprMVar (← mkEq (mkApp4 (mkConst ``iter) (mkConst ``Safe.St) (mkApp (mkConst ``oneA) c) (mkRawNatLit k) s) (← mkAppM ``some #[s']))
  prove a.mvarId!
  let b ← mkFreshExprMVar (← mkEq (mkApp3 (mkConst ``Safe.runA) c (mkRawNatLit (total - k)) (← instantiateMVars s')) v)
  prove b.mvarId!
  g.assign (mkAppN (mkConst ``runA_steps) #[c, mkRawNatLit (total - k), mkRawNatLit k, n, s, s', v, ← byRfl (← mkAdd (mkRawNatLit (total - k)) (mkRawNatLit k)) n, a, b])
  return true

initialize handlers.modify (·.insert ``Safe.runA (unsafe runAHandler))

kernelize oneA

/-! ## The first state of a job, from the program's table of its memory -/

def initWith (m : SMem) (j : Job) : Option St :=
  match initPre j.nArg j.pre Trie.empty m with
  | none => none
  | some (regs, m) => some ⟨regs, m, .code j.entry, Bld.init j.nArg j.want, [], j.path⟩

theorem init_with {p : Program} {j m r} (a : m = SMem.init p.data) (h : initWith m j = r) : Job.init p j = r := by subst a; exact h

unsafe def initHandler : Handler := fun prove g e => do
  let #[p, j] := e.getAppArgs | return false
  let some pn := p.constName? | return false
  unless (← getEnv).contains (pn ++ `mem_eq) do return false
  let some (_, _, v) := (← instantiateMVars (← g.getType)).eq? | return false
  let m := mkConst (pn ++ `mem)
  let h ← mkFreshExprMVar (← mkEq (mkApp2 (mkConst ``initWith) m j) v)
  prove h.mvarId!
  g.assign (mkAppN (mkConst ``init_with) #[p, j, m, v, mkConst (pn ++ `mem_eq), h])
  return true

initialize handlers.modify (·.insert ``Job.init (unsafe initHandler))

kernelize initWith

/-! ## Postconditions compared by tables -/

theorem contains_by (l : List (Place × Val)) (e : Place × Val) : ((placeTable l).get e.1 == some e.2 || l.contains e) = l.contains e := by
  rw [get_placeTable]
  cases h : l.lookup e.1 == some e.2
  · rfl
  · obtain ⟨a, b, rfl, -⟩ := List.lookup_eq_some_iff.1 (beq_iff_eq.1 h); simp

theorem any_by (l : List (Place × Val)) (P : Place) : ((placeTable l).get P).isSome = l.any (·.1 == P) := by
  rw [get_placeTable]
  induction l with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨Q, v⟩ := a
    rw [List.lookup_cons, List.any_cons, ← ih, BEq.comm (a := Q)]
    cases P == Q <;> rfl

def coarserT (c : Contract) (post' : List (Place × Val)) : Bool :=
  post'.all (fun e => e.2 == .any || ((placeTable c.post).get e.1 == some e.2 || c.post.contains e)) &&
    c.post.all fun e => ((placeTable post').get e.1).isSome

def restatesT (c : Contract) (post : List (Place × Val)) : Bool :=
  post.all (fun e => e.2 == .any || !((placeTable c.post).get e.1).isSome && ((e.1 matches .reg _) && Entries.fixed e.2 && c.pre.contains e) ||
      ((placeTable c.post).get e.1 == some e.2 || c.post.contains e)) &&
    c.post.all fun e => ((placeTable post).get e.1).isSome || ((e.1 matches .reg _) && Entries.fixed e.2 && c.pre.contains e)

theorem coarserT_eq : coarserT = Contract.coarser := by
  funext c p; simp only [coarserT, Contract.coarser, contains_by, any_by]

theorem restatesT_eq : restatesT = Entries.restates := by
  funext c p
  simp only [restatesT, Entries.restates, contains_by, any_by]
  congr 2; funext e
  have : c.post.all (·.1 != e.1) = !c.post.any (·.1 == e.1) := by rw [List.not_any_eq_all_not]; rfl
  rw [this]
  cases e.2 == .any <;> cases c.post.contains e <;> cases c.post.any (·.1 == e.1) <;> simp <;> rfl

kernelize coarserT
kernelize restatesT
noncomputable def _root_.Isa.Contract.coarser.k := coarserT.k
theorem _root_.Isa.Contract.coarser.k_eq : Contract.coarser.k = Contract.coarser := coarserT.k_eq.trans coarserT_eq
noncomputable def _root_.NistP.Entries.restates.k := restatesT.k
theorem _root_.NistP.Entries.restates.k_eq : Entries.restates.k = Entries.restates := restatesT.k_eq.trans restatesT_eq

@[kernel_rule] theorem coarser_rule {c p r} (h : coarserT c p = r) : Contract.coarser c p = r := coarserT_eq ▸ h
@[kernel_rule] theorem restates_rule {c p r} (h : restatesT c p = r) : Entries.restates c p = r := restatesT_eq ▸ h

/-! ## Rows of table lookups -/
section
open NistP.Word.Rows

def rowStep (f : Fn) (T : Trie Stmt) (heads : Trie Unit) (lo fuel : Nat) (outs : Nat → List Nat) (bits : Nat → List Word.Bits)
    (vals : Nat → List Nat) (g : Nat → Nat → Fn) : Nat × List Middle × List Tail → Option (Nat × List Middle × List Tail)
  | (0, _) => none
  | (i + 1, Ms, Cs) =>
    match rowBy f T heads lo fuel (outs i) (bits i) (vals i) (g i) Ms Cs with
    | none => none
    | some r => some (i, r.1, r.2)

theorem iter_rows {f T heads lo fuel outs bits vals g} : ∀ {n Ms Cs s},
    iter (rowStep f T heads lo fuel outs bits vals g) n (n, Ms, Cs) = some s → rowsFrom f T heads lo fuel outs bits vals g n Ms Cs = true
  | 0, _, _, _, _ => rfl
  | n + 1, Ms, Cs, s, h => by
    simp only [iter, rowStep, rowsFrom] at h ⊢
    cases c : rowBy f T heads lo fuel (outs n) (bits n) (vals n) (g n) Ms Cs <;> rw [c] at h
    · cases h
    · exact iter_rows h

@[kernel_rule] theorem rowsFrom_rule {f T heads lo fuel outs bits vals g n Ms Cs s}
    (h : iter (rowStep f T heads lo fuel outs bits vals g) n (n, Ms, Cs) = some s) :
    rowsFrom f T heads lo fuel outs bits vals g n Ms Cs = true := iter_rows h

kernelize rowStep
end

kernelize thunked
kernelize jobStep
kernelize Safe.checkShort

end NistP.Kernel
