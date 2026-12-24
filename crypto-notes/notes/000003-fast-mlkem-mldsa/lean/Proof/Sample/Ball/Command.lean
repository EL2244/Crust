import Proof.Top.Kernels
import Proof.Sample.Ball.Find
import Proof.Sample.Ball.Sound
import Proof.Sample.Ball.Acts
import Proof.Sample.Command
import Proof.Routine.Later
/-! # `challenge_find N p "symbol" a64` finds the certificate for `N.draws : Challenges p "symbol" a64`, and `challenge_end` proves it and `N.acts` -/
namespace PQ.Sample.Ball
open Isa Isa.Core X86 Sym Lean Elab Command Meta

local instance (priority := high) : ToExpr Nat := ⟨mkRawNatLit, mkConst ``Nat⟩
local instance (priority := high) : ToExpr W := ⟨Isa.Word.wordExpr, mkApp (mkConst ``BitVec) (mkRawNatLit 64)⟩
local instance {α : Type} [ToExpr α] : ToExpr (Trie α) := ⟨trieE (toTypeExpr α) fun _ => toExpr, mkApp (mkConst ``Trie) (toTypeExpr α)⟩

/-- The ways from a cut, as data. -/
structure View where
  runs : List Run
  defs : Trie Stmt
  bases : Trie (Nat × W)

def viewOf (c : Cfg) (m : SMem) (cut : Cut) (ins : List Loc) (pl : Plan) : Option View :=
  match explore c m pl (cut.run ins) (Bld.init ins.length) with
  | some (Rs, B) =>
    if plainBody B.rev && wfBody ins.length B.body && ins.all (Nat.blt · Loc.count) && cut.fixed.all (Nat.blt ·.1 Loc.count) then
      some ⟨Rs, defsOf B.rev, based ⟨c, m, defsOf B.rev⟩ (B.rev.reverse.map (·.1)) .nil⟩
    else none
  | none => none

deriving instance ToExpr for View
deriving instance ToExpr for Regs
deriving instance ToExpr for Cut

/-- The checks, named so that the kernel evaluates a function on data. -/
inductive Job where
  | call (len tau : Nat) (loop : Cut)
  | over (ids : List Nat)
  | turns (tau : Nat) (last : Cut) (conds shared : List Nat) (cones : List (List Nat)) (from_ n : Nat)
  | last (offs shared : List Nat)
  | entries (offs shared : List Nat) (cones : List (List Nat)) (from_ : Nat)
  | seen (ids : List Nat)

def Job.test (a : Bool) (r : Regs) (cut : Cut) (ins : List Loc) : Job → At → Bool
  | .call len tau loop => callOk ⟨a, len, tau⟩ r loop
  | .over ids => endOk ids
  | .turns tau fin conds shared cones from_ n => Ball.turns tau r cut fin conds shared cones from_ n
  | .last offs shared => lastOk r offs shared
  | .entries offs shared cones from_ => entriesOk r offs shared cones from_
  | .seen ids => opens ins.length ids (r.all a)

def job (a : Bool) (c : Cfg) (m : SMem) (r : Regs) (cut : Cut) (ins : List Loc) (V : View) (j : Job) : Bool :=
  V.runs.all fun R => j.test a r cut ins ⟨a, ⟨c, m, V.defs⟩, V.bases, R⟩

set_option maxRecDepth 100000
kernelize viewOf
kernelize job

theorem job_ways {p : Program} {code m} (hc : code = Trie.ofList p.code) (hm : m = SMem.init p.data) (a r cut ins pl V j)
    (v : some V = viewOf.k (cfgOf p code) m cut ins pl) (e : job.k a (cfgOf p code) m r cut ins V j = true) :
    Ways p a cut ins pl (j.test a r cut ins) = true := by
  subst hc hm
  rw [job.k_eq] at e
  rw [viewOf.k_eq] at v
  unfold viewOf at v
  unfold Ways ways
  split at v
  · rename_i Rs B x
    split at v
    · rename_i k
      cases v
      simp only [x, k, Bool.true_and]; exact e
    · cases v
  · cases v

elab "challenge_find " N:ident p:ident s:str a:term:max : command => do
  let N := (← getCurrNamespace) ++ N.getId
  liftTermElabM <| withTheReader Core.Context ({ · with maxRecDepth := 1000000, maxHeartbeats := 0 }) do
    let p ← realizeGlobalConstNoOverload p
    let pv ← unsafe evalExpr Program (mkConst ``Program) (mkConst p)
    let av ← unsafe Term.evalTerm Bool (mkConst ``Bool) a
    let e ← entryOf p s.getString
    let F ← ofExcept (find av pv e (← entryOf p s!"L{s.getString}_next"))
    let (ae, pe) := (toExpr av, mkConst p)
    let r ← addPlain (N ++ `regs) (mkConst ``Regs) (toExpr F.r)
    let last ← addPlain (N ++ `last) (mkConst ``Cut) (toExpr F.last)
    let all := mkApp2 (mkConst ``Regs.all) r ae
    let (c, m) := (mkApp2 (mkConst ``cfgOf) pe (mkConst (p ++ `trie)), mkConst (p ++ `mem))
    let see (nm : String) (cv : Cut) (iv : List Loc) (pv' : Plan) (cut ins : Expr) : TermElabM (Expr × Expr) := do
      let some V := viewOf (cfgOf pv (Trie.ofList pv.code)) (SMem.init pv.data) cv iv pv' | throwError "no view"
      let Ve ← define (N ++ Name.mkSimple nm) V
      let e := N ++ Name.mkSimple (nm ++ "_eq")
      addRefl e (toTypeExpr (Option View)) (optE (mkConst ``View) Ve) (mkApp5 (mkConst ``viewOf.k) c m cut ins (toExpr pv'))
      pure (Ve, mkConst e)
    let prove (nm : String) (V : Expr × Expr) (cut ins pl j : Expr) : TermElabM Expr := do
      let name := N ++ Name.mkSimple nm
      let lhs := mkAppN (mkConst ``job.k) #[ae, c, m, r, cut, ins, V.1, j]
      mkAppM ``job_ways #[mkConst (p ++ `trie_eq), mkConst (p ++ `mem_eq), ae, r, cut, ins, pl, V.1, j, V.2, ← later name lhs (mkConst ``Bool.true)]
    let thm (type value : Expr) : TermElabM Expr := mkExpectedTypeHint value type
    let (pl3, offs, sh) := (toExpr F.plan, toExpr F.offs, toExpr F.shared)
    let V3 ← see "lastView" F.last (F.r.all av) F.plan last all
    let c4 ← prove "end" V3 last all pl3 (mkApp2 (mkConst ``Job.last) offs sh)
    let o3 ← prove "endSeen" V3 last all pl3 (mkApp (mkConst ``Job.seen) (toExpr F.ids))
    let mut c5 := mkAppN (mkConst ``EntriesFrom.nil) #[pe, r, ae, last, pl3, offs, sh]
    for k in (List.range 12).reverse do
      let cones := toExpr ((F.cones.drop (5 * k)).take 5)
      let x ← prove s!"entries{k}" V3 last all pl3 (mkApp4 (mkConst ``Job.entries) offs sh cones (natE (5 * k)))
      c5 ← thm (mkAppN (mkConst ``EntriesFrom) #[pe, ae, r, last, pl3, offs, sh, natE (5 * k)])
        (mkAppN (mkConst ``EntriesFrom.cons) #[pe, r, ae, last, pl3, offs, sh, cones, natE (5 * k), x, c5])
    let hn ← thm (← mkEq (← mkAppM ``List.lookup #[toExpr s.getString, mkApp (mkConst ``Program.labels) pe]) (← mkAppM ``some #[natE e]))
      (← mkEqRefl (← mkAppM ``some #[natE e]))
    let mut draws := #[]
    for (l, tau) in F.loops.zip [39, 49, 60] do
      let loop ← addPlain (N ++ Name.mkSimple s!"loop{tau}") (mkConst ``Cut) (toExpr l.cut)
      let cones ← addPlain (N ++ Name.mkSimple s!"cones{tau}") (listT (listT natT)) (toExpr l.cones)
      let shared ← addPlain (N ++ Name.mkSimple s!"shared{tau}") (listT natT) (toExpr l.shared)
      let pl := toExpr l.plan
      let V2 ← see s!"loopView{tau}" l.cut (F.r.all av) l.plan loop all
      let c2 ← prove s!"over{tau}" V2 loop all pl (mkApp (mkConst ``Job.over) (toExpr l.ends))
      let o2 ← prove s!"loopSeen{tau}" V2 loop all pl (mkApp (mkConst ``Job.seen) (toExpr l.ids))
      let mut c3 := mkAppN (mkConst ``TurnsFrom.nil) #[pe, r, ae, natE tau, loop, last, pl]
      let mut i := 256
      while 256 - tau < i do
        let n := min 10 (i - (256 - tau))
        i := i - n
        let x ← prove s!"turns{tau}_{i}" V2 loop all pl (mkAppN (mkConst ``Job.turns) #[natE tau, last, toExpr l.conds, shared, cones, natE i, natE n])
        c3 ← thm (mkAppN (mkConst ``TurnsFrom) #[pe, ae, natE tau, r, loop, last, pl, natE i])
          (mkAppN (mkConst ``TurnsFrom.cons) #[pe, r, ae, natE tau, loop, last, pl, toExpr l.conds, shared, cones, natE i, natE n, x, c3])
      for ((pc, ids), len) in l.calls.zip [136, 272] do
        let g := mkApp3 (mkConst ``Call.mk) ae (natE len) (natE tau)
        let V1 ← see s!"callView{len}_{tau}" (callCut ⟨av, len, tau⟩ e) (callIns ⟨av, len, tau⟩) pc
          (mkApp2 (mkConst ``callCut) g (natE e)) (mkApp (mkConst ``callIns) g)
        let c1 ← prove s!"call{len}_{tau}" V1 (mkApp2 (mkConst ``callCut) g (natE e)) (mkApp (mkConst ``callIns) g) (toExpr pc)
          (mkApp3 (mkConst ``Job.call) (natE len) (natE tau) loop)
        let o1 ← prove s!"callSeen{len}_{tau}" V1 (mkApp2 (mkConst ``callCut) g (natE e)) (mkApp (mkConst ``callIns) g) (toExpr pc)
          (mkApp (mkConst ``Job.seen) (toExpr ids))
        draws := draws.push <| ← thm (mkApp3 (mkConst ``Draws) pe (toExpr s.getString) g)
          (mkAppN (mkConst ``Draws.ofPieces) #[pe, natE e, r, toExpr s.getString, ae, natE len, natE tau, loop, last, toExpr pc, pl, toExpr l.ends,
            pl3, offs, sh, toExpr ids, toExpr l.ids, toExpr F.ids, hn, mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true), c1, c2, c3, c4, c5, o1, o2, o3])
    let all ← [0, 2, 4, 1, 3].foldrM (fun i x => mkAppM ``And.intro #[draws[i]!, x]) draws[5]!
    assuming (N ++ `draws) (mkApp3 (mkConst ``Challenges) pe (toExpr s.getString) ae) (← mkAppM ``Challenges.intro #[all])

macro "challenge_end " N:ident p:ident s:str a:term:max : command => do
  let id (x : Name) := mkIdent (N.getId ++ x)
  let (T, len, tau) := (mkIdent `T, mkIdent `len, mkIdent `tau)
  `(kernel_join $(id `draws)
    theorem $(id `acts) ($T : Dsa.Target) (h : Dsa.Target.a64 $T = $a) {$len $tau : Nat} (hl : $len ∈ [136, 272]) (ht : $tau ∈ [39, 49, 60]) :
      PQ.Acts $p $s (Dsa.challenge $T 0 $len $tau) := Challenges.acts (h ▸ $(id `draws)) hl ht)

end PQ.Sample.Ball
