import Small.ToolAlloc
/-! Tool: the walk over blocks, and whole functions. No theorem uses it. -/
namespace Small.Tool
open Threshold Threshold.Processor
open Ir

def tail : M Unit := do if !(← path).dead then node false
def shiftFp (up : Bool) : M Unit := do
  let T ← read
  let parts := if T.frame == 0 then [] else if T.x86 || T.frame < 4096 then [T.frame] else [T.frame / 4096 * 4096, T.frame % 4096].filter (· != 0)
  for k in parts do emit (.op (.lea T.fp ⟨T.fp, none, 0, if up then k else (2 ^ 64 - k) % 2 ^ 64⟩))
def goalOf (cs : List (Class × Nat)) : List (Nat × Nat) := cs.flatMap fun (c, v) => c.ls.map (·, v)

def steer (xs : List Nat) : M Unit := modify fun s => { s with steers := xs }

/-- after: the variables that steer after the block. -/
partial def block (b : Array Node) (after : List Nat) : M Unit := do
  let T ← read
  let befores := steersAt b after
  for (n, k) in b.zipIdx do
    if (← path).dead then return
    let after := befores.getD (k + 1) after
    modify fun s => { s with hold := [], steers := befores[k]!, after := after }
    match n with
    | .ins i dead out to =>
      if dead then do node false; setVar ((writes i).getD 0) (foldOf (← path) i) else instr i out to
    | .exit => node false; leave
    | .zero off len out =>
      let u := (← path).uses out
      let z ← inReg 1 u [] true
      let a ← take T.gprs u []
      remat a (4 * off + 2)
      let e ← take T.gprs u [a]
      remat e (4 * (off + len) + 2)
      node false
      let l ← label
      emit (.label l)
      emit (.op (.put 16 ⟨a, none, 0, 0⟩ z)); emit (.op (.lea a ⟨a, none, 0, 16⟩)); emit (.op (.cmp a (.reg e))); emit (.jmp (some .lt) l)
      setLoc a 0
    | .call f args dst out =>
      let p ← path
      let u := p.uses out dst
      let vs := args.map p.opd
      let keep := both u vs
      for r in T.gprs do
        let q ← path
        let v := q.R[r]!
        if v != 0 && !isTag v && u.contains v && (q.slotOf v).isNone then store r (← freeSlot keep v)
      let order := (vs.zipIdx.partition fun (v, _) => (p.regOf T.gprs v).isSome)
      let mut left := vs
      let base ← if !T.x86 && 32768 ≤ T.frame + 256 then some <$> inReg (4 * T.frame + 2) keep [] else pure none
      modify fun s => { s with outBase := base }
      for (v, j) in order.1 ++ order.2 do
        store (← inReg v (both u left) base.toList) (64 + j)
        left := left.erase v
      node false
      shiftFp true; emit (.call f); shiftFp false
      modify fun s => { s with p := { s.p with R := .replicate 96 0 } }
      if let some d := dst then define d 0
    | .ite c a b x y inx iny out =>
      let bare := y.isEmpty
      if bare then
        -- variables that the branch changes get a place of their own before the test
        let changed := assigned x []
        for (v, _) in out.toList do
          let p ← path
          let k := p.var v
          if changed.contains v && (isTag k || out.toList.any fun (w, _) => w != v && p.var w == k) then
            let u := both (p.uses (inx.join iny)) [p.opd a, p.opd b]
            let held := T.gprs.filter fun r => p.R[r]! == k
            let want := ((← get).pref[v]?).filter (· < 32)
            if held.size < (if isTag k && !(← get).hoisted.contains k then 1 else 2) then
              let r ← take T.gprs u held.toList want
              if let some q := held[0]? then do move (.op (.get 8 r (.reg q))); setLoc r k else copyTo r k u
      let p ← path
      let (m, c', _) ← compare c (p.opd a) (p.opd b) (p.uses (inx.join iny))
      let pre := (← get).moves
      modify fun s => { s with moves := 0 }
      let (els, stop) := (← label, ← label)
      let p0 ← path
      let cx ← aside (block x after)
      let p1 ← path
      setPath p0
      let cy ← aside (block y after)
      steer after
      let p2 ← path
      let mut tx : Array It × Array Nat := (#[], #[])
      let mut ty : Array It × Array Nat := (#[], #[])
      let mut cls : Array It × Array Nat := (#[], #[])
      let mut res := if p1.dead then p2 else p1
      if !p1.dead && !p2.dead then
        let lead2 := bare || !hasCall y || hasCall x
        let cs ← if lead2 then (do pure ((← meet p2 p1 out bare).map fun (c, a, b) => (c, b, a))) else meet p1 p2 out bare
        tx ← aside (do setPath p1; settle (goalOf (cs.map fun (c, a, _) => (c, a))) {}; tail)
        ty ← aside (do setPath p2; settle (goalOf (cs.map fun (c, _, b) => (c, b))) {}; tail)
        cls ← aside (classHints (cs.map (·.1)))
        res := ofClasses (cs.map (·.1))
      else
        tx ← aside (do setPath p1; tail)
        ty ← aside (do setPath p2; tail)
      let skips := !p1.dead && !(cy.1.isEmpty && ty.1.isEmpty)
      hint (2 * pre + if skips then 1 else 0)
      emit (.op m); emit (.jmp (some c'.neg) els)
      put cx; put tx
      if skips then emit (.jmp none stop)
      emit (.label els)
      put cy; put ty; put cls
      emit (.label stop)
      setPath res
    | .loop i hi body head last _ start =>
      let cs ← plan i hi body head start
      settle (goalOf cs) {}
      node false
      classHints (cs.map (·.1))
      let s0 ← get
      let pref := cs.foldl (fun m (c, v) => if c.v == v then m else c.xs.foldl (fun m x => m.insert x c.ls.head!) m) s0.pref
      let tags := (cs.filter fun (c : Class × Nat) => isTag c.1.v && !c.1.ls.isEmpty).map fun (c : Class × Nat) => c.1.v
      let p0 := ofClasses (cs.map Prod.fst)
      set { s0 with pref := pref, hoisted := tags, p := p0 }
      let top ← label
      emit (.label top)
      let round := steersRound i hi body after
      block body round
      steer round
      let p ← path
      if p.dead then throw "the end of a loop is not reached"
      let goal := cs.flatMap fun (c, _) => c.ls.map (·, match c.xs with | x :: _ => p.var x | [] => c.v)
      let u := p.uses last
      settle goal u
      let fixed := goal.map (·.1)
      let (m, c', _) ← compare .lt (p.var i) (p.opd hi) (both u (goal.map (·.2))) (fixed.filter fun r =>
        r < 64 && !(goal.contains (r, p.var i) || goal.contains (r, p.opd hi)))
      node false
      emit (.op m); emit (.jmp (some c') top)
      modify fun s => { s with pref := s0.pref, hoisted := s0.hoisted }

structure Done where
  code : Array It
  hints : Array Nat
  slots : Nat
def allocate (T : Tgt) (q : Fn) : Except String Done := do
  let (nodes, _) := annotate q
  let go : M Unit := do
    for (x, j) in q.ps.zipIdx do let v ← fresh; setVar x v; setLoc (96 + j) v
    if !T.x86 then emit (.op (.push T.sp 16 30))
    block nodes (if T.x86 then opdVars q.res else [])
    let p ← path
    if !p.dead then
      settle [(0, p.opd q.res)] {}
      node false
      leave
  let (_, s) ← (go.run T).run { leaf := !hasCall nodes, params := q.ps }
  pure ⟨s.out, s.hints, s.slots⟩

end Small.Tool
