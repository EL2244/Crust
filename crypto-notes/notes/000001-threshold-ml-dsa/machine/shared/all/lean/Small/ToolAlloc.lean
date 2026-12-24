import Small.ToolIns
/-! Tool: allocation along the structure of the code, with the hints for Walk. No theorem uses it. -/
namespace Small.Tool
open Threshold Threshold.Processor
open Ir

/-- A class at a join: its value afterwards, variables, locations. -/
structure Class where
  v : Nat
  xs : List Nat
  ls : List Nat
def classHints (cs : List Class) : M Unit := do
  hint cs.length
  for c in cs do
    hint (if isTag c.v then 1 else 0)
    hint c.xs.length; c.xs.forM hint
    hint c.ls.length; c.ls.forM hint
def ofClasses (cs : List Class) : Path :=
  cs.foldl (fun p c => c.ls.foldl (fun p l => p.set l c.v) { p with A := c.xs.foldl (fun a x => a.insert x c.v) p.A }) {}
/-- Runs m on an empty buffer and gives back what it wrote. -/
def aside (m : M Unit) : M (Array It × Array Nat) := do
  let s ← get
  set { s with out := #[], hints := #[] }
  m
  let t ← get
  set { t with out := s.out, hints := s.hints }
  pure (t.out, t.hints)
def put (x : Array It × Array Nat) : M Unit := modify fun s => { s with out := s.out ++ x.1, hints := s.hints ++ x.2 }
def setPath (p : Path) : M Unit := modify fun s => { s with p := p }
def group {κ : Type} [BEq κ] (l : List (κ × Nat)) : List (κ × List Nat) :=
  l.foldl (fun acc (k, x) => if acc.any (·.1 == k) then acc.map fun (k', xs) => if k' == k then (k', xs ++ [x]) else (k', xs) else acc ++ [(k, [x])]) []
def leave : M Unit := do
  let T ← read
  if T.x86 then emit (.op (.ret (some T.sp))) else do emit (.op (.pop T.sp 16 30)); emit (.op (.ret none))
  modify fun s => { s with p := { s.p with dead := true } }

/-- The tags that instructions of a loop want in registers, with their number of uses. -/
def wanted (T : Tgt) (p : Path) (is : Array Ins) (varying : List Nat) : List (Nat × Nat) := Id.run do
  let mut known : Std.HashMap Nat Nat := {}
  let mut l : List (Nat × Nat) := []
  for i in is do
    let val (o : Opd) : Nat := match o with
      | .lit c => 4 * c + 1
      | .var x => known.getD x (if varying.contains x then 0 else p.var x)
    let base (r : Ref) : List Nat :=
      let k := r.base.elim 2 fun x => val (.var x)
      let ix := r.index.any fun x => val (.var x) % 4 != 1
      if k % 4 == 3 || (k % 4 == 2 && !T.x86 && (ix || 4096 ≤ k / 4 + r.disp)) then [k] else []
    let need : List Nat := match i with
      | .alu op w _ a b => if val a % 4 == 1 && val b % 4 == 1 then [] else
        let swap := commutes op && !loud w op && (asImm T op w (val a)).isSome
        (if swap || (T.x86 && (val a) / 4 < 2 ^ 32) then [] else [val a]) ++ (if (asImm T op w (val b)).isSome then [] else [val b])
      | .set _ _ a b => [val a, val b].filter fun v => (asCmp T v).isNone
      | .sel _ _ a b => [val a, val b]
      | .put n r a => (if n == 16 then [] else [val a]) ++ base r
      | .get _ _ r => base r
      | .lea _ r => if r.index.isSome then base r else []
      | _ => []
    for v in need do if isTag v && v != 2 then l := (v, 0) :: l
    if let some d := writes i then
      known := known.insert d (match i with
        | .mov _ a => val a
        | .tab _ off => 4 * off + 3
        | .lea _ r => let k := r.base.elim 2 fun x => val (.var x); if r.index.isNone && isTag k then k + 4 * r.disp else 0
        | _ => 0)
  let g := (group l).map fun (v, xs) => (v, xs.length)
  if T.x86 then
    let tabs := g.filter (·.1 % 4 == 3)
    let least := tabs.foldl (fun m x => min m x.1) (2 ^ 70)
    pure (g.filter (·.1 % 4 != 3) ++ if tabs.isEmpty then [] else [(least, (tabs.map (·.2)).sum)])
  else pure g

/-- The classes at the head of a loop. -/
def plan (i : Nat) (hi : Opd) (body : Array Node) (head : Live) (start : Nat) : M (List (Class × Nat)) := do
  let T ← read
  let p ← path
  let changed := (assigned body []).eraseDups
  let is := allIns body #[]
  let counts : Std.HashMap Nat Nat := is.foldl (fun m j => ((writes j).toList ++ reads j).eraseDups.foldl (fun m x => m.insert x (m.getD x 0 + 1)) m) {}
  let count (x : Nat) := counts.getD x 0
  let calls := hasCall body
  let inner := !calls && !hasLoop body
  let (phis, same) := head.toList.partition fun (x, _) => changed.contains x
  let s ← get
  let lanes : Std.HashMap Nat Unit := is.foldl (fun m j => match j with
    | .vec _ _ d a b => (d :: a :: opdVars b).foldl (·.insert · ()) m
    | .dup _ d _ | .get 16 d _ => m.insert d ()
    | .put 16 _ a => (opdVars a).foldl (·.insert · ()) m
    | _ => m) {}
  let wideVar (x : Nat) := s.wide.contains (p.var x) || lanes.contains x
  -- candidates: value at entry, variables, time, weight, phi
  let mut cands : Array (Nat × List Nat × Nat × Nat × Bool) := #[]
  for (x, t) in phis do cands := cands.push (p.var x, [x], t, 2 * count x + (if x == i then 3 else 0), true)
  for (v, xs) in group (same.map fun (x, _) => (p.var x, x)) do
    cands := cands.push (v, xs, xs.foldl (fun m x => min m (head.getD x 0)) (10 * far), (xs.map count).sum + (if xs.any (hi == .var ·) then 1 else 0), false)
  let room := T.gprs.size - min (T.gprs.size - 3) (1 + pressure body fun l => (l.toList.filter fun (x, _) => !head.contains x && !wideVar x).length)
  let used := cands.filter fun c => !(c.2.1.any wideVar) && !(isTag c.1 && !c.2.2.2.2) && c.2.2.1 < start + (if calls then afterCall else far)
  let tags : List (Nat × Nat) := if calls then [] else wanted T p is changed
  let one : Array (Nat × Nat × List Nat × Bool) := used.map fun c => (c.2.2.2.1, c.1, c.2.1, c.2.2.2.2)
  let two : Array (Nat × Nat × List Nat × Bool) := (tags.map fun (t : Nat × Nat) => (t.2, t.1, [], false)).toArray
  let ranked := (one ++ two).qsort fun a b => a.1 > b.1
  let chosen := ranked.extract 0 (if inner then room else min room (T.gprs.size - 4))
  let idle := if inner then (cands.filter fun c => !isTag c.1 && !(c.2.1.any wideVar) && start + far ≤ c.2.2.1 && (p.regOf T.gprs c.1).isSome).extract 0 (room - chosen.size) else #[]
  let tight := !inner || ranked.size > room
  let mut regs : List Nat := []
  let mut res : List (Class × Nat) := []
  let mut later : List (Nat × List Nat × Bool × Bool) := []
  let u := p.uses head
  let mut slots : List Nat := []
  for (v, xs, _, _, phi) in cands do
    let wide := xs.any wideVar
    let inR := wide || chosen.any (·.2.2.1 == xs) || idle.any (·.2.1 == xs)
    if isTag v && !phi then res := res ++ [(⟨v, xs, []⟩, v)]
    else if inR then later := later ++ [(v, xs, phi, wide)]
    else
      let shared := phi && cands.any fun c => c.1 == v && c.2.1 != xs
      let l ← match p.slotOf v with
        | some l => if shared || slots.contains l then freeSlot u 0 slots else pure l
        | none => freeSlot u v slots
      slots := l :: slots
      res := res ++ [(⟨← if phi then fresh else pure v, xs, [l]⟩, v)]
  for (_, v, xs, _) in chosen do if xs.isEmpty then later := later ++ [(v, [], false, false)]
  -- values stay where they are if they can
  let mut wait := []
  for (v, xs, phi, wide) in later do
    let cs := if wide then T.vecs else T.gprs
    let want := (xs.findSome? fun x => (s.pref[x]?).filter (· < 64)).filter fun r => !regs.contains r && cs.contains r && (p.R[r]! == v || p.R[r]! == 0)
    match want.or (cs.find? fun r => p.R[r]! == v && !regs.contains r) with
    | some r => regs := r :: regs; wait := wait ++ [(v, xs, phi, wide, some r)]
    | none => wait := wait ++ [(v, xs, phi, wide, none)]
  for (v, xs, phi, wide, r) in wait do
    let cs := if wide then T.vecs else T.gprs
    let r ← match r with
      | some r => pure r
      | none => do
        let free := cs.reverse.filter (!regs.contains ·)
        let some r := (free.find? fun r => !u.contains p.R[r]!).or free[0]? | throw "no register at the head of a loop"
        pure r
    regs := r :: regs
    let mut ls := [r]
    if !phi && !wide && !isTag v then
      match p.slotOf v with
      | some l => if !slots.contains l then do ls := ls ++ [l]; slots := l :: slots
      | none => if tight then do let l ← freeSlot u v slots; ls := ls ++ [l]; slots := l :: slots
    res := res ++ [(⟨← if phi then fresh wide else pure v, xs, ls⟩, v)]
  pure res

/-- The classes where the paths p and q join, with the value on each; p leads. -/
def meet (p q : Path) (out : Live) (bare : Bool) : M (List (Class × Nat × Nat)) := do
  let T ← read
  let s ← get
  let mut used : List Nat := []
  let mut res : List (Class × Nat × Nat) := []
  let all := T.gprs.toList ++ T.vecs.toList ++ (List.range (max p.S.size q.S.size)).map (96 + ·)
  let gs := group (out.toList.map fun (x, _) => ((p.var x, q.var x), x))
  let tags := (s.hoisted.filter fun v => !gs.any (·.1 == (v, v))).map fun v => ((v, v), [])
  let mut rest := []
  for ((a, b), xs) in gs ++ tags do
    if a == 0 || b == 0 then throw "a live variable is unknown at a join"
    let common := all.filter fun l => p.at l == a && q.at l == b && !used.contains l
    used := common ++ used
    rest := rest ++ [(a, b, xs, common)]
  let u := (p.uses out).fold (fun u v t => u.insert v t) (q.uses out)
  for (a, b, xs, common) in rest do
    let mut ls := common
    let wide := s.wide.contains a || s.wide.contains b
    let cs := if wide then T.vecs else T.gprs
    if !(a == b && isTag a) || (xs.isEmpty && !bare) then
      if !ls.any (· < 64) then
        if let some r := cs.find? fun r => p.R[r]! == a && !used.contains r then ls := r :: ls
      if ls.isEmpty && !xs.isEmpty then
        match (p.slotOf a).filter (!used.contains ·) with
        | some l => ls := [l]
        | none =>
          match cs.find? fun r => !used.contains r && (q.R[r]! == b || !u.contains p.R[r]!) with
          | some r => ls := [r]
          | none => do setPath p; ls := [← freeSlot u 0 (used ++ (all.filter fun l => u.contains (q.at l)))]
    used := ls ++ used
    if !(xs.isEmpty && ls.isEmpty) then res := res ++ [(⟨← if a == b then pure a else fresh wide, xs, ls⟩, a, b)]
  pure res

end Small.Tool
