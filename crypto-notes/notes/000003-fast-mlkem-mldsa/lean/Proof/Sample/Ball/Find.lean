import Proof.Sample.Ball.Check
import Proof.Sample.Find
/-! # The search for the certificate (not trusted) -/
namespace PQ.Sample.Ball
open Isa Isa.Core X86 Sym Std PQ.Sample.Find

structure Loop where
  cut : Cut
  plan : Plan
  ends : List Nat
  conds : List Nat
  shared : List Nat
  cones : List (List Nat)
  ids : List Nat
  calls : List (Plan × List Nat)      -- for the two lengths
  deriving Inhabited

structure Found where
  r : Regs
  last : Cut
  plan : Plan
  offs : List Nat
  shared : List Nat
  cones : List (List Nat)
  ids : List Nat
  loops : List Loop      -- for the three values of tau

def explored (a64 : Bool) (c : Cfg) (m : SMem) (cuts : List Nat) (cut : Cut) (ins : List Loc) : Except String (Plan × List At × Graph) := do
  let B := Bld.init ins.length
  let (pl, _) ← plan c m cuts (fun _ _ => false) (cut.run ins) B 0 false 4000
  let some (Rs, B) := explore c m pl (cut.run ins) B | throw "explore"
  let x : Text := ⟨c, m, defsOf B.rev⟩
  let ids := B.rev.reverse.map (·.1)
  let T := based x ids .nil
  let h : Head := default
  pure (pl, Rs.map (⟨a64, x, T, ·⟩), mkGraph ⟨default, x, h, Rs.headD (cut.run ins), default, ids⟩)

partial def perms {α} [BEq α] : List α → List (List α)
  | [] => [[]]
  | l => l.flatMap fun a => (perms (l.erase a)).map (a :: ·)

def find (a64 : Bool) (p : Program) (entry top : Nat) : Except String Found := do
  let c := cfgOf p (Trie.ofList p.code)
  let m := SMem.init p.data
  let sh : Shape := { (default : Shape) with a64 }
  let L := live sh p entry
  let toTop (i : Nat) : Bool := (p.code[i]?.bind sem).any fun μ => match μ.next with
    | .branch _ (.sym (.code j)) => j == top
    | _ => false
  let some back := (List.range' top 400).find? toTop | throw "no loop"
  let written := (List.range' top (back - top)).flatMap fun i => ((p.code[i]?.bind sem).map fun μ => μ.sets.map (·.1)).getD []
  let alive := sorted ((L.getD top {}).insert (if a64 then A64.link else Loc.mxcsr))
  let cuts := [top, back + 1]
  let g0 : Call := ⟨a64, 136, 60⟩
  let (_, [w0], _) ← explored a64 c m cuts (callCut g0 entry) (callIns g0) | throw "the call has several ways"
  let pick (f : Loc → Bool) (what : String) : Except String Loc := match alive.find? f with | some l => pure l | none => throw s!"no register for {what}"
  let out ← pick (w0.reg · 0 0) "out"
  let ptr ← pick (w0.reg · 2 8) "ptr"
  let stop ← pick (w0.reg · 2 136) "stop"
  let step ← pick (fun l => written.contains l && w0.regIs .nil l 196) "step"
  let pointer := alive.any (w0.reg · 2 0)
  let signs ← pick (fun l => if pointer then w0.reg l 2 0 else w0.R.loads.any fun x => w0.reg l x.first 0) "signs"
  let lanes := alive.filter fun l => written.contains l && w0.regIs .nil l (2 ^ 64 - 1)
  let regs := (lanes.map fun l => (l - 32) / 8).eraseDups
  let fixedAt (w : At) (r : Regs) (pc : Nat) : Cut := ⟨pc, (sorted ((L.getD pc {}).insert Loc.mxcsr)).filterMap fun l =>
    if (r.all a64).contains l then none else match w.R.regs.get l with
      | some (.c v) => some (l, .c v) | some (.p b o) => some (l, .ptr b o) | _ => none⟩
  let loopFor (r : Regs) (tau : Nat) : Except String (Loop × List At) := do
    let calls ← [136, 272].mapM fun len => explored a64 c m cuts (callCut ⟨a64, len, tau⟩ entry) (callIns ⟨a64, len, tau⟩)
    let some (_, w :: _, _) := calls.head? | throw "call"
    let cut := fixedAt w r top
    let (pl, ws, G) ← explored a64 c m cuts cut (r.all a64)
    let ids := G.w.ids
    let x := G.w.x
    let base := evalAll x ids .nil
    let conds := sorted (G.under (ws.flatMap fun w => atomNodes (w.R.asm.map (·.1))))
    let flag (n : Nat) := ids.filter fun i => match x.defs.get i with
      | some (.op .eqz (.n k) _ _) => (match x.defs.get k with
        | some (.op _ a b _) => nf (look base a) 64 == nf (place n) 64 || nf (look base b) 64 == nf (place n) 64 | _ => false)
      | _ => false
    let moved := (List.range 64).flatMap flag
    let dep := moved.foldl (·.insert ·) (G.over moved)
    let need := G.under (ws.flatMap fun w => (r.all a64).flatMap fun l => ((w.R.regs.get l).map svAtoms).getD [])
    let shared := ids.filter fun i => need.contains i && !dep.contains i && !conds.contains i && !isWordLoad G i
    let cones := (List.range tau).map fun n => (sorted ((flag n).foldl (·.insert ·) (G.over (flag n)))).map fun i =>
      match x.defs.get i with
      | some (.op o ..) => if (bitwise o).isSome then 2 * i + 1 else 2 * i
      | some (.cat (_ :: _ :: _)) => 2 * i + 1
      | _ => 2 * i
    pure (⟨cut, pl, conds.filter (!isWordLoad G ·), conds.filter (!isWordLoad G ·), shared, cones, ids, calls.map fun x => (x.1, x.2.2.w.ids)⟩, ws)
  for order in perms regs do
    let places := order.flatMap fun v => lanes.filter fun l => (l - 32) / 8 == v
    let r : Regs := ⟨out, g0.sig.sp, ptr, stop, step, places, signs, pointer⟩
    let last := fixedAt w0 r (back + 1)
    let (l, ws) ← loopFor r 60
    if !([196, 215, 230, 250].all fun i => ws.all (turnOk 60 r l.cut last l.conds l.shared l.cones i 0)) then continue
    let (pl, [w], G) ← explored a64 c m [] last (r.all a64) | throw "the end has several ways"
    let offs := w.R.stores.map fun s => match s.addr with | .n k => (basedAtom w.T k).2.toNat | _ => 0
    let base := evalAll G.w.x G.w.ids .nil
    let cones := (List.range 60).map fun n =>
      match (w.R.stores.zip offs).find? fun e => e.2 ≤ 2 * n && 2 * n + 2 ≤ e.2 + e.1.size with
      | none => []
      | some (st, o) =>
        let word := atomNodes [st.words.getD ((2 * n - o) / 8) (.c 0)]
        sorted (word.foldl (·.insert ·) (G.under (atomNodes ((lane 2 base st (n - o / 2)).map (·.src))) (isWordLoad G)))
    let shared := sorted (G.under (((w.R.regs.get g0.sig.value).map svAtoms).getD []) (isWordLoad G))
    let loops ← [39, 49, 60].mapM fun tau => (·.1) <$> loopFor r tau
    return ⟨r, last, pl, offs, shared, cones, G.w.ids, loops⟩
  throw s!"no order of the registers {regs} fits"

end PQ.Sample.Ball
