import NistP.GoSmall.Check.Strips
import NistP.GoSmall.Check.Find
/-! # The search for what the checks of Strips.lean are given.  No proof looks into it. -/
namespace NistP.GoSmall.Asm.Strip
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

/-- block is the target of the last jump back, again that of the first; the words `kept` are given; store is the comparison of CX with 4, or else the first store through DI. -/
def find (p : Program) (name : String) (planes width kind flag : Nat) (single guard frame : Bool) (second : Loc) (spill : Nat × Nat) (lane : Option Fn := none) (kept : List Nat := []) : Strip :=
  let nD := p.data.length
  let entry := (p.labels.lookup name).getD 0
  let code := (p.code.zipIdx.drop entry).takeWhile fun x => x.1.mn != .s .ret
  let back := code.filterMap fun (x, k) => x.ops.findSome? fun | .label (.code i) => if entry < i && i < k && x.mn != .s .call then some i else none | _ => none
  let block := back.getLastD 0
  let stores := code.filterMap fun
    | ({ ops := [.mem a, .v r _], .. }, i) => if a.base == some 7 then some (i, r) else none
    | _ => none
  let store := (code.findSome? fun | ({ mn := .s .cmp, ops := .r 1 _ :: _, .. }, i) => some i | _ => none).getD (stores.headD default).1
  let U : Strip := { entry, block, store, planes, width, kind, flag, single, guard, frame, second, spill, res := (stores.take planes).map (·.2), kept, again := if kept.isEmpty then 0 else back.headD 0 }
  let a := ran p (U.first nD 0x1f80) (.code block)
  let moving := [rsp, rbp, 0, Loc.cf, Loc.zf, Loc.sf, Loc.of, Loc.mxcsr] ++ U.tracked
  let U := { U with fixed := a.1.post.filterMap fun | (Place.reg l, Val.c v) => if moving.contains l then none else some (l, v) | _ => none }
  let v := U.variants.headD default
  let (c, f) := ran p (U.body nD v.1 v.2 false) (.code store)
  let n := width * planes
  let ins := (List.range f.nIn).map fun i => if i < 4 then [] else if i < 4 + n then (if (i - 4) % width == 0 then [(⟨.n ((i - 4) / width), 0, 64⟩ : Slice)] else [])
    else if v.1 then (if i < 4 + n + planes then [⟨.n (i - 4 - n + planes), 0, 64⟩] else []) else if (i - 4) % width == 0 && i < 4 + 2 * n then [⟨.n ((i - 4) / width), 0, 64⟩] else []
  let U := { U with
    fixed := U.fixed.filter fun e => same c (e.1, .c e.2)
    keep := if kept.isEmpty then default else (normAt false .nil 0 (f.pick (List.range' n kept.length)) planes ((List.range f.nIn).map fun i => if 4 + n ≤ i && i < 4 + n + planes then [⟨.n (i - 4 - n), 0, 64⟩] else [])).getD default
    lane := lane.getD ((normAt false .nil 0 (f.pick ((List.range planes).map (width * ·))) (2 * planes) ins).getD default) }
  let U := { U with onward := ([[true], [false, true], [true, false], [true, true]].find? fun l => stepsTo p ({ U with onward := l }.last nD (width + 1) false 0) (.code U.door) 200 != 0).getD [] }
  let V := { U with settle := 1 }
  let U := { U with settle := if kind == 0 then stepsTo p (V.last nD width true 0) (.inp 6) 200 - stepsTo p (V.last nD width false 0) (.inp 6) 200 else 0 }
  { U with
    firstSteps := (List.range (if guard then 64 else 1)).map fun m => stepsTo p (U.first nD (0x1f80 + m) 0) (.code block)
    bodySteps := U.variants.map fun (v : Bool × Bool) => stepsTo p (U.body nD v.1 v.2 false 0) (.code store)
    lateSteps := if kept.isEmpty then 0 else stepsTo p (U.body nD true false true 0) (.code store)
    lastSteps := U.cases.map fun i => stepsTo p (U.last nD i false 0) (if i ≤ width then .inp 6 else .code U.door) 200
    lastFn := (ran p (U.last nD (width + 1) false) (.code U.door)).2 }

end NistP.GoSmall.Asm.Strip
