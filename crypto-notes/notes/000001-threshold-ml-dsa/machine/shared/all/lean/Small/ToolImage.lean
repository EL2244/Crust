import Small.ToolWalk
import Small.ToolX64
import Small.TopDef
import Small.VecDef
import Small.X64
import Small.ArmEnc
import Lang.ShipKit
import Lang.PrintC
/-! Tool: assembles and places the functions, and gathers what they call. No theorem uses it. -/
namespace Small.Tool
open Threshold Threshold.Processor
open Lang Ir

def rel (to from_ : Nat) : Nat := (to + 2 ^ 64 - from_) % 2 ^ 64
/-- The bytes of each item at the place a; addr gives the places of callees. -/
def assemble (x86 : Bool) (code : Array It) (a : Nat) (addr : Nat → Nat) : Except String (Array (List Nat)) := do
  let mut long : Array Bool := .replicate code.size false
  let size (long : Array Bool) (k : Nat) : Nat := match code[k]! with
    | .label _ => 0
    | it => if !x86 then 4 else match it with
      | .op m => (X.enc m).length
      | .jmp c _ => (X.jump c long[k]! 0).length
      | .call _ => 5
      | _ => 7
  let places (long : Array Bool) : Array Nat × Std.HashMap Nat Nat := Id.run do
    let mut pc := a
    let mut ps := #[]
    let mut ls : Std.HashMap Nat Nat := {}
    for k in [0:code.size] do
      if let .label l := code[k]! then ls := ls.insert l pc
      pc := pc + size long k
      ps := ps.push pc
    pure (ps, ls)
  let mut again := x86
  while again do
    again := false
    let (ps, ls) := places long
    for k in [0:code.size] do
      if let .jmp _ l := code[k]! then
        if !long[k]! && !X.small (rel (ls.getD l 0) ps[k]!) then long := long.set! k true; again := true
  let (ps, ls) := places long
  let mut out := #[]
  for k in [0:code.size] do
    let m : Option Mop := match code[k]! with
      | .label _ => none
      | .op m => some m
      | .jmp c l => some (.jump c (rel (ls.getD l 0) ps[k]!))
      | .call f => some (.call (if x86 then some 4 else none) (.imm (rel (addr f) ps[k]!)))
      | .near d off => some (.near d (rel off ps[k]!))
    match m with
    | none => out := out.push []
    | some m =>
      if x86 then out := out.push (match code[k]!, m with | .jmp .., .jump c o => X.jump c long[k]! o | _, m => X.enc m)
      else match A64.enc m with
        | some w => out := out.push (X.le 4 w)
        | none => throw s!"no encoding for {repr m}"
  pure out
def ofPats (x86 : Bool) (ps : List Pat) (n : Nat) : Array It := Id.run do
  let mut out := #[]
  for (p, j) in ps.zipIdx do
    let (a, b) := (n + 2 * j, n + 2 * j + 1)
    out := out ++ match p with
      | .op m => #[It.op m]
      | .clear r => #[.op (if 32 ≤ r then .vec .xor 64 r r (.reg r) else if x86 then .alu .xor 32 r r (.reg r) else .get 8 r (.imm 0))]
      | .wipe k u v z => #[.op (.cmp u (.reg v)), .jmp (some .ge) b, .label a, .op (.put k (at0 u 0) z), .op (.lea u (at0 u k)),
          .op (.cmp u (.reg v)), .jmp (some .lt) a, .label b]
      | .unless a c m => #[.op a, .jmp (some c) b, .op m, .label b]
      | .burn sp k z r => #[.label a, .op (.push sp k z), .op (.lea r (at0 r (2 ^ 64 - 1))), .op (.cmp r (.imm 0)), .jmp (some .ne) a]
  pure out
def tgt (x86 : Bool) (q : Fn) : Tgt :=
  let T := if x86 then X64.target else A64.target
  let all := (T.free ++ T.own).filter fun r => r != T.sp && r != T.fp && r != 30
  let gprs := all.filter (· < 32)
  ⟨x86, T.fp, T.sp, (if x86 then [0, 2, 1] ++ gprs.filter (2 < ·) else gprs).toArray, (all.filter fun r => 32 ≤ r && r != ferry x86).toArray, q.gap, q.frame⟩
def number' (l : List Nat) (w : Nat) : Nat := l.foldr (fun b a => b + a <<< w) 0
partial def nest : Code → Nat
  | .seq a b | .ite _ _ _ a b => max (nest a) (nest b)
  | .loop _ _ _ b => nest b + 1
  | _ => 0

structure Built where
  D : Data
  S : Source
  names : Array String
  items : Array (Array It × Array (List Nat))
def closure (U : List Proc) : Source × List (Dom × Nat) :=
  let L := Kit.known U
  let hs := ((L.map (·.2) ++ U).flatMap (·.body.hashes)).eraseDups
  (⟨U.map fun p => (key p.head.name, p), L, hs.foldl (fun l (d, k) => let p := hasher d k; (key p.head.name, p) :: Kit.gather l p.body) []⟩, hs)

end Small.Tool
