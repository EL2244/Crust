import Small.ToolState
/-! Tool: encoding for x86-64. No theorem uses it. -/
namespace Small.Tool.X
open Threshold Threshold.Processor
def le (n v : Nat) : List Nat := (List.range n).map fun k => v >>> (8 * k) % 256
def small (v : Nat) : Bool := v < 128 || 2 ^ 64 - 128 ≤ v
def cc : Cond → Nat | .lt => 2 | .ge => 3 | .eq => 4 | .ne => 5 | .le => 6 | .gt => 7
/-- Prefix, REX (w; force: also if empty), opcode (from 256 on after 0x0F), ModRM with g and the operand s, and what follows. -/
def rm (pre : List Nat) (w force : Bool) (op g : Nat) (s : Src) (rest : List Nat := []) : List Nat :=
  let g := g % 16
  let (x, b, tail) : Nat × Nat × List Nat := match s with
    | .reg r => (0, r % 16 / 8, [192 + 8 * (g % 8) + r % 8])
    | .mem a =>
      let mod := if a.disp == 0 && a.base % 8 != 5 then 0 else if small a.disp then 1 else 2
      let d := le (if mod == 2 then 4 else mod) a.disp
      match a.index with
      | some i => (i / 8, a.base / 8, [64 * mod + 8 * (g % 8) + 4, 64 * a.shift + 8 * (i % 8) + a.base % 8] ++ d)
      | none => if a.base % 8 == 4 then (0, a.base / 8, [64 * mod + 8 * (g % 8) + 4, 0x24] ++ d)
        else (0, a.base / 8, [64 * mod + 8 * (g % 8) + a.base % 8] ++ d)
    | .imm _ => (0, 0, [])
  let rex := (if w then 8 else 0) + 4 * (g / 8) + 2 * x + b
  pre ++ (if rex != 0 || force then [64 + rex] else []) ++ (if 256 ≤ op then [0x0F, op - 256] else [op]) ++ tail ++ rest
def ext : Alu → Nat | .add => 0 | .or => 1 | .and => 4 | .sub => 5 | .xor => 6 | .rol => 0 | .shl => 4 | .shr => 5 | _ => 0
def packed : Alu → Nat → Nat
  | .add, 16 => 0xFD | .add, 32 => 0xFE | .add, _ => 0xD4 | .sub, 16 => 0xF9 | .sub, 32 => 0xFA | .sub, _ => 0xFB
  | .mul, _ => 0xD5 | .and, _ => 0xDB | .or, _ => 0xEB | _, _ => 0xEF
def immediate (w : Bool) (e r v : Nat) : List Nat :=
  if small v then rm [] w false 0x83 e (.reg r) (le 1 v) else rm [] w false 0x81 e (.reg r) (le 4 v)
def short (op r : Nat) : List Nat := (if 8 ≤ r then [0x41] else []) ++ [op + r % 8]
def enc : Mop → List Nat
  | .alu .mul w d a (.imm v) => if small v then rm [] (w == 64) false 0x6B d (.reg a) (le 1 v) else rm [] (w == 64) false 0x69 d (.reg a) (le 4 v)
  | .alu .mul w d _ s => rm [] (w == 64) false 0x1AF d s
  | .alu op w d _ s =>
    if op == .shl || op == .shr || op == .rol then
      match s with | .imm v => rm [] (w == 64) false 0xC1 (ext op) (.reg d) [v] | _ => rm [] (w == 64) false 0xD3 (ext op) (.reg d)
    else match s with
      | .imm v => if op == .xor && v == 2 ^ 64 - 1 then rm [] (w == 64) false 0xF7 2 (.reg d) else immediate (w == 64) (ext op) d v
      | s => rm [] (w == 64) false (8 * ext op + 3) d s
  | .get n d (.imm v) => if n == 8 then [0x48 + d / 8, 0xB8 + d % 8] ++ le 8 v else short 0xB8 d ++ le 4 v
  | .get n d s =>
    if 32 ≤ d then (match n, s with
      | 16, .reg _ => rm [0x66] false false 0x16F d s
      | 16, _ => rm [0xF3] false false 0x16F d s
      | _, .mem _ => rm [0xF3] false false 0x17E d s
      | _, _ => rm [0x66] true false 0x16E d s)
    else if let some r := (match s with | .reg r => if 32 ≤ r then some r else none | _ => none) then rm [0x66] true false 0x17E r (.reg d)
    else if n == 1 then rm [] false (match s with | .reg r => 4 ≤ r | _ => false) 0x1B6 d s
    else if n == 2 then rm [] false false 0x1B7 d s else rm [] (n == 8) false 0x8B d s
  | .put n a r =>
    if n == 16 then rm [0xF3] false false 0x17F r (.mem a) else if n == 1 then rm [] false (4 ≤ r) 0x88 r (.mem a)
    else rm (if n == 2 then [0x66] else []) (n == 8) false 0x89 r (.mem a)
  | .lea d a => rm [] true false 0x8D d (.mem a)
  | .near d off => [0x48 + 4 * (d / 8), 0x8D, 8 * (d % 8) + 5] ++ le 4 off
  | .cmp a (.imm v) => immediate true 7 a v
  | .cmp a s => rm [] true false 0x3B a s
  | .pick c d a _ => rm [] true false (0x140 + cc c) d a
  | .setb c d => rm [] false (4 ≤ d) (0x190 + cc c) 0 (.reg d)
  | .mul2 _ _ b => rm [] true false 0xF7 4 (.reg b)
  | .div2 _ _ b => rm [] true false 0xF7 6 (.reg b)
  | .vec op w d _ (.imm k) => rm [0x66] false false (0x170 + (if w == 16 then 1 else if w == 32 then 2 else 3)) (if op == .shr then 2 else 6) (.reg d) [k]
  | .vec op w d _ s => rm [0x66] false false (256 + packed op w) d s
  | .dup w d a => if w == 32 then rm [0x66] false false 0x170 d (.reg a) [0] else rm [0x66] false false 0x16C d (.reg a)
  | .jump none 0 => [0xF3, 0x0F, 0x1E, 0xFA]
  | .jump none off => if small off then [0xEB, off % 256] else 0xE9 :: le 4 off
  | .jump (some c) off => if small off then [0x70 + cc c, off % 256] else [0x0F, 0x80 + cc c] ++ le 4 off
  | .push _ _ r => short 0x50 r
  | .pop _ _ r => short 0x58 r
  | .call _ (.imm off) => 0xE8 :: le 4 off
  | .call _ s => rm [] false false 0xFF 2 s
  | .ret _ => [0xC3]
  | .movk .. => []
def jump (c : Option Cond) (long : Bool) (off : Nat) : List Nat :=
  match c, long with
  | none, true => 0xE9 :: le 4 off
  | some c, true => [0x0F, 0x80 + cc c] ++ le 4 off
  | none, false => [0xEB, off % 256]
  | some c, false => [0x70 + cc c, off % 256]
end Small.Tool.X
