import Small.A64
/-! Tool: the encoder of AArch64. No theorem uses it; enc answers only if the decoder reads the word back. -/
namespace Small.A64
open Threshold Threshold.Processor

def cc : Cond → Nat | .eq => 0 | .ne => 1 | .ge => 2 | .lt => 3 | .gt => 8 | .le => 9
def zr : Src → Option Nat | .reg r => some r | .imm 0 => some 31 | _ => none
/-- A mask of b + 1 ones turned right by a, as (a, b). -/
def mask (v k : Nat) : Option (Nat × Nat) := do
  let ones := (List.range v).countP fun i => k.testBit i
  guard (0 < ones ∧ ones < v)
  let a ← (List.range v).find? fun a => Alu.rol.eval v (2 ^ ones - 1) (v - a) = k
  pure (a, ones - 1)
/-- An immediate of add, sub and cmp: 12 bits, or 12 bits moved up by 12. -/
def imm12 (k : Nat) : Option Nat := if k < 4096 then some k else if k % 4096 = 0 ∧ k < 2 ^ 24 then some (4096 + k / 4096) else none
def rel (off n u : Nat) : Nat := (off + 4) % 2 ^ 64 / u % 2 ^ n
def access (load : Bool) (n r : Nat) (a : Adr) : Option Nat :=
  let s := n.log2
  let top := (if n = 16 then 0x04800000 else s <<< 30 + (r / 32) <<< 26) + (if load then 1 <<< 22 else 0) + 32 * a.base + r % 32
  match a.index with
  | none => if a.disp % n = 0 ∧ a.disp / n < 4096 then some (0x39000000 + top + (a.disp / n) <<< 10) else none
  | some i => if a.disp = 0 then some (0x38206800 + top + i <<< 16 + (if a.shift = 0 then 0 else 4096)) else none
def guess : Mop → Option Nat
  | .alu op v d n b =>
    let sf := (v / 64) <<< 31 + 32 * n + d
    let nb := (v / 64) <<< 22
    match op, b with
    | .xor, .imm 18446744073709551615 => some (0x2A2003E0 + (v / 64) <<< 31 + n <<< 16 + d)
    | .shr, .imm k => some (0x53000000 + sf + nb + k <<< 16 + (v - 1) <<< 10)
    | .shl, .imm k => some (0x53000000 + sf + nb + (v - k) <<< 16 + (v - k - 1) <<< 10)
    | .rol, .imm k => some (0x13800000 + sf + nb + n <<< 16 + (v - k) <<< 10)
    | op, .imm (k + 1) => match op with
      | .add => (imm12 (k + 1)).map fun i => 0x11000000 + sf + i <<< 10
      | .sub => (imm12 (k + 1)).map fun i => 0x51000000 + sf + i <<< 10
      | .and | .or | .xor => (mask v (k + 1)).map fun (a, c) =>
        0x12000000 + (if op = .and then 0 else if op = .or then 1 else 2) <<< 29 + sf + nb + a <<< 16 + c <<< 10
      | _ => none
    | op, b => (zr b).bind fun m => (match op with
      | .add => some 0x0B000000 | .sub => some 0x4B000000 | .and => some 0x0A000000 | .or => some 0x2A000000 | .xor => some 0x4A000000
      | .mul => some 0x1B007C00 | .mulh => some 0x1BC07C00 | .div => some 0x1AC00800 | .shl => some 0x1AC02000 | .shr => some 0x1AC02400
      | .rol => none).map (· + sf + m <<< 16)
  | .get n d (.mem a) => access true n d a
  | .put n a r => access false n r a
  | .get 16 d (.reg r) => some (0x4EA01C00 + (r % 32) <<< 16 + 32 * (r % 32) + d % 32)
  | .get n d (.reg r) =>
    if 32 ≤ d then some (0x9E670000 + 32 * r + d % 32) else if 32 ≤ r then some (0x4E083C00 + 32 * (r % 32) + d)
    else if n ≤ 2 then some (0x53000000 + (8 * n - 1) <<< 10 + 32 * r + d) else some (0x2A0003E0 + (n / 8) <<< 31 + r <<< 16 + d)
  | .get n d (.imm k) =>
    let one (k : Nat) := (List.range (n / 2)).find? fun h => k >>> (16 * h) < 65536 ∧ k % 2 ^ (16 * h) = 0
    match one k with
    | some h => some (0x52800000 + (n / 8) <<< 31 + h <<< 21 + (k >>> (16 * h)) <<< 5 + d)
    | none => (one (2 ^ 64 - 1 - k)).map fun h => 0x12800000 + (n / 8) <<< 31 + h <<< 21 + ((2 ^ 64 - 1 - k) >>> (16 * h)) <<< 5 + d
  | .movk d k s => some (0xF2800000 + (s / 16) <<< 21 + k <<< 5 + d)
  | .lea d ⟨n, none, _, k⟩ => ((imm12 k).map fun i => 0x91000000 + i <<< 10 + 32 * n + d).or
      ((imm12 (2 ^ 64 - k)).map fun i => 0xD1000000 + i <<< 10 + 32 * n + d)
  | .lea d ⟨n, some m, s, _⟩ => some (0x8B000000 + m <<< 16 + s <<< 10 + 32 * n + d)
  | .near d off => let o := rel off 21 1; some (0x10000000 + (o % 4) <<< 29 + (o / 4) <<< 5 + d)
  | .cmp n (.imm k) => (imm12 k).map fun i => 0xF100001F + i <<< 10 + 32 * n
  | .cmp n (.reg m) => some (0xEB00001F + m <<< 16 + 32 * n)
  | .pick c d (.imm 1) (.imm 0) => some (0x1A9F07E0 + (cc c ^^^ 1) <<< 12 + d)
  | .pick c d a b => do pure (0x9A800000 + (← zr b) <<< 16 + cc c <<< 12 + 32 * (← zr a) + d)
  | .vec op v d n (.imm k) => some ((if op = .shl then 0x4F005400 + (v + k) <<< 16 else 0x6F000400 + (2 * v - k) <<< 16) + 32 * (n % 32) + d % 32)
  | .vec op v d n (.reg m) => (match op with
      | .add => some (0x4E208400 + (v.log2 - 3) <<< 22) | .sub => some (0x6E208400 + (v.log2 - 3) <<< 22) | .mul => some 0x4E609C00
      | .and => some 0x4E201C00 | .or => some 0x4EA01C00 | .xor => some 0x6E201C00 | _ => none).map
      (· + (m % 32) <<< 16 + 32 * (n % 32) + d % 32)
  | .dup v d n => some (0x4E000C00 + (v / 8) <<< 16 + 32 * n + d % 32)
  | .jump none 0 => some 0xD503245F
  | .jump none off => some (0x14000000 + rel off 26 4)
  | .jump (some c) off => some (0x54000000 + rel off 19 4 <<< 5 + cc c)
  | .call none (.imm off) => some (0x94000000 + rel off 26 4)
  | .call none (.reg n) => some (0xD63F0000 + 32 * n)
  | .push _ _ r => some (if r < 32 then 0xF81F0FE0 + r else 0x3C9F0FE0 + r % 32)
  | .pop _ _ r => some (0xF84107E0 + r)
  | .ret none => some 0xD65F03C0
  | _ => none
/-- The word of m, if there is one that the decoder reads as m. -/
def enc (m : Mop) : Option Nat := (guess m).filter fun w => w < 2 ^ 32 ∧ operation w = some m

/-- Operations that put the constant k into d, all of them moves in the sense of Num.free. -/
def constant (d k : Nat) : List Mop :=
  let part (h : Nat) := k >>> (16 * h) % 65536
  if (enc (.get 8 d (.imm k))).isSome then [.get 8 d (.imm k)]
  else if k < 2 ^ 32 ∧ (enc (.get 4 d (.imm (k + 2 ^ 64 - 2 ^ 32)))).isSome then [.get 4 d (.imm (k + 2 ^ 64 - 2 ^ 32))] else
  let full := (List.range 4).countP (part · = 65535) > (List.range 4).countP (part · = 0)
  let fill := if full then 65535 else 0
  match (List.range 4).filter (part · ≠ fill) with
  | h :: hs => .get 8 d (.imm (if full then 2 ^ 64 - 1 - (65535 - part h) <<< (16 * h) else part h <<< (16 * h))) ::
      hs.map fun h => .movk d (part h) (16 * h)
  | [] => []
/-- d := n + k for k below 2^24, in one or two operations; down: n - k. -/
def addTo (d n k : Nat) (down := false) : List Mop :=
  let sgn (k : Nat) := if down then (2 ^ 64 - k) % 2 ^ 64 else k
  if (imm12 k).isSome then [.lea d ⟨n, none, 0, sgn k⟩]
  else [.lea d ⟨n, none, 0, sgn (k / 4096 * 4096)⟩, .lea d ⟨d, none, 0, sgn (k % 4096)⟩]

end Small.A64
