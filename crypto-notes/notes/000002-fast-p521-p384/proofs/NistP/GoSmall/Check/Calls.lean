import Isa.Contract
/-! # Contracts of the units without a loop over elements, and what a lookup is (part of the statements) -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86

def regs (l : List (Loc × Val)) : List (Place × Val) := l.map fun e => (.reg e.1, e.2)
/-- What vzeroupper leaves. -/
def uppers : List (Loc × Val) := (List.range 96).map fun i => (Loc.v (i / 6) (2 + i % 6), .c 0)

/-- An argument on Go's stack: a number, a word that is not read, a pointer to given words, or a pointer with runs of words (first, count) behind it. -/
inductive Param where
  | word (v : Nat)
  | unused
  | words (l : List W)
  | buf (runs : List (Nat × Nat)) (written : Bool)

/-- The contract of a function without a frame under ABI0.  Inputs are the words of the buffers in order and the return
address; results are the words of the buffers that are written.  The stack pointer, the frame pointer, MXCSR (on arm64 also x18, g in x28,
x30, FPCR and DIT) are kept; on amd64 the upper parts of the first sixteen vector registers end cleared. -/
def leaf (a64 : Bool) (nD entry : Nat) (ps : List Param) : Contract :=
  let sp := if a64 then A64.spLoc else 4
  let kept := if a64 then [sp, A64.xLoc 18, A64.xLoc 28, A64.xLoc 29, A64.xLoc 30, A64.fpcrLoc, A64.ditLoc] else [sp, 5, Loc.mxcsr]
  let cells (all : Bool) := ps.zipIdx.flatMap fun
    | (.buf rs w, i) => if all || w then rs.flatMap fun r => (List.range' r.1 r.2).map (Place.cell (nD + 1 + i)) else []
    | _ => []
  let ins := cells true
  { entry
    regions := ⟨nD, 0, 8 * (ps.length + 1), false⟩ :: ps.zipIdx.flatMap fun
      | (.buf rs w, i) => rs.map fun r => ⟨nD + 1 + i, 8 * r.1, 8 * (r.1 + r.2), w⟩
      | (.words l, i) => [⟨nD + 1 + i, 0, 8 * l.length, false⟩]
      | _ => []
    aligns := if a64 then [(nD, 16, 0)] else []
    pre := (.reg sp, .ptr nD 0) :: (ps.zipIdx.flatMap fun
        | (.word v, i) => [(.cell nD (i + 1), .c (.ofNat 64 v))]
        | (.buf .., i) => [(.cell nD (i + 1), .ptr (nD + 1 + i) 0)]
        | (.words l, i) => (.cell nD (i + 1), .ptr (nD + 1 + i) 0) :: l.zipIdx.map fun e => (.cell (nD + 1 + i) e.2, .c e.1)
        | _ => []) ++
      (ins ++ [if a64 then Place.reg (A64.xLoc 30) else .cell nD 0]).zipIdx.map fun e => (e.1, .inp e.2)
    post := (cells false).zipIdx.map (fun e => (e.1, .out e.2)) ++ (.reg sp, .ptr nD (if a64 then 0 else 8)) :: regs (if a64 then [(A64.xLoc 30, .inp ins.length)] else uppers) ++
      ((List.range Loc.count).filter (!kept.contains ·)).map fun l => (.reg l, .any)
    exit := .inp ins.length
    pub := [] }

/-- Under its contract the code ends, keeps to its memory, shows an observer addresses only, and relates inputs and results by R. -/
def Meets (env : Env) (p : Program) (c : Contract) (R : List W → List W → Prop) : Prop :=
  ∃ f, Valid env p c f (fun _ => True) ∧ ∀ x, R x (f x)

/-- A lookup: result out j k, for j < n and k < limbs, is input entry k e for the index e above the lowest bit of digit j (16 bits, four
to a word, from input digits on), or input bias + k less that if negate and the digit is odd. -/
structure Look where
  n : Nat
  limbs : Nat
  size : Nat
  digits : Nat
  negate : Option Nat
  out : Nat → Nat → Nat
  entry : Nat → Nat → Nat
  width : Nat := 16

/-- The low `width` of the 16 bits of digit j. -/
def Look.digit (L : Look) (x : List W) (j : Nat) : Nat := (x.getD (L.digits + j / 4) 0).toNat >>> (16 * (j % 4)) % 2 ^ L.width

def Look.Holds (L : Look) (x y : List W) : Prop :=
  ∀ j, j < L.n → L.digit x j / 2 < L.size → ∀ k, k < L.limbs → y.getD (L.out j k) 0 =
    match L.negate, L.digit x j % 2 with
    | some b, 1 => x.getD (b + k) 0 - x.getD (L.entry k (L.digit x j / 2)) 0
    | _, _ => x.getD (L.entry k (L.digit x j / 2)) 0

/-- scanThree(z, t, limbs, groups, digits): three limbs of four elements; the table has groups of four entries, limb by limb; the top bit of a digit is ignored. -/
def threeCall (nD entry groups limbs : Nat) : Contract :=
  leaf true nD entry [.buf ((List.range 4).map fun j => (j * limbs, 3)) true, .buf ((List.range groups).map fun g => (g * 4 * limbs, 12)) false,
    .word limbs, .word groups, .buf [(0, 1)] false]

def threeLook (groups : Nat) : Look :=
  ⟨4, 3, 4 * groups, 12 + 12 * groups, none, fun j k => 3 * j + k, fun k e => 12 + 12 * (e / 4) + 4 * k + e % 4, 15⟩

/-- drain(w *uint64): the word ends zero, and so do the 80 words of the stack below the saved BP, which is public; AX, CX, X0 and the flags are lost, and everything else is kept. -/
def drainCall (nD entry : Nat) : Contract :=
  ⟨entry, [⟨nD, 0, 648, true⟩, ⟨nD, 648, 664, false⟩, ⟨nD + 1, 0, 8, true⟩], [], [(.reg 4, .ptr nD 648), (.reg 5, .inp 0), (.cell nD 82, .ptr (nD + 1) 0), (.cell nD 81, .inp 1)],
    (.cell (nD + 1) 0, .c 0) :: (List.range 80).map (fun i => (.cell nD i, .c 0)) ++ (.cell nD 80, .inp 0) :: (.reg 4, .ptr nD 656) :: (.reg 5, .inp 0) ::
      regs ([0, 1, Loc.cf, Loc.zf, Loc.sf, Loc.of, Loc.v 0 0, Loc.v 0 1].map (·, .any)), .inp 1, [0]⟩

/-- zeroRegisters(level) on amd64: the general registers but SP, BP and R14, the flags, and the vector registers end as constants: the low 128
bits of the first sixteen at level 0, all of these at level 1, all thirty-two and the masks at level 2.  Everything else is kept. -/
def zeroCall (nD entry level : Nat) : Contract :=
  let vectors := (List.range (if level = 2 then 32 else 16)).flatMap fun r => (List.range (if level = 0 then 2 else 8)).map (Loc.v r)
  let zeros := [0, 1, 2, 3, 6, 7, 8, 9, 10, 11, 12, 13, 15, Loc.cf, Loc.sf, Loc.of] ++ vectors ++ if level = 2 then (List.range 8).map Loc.k else []
  ⟨entry, [⟨nD, 0, 16, false⟩], [], [(.reg 4, .ptr nD 0), (.cell nD 1, .c (.ofNat 64 level)), (.cell nD 0, .inp 0)],
    regs ((4, .ptr nD 8) :: (Loc.zf, .c 1) :: zeros.map (·, .c 0)), .inp 0, []⟩

/-- zeroRegistersArm(): the general registers but x18 and x28 to x30, the flags, and the vector registers (with the upper half of 256 bits
of SVE) end as constants.  Everything else is kept, and no memory is touched. -/
def zeroCallArm (entry : Nat) : Contract :=
  let zeros := ((List.range 28).erase 18).map A64.xLoc ++ [A64.nLoc, A64.vLoc] ++ (List.range 32).flatMap fun r => (List.range 4).map (Loc.v r)
  ⟨entry, [], [], [(.reg (A64.xLoc 30), .inp 0)], regs ((A64.xLoc 30, .inp 0) :: (A64.zLoc, .c 1) :: (A64.cLoc, .c 1) :: zeros.map (·, .c 0)), .inp 0, []⟩

end NistP.GoSmall.Asm
