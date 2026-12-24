import NistP.GoSmall.Check.Scan
import NistP.GoSmall.Check.Find
/-! # The search for what the checks of Check/Scan.lean are given.  Not trusted. -/
namespace NistP.GoSmall.Asm
open Isa Isa.Core Isa.X86 Isa.Sym NistP.Word

def Scanner.find (p : Program) (name : String) (limbs : Nat) (bias : List W) : Scanner :=
  let nD := p.data.length
  let entry := entryOf p name
  let code := p.code.zipIdx.drop entry
  let jumps := code.filterMap fun | ({ mn := .s (.jcc .g), ops := [.label (.code i)], .. }, k) => some (i, k + 1) | _ => none
  let (group, out) := jumps.headD default
  let signs := ((code.drop (out - entry)).findSome? fun x => if x.1.mn == .v .vpbroadcastq then some x.2 else none).getD 0
  let U : Scanner := { entry, block := (jumps.getD 1 default).1, group, out, signs, limbs, bias }
  let back (x : Nat) : Val := if 4 < x then .code U.block else .inp (1 + 8 * limbs)
  { U with
    pickAll := (ran p (U.body nD 1) (.code out)).2
    heads := [1, 2, 3, 4].map fun x => (ran p (U.head nD x) (.code group)).2
    tails := [1, 2, 3, 4].map fun x => (ran p (U.tail nD x) (back x)).2
    steps := [stepsTo p (U.first nD 0) (.code U.block), stepsTo p (U.head nD 1 0) (.code group), stepsTo p (U.body nD 1 0) (.code out),
      stepsTo p (U.put nD 1 0) (.code signs), stepsTo p (U.tail nD 5 0) (back 5), stepsTo p (U.tail nD 1 0) (back 1)] }

def negation384 : List W := [0x20002fffffffd, 0x1fffffffffffe, 0x2fffcfffffffb] ++ List.replicate 5 0x2fffffffffffd
def negation521 : List W := List.replicate 4 0x1fffffffffffe ++ List.replicate 7 0xfffffffffffe

end NistP.GoSmall.Asm
