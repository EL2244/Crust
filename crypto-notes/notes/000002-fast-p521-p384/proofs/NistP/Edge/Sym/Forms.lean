import NistP.Edge.Sym.Exec
/-!
# The forms in which the helper functions give their results, and shorter ones
-/
namespace NistP.Edge.Sym
open Isa

def Form.c (n : Nat) : Atom := .c (BitVec.ofNat 64 n)
def Form.o (p : Isa.Op) (a b : Atom) (d : Atom := .c 0) : Stmt := .op p a b d
open Form

def isZeroRule (name : String) : Rule :=
  ⟨name, [.arg 0], [top], [.ret], [top],
   ⟨1, [o .xor (.n 0) (c top), o .sub (.n 0) (c 1), o .and (.n 1) (.n 2), o .sar (.n 3) (c 63)], [.n 4]⟩,
   ⟨1, [o .eqz (.n 0) (c 0), o .sub (c 0) (.n 1)], [.n 2]⟩⟩

def lessNice : Fn := ⟨2, [o .ltu (.n 0) (.n 1), o .sub (c 0) (.n 2)], [.n 3]⟩
def isLessRule (name : String) : Rule :=
  ⟨name, [.arg 0, .arg 1], [top, top], [.ret], [top],
   ⟨2, [o (.borrow 64) (.n 0) (.n 1), o .sbb (c 0) (c 0) (.n 2)], [.n 3]⟩, lessNice⟩
def isLessRule' (name : String) : Rule :=
  ⟨name, [.arg 0, .arg 1], [top, top], [.ret], [top],
   ⟨2, [o (.borrow 64) (.n 0) (.n 1), o .sub (c 0) (.n 2)], [.n 3]⟩, lessNice⟩

def chooseRule (name : String) : Rule :=
  ⟨name, [.arg 0, .arg 1, .arg 2], [top, top, top], [.ret], [top],
   ⟨3, [o .xor (.n 1) (.n 2), o .and (.n 0) (.n 3), o .xor (.n 2) (.n 4)], [.n 5]⟩,
   ⟨3, [o (.tern 202) (.n 0) (.n 1) (.n 2)], [.n 3]⟩⟩

def bitMaskRule (name : String) : Rule :=
  ⟨name, [.arg 0, .arg 1], [top, 63], [.ret], [top],
   ⟨2, [o .sub (c 63) (.n 1), o .shl (.n 0) (.n 2), o .sar (.n 3) (c 63)], [.n 4]⟩,
   ⟨2, [o .shr (.n 0) (.n 1), o .and (.n 2) (c 1), o .sub (c 0) (.n 3)], [.n 4]⟩⟩

def zerosRule (name : String) (p : Isa.Op) : Rule :=
  ⟨name, [.arg 0], [top], [.ret], [64], ⟨1, [o p (.n 0) (c 0), o .mux (.n 0) (.n 1) (c 64)], [.n 2]⟩, ⟨1, [o p (.n 0) (c 0)], [.n 1]⟩⟩

def sumRaw : Fn := ⟨3, [o .add (.n 0) (.n 1), o (.carry 64) (.n 0) (.n 1), o .adc (c 0) (c 0) (.n 4),
  o .add (.n 3) (.n 2), o (.carry 64) (.n 3) (.n 2), o .adc (.n 5) (c 0) (.n 7)], [.n 6, .n 8]⟩
def sumNice : Fn := ⟨3, [o .adc (.n 0) (.n 1) (.n 2), o (.carry 64) (.n 0) (.n 1) (.n 2)], [.n 3, .n 4]⟩
def diffRaw : Fn := ⟨3, [o .sub (.n 0) (.n 1), o (.borrow 64) (.n 0) (.n 1), o .sbb (c 0) (c 0) (.n 4),
  o .sub (.n 3) (.n 2), o (.borrow 64) (.n 3) (.n 2), o .sbb (.n 5) (c 0) (.n 7), o .and (.n 8) (c 1)], [.n 6, .n 9]⟩
def diffNice : Fn := ⟨3, [o .sbb (.n 0) (.n 1) (.n 2), o (.borrow 64) (.n 0) (.n 1) (.n 2)], [.n 3, .n 4]⟩

/-- The carry as the built-in functions take it from a byte. -/
def carryIn : List Stmt := [o (.ext 0 8) (.n 2) (c 0), o .add (.n 3) (c 255), o .shr (.n 4) (c 8)]
def twoSteps (add : Bool) (x : Nat) : List Stmt :=
  let (f, g, h) : Isa.Op × Isa.Op × Isa.Op := if add then (.add, .carry 64, .adc) else (.sub, .borrow 64, .sbb)
  [o f (.n 0) (.n 1), o g (.n 0) (.n 1), o h (c 0) (c 0) (.n (x + 2)), o f (.n (x + 1)) (.n x), o g (.n (x + 1)) (.n x),
   o h (.n (x + 3)) (c 0) (.n (x + 5))]
def carryRule (name : String) (add : Bool) (raw : Fn) : Rule :=
  ⟨name, [.arg 1, .arg 2, .cell 0], [top, top, 1], [.ret, .cell 0], [top, 1], raw, if add then sumNice else diffNice⟩

def addX86 : Fn := ⟨3, carryIn ++ twoSteps true 5 ++ [o (.ext 0 8) (.n 11) (c 0)], [.n 9, .n 12]⟩
def subX86 : Fn := ⟨3, carryIn ++ twoSteps false 5 ++ [o .shr (.n 11) (c 63)], [.n 9, .n 12]⟩
def addPlain : Fn := ⟨3, [o (.ext 0 8) (.n 2) (c 0)] ++ twoSteps true 3 ++ [o (.ext 0 8) (.n 9) (c 0)], [.n 7, .n 10]⟩
def subPlain : Fn := ⟨3, [o (.ext 0 8) (.n 2) (c 0)] ++ twoSteps false 3 ++ [o .and (.n 9) (c 1)], [.n 7, .n 10]⟩
def addLong : Fn := ⟨3, [o (.ext 0 8) (.n 2) (c 0), o .add (.n 0) (.n 1), o (.carry 64) (.n 0) (.n 1), o .adc (c 0) (c 0) (.n 5),
  o .add (.n 4) (.n 3), o (.carry 64) (.n 4) (.n 3), o .adc (c 0) (c 0) (.n 8), o .or (.n 6) (.n 9), o (.ext 0 8) (.n 10) (c 0)], [.n 7, .n 11]⟩
def subLong : Fn := ⟨3, [o (.ext 0 8) (.n 2) (c 0), o .sub (.n 0) (.n 1), o (.borrow 64) (.n 0) (.n 1), o .sbb (c 0) (c 0) (.n 5),
  o .sub (.n 4) (.n 3), o (.borrow 64) (.n 4) (.n 3), o .sbb (c 0) (c 0) (.n 8), o .or (.n 6) (.n 9), o .shr (.n 10) (c 63)], [.n 7, .n 11]⟩

def smulRule (name : String) : Rule :=
  ⟨name, [.arg 0, .arg 1], [2 ^ 63 - 1, 2 ^ 63 - 1], [.lo, .hi], [top, top],
   ⟨2, [o .mul (.n 0) (.n 1), o .umulh (.n 0) (.n 1)], [.n 2, .n 3]⟩, ⟨2, [o .mul (.n 0) (.n 1), o .smulh (.n 0) (.n 1)], [.n 2, .n 3]⟩⟩

def cRules : List Rule :=
  [smulRule "fastp_w_smulw", isZeroRule "fastp_w_is_zero", isLessRule "fastp_w_is_less", chooseRule "fastp_w_choose", bitMaskRule "fastp_w_bit_mask",
   zerosRule "fastp_w_ctz" .tzcnt, zerosRule "fastp_w_clz" .lzcnt,
   carryRule "fastp_w_addc" true addX86, carryRule "fastp_w_subb" false subX86, carryRule "fastp_w_addc" true addLong,
   carryRule "fastp_w_subb" false subLong, carryRule "fastp_w_addc" true addPlain, carryRule "fastp_w_subb" false subPlain]

def goRules : List Rule :=
  [isZeroRule "isZero", isLessRule' "isLess", chooseRule "choose", bitMaskRule "bitMask", zerosRule "ctz" .tzcnt, zerosRule "clz" .lzcnt,
   ⟨"bits.Add64", [.arg 0, .arg 1, .arg 2], [top, top, 1], [.lo, .hi], [top, 1], sumRaw, sumNice⟩,
   ⟨"bits.Sub64", [.arg 0, .arg 1, .arg 2], [top, top, 1], [.lo, .hi], [top, 1], diffRaw, diffNice⟩]

def truth (x : Nat) : List Stmt := [o .add (.n x) (c 255), o .shr (.n (x + 1)) (c 8)]
def flagIn : List Stmt := [o .add (.n 2) (c 255), o (.carry 64) (.n 2) (c 255), o .adc (c 0) (c 0) (.n 4), o .shr (.n 3) (c 8),
  o .shl (.n 5) (c 56), o .or (.n 6) (.n 7), o .shr (.n 5) (c 8)]
def addRust : Fn := ⟨3, flagIn ++ [o .add (.n 0) (.n 1), o (.carry 64) (.n 0) (.n 1), o .adc (c 0) (c 0) (.n 11), o .add (.n 10) (.n 8),
  o (.carry 64) (.n 10) (.n 8), o .adc (.n 12) (.n 9) (.n 14)] ++ truth 15, [.n 13, .n 17]⟩
def subRust : Fn := ⟨3, flagIn ++ [o .sub (.n 0) (.n 1), o (.borrow 64) (.n 0) (.n 1), o .sbb (c 0) (c 0) (.n 11), o .sub (.n 10) (.n 8),
  o (.borrow 64) (.n 10) (.n 8), o .sbb (.n 12) (.n 9) (.n 14), o .shr (.n 15) (c 63)] ++ truth 16, [.n 13, .n 18]⟩

def addOver : Fn := ⟨3, [o .add (.n 0) (.n 1), o (.carry 64) (.n 0) (.n 1), o .adc (c 0) (c 0) (.n 4),
  o .add (.n 3) (.n 2), o (.carry 64) (.n 3) (.n 2), o .adc (c 0) (c 0) (.n 7), o .or (.n 5) (.n 8)], [.n 6, .n 9]⟩
def subOver : Fn := ⟨3, [o .sub (.n 0) (.n 1), o (.borrow 64) (.n 0) (.n 1), o .sbb (c 0) (c 0) (.n 4), o .shr (.n 5) (c 63),
  o .sub (.n 3) (.n 2), o (.borrow 64) (.n 3) (.n 2), o .sbb (c 0) (c 0) (.n 8), o .shr (.n 9) (c 63), o .or (.n 6) (.n 10)], [.n 7, .n 11]⟩

def pairRule (name : String) (add : Bool) (raw : Fn) : Rule :=
  ⟨name, [.arg 0, .arg 1, .arg 2], [top, top, 1], [.lo, .hi], [top, 1], raw, if add then sumNice else diffNice⟩

def rustRules : List Rule :=
  [isZeroRule "fastp::words::is_zero", isLessRule "fastp::words::is_less", chooseRule "fastp::words::choose",
   bitMaskRule "fastp::words::bit_mask", zerosRule "fastp::words::ctz" .tzcnt, zerosRule "fastp::words::clz" .lzcnt,
   pairRule "fastp::words::addc" true addRust, pairRule "fastp::words::subb" false subRust,
   pairRule "fastp::words::addc" true addOver, pairRule "fastp::words::subb" false subOver]

def subBoth : Fn := ⟨3, [o .sub (.n 0) (.n 1), o (.borrow 64) (.n 0) (.n 1), o .sbb (c 0) (c 0) (.n 4),
  o .sub (.n 3) (.n 2), o (.borrow 64) (.n 3) (.n 2), o .sbb (c 0) (c 0) (.n 7), o .or (.n 5) (.n 8), o .shr (.n 9) (c 63)], [.n 6, .n 10]⟩

/-- The carry is behind the third argument. -/
def lastRule (name : String) (add : Bool) (raw : Fn) : Rule :=
  ⟨name, [.arg 0, .arg 1, .cell 2], [top, top, 1], [.ret, .cell 2], [top, 1], raw, if add then sumNice else diffNice⟩

def smallRules : List Rule :=
  [lastRule "adc" true addX86, lastRule "sbb" false subX86, lastRule "adc" true addOver, lastRule "sbb" false subBoth,
   lastRule "adc" true sumRaw, lastRule "sbb" false diffRaw]

end NistP.Edge.Sym
