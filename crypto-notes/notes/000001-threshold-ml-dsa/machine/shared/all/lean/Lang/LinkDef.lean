import Lang.KeccakProg
import Lang.Trace
import Fips.Keccak
/-! Linking: each xof becomes a call of the sponge. -/
namespace Threshold.Lang
open Kp

def domName : Dom → String | .shake256 => "shake256" | .shake128 => "shake128" | .cshake => "cshake256"
def domRate : Dom → Nat | .shake128 => 168 | _ => 136
def domSuffix : Dom → Nat | .cshake => 0x04 | _ => 0x1F
def whole (a : Nat) : Slice := ⟨a, .lit 0, .len a⟩
def Proc.call (p : Proc) (x : Option Nat) (args : List Expr) (arrs : List Nat) : Stmt :=
  .call p.head p.body p.res x args (arrs.map whole)

/-- Absorbs the n arrays j, j + 1, ... into the state, which is array k + 1, and fills array k. -/
def absorbs (d : Dom) (k : Nat) : Nat → Nat → Stmt
  | 0, _ => sponge_squeeze.call none [.var 0, .lit (domRate d), .lit (domSuffix d)] [k + 1, k]
  | n + 1, j => .seq (sponge_absorb.call (some 0) [.var 0, .lit (domRate d)] [k + 1, j]) (absorbs d k n (j + 1))

/-- The function d on an input of k parts: arrays 0 to k - 1 are the parts, k is the output, k + 1 the state. -/
def hasher (d : Dom) (k : Nat) : Proc where
  head := {
    name := domName d ++ "_" ++ toString k, nargs := 0, vars := [⟨"pos", .u64, .pub⟩]
    params := (List.range k).map (fun j => ⟨"m" ++ toString j, .u8, .any, none, false⟩) ++ [⟨"out", .u8, .any, none, true⟩]
    locals := [⟨"state", .u64, .any, some 25, false⟩] }
  body := .seq (.set 0 (.lit 0))
    (if d = .cshake then .seq (sponge_start.call none [] [k + 1]) (absorbs d k k 0) else absorbs d k k 0)
  res := .lit 0

def Stmt.link : Stmt → Stmt
  | .seq a b => .seq a.link b.link
  | .ite c a b => .ite c a.link b.link
  | .for i lo hi b => .for i lo hi b.link
  | .call h b res x args arrs => .call h b.link res x args arrs
  | .xof d dst parts =>
    let p := hasher d parts.length
    .call p.head p.body p.res none [] (parts ++ [dst])
  | c => c
def Proc.link (p : Proc) : Proc := { p with body := p.body.link }

/-- Every output of an xof has a literal length below 2^64. -/
def Stmt.linkable : Stmt → Bool
  | .seq a b | .ite _ a b => a.linkable && b.linkable
  | .for _ _ _ b | .call _ b .. => b.linkable
  | .xof _ ⟨_, _, .lit n⟩ _ => n < 2 ^ 64
  | .xof .. => false
  | _ => true

/-- The leakage of the sponge on inputs and an output of these lengths: that of its run on zeros. -/
def hashLeaks (d : Dom) (parts : List Nat) (out : Nat) : Events :=
  (trace keccakOracle (hasher d parts.length) ((parts ++ [out]).map (List.replicate · 0)) ++ [Ev.leak []]).filter (·.isLeak)
/-- Puts the leakage of the sponge in the place of each call of a function. -/
def expand (t : Events) : Events := t.flatMap fun
  | .hash d parts out => hashLeaks d parts out
  | e => [e]

end Threshold.Lang
