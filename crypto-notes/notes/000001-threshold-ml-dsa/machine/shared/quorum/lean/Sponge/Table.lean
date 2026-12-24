import Sponge.Def
import Lang.LinkDef
/-! The permutation as program text: a table, in the place of the body of keccak_f. -/
namespace Threshold.Lang
open Sponge (lanesOf)

/-- An empty loop, the loads of the lanes, and the stores of the values e j. -/
def tableOf (e : Nat → Expr) : Stmt := .seq (.for 25 (.lit 0) (.lit 0) .skip) (.seq
  ((List.range 25).foldr (fun j => .seq (.set j (.get 0 (.lit j)))) .skip) ((List.range 25).foldr (fun j => .seq (.put 0 (.lit j) (e j))) .skip))
/-- The body b in all calls of keccak_f. -/
def withBody (b : Stmt) : Stmt → Stmt
  | .seq x y => .seq (withBody b x) (withBody b y)
  | .ite c x y => .ite c (withBody b x) (withBody b y)
  | .for i lo hi x => .for i lo hi (withBody b x)
  | .call h x res y args arrs => .call h (if h.name = "keccak_f" then b else withBody b x) res y args arrs
  | c => c
def Proc.with (b : Stmt) (p : Proc) : Proc := { p with body := if p.head.name = "keccak_f" then b else withBody b p.body }
variable (π : Sponge.St → Sponge.St)
/-- The variables 0 to 24 hold the lanes of x. -/
def hit (x : Sponge.St) : Expr :=
  (List.range 25).foldr (fun j => .bin .and .u8 (.bin .eq .u64 (.var j) (.lit (rd (lanesOf x) j)))) (.lit 1)
def pick (i : Nat) : List Sponge.St → Expr
  | [] => .lit 0
  | x :: l => .sel (hit x) (.lit (rd (lanesOf (π x)) i)) (pick i l)
noncomputable def table : Stmt := tableOf fun j => pick π j (MM.univ _)
noncomputable abbrev Stmt.on (c : Stmt) : Stmt := withBody (table π) c
noncomputable abbrev Proc.on (p : Proc) : Proc := p.with (table π)

/-- A body with the leakage of every table. -/
def flat : Stmt := tableOf fun _ => .lit 0
/-- The leakage of the sponge over a table, on inputs and an output of these lengths. -/
def hashLeaksOn (d : Dom) (parts : List Nat) (out : Nat) : Events :=
  (trace keccakOracle ((hasher d parts.length).with flat) ((parts ++ [out]).map (List.replicate · 0)) ++ [Ev.leak []]).filter (·.isLeak)
end Threshold.Lang
