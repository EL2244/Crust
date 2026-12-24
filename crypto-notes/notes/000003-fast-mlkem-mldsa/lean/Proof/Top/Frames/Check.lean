import Proof.Top.Depth
import Proof.Top.Command
import Proof.Top.Backs
import Gen.Text.Cleared
/-! # A check of the stack of C code -/
namespace PQ.Frames
open NistP.Edge Lean Elab Command Meta
open Top (code linked deep)

def find : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | e :: r, k => bif Nat.beq e.1 k then e.2 else find r k

def table (out : String → Nat) (t : List (Nat × Nat)) (f : String) : Nat := max (out f) (find t (code f))

def fits (P : Program) (d : String → Nat) : Bool := P.funcs.all fun e => (need d e.2.body).any fun n => Nat.ble (16 + 8 * e.2.vars + n) (d e.1)

theorem Fits.of {P out t} (h : fits P (table out t) = true) : Fits P out (table out t) :=
  ⟨fun _ => Nat.le_max_left .., fun e m => by
    obtain ⟨n, a, b⟩ := (Option.any_eq_true ..).1 (List.all_eq_true.1 h e m)
    exact ⟨n, a, Nat.le_of_ble_eq_true b⟩⟩

def below (P : Program) (d : String → Nat) (target : String) (limits : List (String × Nat)) : Bool :=
  limits.all fun e => let f := "fastpq_" ++ e.1 ++ "_" ++ target
    (P.funcs.find? (Nat.beq (code f) <| code ·.1)).any (·.1 == f) && Nat.ble (d f) (1024 * e.2)

theorem Below.of {P out target limits} (t) (h : fits P (table out t) = true) (k : below P (table out t) target limits = true) :
    Below P out target limits :=
  ⟨_, .of h, fun e m => by
    have := List.all_eq_true.1 k e m
    simp only [Bool.and_eq_true, Option.any_eq_true, beq_iff_eq, Nat.ble_eq] at this
    obtain ⟨⟨x, a, b⟩, c⟩ := this
    exact ⟨List.lookup_isSome_iff.2 ⟨x, List.mem_of_find?_eq_some a, by simp [b]⟩, c⟩⟩

/-- `c_depths N files out` defines `N`, the least table that fits. -/
elab "c_depths " N:ident files:term:max out:term:max : command => liftTermElabM <| deep do
  let fs := (← unsafe Term.evalTerm (List Program) (mkApp (mkConst ``List [0]) (mkConst ``Program)) files).flatMap (·.funcs)
  let o ← unsafe Term.evalTerm (String → Nat) (← mkArrow (mkConst ``String) (mkConst ``Nat)) out
  let mut d : Std.HashMap String Nat := {}
  for _ in [0:16] do
    for (f, F) in fs do
      let some n := need (fun g => d.getD g (o g)) F.body | throwError "{f} has no bound"
      d := d.insert f (max (d.getD f (o f)) (16 + 8 * F.vars + n))
  let t := d.toList.map fun e => (code e.1, e.2)
  addAndCompile <| .defnDecl { name := (← getCurrNamespace) ++ N.getId, levelParams := [], type := toTypeExpr (List (Nat × Nat)), value := toExpr t, hints := .abbrev, safety := .safe }

end PQ.Frames
