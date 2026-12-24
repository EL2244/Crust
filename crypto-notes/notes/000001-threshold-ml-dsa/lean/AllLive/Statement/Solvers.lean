import AllLive.Statement.KeyOnly
import AllLive.Statement.Quantum
/-! # The all-live signer: the reductions as quantum programs

What gives `QuantumBound` its meaning. The game answers a call of an oracle by that one call, and each reduction of the
bound is a quantum program around the adversary, in the sense of `Common.Hop.Reduction`. Calls are counted, and gates are
not. A reduction keeps its private oracles as uniform random functions and reads its tables at the called point.

The quantum bound ends at SelfTargetMSIS in the form with two calls. `Published` and `KeyOnlyEnd` serve classical calls
alone, the step of `Quantum.OneOracleQuantum` is not joined here, and no quantum bound uses the clause on `toForgery`. -/
noncomputable section
namespace AllLive
open Classical Common Common.Hop Finset
open Rime (B Key Strings)

/-- The types of the answers of all oracles. -/
def kinds (r : Row) : List Type := [Out, Mat, Vec 5 (Fin 9) × Vec 6 (Fin 9), Rho, Vec 5 (Fin 256) × Vec 6 (Fin 256), Dig, Key,
  Share r, Seed, Strings, Pad r.bits, Fin r.K → B 8, Vec 5 (B 10), r.Wraps]
/-- The game answers a call of an oracle by that one call, with no draw and no change of state, and each oracle is
uniform on one of these types. -/
def Host : Prop := ∀ G : Setting, (∀ z s, (game G).host (.inl z) s = .ask (.inr z) fun y => .ret (y, s)) ∧
  Uniform (game G).ν (kinds G.r)

variable {G : Setting}
/-- The reply to a request that is refused. It fills the routines below at requests, where they are never run. -/
def Req.refused : (x : Req G) → x.Rep | .load .. => false | .deal _ | .commit _ | .reveal .. | .flag .. | .respond .. => none
/-- The distinguisher against the KEM answers a call from its own table of the oracles. -/
def fromOwn (_ : Unit) : (x : Ora G.r G.κ ⊕ Req G) → Prog (Empty ⊕ Ora G.r G.κ ⊕ Use G.r) (Two Nothing (Apart G)) (Reply G x)
  | .inl z => call (R := Two Nothing (Apart G)) (.inr (.inl z))
  | .inr x => pure x.refused
/-- The tables of the lattice reductions: the matrix at its seed, the cells written at seeds that were sent, and the
points of the hash that were set. -/
abbrev Tables (G : Setting) := ((Rho × Mat) × Outer.Written G) × Inner.Cover
/-- At most `qc` cells are written, and at most `8 qs K` points are set. -/
def Tables.Few (t : Tables G) : Prop :=
  {p | t.1.2 p ≠ none}.encard ≤ G.qc ∧ {y | t.2 y ≠ none}.encard ≤ (8 * (G.qs * G.r.K) : ℕ)
/-- The lattice reductions answer a call from these tables, else by the hash of the problem or by private functions. -/
def fromTables (t : Tables G) : (x : Ora G.r G.κ ⊕ Req G) →
    Prog (Bytes ⊕ Outer.Side G ⊕ Empty) (Two (fun _ => Out) (Two Outer.Side.Ans Nothing)) (Reply G x) :=
  let R := Two (fun _ : Bytes => Out) (Two (Outer.Side.Ans (G := G)) Nothing)
  let own (z : Outer.Side G) := call (R := R) (.inr (.inl z))
  fun
  | .inl (.inl y) => (t.2 y).elim (call (R := R) (.inl y)) pure
  | .inl (.inr (.expandA rho)) => if rho = t.1.1.1 then pure t.1.1.2 else own (.point (.expandA rho))
  | .inl (.inr (.commit gid j sd)) => (t.1.2 (gid, j, sd)).elim (own (.point (.commit gid j sd))) (pure ·.1)
  | .inl (.inr (.commitPad gid j sd k)) => (t.1.2 (gid, j, sd)).elim
      (do (· k) <$> own (.pads gid j (← own (.point (.commit gid j sd))))) (pure <| ·.2 k)
  | .inl (.inr x) => own (.point x)
  | .inr x => pure x.refused
/-- **The reductions are quantum programs.** The distinguisher against the KEM makes one call for a slot and `work` calls
for a request. The solvers of MLWE and SelfTargetMSIS, which are the programs of `advKey` and `advTarget`, and the program
that `keyOnlyForger` runs once it has drawn a low part, make two calls for a slot, four in the usual model. For a request
they make `work` calls beside those of trials, which are charged here to each request, and in `Cheap` to attempts alone. -/
def Solvers : Prop := ∀ (G : Setting) (S : Finset G.Party), let w := G.r.work + 3 * (9 * 2701 * G.r.K)
  (∀ j : G.Party, Reduction (toCpa j) Sum.isLeft (fun _ => false) (toCpa j).run (fun _ => ()) (fun _ => True) fromOwn (kinds G.r) 1 G.r.work 1) ∧
  Reduction ((outer G).comp (Inner.toKey G.C G.qs S)) Sum.isLeft (fun _ => true)
    (fun A => (Inner.toKey G.C G.qs S).run ((outer G).run A))
    (fun s => ((s.1.given.1, s.1.written), s.2.set)) Tables.Few fromTables (kinds G.r) 2 w 4 ∧
  Reduction ((outer G).comp (Inner.toTarget G.C G.qs S)) Sum.isLeft (fun _ => true)
    (fun A => (Inner.toTarget G.C G.qs S).run ((outer G).run A))
    (fun s => ((s.1.given.1, s.1.written), s.2.set)) Tables.Few fromTables (kinds G.r) 2 w 4 ∧
  Reduction ((outer G).comp (Inner.toForgery G.C G.qs S)) Sum.isLeft (fun _ => true)
    (fun A => (Inner.toForgery G.C G.qs S).run ((outer G).run A))
    (fun s => ((s.1.given.1, s.1.written), s.2.set)) Tables.Few fromTables (kinds G.r) 2 w 4
end AllLive
