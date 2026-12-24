import Moulin.Proof.Signer.U.Spec
import MoulinUnaided.Whole.Simulator
open Moulin.Proof.Box MoulinUnaided.Box
noncomputable section
namespace Moulin.Proof.FirmUp
open Classical Finset Function Shared.Games Common MoulinUnaided.Box
open Common (Gains Sends Layer)
open Moulin.Proof.Box (Ora X)
variable {G : Setup}

structure Entry where
  (c : ℕ) (i : Tn) (of : ℕ) (row : Row) (A : Mat) (mu m : Bytes) (wt : Digits) (counted : Bool)
abbrev Book := List Entry
def noting {Q L σ : Type} {R : Q → Type} (h : (x : Q) → σ → X (R x × σ)) (add : (x : Q) → R x → σ → σ → L → L)
    (x : Q) (s : σ × L) : X (R x × σ × L) := (fun y => (y.1, y.2, add x y.1 s.1 y.2 s.2)) <$> h x s.1
def taken (c : ℕ) (u : MoulinUnaided.Box.Run G) (a : Request G) (ts : Tn → Option Ready) (y : Tn → Fin 256 → F) : Book :=
  (univ : Finset Tn).toList.filterMap fun i => (ts i).map fun t =>
    ⟨c, i, u.of, u.row, a.A, a.mu, a.m, wTilde u.row a.A t.rows.test.tie (y i), false⟩
def adds : (x : MoulinUnaided.Box.Call G) → x.Reply → State G → State G → Book → Book
  | .turn c (.two y), some _, s, _, l => match s.led c with
    | some (u, a) => match a.attempts with
      | .two ts => l ++ taken c u a ts y
      | _ => l
    | none => l
  | .turn c (.four _), some _, s, _, l => match s.led c with
    | some (_, a) => match a.attempts with
      | .four ts => if a.out2 = none ∧ a.out3 = none ∧ a.out4 = none then
          l.map fun e => if e.c = c ∧ (ts e.i).isSome then { e with counted := true } else e else l
      | _ => l
    | none => l
  | _, _, _, _, l => l

def given (l : Book) (of : ℕ) (m : Option Bytes) : X (List Bytes) :=
  (fun ps => ps.filterMap id) <$> (l.filter fun e => e.counted ∧ e.of = of ∧ m.all (· = e.m)).mapM fun e =>
    (Option.map (Firm.picked e.A e.mu e.wt)) <$> pickOffset e.row MoulinUnaided.Box.hash e.A e.mu e.wt
inductive Plea | pair (no : ℕ) (f : Firm.Two') | found (no : ℕ) (k : Pair)
def verdict (byMsg : Bool) : Plea → State G → Book → X Bool
  | .pair no f, s, l => s.stored[no]?.elim (pure false) fun x => do
    let pk := x.2.pk (← call (Ora.a x.2.rho)); let y ← Firm.spots MoulinUnaided.Box.hash pk f
    let ps ← given l x.2.of (if byMsg then some f.1 else none)
    pure (decide (∃ z ∈ y, z.1 ∉ ps ∨ z.2))
  | .found no k, s, _ => s.stored[no]?.elim (pure false) fun x =>
    (fun A => decide (Finds A x.2.T k)) <$> call (Ora.a x.2.rho)
def game (byMsg : Bool) : Game Unit (MoulinUnaided.Box.Call.Reply (G := G)) Plea :=
  .on Ora.law (pure ((), (.init, []))) (noting MoulinUnaided.Box.answer adds) fun o s => verdict byMsg o s.1 s.2

def lastU : Plea → Sim G → Firm.Plea
  | .pair no f, m => ⟨m.s.stored[no]?.map fun x => (x.2.of, f), m.found⟩
  | .found no k, m => ⟨none, (m.s.stored[no]?.map fun x => (x.2.of, k)).toList ++ m.found⟩
def sim (G : Setup) : Layer Unit (MoulinUnaided.Box.Call.Reply (G := G)) Plea Unit Box.Call.Reply Firm.Plea where
  σ := Sim G
  Z := Empty
  V := Nothing
  ν _ := pure ()
  first _ := pure ((), .init)
  host x m := below (Sim.answer x m)
  last o m := pure (lastU o m)

end Moulin.Proof.FirmUp
