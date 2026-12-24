import Moulin.Wire
import Oracle.Env
/-! One oracle with answers of type Big for H, the calls of the model, hedges and seeds of keys; the place of each point of the three
hash functions in it. -/
namespace Threshold.Moulin
open Skel E2E E2E.RO Fields MM Classical
noncomputable section

abbrev RCall := E2E.RO.Call K
inductive Pt | h (x : Bytes) | ro (c : RCall) | hedge (p : Party) | key (p : Party)
/-- A number below 2^512 whose first k digits in base m are v 0, ..., v (k - 1), chosen by the number z below 2^512. -/
def unext (m k : Nat) (v : Nat → Nat) (z : Nat) : Nat :=
  let a := (List.range k).foldl (fun a i => a * m + v i) 0
  let lo := (a * 2 ^ 512 + m ^ k - 1) / m ^ k
  let hi := ((a + 1) * 2 ^ 512 + m ^ k - 1) / m ^ k
  lo + z * (hi - lo) / 2 ^ 512
def yOf (b : Bytes) : Y := fun i => Fin.ofNat 256 (b.getD i 0)
def bigP (b : Big) (n : Nat) : Nat := if h : n < 2 ^ 22 then (b.2.1 ⟨n, h⟩).val else 0
def bigQ (b : Big) (n : Nat) : Nat := if h : n < 2 ^ 22 then (b.2.2.1 ⟨n, h⟩).val else 0
def bigG (b : Big) (n k : Nat) : Nat := if h : n < 3840 ∧ k < 21 then (b.2.2.2 (⟨n, h.1⟩, ⟨k, h.2⟩)).val else 0
/-- Chunk j of block t, from the answer b. -/
def chunkOf (u : Use) (b : Big) (t j : Nat) : Y :=
  let pad := tab 64 fun i => b.byte (4096 * t + 64 * j + i)
  match u with
  | .bytes => yOf pad
  | .modP => yOf (le 64 (unext P 8 (fun i => bigP b (512 * t + 8 * j + i)) (num pad)))
  | .modQ => yOf (le 64 (unext q 16 (fun i => bigQ b (1024 * t + 16 * j + i)) (num pad)))
  | .gauss => yOf ((List.range 4).flatMap fun i => le 16 (bigG b (256 * (t % 15) + 4 * j + i) (t / 15)))
def domNum : Dom → Nat | .shake256 => 0 | .shake128 => 1 | .cshake => 2
/-- A call that no party makes. -/
def junk (p : XQ) : RCall := .key ([domNum p.1, p.2.2, p.2.1.length] ++ p.2.1 ++ List.replicate 64 0) .wide
def Named (p : XQ) (x : RCall × Nat) : Prop := Wf x.1 ∧ x.2 < (use x.1).blocks ∧ p.1 = .cshake ∧ p.2.1 = input x.1 x.2 ∧ p.2.2 < 64
/-- The point that is asked, and how its answer is read. -/
def route (p : XQ) : Pt × (Big → Y) :=
  if p.1 = .shake256 ∧ p.2.2 = 0 then (.h p.2.1, Big.y)
  else if h : ∃ x, Named p x then (.ro (choose h).1, fun b => chunkOf (use (choose h).1) b (choose h).2 p.2.2)
  else (.ro (junk p), Big.y)
/-- Each query is answered by a program over other points. -/
def onto {Q A Q' A' α : Type} (f : Q → Prog Q' A' A) : Prog Q A α → Prog Q' A' α
  | .ret x => .ret x
  | .ask p k => (f p).bind fun a => onto f (k a)
  | .coin d k => .coin d fun b => onto f (k b)
def askP (p : XQ) : Prog Pt Big Y := .ask (route p).1 fun b => .ret ((route p).2 b)
/-- With the points that E and pad answer. -/
def askE (E : Env) (pad : Orc.Pad) (p : XQ) : Prog Pt Big Y := (Orc.answer id E pad p).elim .ret askP
/-- The three hash functions and the oracles of the specification, read from Ω. -/
def oracleOf (Ω : Pt → Big) (E : Env) (pad : Orc.Pad) : Lang.Oracle := fun p =>
  (Orc.answer id E pad p).elim id fun z => (route z).2 (Ω (route z).1)
def opsOf (Ω : Pt → Big) (E : Env) : Spec.Ops := ⟨fun x => (Ω (.h x)).y, fun c => Ω (.ro c), E⟩
/-- The chance that the run of T gives a value, weighed by g. -/
def runP {α : Type} (T : Prog Pt Big α) (g : α → Rat) : Rat := (T.run (lazy (univ Big)) []).E fun r => g r.1
end
end Threshold.Moulin
