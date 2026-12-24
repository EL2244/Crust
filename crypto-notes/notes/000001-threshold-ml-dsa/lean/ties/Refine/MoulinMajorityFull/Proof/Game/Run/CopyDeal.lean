import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Refine.MoulinMajorityFull.Proof.Game.Run.Tab
import Shared.Gauss.Hints.HintRing
open Common Moulin
namespace MoulinMajority
open Finset Moulin.Proof Shared.Games
open Moulin.Engine (nth)
variable {G : Setup} {ι : Type}

def lin (n : ℕ × ℕ) (l : List (Twin × Vals)) : Tw :=
  Tw.of n (fun k => l.foldl (fun s y => s + y.1.1 * (y.2 k).1) 0) fun k => l.foldl (fun s y => s + y.1.2 * (y.2 k).2) 0
def weightD [DecidableEq ι] (x : ι → ℕ) (s : Finset ι) (a : ι) (e : ℕ) : Twin :=
  ∏ b ∈ s.erase a, ((e : Twin) - x b) * (ZMod.inv Moulin.P ((x a : Fp) - x b), ZMod.inv q ((x a : Fq) - x b))
def weightInC (s : Finset (Party G)) (i : Party G) : Twin := if i ∈ s then weightD G.point s i 0 else 0
variable (t : Task G)
variable (i : Party G) (o : PartyState G)
def padTerms (s : Finset (Party G)) (keys : Party G → PairStreams × PairStreams) (u : Use) : List (Twin × Vals) :=
  if i ∈ s then ((s.erase i).sort (· ≤ ·)).map fun j => if i < j then (1, nth ((keys j).1 u)) else (-1, nth ((keys j).2 u)) else []
def paddedC (flight n : ℕ) (x : ℕ → Fp) : Tw := let D := t.dealers.toFinset
  lin (n, 0) ((weightInC D i, ofP x) :: padTerms i D o.streams (.opening (.ofNat 32 flight)))
end MoulinMajority
