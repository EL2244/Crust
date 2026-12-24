import Aggregate.Unregistered.Statement.Key.Block

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered

open Aggregate.Circuit.Rounds.Circ

def Lin.eval (v : Var → Bool) (l : Lin) : Bool := l.vs.foldr (fun x b => v x ^^ b) l.k

def Con.Ok (c : Con) (v : Var → Bool) : Prop := (c.a.eval v && c.b.eval v) = c.c.eval v

def bitOf (z : ℕ → W) (x : Var) : Bool := (z (loc x).1).getLsbD (loc x).2

structure Sys (v : Var → Bool) : Prop where
  l1 : ∀ a < 280, ∀ k < 8, (c1 a k).Ok v
  l2 : ∀ a < 280, ∀ k < 8, (c2 a k).Ok v
  l3 : ∀ a < 280, ∀ k < 4, (c3 a k).Ok v
  l4 : ∀ a < 280, ∀ k < 2, (c4 a k).Ok v
  cnt : ∀ j < 6, ∀ a < 280, (cCnt j a).Ok v
  high : cHigh.Ok v
  low : ∀ j < 3, (cLow j).Ok v
  tk : ∀ b < 5, ∀ i < takers b, (cTk b i).Ok v
  val : ∀ b < 5, ∀ i < places (b + 1), ∀ e < 23, (cVal b i e).Ok v

def num (v : Var → Bool) (b i : ℕ) : ℕ := ∑ e ∈ Finset.range 23, (v (.val b i e)).toNat * 2 ^ e

def ref (v : Var → Bool) (a : ℕ) : Bool := decide (8380417 ≤ num v 0 a)

def refs (f : ℕ → Bool) (n : ℕ) : ℕ := ((List.range n).filter f).length

def keptList (v : Var → Bool) : List ℕ := ((List.range 280).filter fun a => !ref v a).map (num v 0)

def Work (j : ℕ) : Prop := (∃ i < 563, j = fw i) ∨ (word 31 0 ≤ j ∧ j < word 31 92)

def StateWord (j : ℕ) : Prop := j < word 25 0 ∧ j % 128 < 120

def Counted (v : Var → Bool) : Prop :=
  (∀ j < 5, ∀ a < 280, v (.cnt j a) = (refs (ref v) (a + 1)).testBit j) ∧ refs (ref v) 280 ≤ 24

def RowsIff : Prop := ∀ z : ℕ → W, (∀ g ∈ blockCirc.genRows, g.Ok z) ↔ Sys (bitOf z)

def CountSound : Prop := ∀ v, Sys v → Counted v

def MoveSound : Prop := ∀ v, Sys v → Counted v → (List.range 256).map (num v 5) = (keptList v).take 256

def SysComplete : Prop :=
  ∀ v₀ : Var → Bool, refs (ref v₀) 280 ≤ 24 → ∃ v, (∀ a e, v (.val 0 a e) = v₀ (.val 0 a e)) ∧ Sys v

def Placed : Prop :=
  ∀ (z₁ : ℕ → W) (v : Var → Bool), (∀ a e, v (.val 0 a e) = bitOf z₁ (.val 0 a e)) → Sys v →
    ∃ z, (∀ j, ¬ Work j → z j = z₁ j) ∧ Sys (bitOf z)

def UnitsSound : Prop :=
  ∀ (z : ℕ → W) (r s : ℕ), Names z r s → (∀ u ∈ blockCirc.units, u.Ok 7 z) → ∀ a < 280,
    draw (seedOf (rhoB z) r s) a = if ref (bitOf z) a then none else some (num (bitOf z) 0 a)

def UnitsComplete : Prop :=
  (∀ z₀ : ℕ → W, ∃ z₁, (∀ j, ¬ StateWord j → z₁ j = z₀ j) ∧ ∀ u ∈ blockCirc.units, u.Ok 7 z₁) ∧
  ∀ z z₁ : ℕ → W, (∀ j, ¬ Work j → z j = z₁ j) → (∀ u ∈ blockCirc.units, u.Ok 7 z₁) → ∀ u ∈ blockCirc.units, u.Ok 7 z

def LoopFacts : Prop :=
  RejOne ∧
  (∀ seed, refs (fun a => (draw seed a).isNone) 280 ≤ 24 →
    ∃ n ≤ 24, RejNTTPoly seed (((List.range 280).filterMap (draw seed)).take 256) n) ∧
  ∀ seed a n, RejNTTPoly seed a n → n ≤ 24 → refs (fun a => (draw seed a).isNone) 280 ≤ 24

end Aggregate.Circuit.Unregistered
