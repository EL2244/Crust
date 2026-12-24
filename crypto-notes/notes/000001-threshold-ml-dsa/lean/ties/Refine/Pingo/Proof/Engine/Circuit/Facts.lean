import Refine.Pingo.Proof.Engine.Circuit.Plan
/-! # The numbers of wires name the wires of the model -/
noncomputable section
namespace Refine.Pingo.Eng
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Engine (Bit Triple up)
open Finset (range)
open pingo.engine
namespace Cc
open Engine (Src Global Place CellName carries)
deriving instance DecidableEq for Engine.Place
deriving instance DecidableEq for Engine.Src
set_option synthInstance.maxSize 4096
variable (a n far : ℕ)
instance : DecidableEq (Global a n) := inferInstanceAs (DecidableEq (List (Src ((Fin 2 × (Fin 4 ⊕ Fin 43) ⊕ Fin n) ⊕ Fin a × Fin 13) (Place a n))))
instance (r i : ℕ) : Decidable (made r i) := by unfold made; infer_instance

def reads (x : Out) : List ℕ := x.1.flatMap (fun t => t.1 ++ t.2) ++ x.2.1
def opened (r : ℕ) : List (Place a n) := if 13 ≤ r then [.d (.ofNat _ (r - 13))] else []
/-- The masked places of a round are those of the plan, and the plan reads wires that are set. -/
def Planned (r : ℕ) : Prop :=
  (sent a n far r).map (fun p => (p.prods far, p.lin far, number a n p)) =
    (plan a n r).map (fun x => (x.1.map fun t => (mean a n far t.1, mean a n far t.2), mean a n far x.2.1, x.2.2)) ++
      (opened a n r).map (fun p => (p.prods far, p.lin far, number a n p)) ∧
  (sent a n far r).drop (plan a n r).length = opened a n r ∧ (plan a n r).length ≤ 90 ∧ 0 < (sent a n far r).length ∧
  (∀ x ∈ plan a n r, x.2.2.isSome ∧ ∀ i ∈ reads x, i < total a n ∧ since a n far i ≤ r) ∧
  (∀ p ∈ sent a n far r, ∀ i ∈ number a n p, i < total a n ∧ meaning a n far i = [.shown p]) ∧
  ∀ i < total a n, since a n far i = r + 1 → made r i ∨ some i ∈ (sent a n far r).map (number a n)
instance (r : ℕ) : Decidable (Planned a n far r) := by unfold Planned; infer_instance
/-- Columns and the high bits of E, and the wires that new sets. -/
def Summed : Prop :=
  (∀ l < 13, mean a n far (colList a n l) = meaning a n far (239 + l) ∧ (∀ i ∈ colList a n l, i < total a n ∧ since a n far i ≤ l + 1) ∧
    meaning a n far (226 + l) = Engine.eWire far l ∧ since a n far (226 + l) ≤ max 13 (l + 14) ∧ (l < 8 → since a n far (226 + l) ≤ 13) ∧
    (8 ≤ l → mean a n far (top n far l) = meaning a n far (226 + l) ∧ ∀ i ∈ top n far l, i < total a n ∧ since a n far i ≤ l + 13)) ∧
  (∀ i < total a n, ∀ s ∈ meaning a n far i, roundOf a n s < since a n far i - if (239 ≤ i ∧ i < 252) ∨ (234 ≤ i ∧ i < 239) then 1 else 0) ∧
  1 ≤ a ∧ a ≤ 17 ∧ 2 ≤ n ∧ n ≤ 21 ∧ total a n ≤ 2 ^ 10 ∧ far < 2 ^ 16
instance : Decidable (Summed a n far) := by unfold Summed; infer_instance
/-- What new puts on each wire: nothing, one, a fair bit or a bit of a mask. -/
def first (i : ℕ) : Option (Option ℕ) :=
  if i < 226 then let t := i / 113; let j := i % 113
    if j = 0 then some none else if j ∈ [1, 2, 4, 8] then some (some (47 * t + Nat.log2 j)) else if 16 ≤ j ∧ j < 59 then some (some (47 * t + j - 12))
    else if 59 ≤ j ∧ j - 59 ∈ [0, 8, 16, 25, 34] then some (some (47 * t + j - 55)) else none
  else if 252 ≤ i ∧ i < 252 + n then some (some (94 + i - 252)) else if i = 252 + n then some none else if i = 253 + n then some (some 94) else none
def fairAt' : Engine.FairBit n → ℕ | .inl (t, .inl b) => 47 * t + b | .inl (t, .inr s) => 47 * t + 4 + s | .inr s => 94 + s
def Starts : Prop := ∀ i < total a n, since a n far i ≤ 1 → (i < maskAt n ∨ carryAt a n ≤ i) → match first n i, meaning a n far i with
  | none, [] => True
  | some none, [.one] => True
  | some (some j), [.drawn (.inl x)] => fairAt' n x = j
  | _, _ => False
instance : Decidable (Starts a n far) := by
  unfold Starts; refine @Nat.decidableBallLT _ _ fun i _ => @instDecidableForall _ _ _ (@instDecidableForall _ _ _ ?_); split <;> infer_instance
def outs (r : ℕ) : ℕ := 2 * ([0, 6, 5, 0][min r 3]! + ((List.range 5).map fun b => (if r < blk b then 1 else 0) + if 0 < b ∧ r = blk b then 1 else 0).sum +
  ((if 8 ≤ r ∧ r ≤ 10 then 1 else 0) + (if r = 11 then 1 else 0) + 4 * if r = 12 then 1 else 0)) + (if r < n then 1 else 0) +
  (if r < 13 then carries a r else 0) + if 13 ≤ r then 1 else 0
def Counted : Prop := (∀ r < 26, 1 ≤ r → outs a n r = (sent a n far r).length) ∧
  (Engine.coinCircuit a n far).products.length = 217 + n + below a 13 ∧ (Engine.coinCircuit a n far).order.length ≤ 2 ^ 10 ∧
  ((Engine.coinCircuit a n far).order.filter fun p => (number a n p).isSome).length + 13 = (Engine.coinCircuit a n far).order.length
instance : Decidable (Counted a n far) := by unfold Counted; infer_instance
def Fine : Prop := (∀ r < 26, 1 ≤ r → Planned a n far r) ∧ Summed a n far ∧ Starts a n far ∧ Counted a n far
instance : Decidable (Fine a n far) := by unfold Fine; infer_instance
end Cc

end Refine.Pingo.Eng
