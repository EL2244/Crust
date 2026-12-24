import MoulinHelped.Sealed.OnBytes.ChosenMoves.Process
/-! # Helped Moulin, chosen keys and resharing on bytes: the key that a pad reads

In the runs of the witnesses all pair keys are 0 and pads do not depend on them. This control reads single steps at each table. -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves
open Classical Finset Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinHelped.Sessions (pairOf)
open Moulin.Engine (nth)

/-- Let k be the key of i toward j under the name that the process holds. The deposit, a padded message and a verdict between i and j read the pad under k on their context, which the lower party adds and the higher
one subtracts. The late pad of a key run is read under k on the identifier, in the direction that is asked. -/
def ReadsKey : Prop := ∀ (G : Setup) (i j : Party G) spare hedge (κ : Ring G) (r v k : Dig) (o : (z : Oracle G ⊕ Kem G) → Two (Oracle.Ans G) Kem.Ans z), i ≠ j →
  fixed o (keyOf i spare j (κ j)) = .pure k → let u : Lane := o (.inl (.inl (.inr (.keyed k (.pad v (marks (κ j) κ.new (pairOf i j).1 (pairOf i j).2)))))); let y : Vals := if i < j then nth u else -nth u
  fixed o (Wish.real i spare hedge (.old κ (.deposit r v {i, j}))) = .pure y ∧
  (∀ n own m, fixed o (Wish.real i spare hedge (.old κ (.padded v {i, j} n own m))) = .pure (leaves {i, j} n own i (m + y))) ∧
  (∀ n m z, fixed o (Wish.real i spare hedge (.old κ (.verdict v {i, j} n m z))) = .pure (decide (∀ c, Owns {i, j} n i c → (z c).2 + ((m + y) c).2 = 0))) ∧
  ∀ out, (fun s : PairStreams => s .online) <$> fixed o (Wish.real i spare hedge (.flow j (κ j) v out κ.new)) = PMF.pure (let x := if out then (i, j) else (j, i); o (.inl (.inl (.inr (.keyed k (.pad v (marks (κ j) κ.new x.1 x.2)))))))
end MoulinHelped.Sealed.OnBytes.ChosenMoves
