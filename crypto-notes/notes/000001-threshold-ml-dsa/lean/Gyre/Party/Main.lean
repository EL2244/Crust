import Gyre.Party.Proof.HonestMain
import Gyre.Party.Proof.HonestMove
import Gyre.Party.Proof.HonestCertified
import Gyre.Party.Proof.HonestStock
import Gyre.Party.Proof.NamingMain
import Gyre.Party.Bridge.Proof.Delivers
import Gyre.Party.Proof.Linked
/-! # Gyre's party on bytes: unforgeability, progress, and the outputs of the coordinator -/
namespace Gyre.Party.Main

theorem unforgeable : Bridge.Unforgeable := Bridge.unforgeable
theorem asks : Bridge.Asks := fun _ _ _ _ _ _ _ N L _ => Online.asksOnce' _ L N _ (Engine.starts _ _ _ _ _)
theorem counts : ∀ wide, Bridge.CountsFor wide := Bridge.countsFor
theorem wideUnforgeable : Bridge.WideUnforgeable := Bridge.wideUnforgeable
theorem derives : Linked.Derives := Linked.derives
theorem linked : Linked.Unforgeable := fun p κ H E Ends enc₀ 𝒜 NG N Q Q' a F G L h =>
  ⟨fun x => (derives _ _ _ _ _ _ _ 𝒜 Q' h).trans (add_le_add (unforgeable p κ H E Ends enc₀ _ NG N Q a F G L x) le_rfl),
    fun x => (derives _ _ _ _ _ _ _ 𝒜 Q' h).trans (add_le_add (wideUnforgeable p κ H E Ends enc₀ _ NG N Q a F G L x) le_rfl)⟩
theorem generates : ∀ O H E Ends dec assemble, Generates O H E Ends dec assemble := fun _ _ _ _ _ _ => Party.generates
theorem signs : ∀ O H E Ends dec assemble, Signs O H E Ends dec assemble := fun _ _ _ _ _ _ => Party.signs
theorem reshares : ∀ O H E Ends dec assemble, Reshares O H E Ends dec assemble := fun _ _ _ _ _ _ => Party.reshares
theorem outputs : ∀ O H E Ends dec assemble, Outputs O H E Ends dec assemble := fun O H E => Party.outputs H E O
theorem verifies : ∀ O E Ends dec, Verifies O E Ends dec := Party.verifies
theorem certifies : ∀ O H E Ends dec assemble, Certifies O H E Ends dec assemble := fun _ _ _ _ _ _ => Party.certifies
theorem naming : ∀ O H E Ends dec assemble, Naming O H E Ends dec assemble := Naming.naming
theorem merges : Merges := Naming.merges
/-- A decoder that meets `Decodes` meets the premise of the first two. -/
theorem keeps (dec) (h : ∀ f n l, (l.map (·.1)).Nodup → (∀ a ∈ l, a.1 < 256 ∧ a.2.length = n) → f ≤ 64 → n < 2 ^ 31 →
    Decodes f n l (dec f n l)) : Keeps dec :=
  fun f n l rise a b c many on => (h f n l (rise.imp ne_of_lt) a b c).2 l (.refl _) many (Nat.le_add_right ..) on fun _ ha _ => ha
end Gyre.Party.Main
