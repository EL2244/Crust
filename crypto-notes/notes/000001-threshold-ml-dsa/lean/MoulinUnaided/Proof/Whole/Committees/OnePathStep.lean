import MoulinUnaided.Proof.Whole.Committees.OnePathNet
import MoulinUnaided.Proof.Whole.Committees.OnePathSpec
open Common MoulinUnaided.Box MoulinUnaided.Layout MoulinUnaided.Whole.Committees MoulinUnaided.Whole.DigestLayer MoulinUnaided.Whole.PadLayer
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes.Path
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.Pairwise.KemCode (Table Hash Ans)
open MoulinUnaided.Whole.DigestLayer.Seeded.Follow (up)
open MoulinUnaided.Whole.Committees (world)
open MoulinUnaided.Whole.Committees.Wit (idle)
open _root_.Common (Two ofCoins right NoDraw)
open _root_.Common (Nothing)
open Common.Hop (eval)
variable {G : Box.Setup}
  {ρ : ℕ}
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

abbrev Kinds (G : Box.Setup) := chained (eng G) (Item G) Long (Vec 5 Fq) Long
theorem turn_up {O : Type} (y : Turn (eng G) (Item G) O) : turn y = up y := by cases y <;> rfl
theorem listed_on {l : List (ℕ × List Bytes)} (h : ∀ y ∈ l, y.1 = ρ) {y z key} (e : Committees.Listed (G := G) l y z key) :
    y.old ∪ y.new ⊆ G.on ρ := fun i hi => by
  obtain ⟨keys, hk, -⟩ := e.2 i hi
  obtain ⟨_, _, rfl, -⟩ := List.lookup_eq_some_iff.1 hk
  exact mem_filter.2 ⟨mem_univ _, h (G.home i, keys) (by simp)⟩
theorem listed_cut {l : List (ℕ × List Bytes)} (h : ∀ y ∈ l, y.1 = ρ) {y z} {e : Pairwise.Given (eng G)} :
    Committees.Listed (G := G) l y z (cut (G.on ρ) e).pk ↔ Committees.Listed (G := G) l y z e.pk :=
  ⟨fun q => ⟨q.1, fun i hi => (q.2 i hi).imp fun _ a => ⟨a.1, fun c => (if_pos (listed_on h q hi)).symm.trans (a.2 c)⟩⟩,
    fun q => ⟨q.1, fun i hi => (q.2 i hi).imp fun _ a => ⟨a.1, fun c => (if_pos (listed_on h q hi)).trans (a.2 c)⟩⟩⟩

end MoulinUnaided.Whole.Parts.Sizes.Path
