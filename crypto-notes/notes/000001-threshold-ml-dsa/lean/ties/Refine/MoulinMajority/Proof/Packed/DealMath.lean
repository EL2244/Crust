import Refine.MoulinMajority.Proof.Packed.Interp
import Refine.MoulinMajority.Proof.Packed.Turn
open Moulin MoulinMajority.Packed
/-! # A dealing of a packed batch, as the code forms it

For dealing g the dealer splits the positions of the side into nodes, whose streams fix the polynomial, and targets: itself
and the parties that it tells a value. The polynomial at a point is the weighted sum of the node's streams. -/
noncomputable section
namespace Refine.Moulin.Packed
open Classical Finset MoulinMajority
open Refine.Moulin.Pk (weightG)
variable {G : Setup} (t : MoulinMajority.Task G)

/-- The positions whose streams fix dealing g of the dealer at position me, and the positions that it evaluates. -/
def nodesAt (me g m o : ℕ) : List ℕ := (List.range m).filter fun j => j ≠ me ∧ ¬ tells me j g m o
def targetsAt (me g m o : ℕ) : List ℕ := (List.range m).filter fun j => j = me ∨ tells me j g m o
/-- The parties of the nodes of dealing g of deal b at dealer i. -/
def nodeParties (b : Bool) (i : Party G) (g : ℕ) : List (Party G) :=
  (nodesAt (pos t b i) g (holders t b).length (opens t b)).map fun j => (holders t b).getD j i

theorem nodeParties_nodup (b : Bool) (i : Party G) (g : ℕ) : (nodeParties t b i g).Nodup := by
  unfold nodeParties
  refine List.Nodup.map_on ?_ ((List.nodup_range).filter _)
  intro x hx y hy e
  simp only [nodesAt, List.mem_filter, List.mem_range] at hx hy
  rw [List.getD_eq_getElem _ _ hx.1, List.getD_eq_getElem _ _ hy.1] at e
  exact ((Packed.seats_nodup b).getElem_inj_iff).1 e

theorem nodeParties_toFinset (b : Bool) (i : Party G) (g : ℕ) :
    (nodeParties t b i g).toFinset = (holders t b).toFinset.erase i \ (toldParties t b i g).toFinset := by
  ext j
  simp only [nodeParties, List.mem_toFinset, List.mem_map, nodesAt, List.mem_filter, List.mem_range, mem_sdiff, mem_erase,
    decide_eq_true_eq]
  constructor
  · rintro ⟨p, ⟨hp, hne, hnt⟩, rfl⟩
    rw [List.getD_eq_getElem _ _ hp]
    have hj : (holders t b)[p] ∈ holders t b := List.getElem_mem hp
    have e : pos t b (holders t b)[p] = p := by
      have h1 := pos_lt t hj
      have h2 := List.getElem_idxOf h1
      exact ((Packed.seats_nodup b).getElem_inj_iff).1 h2
    refine ⟨⟨fun h => hne ?_, hj⟩, fun h => hnt ?_⟩
    · rw [← e, h]
    · rw [← e]; exact (mem_told t hj g).1 h
  · rintro ⟨⟨hne, hj⟩, hnt⟩
    refine ⟨pos t b j, ⟨pos_lt t hj, fun h => hne ?_, fun h => hnt ((mem_told t hj g).2 h)⟩, ?_⟩
    · by_cases hi : i ∈ holders t b
      · exact ((List.idxOf_inj hj).1 h.symm.symm).trans rfl |> fun e => by
          have := (List.idxOf_inj hj (y := i)).1 h.symm.symm; exact this
      · exact absurd h (by rw [pos_out t hi]; exact (pos_lt t hj).ne)
    · rw [List.getD_eq_getElem _ _ (pos_lt t hj)]; exact List.getElem_idxOf (pos_lt t hj)

/-- Dealer i's polynomial of dealing g, mod P, at x: the weighted sum of the node's streams. -/
theorem poly_fst (b : Bool) (i : Party G) (o : PartyState G) (x g : ℕ) :
    (poly t i o b x g).1 = ∑ a : Fin (nodeParties t b i g).length,
      weightG ((nodeParties t b i g).map fun j => ((G.point j : ℕ) : Fp)) a (x : Fp) *
        (Engine.nth ((o.streams (nodeParties t b i g)[a]).1 (.point b)) g).1 := by
  unfold poly
  exact through_fst_list G.point (nodeParties_nodup t b i g) (fun j => by
    rw [← List.mem_toFinset, nodeParties_toFinset]) _ _
end Refine.Moulin.Packed
