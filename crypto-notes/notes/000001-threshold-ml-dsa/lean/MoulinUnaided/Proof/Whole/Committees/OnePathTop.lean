import MoulinUnaided.Proof.Whole.Committees.OnePathGate
import MoulinUnaided.Proof.Whole.Committees.PlayTop
open Common.ExpandA MoulinUnaided.Layout MoulinUnaided.Whole.Committees
noncomputable section
namespace MoulinUnaided.Whole.Parts.Sizes.Path
open Classical Finset MoulinUnaided.Join
open Moulin.Engine hiding Fq q
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.Pairwise.KemCode (Table Hash Ans)
open MoulinUnaided.Whole.Committees (world)
open MoulinUnaided.Whole.Committees.Wit (idle)
open _root_.Common (Two ofCoins right NoDraw)
open _root_.Common (Nothing)
open Common.Hop (eval)
variable {G : Box.Setup} {k : Kit G} {t : Table}

open _root_.Common (Tab lazyT Agrees)
open MoulinUnaided.Whole.Committees.Play (met_toy)
open MoulinUnaided.Box.More (Unfixed table49)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

def chosen [Unfixed] : Table := (fun x => table49 (.h (x.elim List.ofFn List.ofFn)),
  fun p => fill (ntt (table49 (.a p.1) p.2.1 p.2.2)) (Classical.arbitrary Full).1)
theorem chosen_h [Unfixed] (x) : chosen.1 x = Unfixed.h (x.elim List.ofFn List.ofFn) := by
  have : (x.elim List.ofFn List.ofFn).length ≠ 48 := by rcases x with x | x <;> simp only [Sum.elim_inl, Sum.elim_inr, List.length_ofFn] <;> decide
  exact if_neg this
def stream : Common.ExpandA.Stream := fill (ntt fun _ => 1) (Classical.arbitrary Full).1
theorem chosen_a [Unfixed] (p) : chosen.2 p = stream := rfl
theorem few_of {d b r} (h : Play.Honest (settled k t) d b r) : #(G.on (k.number (k.index b) (r.shape d.pk))) ≤ 255 :=
  ((Wit.facts h.1.1 h.1.2.2.1).1.counts (h.1.1.1.2 _).1).1.le.trans (h.1.2.2.1.2.1.2.2.1.trans (by decide))
theorem met : Met := by
  obtain ⟨G, k, w, hK, ⟨b, r, h, q⟩, b', r', h', q'⟩ := met_toy
  refine ⟨G, coded k, w, 0, coded_ok h.1.1.2.1, fun t => ?_⟩
  erw [coded_drawn hK]
  exact ⟨⟨b, r, ⟨coded_primed hK t h.1, h.2⟩, q⟩, b', r', ⟨coded_primed hK t h'.1, h'.2⟩, q'⟩
end MoulinUnaided.Whole.Parts.Sizes.Path
