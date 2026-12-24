import MoulinMajority.Proof.Selection.SmallPick
noncomputable section
namespace MoulinMajority.Bound
open Classical Finset
variable {G : Setup} {ρ : ℕ}

def narrowed (ρ : ℕ) (p : Selector G) : Selector G := { p with wide := p.wide ∧ 2 * p.blamed.length < G.f ρ }

theorem prep_eq {p : Selector G} (hnt : ¬ (p.suspects ≠ [] ∧ min (G.f ρ : ℤ) (places G ρ) / 2 < p.count)) :
    p.prep ρ = narrowed ρ p := by
  unfold Selector.prep narrowed
  rw [if_neg (by unfold Selector.count at hnt; exact hnt)]

theorem pick_flat {L K : Finset (Party G)} {p : Selector G} (z : Search G) (hLK : L ⊆ K) (hK : #K + G.threshold ρ ≤ #(G.members ρ))
    (hI : p.Inv ρ L) (hH : p.Held ρ K) (hnt : ¬ (p.suspects ≠ [] ∧ min (G.f ρ : ℤ) (places G ρ) / 2 < p.count))
    (hfit : #p.marked + 2 * (apart (among p.disputes p.marked)).length ≤ #(G.members ρ) - G.threshold ρ) :
    p.pick ρ z = ({ narrowed ρ p with
        matched := apart (among p.disputes p.marked) ++ z.pairs ∅ [],
        allowed := (G.members ρ \ (p.marked ∪ (apart (among p.disputes p.marked)).foldr (· ∪ ·) ∅)).sort (· ≤ ·) },
      some (if (narrowed ρ p).wide then (G.members ρ \ (p.marked ∪ (apart (among p.disputes p.marked)).foldr (· ∪ ·) ∅)).sort (· ≤ ·)
        else ((G.members ρ \ (p.marked ∪ (apart (among p.disputes p.marked)).foldr (· ∪ ·) ∅)).sort (· ≤ ·)).take (G.threshold ρ))) := by
  have hprep := prep_eq hnt
  obtain ⟨o1, o2, o3⟩ := leave_all z hLK hK hI hH (p.prep ρ).queue.reverse ((p.prep ρ).blamed ++ (p.prep ρ).suspects).toFinset
    (by intro i hi; simp only [Selector.marked, List.mem_toFinset, List.mem_append] at hi ⊢; tauto)
    (fun i hi => List.mem_reverse.1 hi)
  have hm : (narrowed ρ p).marked = p.marked := rfl
  have hout : (p.prep ρ).outOf ρ z = p.marked := by
    apply Subset.antisymm
    · have h := o2; rw [hprep] at h ⊢; exact h
    · intro i hi
      rcases mem_marked.1 hi with h | h | h
      · exact o1 (by rw [hprep]; simp [narrowed, h])
      · exact o3 i (List.mem_reverse.2 (by rw [hprep]; exact h))
      · exact o1 (by rw [hprep]; simp [narrowed, h])
  rw [pick_split]; dsimp only
  rw [hout, hprep]
  set A := apart (among p.disputes p.marked) with hA
  have hrest : among (among p.disputes p.marked) (A.foldr (· ∪ ·) ∅) = [] :=
    among_ends_apart fun e he => card_pos.1 (by rw [(hI.pairs e (mem_among.1 he).1).1]; omega)
  have hcand : (narrowed ρ p).cand ρ z p.marked A.length =
      some (A ++ z.pairs ∅ [], (G.members ρ \ (p.marked ∪ ∅ ∪ A.foldr (· ∪ ·) ∅)).sort (· ≤ ·)) := by
    unfold Selector.cand; dsimp only
    have hpairs : (narrowed ρ p).disputes = p.disputes := rfl
    rw [hpairs, ← hA, List.take_length, hrest, cover_nil z (by unfold places; omega)]
    rfl
  have hcand' : (narrowed ρ p).cand ρ z p.marked (apart (among (narrowed ρ p).disputes p.marked)).length =
      some (A ++ z.pairs ∅ [], (G.members ρ \ (p.marked ∪ ∅ ∪ A.foldr (· ∪ ·) ∅)).sort (· ≤ ·)) := hcand
  rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append, List.findSome?_cons, hcand']
  have hst : (narrowed ρ p).stuck = false := hH.stuck
  simp [Option.filter, hst]
end MoulinMajority.Bound
