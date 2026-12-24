import MoulinMajority.Proof.Selection.Pick
noncomputable section
namespace MoulinMajority
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem pick_spec {p : Selector G} {z : Search G} {S : List (Party G)} (h : (p.pick ρ z).2 = some S) :
    ∃ j U, (p.prep ρ).stuck = false ∧
      z.cover (among (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z)) (((apart (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z))).take j).foldr (· ∪ ·) ∅))
        (places G ρ - #((p.prep ρ).outOf ρ z) - 2 * j) = some U ∧
      (p.pick ρ z).1 = { (p.prep ρ) with
        matched := ((apart (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z))).take j ++
          z.pairs U (among (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z)) (((apart (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z))).take j).foldr (· ∪ ·) ∅))),
        allowed := (G.members ρ \ ((p.prep ρ).outOf ρ z ∪ U ∪ ((apart (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z))).take j).foldr (· ∪ ·) ∅)).sort (· ≤ ·) } ∧
      S = if (p.prep ρ).wide then (G.members ρ \ ((p.prep ρ).outOf ρ z ∪ U ∪ ((apart (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z))).take j).foldr (· ∪ ·) ∅)).sort (· ≤ ·)
        else ((G.members ρ \ ((p.prep ρ).outOf ρ z ∪ U ∪ ((apart (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z))).take j).foldr (· ∪ ·) ∅)).sort (· ≤ ·)).take (G.threshold ρ) := by
  rw [pick_split] at h ⊢
  simp only [] at h ⊢
  generalize hy : (List.range ((apart (among (p.prep ρ).disputes ((p.prep ρ).outOf ρ z))).length + 1)).reverse.findSome?
    ((p.prep ρ).cand ρ z ((p.prep ρ).outOf ρ z)) = y at h ⊢
  cases y with
  | none => simp at h
  | some y =>
    cases hst : (p.prep ρ).stuck with
    | true => simp [Option.filter, hst] at h
    | false =>
      simp only [Option.filter, hst, Bool.false_eq_true, not_false_eq_true, decide_true, if_true, Option.elim] at h ⊢
      obtain ⟨j, -, hj⟩ := List.exists_of_findSome?_eq_some hy
      simp only [Selector.cand] at hj
      obtain ⟨U, hU, rfl⟩ := Option.map_eq_some_iff.1 hj
      exact ⟨j, U, trivial, hU, rfl, (Option.some.inj h).symm⟩
end MoulinMajority
