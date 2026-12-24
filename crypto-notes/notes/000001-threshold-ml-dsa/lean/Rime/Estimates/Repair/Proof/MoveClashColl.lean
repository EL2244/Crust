import Rime.Estimates.Repair.Proof.MoveClashLog
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Moves.Clash
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Moves.MacHop Rime.Estimates.Recorded
open scoped ENNReal
variable {G : Setting} {T : Signer G} {g : Tab3 T}

theorem not_apart {L : Seen (V3 T)} (v : Vals g L) {z z' : Z3 T} (hz : z ∈ L.map (·.1)) (hz' : z' ∈ L.map (·.1))
    (ne : z ≠ z') (e : mark z (g z) = mark z' (g z')) : ¬ Hop.Apart mark L := by
  intro ap
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hz
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hz'
  refine ne (ap a ha b hb ?_)
  rw [v a ha, v b hb]; exact e
theorem mark_group (pid V pub : Dig) : mark (pt (.group pid V pub)) (g (pt (.group pid V pub))) = val g (.group pid V pub) := rfl
theorem mark_params (p : Description G) : mark (pt (.description p)) (g (pt (.description p))) = val g (.description p) := rfl
theorem mark_pub (P : Public G) : mark (pt (.publicValues P)) (g (pt (.publicValues P))) = val g (.publicValues P) := rfl
theorem mark_root (z : Root G) : mark (pt (rootPt z)) (g (pt (rootPt z))) = rootVal g z := by cases z <;> rfl
theorem pt_inj {x x' : Point G} (h : (pt x : Z3 T) = pt x') : x = x' := by
  simp only [pt, Sum.inr.injEq, Sum.inl.injEq, Ora.h.injEq] at h; exact h
theorem clash_far {L : Seen (V3 T)} (v : Vals g L) {p : Description G} {V : Dig} {P : Public G} {z : Root G} {V' pub : Dig}
    (m1 : pt (.description p) ∈ L.map (·.1)) (m3 : pt (.group (val g (.description p)) V (val g (.publicValues P))) ∈ L.map (·.1))
    (n1 : pt (rootPt z) ∈ L.map (·.1)) (n2 : pt (.group (rootVal g z) V' pub) ∈ L.map (·.1)) (hz : z ≠ .inl p)
    (e : val g (.group (val g (.description p)) V (val g (.publicValues P))) = val g (.group (rootVal g z) V' pub)) : ¬ Hop.Apart mark L := by
  by_cases hg : (pt (.group (val g (.description p)) V (val g (.publicValues P))) : Z3 T) = pt (.group (rootVal g z) V' pub)
  · have h := pt_inj hg
    simp only [Point.group.injEq] at h
    refine not_apart v m1 n1 (fun h' => hz ?_) ?_
    · have := pt_inj h'; cases z with
      | inl q => simp only [rootPt, Point.description.injEq] at this; rw [this]
      | inr b => simp [rootPt] at this
    · rw [mark_params, mark_root]; exact h.1
  · exact not_apart v m3 n2 hg (by rw [mark_group, mark_group]; exact e)
theorem clash_near {L : Seen (V3 T)} (v : Vals g L) {p : Description G} {V V' : Dig} {P P' : Public G}
    (m2 : pt (.publicValues P) ∈ L.map (·.1)) (m3 : pt (.group (val g (.description p)) V (val g (.publicValues P))) ∈ L.map (·.1))
    (n2 : pt (.publicValues P') ∈ L.map (·.1)) (n3 : pt (.group (val g (.description p)) V' (val g (.publicValues P'))) ∈ L.map (·.1))
    (hP : P ≠ P') (e : val g (.group (val g (.description p)) V (val g (.publicValues P))) =
      val g (.group (val g (.description p)) V' (val g (.publicValues P')))) : ¬ Hop.Apart mark L := by
  by_cases hg : (pt (.group (val g (.description p)) V (val g (.publicValues P))) : Z3 T) = pt (.group (val g (.description p)) V' (val g (.publicValues P')))
  · have h := pt_inj hg
    simp only [Point.group.injEq] at h
    exact not_apart v m2 n2 (fun h' => hP (by have := pt_inj h'; simpa using this)) (by rw [mark_pub, mark_pub]; exact h.2.2)
  · exact not_apart v m3 n3 hg (by rw [mark_group, mark_group]; exact e)
end Rime.Estimates.Repair.Moves.Clash
