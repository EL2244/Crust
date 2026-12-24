import Moulin.Proof.Majority.Roster.NamedSetup
import MoulinUnaided.Whole.Committee
open Moulin.Proof MoulinUnaided.Whole.Parts.Shapes
noncomputable section
namespace MoulinUnaided.Whole.Committees
open Classical Finset MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Parts.Shapes (Shape Shaped Caps laid shaped rising on_empty)

theorem finite_fit : {s : Shape | Fit s}.Finite := by
  refine ((range 129 ×ˢ range 129 ×ˢ ({Class.c32, Class.c128} : Finset Moulin.Proof.Class) ×ˢ (range 128).powerset).image
    fun x => (⟨x.1, x.2.1, x.2.2.1, x.2.2.2⟩ : Shape)).finite_toSet.subset fun s ⟨_, h2, h3, _, h5, _⟩ => ?_
  refine mem_coe.2 (mem_image.2 ⟨(s.t, s.size, s.cls, s.C), ?_, rfl⟩)
  simp only [mem_product, mem_range, mem_powerset]
  exact ⟨by omega, by omega, by cases s.cls <;> simp, h5.trans (range_subset_range.2 h3)⟩
variable {K : ℕ} {sh : Fin K → Shape} (c : Caps) (fit : ∀ i, Fit (sh i))
include fit in
theorem laid_ok : (laid sh c).Ok := by
  refine ⟨fun j => ?_, fun ρ => ?_⟩
  · obtain ⟨y, rfl⟩ := (seats sh).surjective j
    have := y.2.2; have := (fit y.1).2.2.1
    rw [point_seat]; omega
  · by_cases h : ρ < K
    · obtain ⟨h1, h2, -, h4, -, h6⟩ := fit ⟨ρ, h⟩
      have s := shaped sh c ⟨ρ, h⟩; have r := rising sh c ⟨ρ, h⟩; have n := s.counts r
      rw [show ρ = (⟨ρ, h⟩ : Fin K).1 from rfl, s.1, s.2.1]
      exact ⟨r, h1, h4, lt_of_le_of_lt n.2 h6, n.1 ▸ .inr h2⟩
    · have t : (laid sh c).t ρ = 3 := dif_neg h
      have k : (laid sh c).cls ρ = .c32 := dif_neg h
      rw [t, k, on_empty sh c h]
      exact ⟨fun _ h => by simp at h, by omega, by decide, by simp, .inl rfl⟩
theorem exists_setup : Exists := fun m c => by
  have := finite_fit.to_subtype
  obtain ⟨K, ⟨e⟩⟩ := Finite.exists_equiv_fin (Fin m × {s : Shape | Fit s})
  have fit i : Fit ((e.symm i).2 : Shape) := (e.symm i).2.2
  refine ⟨laid (fun i => (e.symm i).2) c, fun k s => if h : k < m ∧ Fit s then e (⟨k, h.1⟩, ⟨s, h.2⟩) else 0,
    laid_ok c fit, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun k hk s hs => ?_, fun k hk k' hk' s s' hs hs' h => ?_⟩
  · simpa [hk, hs] using shaped (fun i => ((e.symm i).2 : Shape)) c (e (⟨k, hk⟩, ⟨s, hs⟩))
  · simpa [hk, hs, hk', hs', Fin.val_inj] using h
end MoulinUnaided.Whole.Committees
