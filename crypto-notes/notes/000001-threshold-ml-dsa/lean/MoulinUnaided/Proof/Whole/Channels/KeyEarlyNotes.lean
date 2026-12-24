import MoulinUnaided.Proof.Whole.Channels.KeyPlan
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise
open Classical Finset
variable {G : Setup} {T : Kinds} {N : Hosts G} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B]
  {u : Notes N T}

theorem Notes.keep_ne {w new y} (h : y.1 ≠ w) : (u.keep w new).rings y = u.rings y := by simp [Notes.keep, h]
theorem Notes.keep_none {w new j} (h : u.rings (w, j) = none) : (u.keep w new).rings (w, j) = new j := by simp [Notes.keep, h]
theorem Notes.key_congr {u' : Notes N T} {w j} (h : u'.rings (w, j) = u.rings (w, j)) (i) : u'.key w j i = u.key w j i := by
  simp only [Notes.key, h]
theorem unkeyed {t : Moulin.Engine.Task G} (ht : t.Ok) {j i : Party G} (hj : j ∈ crew t) (hi : i ∈ (crew t).erase j) (hk : ¬ Keyed t j i) :
    j ∈ t.old ∧ i ∈ t.old ∧ (∃ no, B.record t = some no) ∧ i ∈ (G.on (G.home j) \ G.C).erase j := by
  simp only [crew, mem_erase, mem_sdiff, mem_union] at hj hi
  have h1 : i ∉ t.new ∧ j ∉ t.new := not_or.1 fun h => hk ⟨hi.1, mem_union.2 hi.2.1, h⟩
  have hj' := hj.1.resolve_right h1.2
  have hi' := hi.2.1.resolve_right h1.1
  have home {P : Finset (Party G)} {ρ} (hP : P ⊆ G.on ρ) (hi : i ∈ P) (hj : j ∈ P) : i ∈ G.on (G.home j) := by
    have h2 := hP hi; have h3 := hP hj
    simp only [Setup.on, mem_filter, mem_univ, true_and] at h2 h3 ⊢
    rw [h2, h3]
  refine ⟨hj', hi', ?_⟩
  obtain ⟨kind⟩ := t
  cases kind with
  | make ρ => exact (h1.1 hi').elim
  | batch P ρ no K => exact ⟨⟨_, rfl⟩, mem_erase.2 ⟨hi.1, mem_sdiff.2 ⟨home ht.2.1 hi' hj', hi.2.2⟩⟩⟩
  | hand P ρ no ρ' => exact ⟨⟨_, rfl⟩, mem_erase.2 ⟨hi.1, mem_sdiff.2 ⟨home ht.2.1 hi' hj', hi.2.2⟩⟩⟩

end MoulinUnaided.Whole.Pairwise
