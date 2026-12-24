import MoulinUnaided.Proof.Whole.Channels.KeyPlan
open Moulin.Engine
noncomputable section
namespace MoulinUnaided.Whole.Pairwise.OnHosts
open Classical Finset
variable {G : Setup} {T : Kinds} {I₀ Q₀ : Type} {R₀ : Q₀ → Type} {B : Net G T I₀ R₀} [Under B] {g : Ghost B.sight}
  {z z' : B.sight.St}

theorem grows_refl (h : g.Good z) : g.Grows z z := ⟨h, fun _ _ => id, fun _ _ _ _ => id, fun _ _ _ _ _ => rfl⟩
theorem still_refl (h : g.Good z) : g.Still z z := ⟨grows_refl h, rfl, rfl, rfl, rfl, rfl⟩

theorem senders_subset (t : Moulin.Engine.Task G) (n : Title) : senders t n ⊆ t.old ∪ t.new := by
  rcases n with e | e <;> cases e <;> simp [senders, Echo.senders]
theorem home_of_new {t : Moulin.Engine.Task G} {a b : Party G} (ha : a ∈ t.new) : b ∈ G.on (G.home a) ↔ b ∈ t.new := by
  unfold Task.new at ha ⊢
  cases e : t.to with
  | none => simp [e] at ha
  | some ρ => simp only [e, Option.elim, Setup.on, mem_filter, mem_univ, true_and] at ha ⊢; rw [ha]
theorem record_pair {t : Moulin.Engine.Task G} (ht : t.Ok) {j i : Party G} (hj : j ∈ t.old ∪ t.new) (hi : i ∈ t.old ∪ t.new) (hne : i ≠ j)
    (hk : ¬ Keyed t j i) : j ∈ t.old ∧ i ∈ t.old ∧ ¬ Keyed t i j ∧ i ∈ G.on (G.home j) ∧ ∃ no, B.record t = some no := by
  have h1 : i ∉ t.new ∧ j ∉ t.new := not_or.1 fun h => hk ⟨hne, hi, h⟩
  have hj' : j ∈ t.old := (mem_union.1 hj).resolve_right h1.2
  have hi' : i ∈ t.old := (mem_union.1 hi).resolve_right h1.1
  refine ⟨hj', hi', fun h => h.2.2.elim h1.2 h1.1, ?_⟩
  obtain ⟨kind⟩ := t
  cases kind with
  | make ρ => exact absurd hj' h1.2
  | batch P ρ no K | hand P ρ no ρ' =>
    have h2 := ht.2.1 hj'; have h3 := ht.2.1 hi'
    simp only [Setup.on, mem_filter, mem_univ, true_and] at h2 h3 ⊢
    exact ⟨h3.trans h2.symm, _, rfl⟩

end MoulinUnaided.Whole.Pairwise.OnHosts
