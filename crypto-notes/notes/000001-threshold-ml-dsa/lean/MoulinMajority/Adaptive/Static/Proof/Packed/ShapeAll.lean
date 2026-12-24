-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.ShapeAll`.
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeCoins
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeFields
import MoulinMajority.Adaptive.Static.Proof.Packed.ShapeOnce
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup} {t : Task G}

theorem shaped (h : Ok t) (γ : ℕ → Broadcast G) (h3 : Test t γ 3) : Shaped t γ := by
  have F := h.facts
  have hc := coins_prof
  have h3' : #(γ 3).audited = t.audits ∧ (γ 3).audited ⊆ range t.candidates := by
    simpa [Test] using h3
  refine ⟨fun n hn => ?_, ⟨fun n hn => shows_len F hc (γ 3) hn, checked_len3 γ, fun n hn => checked_len F hc γ hn,
    spent_len γ⟩, ⟨checked_pairs F hc γ, spent_pairs γ⟩, F.shows hc γ, F.checked hc γ, F.spent γ, F.outs hc γ,
    F.once (γ 3) h3'⟩
  obtain ⟨k, hp, -, -⟩ := claims_prof F hc (n := n + 4) (by simp; omega)
  exact ⟨k, by simpa using hp⟩
theorem shapes : Shapes := fun _ _ h γ h3 => shaped h γ h3

theorem kinds : Each fun _ t => (∀ n ∈ Icc 4 10, ∀ x ∈ claimsAt t n, x.mask = some false) ∧
    (claimsAt t 11).map (·.mask) = List.replicate (2 * attemptGroups t) none ++ List.replicate (242 * attemptGroups t) (some true) :=
  fun _ _ h => kinds_of h.facts coins_prof

theorem lists {γ : ℕ → Broadcast G} (hp : Shaped t γ) : Lists t (course t γ) := by
  have hm : (82 * polysPerVector t + 3457 * attemptGroups t + polysPerUnit t + 1) ≤ (plan t).products := le_max_left _ _
  have hm' : 2816 * t.attempts ≤ (plan t).products := le_max_right _ _
  have hlen : (checked t γ).length = 2 * roots t + ∑ n ∈ Icc 4 11, openedIn t n := by
    unfold checked
    rw [show List.range' 3 9 = [3, 4, 5, 6, 7, 8, 9, 10, 11] from rfl]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.length_append]
    rw [hp.lengths.2.1, hp.lengths.2.2.1 4 (by simp), hp.lengths.2.2.1 5 (by simp), hp.lengths.2.2.1 6 (by simp),
      hp.lengths.2.2.1 7 (by simp), hp.lengths.2.2.1 8 (by simp), hp.lengths.2.2.1 9 (by simp),
      hp.lengths.2.2.1 10 (by simp), hp.lengths.2.2.1 11 (by simp)]
    rw [show Icc 4 11 = {4, 5, 6, 7, 8, 9, 10, 11} by decide]
    simp
  have k7 : place t true 7 ≤ place t true 11 := place_mono t true (by norm_num)
  refine ⟨⟨?_, ?_, ?_⟩, ⟨hp.checked, fun x hx => ?_⟩⟩
  · show ((checked t γ).map (·.pairs.length)).sum + polysPerUnit t + 1 ≤ _
    rw [hp.products.1]; exact hm
  · show products (spent t γ) ≤ _
    rw [hp.products.2]; exact hm'
  · show _ ≤ (checked t γ).length
    rw [hlen, show Icc 4 11 = {4, 5, 6, 7, 8, 9, 10, 11} by decide]
    simp
    omega
  · change x ∈ spent t γ at hx
    simp only [spent, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨h1, h2⟩ := hp.spent y.1 (List.fst_mem_of_mem_zipIdx hy)
    exact ⟨kept_of (kept_mono k7 h1), fun p hp' => ⟨kept_of (kept_mono k7 (h2 p hp').1), kept_of (kept_mono k7 (h2 p hp').2)⟩⟩
end MoulinMajority.Adaptive.Packed
