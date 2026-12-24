import MoulinMajority.Proof.Selection.Pick
import MoulinMajority.Proof.Selection.Sure
noncomputable section
namespace MoulinMajority
open Classical Finset
variable {G : Setup} {ρ : ℕ}

theorem fair_univ {L K : Finset (Party G)} {W S : List (Party G)} {y : Finding G} (h : y.FairOn ρ L K W S) :
    y.FairOn ρ L univ W S :=
  ⟨⟨h.1.1, h.1.2.1, ⟨h.1.2.2.1.1, fun i hi => ⟨(h.1.2.2.1.2 i hi).1, mem_univ _⟩⟩, h.1.2.2.2⟩,
    ⟨h.2.1.1, h.2.1.2.1, ⟨h.2.1.2.2.1.1, fun i hi => ⟨(h.2.1.2.2.1.2 i hi).1, mem_univ _⟩⟩, h.2.1.2.2.2⟩, h.2.2⟩
theorem life_univ {L K : Finset (Party G)} {n : ℕ} {p : Selector G} (h : History ρ L K n p) : History ρ L univ n p := by
  induction h with
  | start => exact .start
  | picks z _ ih => exact .picks z ih
  | signs _ ih => exact .signs ih
  | chance z _ hS ih => exact .chance z ih hS
  | fails z b _ hW hWS hSA hy ih => exact .fails z b ih hW hWS hSA (fair_univ hy)

theorem elim_fields {β : Type} (q : Selector G) (o : Option β) (f : β → List (Finset (Party G))) (a : β → List (Party G))
    (g : β → Option (List (Party G))) :
    (o.elim (q, none) fun y => ({ q with matched := f y, allowed := a y }, g y)).1.queue = q.queue ∧
    (o.elim (q, none) fun y => ({ q with matched := f y, allowed := a y }, g y)).1.stuck = q.stuck ∧
    (o.elim (q, none) fun y => ({ q with matched := f y, allowed := a y }, g y)).1.wide = q.wide ∧
    (o.elim (q, none) fun y => ({ q with matched := f y, allowed := a y }, g y)).1.suspects = q.suspects := by
  cases o <;> simp
theorem pick_fields (p : Selector G) (z : Search G) : (p.pick ρ z).1.queue = (p.prep ρ).queue ∧
    (p.pick ρ z).1.stuck = (p.prep ρ).stuck ∧ (p.pick ρ z).1.wide = (p.prep ρ).wide ∧
    (p.pick ρ z).1.suspects = (p.prep ρ).suspects := by
  rw [pick_split]; dsimp only
  exact elim_fields (β := List (Finset (Party G)) × List (Party G)) _ _ (fun y => y.1) (fun y => y.2) _
theorem elim_np {β : Type} (q : Selector G) (o : Option β) (f : β → List (Finset (Party G))) (a : β → List (Party G))
    (g : β → Option (List (Party G))) :
    (o.elim (q, none) fun y => ({ q with matched := f y, allowed := a y }, g y)).1.blamed = q.blamed ∧
    (o.elim (q, none) fun y => ({ q with matched := f y, allowed := a y }, g y)).1.disputes = q.disputes := by
  cases o <;> simp
theorem pick_np (p : Selector G) (z : Search G) : (p.pick ρ z).1.blamed = p.blamed ∧ (p.pick ρ z).1.disputes = p.disputes := by
  rw [pick_split]; dsimp only
  exact ⟨(elim_np (β := List (Finset (Party G)) × List (Party G)) _ _ (fun y => y.1) (fun y => y.2) _).1.trans (prep_named ρ p),
    (elim_np (β := List (Finset (Party G)) × List (Party G)) _ _ (fun y => y.1) (fun y => y.2) _).2.trans (prep_pairs ρ p)⟩
theorem pick_few {p : Selector G} (z : Search G) (h : p.Few ρ) : (p.pick ρ z).1.Few ρ := fun i hi => by
  obtain ⟨h1, h2⟩ := pick_np (ρ := ρ) p z
  rw [h2]; exact h i (h1 ▸ hi)
theorem prep_wide_empty {p : Selector G} (h : p.wide = true → p.suspects = []) : (p.prep ρ).wide = true → (p.prep ρ).suspects = [] := by
  unfold Selector.prep; split_ifs with hc
  · intro _; rfl
  · intro hw; simp only [decide_eq_true_eq] at hw; exact h hw.1

theorem pick_held {K : Finset (Party G)} {p : Selector G} (z : Search G) (h : p.Held ρ K) : (p.pick ρ z).1.Held ρ K := by
  obtain ⟨h1, h2, h3, h4⟩ := pick_fields (ρ := ρ) p z
  refine ⟨fun i hi => h.queue i (by rw [← prep_queue ρ p, ← h1]; exact hi), fun hw => ?_, by rw [h2, prep_stuck]; exact h.stuck,
    pick_few z h.few⟩
  rw [h4]; exact prep_wide_empty h.narrow (by rw [← h3]; exact hw)

theorem life_held (hW : WideNames) {L K : Finset (Party G)} (hG : G.Ok) (hne : (G.members ρ).Nonempty) (hLK : L ⊆ K)
    (hKon : K ⊆ G.members ρ) (hL : #L ≤ G.f ρ) (hK : #K + G.threshold ρ ≤ #(G.members ρ)) {n : ℕ} {p : Selector G} (h : History ρ L K n p) :
    p.Held ρ K := by
  have hLon : #(L ∩ G.members ρ) ≤ G.f ρ := (card_le_card inter_subset_left).trans hL
  induction h with
  | start => exact ⟨by simp, by simp, rfl, fun i _ => by simp⟩
  | picks z _ ih => exact pick_held z ih
  | signs _ ih => exact ⟨ih.queue, ih.narrow, ih.stuck, ih.few⟩
  | @chance m q S z hl hS ih =>
    have hI := life_inv hG hLon (life_univ hl)
    have := hW G ρ L K q z S S {} (q.pick ρ z).1.failed hG hne hLK hKon hL hK hI ih
      (drawn_on hS (List.prefix_refl _) (pick_allowed hI hS).2) found_empty_true
    exact this
  | @fails m q W S y z b hl hWp hWS hSA hy ih =>
    have hI := life_inv hG hLon (life_univ hl)
    exact hW G ρ L K q z W S y b hG hne hLK hKon hL hK hI ih (drawn_on hWp hWS hSA) hy.on.1

theorem bounded_of (hW : WideNames) (hs : CountSmall) (hl : CountLarge) : SelectionBound := by
  intro G ρ L K n p hG hne hLK hKon hL hK hlife
  have hLon : #(L ∩ G.members ρ) ≤ G.f ρ := (card_le_card inter_subset_left).trans hL
  have hI := life_inv hG hLon (life_univ hlife)
  have hH := life_held hW hG hne hLK hKon hL hK hlife
  refine ⟨fun i hi => (hI.named i hi).1, fun z => ?_, ?_⟩
  · obtain ⟨S, hS, -⟩ := pickSome G ρ L K p hG hne hLK hKon hL hK hI hH z
    simp [hS]
  · by_cases hk : #K ≤ min (G.f ρ) (#(G.members ρ) - G.threshold ρ) / 2
    · have := hs G ρ L K n p hG hne hLK hKon hL hK hk hlife
      unfold maxFailures; simp only []; rw [if_pos hk]; exact this
    · exact hl G ρ L K n p hG hne hLK hKon hL hK (by omega) hlife
end MoulinMajority
