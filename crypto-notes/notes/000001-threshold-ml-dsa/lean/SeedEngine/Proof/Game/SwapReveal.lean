import SeedEngine.Proof.Game.SwapRevealHost
import SeedEngine.Proof.Game.SwapRevealState
import SeedEngine.Proof.Game.SwapRevealLaw
/-! The helper reveals values. -/
noncomputable section
namespace SeedEngine.Proof.Game.Swap
open Common Finset Function Classical Setting
open scoped ENNReal
variable {G : Setting} [G.Chosen] {X : G.Profile} {M : G.Program → G.Matching}
open Reveal

theorem step_reveal (ok : G.Ok) (hX : X.Ok M) (rid S v z ask) : Step X M (.inr (.reveal rid S v z ask)) := by
  rintro ⟨s, T⟩ hs hl hr
  by_cases e : S = ∅
  · subst e; exact reveal_empty hs T hl hr _
  by_cases f : ∃ ω, Fair M (plug s ω) (.inr (.reveal rid S v z ask))
  swap
  · exact Linked.unfair hl fun ω _ k => f ⟨ω, k⟩
  obtain ⟨ω₀, f⟩ := f
  obtain ⟨B, hB, hj, hx, hks, -, hc, hS, hask⟩ := f.resolve_left e
  replace hB : s.F.records rid = some B := hB
  have K := hs.kept rid B hB
  have hP := K.good hX
  have hS₁ : ∀ y ∈ S, s.log rid y = none := fun y hy => (hS y hy).1
  have hS₂ : ∀ y ∈ S, Serves B.req.prog y v := fun y hy => ⟨(hS y hy).2.1, fun c t a => ⟨hc, (hS y hy).2.2.2.1 c t a⟩⟩
  have hM : ∀ p ∈ ask, B.req.prog.Matched p := fun p hp => (hS₂ _ (hask p hp).1).1
  let x := hx.choose_spec.choose
  have dl := Draws.shows hl _ (left_law (zc := z) ok hX hs hB hj hks
    (fun y hy => ⟨hS₁ y hy, hS₂ y hy, (hS y hy).2.2.2.2⟩) hl x)
  have dr := Draws.mix hr (S := (· ∈ S)) (by rintro _ ⟨p, rfl, hp⟩; exact (hask p hp).1) _
    (right_law ok hX hs hB hj (fun p hp => ⟨hS₁ _ (hask p hp).1, hM p hp⟩) hr x)
  refine Linked.draws hl hr dl dr (fun m => .pure (revealed s T rid S v z ask m)) (fun ω _ _ => ?_) (fun ω _ => ?_)
    fun m hm r hr => ?_
  · rw [host_true, PMF.pure_bind]
    congr 2
    funext y
    simp only [trueMsg, show (plug s ω).F.records rid = some B from hB, cutTo]
    by_cases a : y ∈ S
    · rw [dif_pos ⟨a, hx⟩, if_pos a]; rfl
    · rw [dif_neg fun c => a c.1, if_neg a]
  · rw [host_false]
    congr 2
    funext u y
    simp only [drawnMsg, cutTo]
    split_ifs with a b
    · obtain ⟨p, rfl, hp⟩ := b
      simp only [if_pos hp, shownBy, show (plug s ω).F.records rid = some B from hB, liftR]
      rw [dif_pos ⟨hj, hp, (hask p hp).2.2.1, (hask p hp).2.1.imp_right fun c => ⟨_, c⟩, hx⟩]
    · cases y
      case prog p => exact if_neg fun c => b ⟨p, rfl, c⟩
      all_goals rfl
    · rfl
  · rw [(PMF.mem_support_pure_iff _ _).1 hr]
    obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hm
    refine ⟨inv_shown hs hB hj hks (fun y hy => ⟨hS₁ y hy, hS₂ y hy⟩) fun p hp => ⟨(hask p hp).1, (hask p hp).2.2.1⟩,
      funext fun ω => propext ((left_shown hB hS₁ ω).trans (and_congr_right fun _ => ⟨fun h => ?_, fun h y hy x' => ?_⟩)),
      funext fun ω => propext ((right_shown hB hS₁ (fun p k => (K.asked p k).1) (fun p k => (hask p k).1) ω).trans
        (and_congr_right fun _ => ⟨fun h => ?_, fun h p hp x' => ?_⟩))⟩
    · funext y
      by_cases a : y ∈ S
      · rw [← h y a x]; exact if_pos a
      · exact (if_neg a).trans (if_neg a).symm
    · rw [actual_priv hP.shape (hS₂ y hy).1 (privs_eq ok hP.shape hj x' x), ← h]
      exact (if_pos hy).symm
    · rintro _ ⟨p, rfl, hp⟩
      exact h p hp x
    · rw [ran_priv ok hP.shape hj _ x' x (hM p hp)]
      exact h _ ⟨p, rfl, hp⟩

end SeedEngine.Proof.Game.Swap
