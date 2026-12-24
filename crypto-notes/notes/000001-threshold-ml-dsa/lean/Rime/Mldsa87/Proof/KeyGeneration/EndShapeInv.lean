import Rime.Mldsa87.Proof.KeyGeneration.EndShapeTac
import Rime.Mldsa87.Proof.KeyGeneration.EndSpec
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Keygen.Shape
open Classical Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {s : Box' T}
structure Capped (ld : Party G) (s : Box' T) : Prop where
  nodup : (s.shown.map (·.1)).Nodup
  under : ∀ p ∈ s.shown, p.1 < G.W.qRun
  made : ∀ m, s.made m ≠ none → m < G.W.qRun
  image : ∀ x ∈ s.image, x.2.1.length = (dealtBy ld).length ∧ x.2.2.2.length = (dealtBy ld).length
theorem Capped.fits (h : Capped ld s) : s.data.Fits ld := by
  refine ⟨?_, h.image⟩
  have : (s.shown.map (·.1)).toFinset ⊆ Finset.range G.W.qRun := fun m hm => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hm); exact Finset.mem_range.2 (h.under p hp)
  have l := Finset.card_le_card this
  rwa [List.toFinset_card_of_nodup h.nodup, List.length_map, Finset.card_range] at l
theorem deal_made (m : ℕ) (x : Deal G) : Gives (fun _ => s.made m ≠ none) (dealOf 13 s m x) := by
  unfold dealOf; rw [if_pos (by decide)]
  refine gives_bind (P := fun _ => s.made m ≠ none) (gives_over (P := fun a => s.made m = some a) (fun _ e => e) fun _ e => by simp [e]) ?_
  exact fun _ e => gives_same e
theorem capped_make (h : Capped ld s) m i pid mine : Gives (fun r => Capped ld r.2) (act C' ld 13 s (.make m i pid mine)) := by
  refine gives_must fun e => gives_any fun r => gives_any fun k => gives_pure ⟨h.1, h.2, fun n hn => ?_, h.4⟩
  by_cases e' : n = m
  · exact e' ▸ e.2.1
  · exact h.3 n (by simpa [update_of_ne e'] using hn)
theorem capped_show (h : Capped ld s) (m : ℕ) (x : Deal G) : Gives (Capped ld) (if x = .seed C' ∧ m ∉ s.shown.map (·.1) then
    (fun k => { s with shown := s.shown ++ [(m, k)] }) <$> dealOf 13 s m (.seed C') else pure s) := by
  refine gives_ite (fun e => gives_over (deal_made (s := s) m (.seed C')) fun k u => ⟨?_, fun p hp => ?_, h.3, h.4⟩) fun _ => gives_pure h
  · simpa [List.nodup_append, h.1] using fun a b hp (e' : a = m) => e.2 (List.mem_map.2 ⟨_, hp, e'⟩)
  · rcases List.mem_append.1 hp with hp | hp
    · exact h.2 p hp
    · rw [List.mem_singleton.1 hp]; exact h.3 m u
theorem capped_deal (h : Capped ld s) m x : Gives (fun r => Capped ld r.2) (act C' ld 13 s (.deal m x)) := by
  have h' : Capped ld (if Late C' x then { s with past := m :: s.past } else s) := by
    split_ifs; exacts [⟨h.1, h.2, h.3, h.4⟩, h]
  have := capped_show (C' := C') h' m x
  unfold act
  refine gives_must fun _ => ?_
  dsimp only
  split_ifs at this ⊢ <;> exact gives_bind this fun a u => gives_map fun _ => u
theorem capped_image (h : Capped ld s) V ims : Gives (fun r => Capped ld r.2) (act C' ld 13 s (.image V ims)) := by
  unfold act
  refine gives_must fun e => gives_any fun _ => gives_any fun _ => gives_any fun _ => ?_
  dsimp only; rw [if_pos (by decide)]
  refine gives_bind (P := fun r => r.2.length = (dealtBy ld).length) (gives_map fun _ => List.length_ofFn) fun r u =>
    gives_pure ⟨h.1, h.2, h.3, fun x hx => ?_⟩
  cases hx; exact ⟨by simp [e.2], u⟩
theorem act_capped (h : Capped ld s) (x : Op T) : Gives (fun r => Capped ld r.2) (act C' ld 13 s x) := by
  cases x
  case make => exact capped_make h ..
  case deal => exact capped_deal h ..
  case image => exact capped_image h ..
  all_goals
    simp only [act]
    repeat' first
      | with_reducible exact gives_fail | with_reducible exact gives_stop
      | with_reducible refine gives_must fun _ => ?_ | with_reducible refine gives_sure ?_
      | with_reducible refine gives_any fun _ => ?_ | with_reducible refine gives_ite (fun _ => ?_) fun _ => ?_
      | with_reducible refine gives_map fun _ => ?_ | with_reducible refine gives_pure ?_ | split | dsimp only
      | exact ⟨h.1, h.2, h.3, h.4⟩
theorem answer_capped (h : Capped ld s) (x : Op T) : Leaves (fun r => Capped ld r.2) (answer C' ld 13 x s) := by
  have r (x : Op T) : Leaves (fun r => Capped ld r.2) (refuse C' ld 13 s x) := by
    unfold refuse; split_ifs
    · exact h
    · exact leaves_bind (act_capped (C' := C') h x) fun | some a, u => u a rfl | none, _ => ⟨h.1, h.2, h.3, h.4⟩
  cases x
  case pub => exact leaves_map _ fun _ => h
  all_goals exact r _
end Rime.Mldsa87.Keygen.Shape
