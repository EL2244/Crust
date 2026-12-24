import Rime.Estimates.Repair.Proof.KeyGeneration.EndShapeTac
import Rime.Estimates.Repair.Proof.KeyGeneration.EndSpec
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shape
open Classical Function Shared.Games Common
variable {G : Setting} {T : Signer G} {C' : PieceSet G} {ld : Party G} {s : Box' T}
structure Capped (ld : Party G) (s : Box' T) : Prop where
  nodup : (s.shown.map fun z => (z.1, z.2.1)).Nodup
  under : ∀ p ∈ s.shown, p.1 < G.W.qRun
  made : ∀ m, s.made m ≠ none → m < G.W.qRun
  image : ∀ x ∈ s.image, x.2.1.length = (dealtBy ld).length ∧ x.2.2.2.length = (dealtBy ld).length
theorem part_mem (C : PieceSet G) : C ∈ pieceSets G := by
  refine List.mem_filterMap.2 ⟨Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1), List.mem_range.2 (Nat.ofBits_lt_two_pow _), ?_⟩
  have : (Finset.univ.filter fun i : Party G => (Nat.ofBits fun i : Fin G.n => decide (i ∈ C.1)).testBit i) = C.1 := by
    ext i; simp
  simp only [this, C.2, dif_pos]
theorem Capped.fits (h : Capped ld s) : s.data.Fits ld := by
  refine ⟨?_, h.image⟩
  have sub : (s.shown.map fun z => (z.1, z.2.1)) ⊆ List.range G.W.qRun ×ˢ pieceSets G := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
    exact List.pair_mem_product.2 ⟨List.mem_range.2 (h.under p hp), part_mem _⟩
  have l := (h.nodup.subperm sub).length_le
  rw [List.length_map, List.length_product, List.length_range] at l
  exact l.trans (Nat.mul_le_mul le_rfl (by unfold Setting.width; omega))
theorem deal_made (m : ℕ) (x : Deal G) : Gives (fun _ => s.made m ≠ none) (dealOf 13 s m x) := by
  unfold dealOf; rw [if_pos (by decide)]
  refine gives_bind (P := fun _ => s.made m ≠ none) (gives_over (P := fun a => s.made m = some a) (fun _ e => e) fun _ e => by simp [e]) ?_
  exact fun _ e => gives_same e
theorem capped_make (h : Capped ld s) m i pid mine : Gives (fun r => Capped ld r.2) (act C' ld 13 s (.make m i pid mine)) := by
  refine gives_must fun e => gives_any fun r => gives_any fun k => gives_pure ⟨h.1, h.2, fun n hn => ?_, h.4⟩
  by_cases e' : n = m
  · exact e' ▸ e.2.1
  · exact h.3 n (by simpa [update_of_ne e'] using hn)
theorem capped_shown (h : Capped ld s) (m : ℕ) (C : PieceSet G) (e : ∀ z ∈ s.shown, (z.1, z.2.1) ≠ (m, C)) :
    Gives (Capped ld) ((fun k => { s with shown := s.shown ++ [(m, C, k)] }) <$> dealOf 13 s m (.seed C)) := by
  refine gives_over (deal_made (s := s) m (.seed C)) fun k u => ⟨?_, fun p hp => ?_, h.3, h.4⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.1, List.nodup_singleton _, fun a ha b hb => ?_⟩
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 ha
    rw [List.map_singleton, List.mem_singleton] at hb
    exact hb ▸ e z hz
  · rcases List.mem_append.1 hp with hp | hp
    · exact h.2 p hp
    · rw [List.mem_singleton.1 hp]; exact h.3 m u
theorem capped_deal (h : Capped ld s) m x : Gives (fun r => Capped ld r.2) (act C' ld 13 s (.deal m x)) := by
  have hp : Capped ld { s with past := m :: s.past } := ⟨h.1, h.2, h.3, h.4⟩
  unfold act
  refine gives_must fun _ => ?_
  dsimp only
  split_ifs
  all_goals
    cases x
    all_goals dsimp only
    all_goals first
      | exact gives_map fun _ => h | exact gives_map fun _ => hp
      | exact gives_bind (gives_pure h) fun a u => gives_map fun _ => u
      | exact gives_bind (gives_pure hp) fun a u => gives_map fun _ => u
      | split_ifs with e
        · first
          | exact gives_bind (capped_shown h m _ e.2) fun a u => gives_map fun _ => u
          | exact gives_bind (capped_shown hp m _ e.2) fun a u => gives_map fun _ => u
        · first | exact gives_map fun _ => h | exact gives_map fun _ => hp
          | exact gives_bind (gives_pure h) fun a u => gives_map fun _ => u
          | exact gives_bind (gives_pure hp) fun a u => gives_map fun _ => u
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
end Rime.Estimates.Repair.Still.Keygen.Shape
