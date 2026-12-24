import MoulinHelped.Probed.Proof.BoxBase
open Common.Hop MoulinMajority MoulinHelped.MacField
noncomputable section
namespace MoulinHelped.Brief
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open scoped ENNReal
variable {G : Setup} {α : Type} {l : Trail G} {c : Call G}

theorem ghosted_leP (pay : α → ℝ≥0∞) (A : CallerP G α) (z : Haunted G) :
    Hop.val (probeOn Prod.fst ghosted) (fun a z => if z.2.1 then 1 else pay a) A z ≤
    Hop.val flaggedP (fun a z => if z.2 then 1 else pay a) A (z.1, z.2.1) := by
  refine val_le_rel (fun z w => w = (z.1, z.2.1)) (fun a s t e => by subst e; exact le_rfl) (fun x s t F F' e h => ?_) A z _ rfl
  subst e
  rcases x with (no | c) | c
  · simp only [probeOn, ghosted, flagged, lazy, Up.mean_map]
    exact Up.mean_mono _ fun u _ => h _ _ _ (by rw [decide_eq_false (show ¬ Lies s.1 (.inl no) from id), Bool.or_false])
  · simp only [probeOn, ghosted, flagged, lazy]
    by_cases e : c.holds (s.1.last c)
    · simp only [if_pos e, Up.mean_map]; exact Up.mean_mono _ fun u _ => h _ _ _ rfl
    · rw [if_neg e, if_neg e, Up.mean_map, Up.mean_pure', Up.mean_pure']
      exact h _ _ _ (by rw [decide_eq_false (show ¬ Lies s.1 (.inr c) from fun z => e z.2.1), Bool.or_false])
  · simp only [probeOn, Up.mean_pure']; exact h _ _ _ rfl
theorem masksP : MasksP := fun G α pay A one R => by
  let g : Ghost := ⟨fun _ _ _ => (none, none), fun _ _ => 0, ∅, ∅⟩
  have := valP_family_le (P := Ok) (π := id) (π' := Prod.fst) (h := boxR) (h' := ghosted) (fin := fun a _ => pay a) (fin' := fun a z => if z.2.1 then 1 else pay a)
    (fun z => (unif (Noise G)).map (veiled z.1 z.2.2)) (fun l z => z.2.1 = true ∨ Facts l z.1 z.2.2) (fun z => budget G z.2.2)
    (fun z => z.2.1 = true) (fun a _ => one a) ⟨fun a t e => by rw [if_pos e], fun x z e r hr => ?_⟩ (fun a l t _ => ?_)
    (fun l t x F Ψ => step_le t x F Ψ)
    (fun t c s hs => by obtain ⟨ν, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hs; rfl) A [] ({}, false, g) R (.inr Facts.start)
  · rw [Up.mean_map, show veiled ({} : Box G) g = fun _ => {} from rfl, Up.mean_const] at this
    rw [worthP, probing_eq]
    refine this.trans (add_le_add (ghosted_leP pay A _) (le_of_eq ?_))
    show budget G g = _
    unfold budget grid
    rw [show g.three = ∅ from rfl, show g.two = ∅ from rfl, Finset.sdiff_empty, card_product, card_range, card_range, mul_add]
  · obtain ⟨b, fl, g⟩ := z
    dsimp only at e; subst e
    rcases x with no | c <;> simp only [ghosted] at hr
    · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl
    · split_ifs at hr
      all_goals first | (obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; rfl) | rw [(PMF.mem_support_pure_iff ..).1 hr]
  · rw [Up.mean_const]
    refine le_trans ?_ le_self_add
    split_ifs; exacts [one a, le_rfl]
end MoulinHelped.Brief
