import Rime.BoundSessions.Proof.Agreement.KeyLateSiHop
import Rime.BoundSessions.Proof.KeyGeneration.LateLazy
open Common.Hop
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.Keygen (Box' Hop)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen
export Rime.BoundSessions.Keygen (Below Caller Cell Cell.law Low ask pub)
end Rime.BoundSessions.Agreement.Keygen
namespace Rime.BoundSessions.Agreement.Keygen.Shown
export Rime.Keygen.Shown (Keeps Pair Tame val_le)
end Rime.BoundSessions.Agreement.Keygen.Shown
namespace Rime.BoundSessions.Agreement.Keygen.Shown
export Rime.BoundSessions.Keygen.Shown (Same Tabs cellSi free_of frozen_cell pair_act pair_free pair_opened pair_pub step_image)
end Rime.BoundSessions.Agreement.Keygen.Shown
noncomputable section
namespace Rime.BoundSessions.Agreement.Keygen.Shown
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type}
variable (C' : PieceSet G) (ld : Party G)
variable (s : Box' T)
theorem cell_le (tl : Tools) (c : Event) (B : Keygen.Caller T) :
    (Game.on (laws Ora.law Cell.law) (V := Below T) (firstOf C' ld c) (cellSi C' ld) (lastOf C' ld c)).chance B ≤ (boxed C' ld 9 T c).chance B := by
  rw [boxed_on, ← ENNReal.ofReal_le_ofReal_iff (chance_nonneg _ _), tl.valued, tl.valued]
  simp only [Game.on, raise_lower]
  refine pair_free ld none (tame_first C' ld c) _ _ _ _ ⟨rfl, fun _ => rfl⟩ fun y A A' hy r => ?_
  refine val_le (Same ld) (fun s => s.1.lost ∧ ¬ s.1.won) (fun _ => False) (fun _ _ => PMF.coe_le_one _ _) (fun x s d r hr => ?_)
    (fun a s d => ?_) (fun _ _ h => h.elim) (fun _ _ h => h.elim) (fun a s s' r => ?_) (fun x s s' F F' r u d _ => ?_) _ _ _
    ⟨rfl, fun _ => hy.2.1, by rw [hy.2.2.1]; exact r⟩
  · simp only [Game.law, raise_lower, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    have : ∀ {α : Type} {P : α → Prop} (p : Low T α) A, Tame (fun _ => True) P p → ∀ y ∈ (lazyT (laws Ora.law Cell.law) p A).support, P y.1 := by
      intro α P p; induction p with
      | ret a => intro A h y hy; rw [lazyT_ret, PMF.mem_support_pure_iff] at hy; subst hy; exact h
      | draw p k ih => intro A h y hy; rw [lazyT_draw, PMF.mem_support_bind_iff] at hy; obtain ⟨b, -, hb⟩ := hy; exact ih b A (h b) y hb
      | ask z k ih =>
        intro A h y hy
        cases e : A z with
        | some v => rw [lazyT_ask_some _ e] at hy; exact ih v A (h.2 v) y hy
        | none => rw [lazyT_ask_none _ e, PMF.mem_support_bind_iff] at hy; obtain ⟨b, -, hb⟩ := hy; exact ih b _ (h.2 b) y hb
    show y.1.2.lost ∧ ¬ y.1.2.won
    rw [this _ _ (frozen_cell C' ld s.1 x (.inl d.1)) y hy]; exact d
  · simp only [Game.fin, raise_lower, last_lost C' ld s.1 c a d]
    exact PMF.pure_apply_of_ne _ _ (by simp)
  · obtain ⟨s, A⟩ := s; obtain ⟨s', A'⟩ := s'; obtain rfl : s = s' := r.1
    simp only [Game.fin, raise_lower, lazy_eq_map, ← avg_true, avg_map]
    exact pair_free ld s.image (tame_last C' ld s (fun _ => free_of ld _ rfl) c a) _ _ _ _ r.2.2 fun _ _ _ _ _ => le_rfl
  · obtain ⟨s, A⟩ := s; obtain ⟨s', A'⟩ := s'; obtain rfl : s = s' := r.1
    simp only [Game.law, raise_lower, avg_map]
    have fin : ∀ {p q : Low T (x.Reply × Box' T)}, Pair (laws Ora.law Cell.law) (Tabs ld s.image) (fun r => Keeps s r.2) p q →
        avg (lazyT (laws Ora.law Cell.law) p A) (F ∘ fun r => (r.1.1, r.1.2, r.2)) ≤
        avg (lazyT (laws Ora.law Cell.law) q A') (F' ∘ fun r => (r.1.1, r.1.2, r.2)) :=
      fun h => h _ _ _ _ r.2.2 fun a B B' k t => u a.1 (a.2, B) (a.2, B') ⟨rfl, k.2, by rw [k.1]; exact t⟩
    have a := fun hx => pair_act C' ld s r.2.1 x hx
    cases x with
    | pub z => exact fin (pair_pub C' ld s r.2.1 z)
    | opened x => exact fin (pair_opened C' ld s r.2.1 x)
    | image V ims => exact step_image C' ld s V ims r _ _ (fun y s' B B' h => u y (s', B) (s', B') h) fun y h => d _ h
    | _ => exact fin (a Bool.false_ne_true)
end Rime.BoundSessions.Agreement.Keygen.Shown
namespace Rime.BoundSessions.Agreement.Keygen
open Common
theorem lates (tl : Tools) : Lates := fun G T c C' ld w B v M fit hv hB => by
  have := fit.count
  refine ⟨Shown.hop_seed C' ld tl c B v M _ hv hB, ?_⟩
  have a := Shown.hop_cell C' ld tl c fit B v M hv hB
  have b := Shown.cell_le C' ld tl c B
  unfold Hop Near at *
  exact a.trans (by gcongr)
end Rime.BoundSessions.Agreement.Keygen
