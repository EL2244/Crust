import Ogive.Proof.Three.Settle
/-! # Settled points stay settled, and the whole claim -/
noncomputable section
namespace Ogive.Three.Proof
open Classical Finset Function Common Three.Front AllLive.Proof
set_option maxRecDepth 8000
variable {Γ : Setting} {v : Way} {a : Rho × Mat} {x₀ : Option Pair} {β β' : Books Γ} {e : Extra Γ}

/-- Tossed pools and opened lists stay so. -/
def Wider (β β' : Books Γ) : Prop := (∀ p, (β.pools p).isSome → (β'.pools p).isSome) ∧ ∀ d, (β.live d).isSome → (β'.live d).isSome
theorem wider_rfl : Wider β β := ⟨fun _ h => h, fun _ h => h⟩
theorem isSome_update {Y : Type} {f : Hash → Option Y} {x y} (z) (h : (f z).isSome) : (update f x (some y) z).isSome := by
  by_cases k : z = x
  · subst k; rw [update_self]; rfl
  · rwa [update_of_ne k]
theorem Wider.settled (h : Wider β β') {z} (k : Settled β z) : Settled β' z := by
  unfold Settled at k ⊢
  split
  all_goals first | exact k | exact h.1 _ k | exact h.2 _ k | trivial
theorem wider_score {i d₁ P r t l rq} : Leaves (fun y => Wider β y.2.1) (score v a.2 β e i P r x₀ t d₁ l rq) := by
  refine leaves_bind' fun _ => leaves_bind' fun _ => leaves_bind' fun _ => lv_ite
    (fun _ => leaves_then (P := fun o => ∀ z, o = some z → Wider β z.2.2.1) ?_ fun _ h => ?_) fun _ => leaves_then (P := fun o => ∀ z, o = some z → Wider β z.2.2.1) ?_ fun _ h => ?_
  any_goals exact lv_elim (fun _ => wider_rfl) fun z k => leaves_bind' fun _ => leaves_bind' fun _ => h z k
  · refine leaves_bind' fun _ => lv_ite (fun _ => leaves_bind' fun _ => ?_) fun _ => leaves_bind' fun _ => ?_
    all_goals
      refine leaves_bind' fun _ => lv_ite (fun _ => leaves_bind' fun _ => leaves_bind' fun _ z h => ?_) fun _ z h => by cases h; exact wider_rfl
      dsimp only at h
      split_ifs at h
      cases h; exact wider_rfl
  · refine leaves_bind' fun _ => leaves_bind' fun _ => lv_ite (fun _ => leaves_bind' fun _ => lv_ite
      (fun _ => leaves_bind' fun _ => lv_ite (fun _ => leaves_bind' fun _ z h => ?_) fun _ z h => ?_) fun _ => leaves_bind' fun _ z h => ?_) fun _ _ h => nomatch h
    all_goals cases h; exact wider_rfl
theorem wider_step (x : Op Γ) : Leaves (fun y => Wider β y.2.1) (step v a x₀ x β e) := by
  cases x with
  | ora z => exact leaves_map' _ fun _ => wider_rfl
  | deal rest => exact wider_rfl
  | toss pid S J named => exact leaves_map' _ fun _ => ⟨isSome_update, fun _ h => h⟩
  | commit i pid b K =>
    refine lv_elim (fun _ => wider_rfl) fun P _ => lv_ite (fun _ => leaves_bind' fun _ => ?_) fun _ => leaves_bind' fun _ => ?_
    all_goals exact lv_elim (fun _ => wider_rfl) fun _ _ => leaves_bind' fun _ => leaves_ret' (by split_ifs <;> exact wider_rfl)
  | «open» i pid b K cm sum =>
    exact lv_elim (fun _ => wider_rfl) fun P _ => lv_ite (fun _ => leaves_bind' fun _ => leaves_bind' fun _ => lv_ite
      (fun _ => leaves_bind' fun _ => lv_ite (fun _ => leaves_map' _ fun _ => wider_rfl) fun _ => wider_rfl) fun _ => wider_rfl) fun _ => wider_rfl
  | take i pid b K sd =>
    simp only [step]; split
    exacts [leaves_bind' fun _ => lv_elim (fun _ => wider_rfl) fun _ _ => lv_ite (fun _ => wider_rfl) fun _ => wider_rfl, wider_rfl]
  | name r places => exact leaves_map' _ fun _ => wider_rfl
  | list i r places =>
    simp only [step]; split
    · refine leaves_bind' fun (mu, d) => lv_ite (fun _ => lv_ite (fun _ => leaves_bind' fun _ => ?_) fun _ => leaves_map' _ fun _ => wider_rfl) fun _ => wider_rfl
      exact lv_ite (fun _ => leaves_bind' fun _ => leaves_map' _ fun _ => ⟨fun _ h => h, isSome_update⟩) fun _ => leaves_map' _ fun _ => ⟨fun _ h => h, isSome_update⟩
    · exact wider_rfl
  | coin i d₁ c =>
    exact lv_elim (fun _ => wider_rfl) fun _ _ => lv_ite (fun _ => leaves_map' _ fun _ => by split_ifs <;> exact wider_rfl)
      fun _ => leaves_bind' fun _ => lv_ite (fun _ => wider_rfl) fun _ => wider_rfl
  | score i d₁ rq => simp only [step]; split; exacts [wider_score, wider_rfl]
  | release i d₁ n told =>
    simp only [step]; split
    · refine leaves_bind' fun _ => lv_ite (fun _ => leaves_bind' fun _ => lv_elim (fun _ => wider_rfl) fun _ _ => leaves_bind' fun _ =>
        lv_map _ (lv_mono lv_lastRelease fun z ⟨_, h⟩ => ?_)) fun _ => lv_elim (fun _ => wider_rfl) fun _ _ => leaves_bind' fun _ => leaves_bind' fun _ =>
          lv_ite (fun _ => lv_map _ (lv_mono lv_onLabel fun z h => ?_)) fun _ => wider_rfl
      · show Wider β z.2; rw [h]; exact wider_rfl
      · show Wider β z.2; rcases h with ⟨-, _, h⟩ | ⟨-, h⟩ <;> rw [h] <;> exact wider_rfl
    · exact wider_rfl
  | shows i d₁ value =>
    exact lv_elim (fun _ => wider_rfl) fun _ _ => lv_ite (fun _ => leaves_ret' (by split_ifs <;> exact wider_rfl))
      fun _ => leaves_bind' fun _ => lv_ite (fun _ => wider_rfl) fun _ => wider_rfl
theorem wider_answer (x : Op Γ) : Leaves (fun y => Wider β y.2.1) (answer v a x₀ x β e) :=
  lv_ite (fun _ => wider_rfl) fun _ => lv_ite (fun _ => wider_step x) fun _ => wider_rfl
theorem safe_answer (lv : 1 ≤ v.level) (t : Tidy v β e) (x : Op Γ) : Within (Safe β) (answer v a x₀ x β e) :=
  within_ite (fun _ => trivial) fun _ => within_ite (fun al => safe_step t (al.1 lv)) fun _ => trivial
theorem settles : Settles := fun _ _ x s lv t => lv_map _ (lv_mono (lv_and (stays_serve (safe_answer lv t x) s.2.2.2.2) (lv_serve (wider_answer x) _ _))
  fun _ h => ⟨rfl, rfl, fun z k => ⟨h.1 z k, h.2.settled k⟩⟩)
end Ogive.Three.Proof
