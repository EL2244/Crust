import Ogive.Proof.Plan.ThreeTidy
import Ogive.Proof.Shared.HostsThreeClerk
/-! # The calls of the clerk, counted by kind -/
noncomputable section
namespace Ogive.Three.Proof.OrderStep
open Classical Finset Function Common Common.Hop Logic Clerk
variable {Γ : Setting} {c : Op Γ → Bool} {w : ℕ}

theorem ask_cost (x : Op Γ) {m : ℕ} (h : (c x).toNat ≤ m) : (prog c).U (ask x) m := of_calls ⟨h, fun _ => trivial⟩
theorem at_cost {α : Type} {σ : Clerk.State Γ} {i : Γ.Party} {step : Desk Γ → Clerk.Code Γ (α × Desk Γ)} {m : ℕ}
    (h : (prog c).U (step (σ.keepers i)) m) : (prog c).U (σ.at i step) m := umap h
theorem else_cost {α σ : Type} {s : σ} {x : OptionT (Clerk.Code Γ) (α × σ)} {m : ℕ} (h : (prog c).option.U x m) : (prog c).U (orElse s x) m :=
  umap (onRun h)
/-- A move makes one call that is not light, and at most one light call before it. -/
theorem move_cost (one : ∀ x, isOra x = false → (c x).toNat ≤ w)
    (two : ∀ x y, isLight x → isLight y = false → isOra y = false → (c x).toNat + (c y).toNat ≤ w) (m : Move Γ) (σ : Clerk.State Γ) :
    (prog c).U (Clerk.answer m σ) w := by
  cases m with
  | deal rest => exact onIte (fun _ => ret) fun _ => umap (ask_cost _ (one _ rfl))
  | pool S J J' => exact onIte (fun _ => umap (onSample _)) fun _ => ret
  | toss pid named => exact onElim ret fun _ _ => umap (ask_cost _ (one _ rfl))
  | keep i pid => exact ret
  | commit i pid b K => simp only [Clerk.answer]; refine at_cost ?_; exact onElim ret fun _ _ => umap (ask_cost _ (one _ rfl))
  | «open» i pid b K cm sum =>
    simp only [Clerk.answer]; refine at_cost ?_
    exact else_cost (free (onTest _) fun _ _ => Logic.last (umk (ask_cost _ (one _ rfl))) fun _ => trivial)
  | take i pid b K sd =>
    simp only [Clerk.answer]; refine at_cost ?_
    refine else_cost (free (onNeed _) fun P _ => ?_)
    split
    · exact free (onTest _) fun _ _ => Logic.last (umk (ask_cost _ (one _ rfl))) fun _ => trivial
    · exact onFail
  | list i r =>
    simp only [Clerk.answer]; refine at_cost ?_
    refine else_cost (free (onNeed _) fun _ _ => free (onTest _) fun _ _ => free (onNeed _) fun l _ => free (onTest _) fun _ _ => ?_)
    refine T.le (next (onLift (ask_cost (.name r l) le_rfl)) ?_) (two (.name r l) (.list i r l) rfl rfl rfl)
    rintro ⟨mu, d₁⟩
    exact free (onTest _) fun _ _ => Logic.last (onLift (ask_cost _ le_rfl)) fun _ => trivial
  | score i d₁ r =>
    simp only [Clerk.answer]; refine at_cost ?_
    refine else_cost (free (onNeed _) fun l _ => free (onNeed _) fun P _ => ?_)
    refine T.le (next (a := w - (c (.score i d₁ r)).toNat) ?_ fun done => free (onTest _) fun _ _ =>
      Logic.last (onLift (ask_cost _ le_rfl)) fun _ => trivial) (by have := one (.score i d₁ r) rfl; omega)
    split
    · rename_i n kit coin _
      exact T.le (next (b := 0) (onLift (ask_cost (.coin i d₁ coin) le_rfl)) fun _ => free (onTest _) fun _ _ => ret)
        (by have := two (.coin i d₁ coin) (.score i d₁ (.first n kit coin)) rfl rfl rfl; omega)
    · exact free (onTest _) fun _ _ => ret
    · exact onFail
  | release i d₁ n told =>
    simp only [Clerk.answer]; refine at_cost ?_
    refine else_cost (free (onNeed _) fun l _ => free (onTest _) fun _ _ => ?_)
    split
    · exact free (onTest _) fun _ _ => free (onNeed _) fun _ _ => Logic.last (onLift (ask_cost _ (one _ rfl))) fun _ => trivial
    · exact onFail
  | reclaim i d₁ value =>
    simp only [Clerk.answer]; refine at_cost ?_
    unfold Clerk.reclaim; split
    · exact umap (ask_cost _ (one _ rfl))
    · exact ret
theorem light_not {x : Op Γ} (h : isLight x) : isOra x = false := by cases x <;> first | rfl | exact absurd h Bool.false_ne_true
theorem counts3 (𝒜 : Adversary Γ) (q n : ℕ) (h : Counted 𝒜 q n) : Counts3 (clerk 𝒜) q n := by
  intro a
  have moves (c : Op Γ → Bool) (o : ∀ z, c (.ora z) = false) (one : ∀ x, isOra x = false → (c x).toNat ≤ 1)
      (two : ∀ x y, isLight x → isLight y = false → isOra y = false → (c x).toNat + (c y).toNat ≤ 1) : Law.Calls c (clerk 𝒜 a) n := by
    refine Law.calls_map.2 ?_
    have := calls_serve (o := fun x => !Sum.isLeft x) (o' := c) (h := Clerk.host) (fun _ => True) 0 (q := n) (n := q) (p := 𝒜 a) (s := Clerk.start)
      (by rintro (z | m) σ -
          · exact umap (ask_cost _ (by simp [o]))
          · exact move_cost one two m σ) (h.2 a) (by simpa using h.1 a) trivial
    simpa using this
  refine ⟨Law.calls_map.2 ?_, moves _ (fun _ => rfl) (fun x _ => Bool.toNat_le _) fun x y _ hy _ => by rw [hy]; exact Bool.toNat_le _,
    moves _ (fun _ => rfl) (fun x _ => Bool.toNat_le _) fun x y hx _ _ => by simp [hx, Bool.toNat_le]⟩
  have := calls_serve (o := Sum.isLeft) (o' := isOra) (h := Clerk.host) (fun _ => True) 0 (q := q) (n := n) (p := 𝒜 a) (s := Clerk.start)
    (by rintro (z | m) σ -
        · exact umap (ask_cost _ le_rfl)
        · exact move_cost (fun x hx => by rw [hx]; rfl) (fun x y hx _ hy => by rw [hy, light_not hx]; rfl) m σ) (h.1 a) (h.2 a) trivial
  simpa using this
end Ogive.Three.Proof.OrderStep
