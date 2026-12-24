import MoulinMajority.Proof.Blame.EarlyFly
noncomputable section
namespace MoulinMajority.Packed.Name
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {U : Above G} {μ : Mode G (Laws U)} {α β : Type} {m : CoordRuns G} {z : St U} (t : Task G)

theorem gives_any {p : Coordinator G α} {f : α → Coordinator G β} {Q : β → CoordRuns G → St U → Prop}
    (h : ∀ a m z, Gives μ (f a) m z Q) : Gives μ (p >>= f) m z Q :=
  Gives.bind (Gives.steady (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun a m z _ => h a m z)
theorem gives_ite {c : Prop} [Decidable c] {p p' : Coordinator G α} {Q : α → CoordRuns G → St U → Prop}
    (h : c → Gives μ p m z Q) (h' : ¬ c → Gives μ p' m z Q) : Gives μ (if c then p else p') m z Q := by
  split_ifs with e
  exacts [h e, h' e]

theorem ending_misfit (h : RoundLog G) (c : Party G → ℕ) : Gives μ (h.discloseAndReplay t c) m z fun y _ _ => y.misfit = none := by
  unfold RoundLog.discloseAndReplay
  refine gives_any fun ⟨_, w, _⟩ m z => ?_
  refine gives_ite (fun _ => Gives.pure rfl) fun _ => gives_ite (fun _ => Gives.pure rfl) fun _ => Gives.pure rfl

theorem early_misfit (key : KeyInfo) (p : PreCommit G (PrepResult G)) : ∀ (h : RoundLog G) (v : View G) (c : Party G → ℕ) m z,
    Gives μ (coordBeforeCommit t key p h v c) m z fun y _ _ => ∀ x, y = .inl x → x.misfit = none := by
  induction p with
  | done κ => intro h v c m z; rw [coordBeforeCommit]; exact Gives.pure nofun
  | fail =>
    intro h v c m z
    rw [coordBeforeCommit]
    · exact Gives.map ((ending_misfit t h c).mono fun y _ _ e x hx => by cases hx; exact e)
    all_goals intros; contradiction
  | ask x k _ => exact x.elim
  | send s k ih =>
    intro h v c m z
    rw [early_fly_eq]
    refine gives_any fun y m z => ?_
    refine gives_ite (fun _ => Gives.pure ?_) fun _ => gives_any fun h₁ m z => gives_any fun r m z => ?_
    · rintro x ⟨⟩; rfl
    refine gives_ite (fun _ => Gives.pure ?_) fun _ => gives_ite (fun _ => Gives.map ((ending_misfit t _ _).mono ?_))
      fun _ => ih _ _ _ _ _ _ _
    · rintro x ⟨⟩; rfl
    · intro y _ _ e x hx; cases hx; exact e
end MoulinMajority.Packed.Name
