import RobustTables.Proof.After.Eval

/-! # After the message: the steps joined -/
noncomputable section
namespace RobustTables.After
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal)
open MoulinTables.Wire.Ends (Names Steps)
open scoped ENNReal
variable {p : Profile} {X : Firm p} {τ : Type}

/-- What holds on the support of the left side may join the relation. -/
theorem coupled_left_and {α β : Type} {Rel : α → β → Prop} {μ : PMF α} {μ' : PMF β} (c : Coupled Rel 1 0 μ μ') {P : α → Prop}
    (h : ∀ a ∈ μ.support, P a) : Coupled (fun a b => Rel a b ∧ P a) 1 0 μ μ' := fun F F' h1 hF => by
  rw [mean_congr μ (g := F) (g' := fun a => if P a then F a else 0) fun a ha => (if_pos (h a ha)).symm]
  refine c _ F' (fun a => ?_) fun a b r => ?_ <;> split_ifs with e
  exacts [h1 a, zero_le, hF a b ⟨r, e⟩, zero_le]

/-- Each move of the middle game keeps the invariant. -/
theorem left_keeps (k : Keeps) {C C' : Finset p.Party} {ε : ℝ} (fine : X.Fine C C' ε) (Q ν key) (G : Hasher τ) (γ : Wires X) (α : Lates X) (x) (s : Left X τ)
    (h : Sound C C' key γ α s.1.2.1 s.1.2.2) : ∀ r ∈ (left C C' Q ν key G γ α x s).support, Sound C C' key γ α r.2.1.2.1 r.2.1.2.2 := by
  obtain ⟨⟨U, W, V⟩, t⟩ := s
  obtain ⟨k₁, k₂⟩ := (k p X C C' Q ε key τ G γ α fine).2 W V h
  intro r hr
  obtain ⟨u, hu, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  dsimp only at hu ⊢
  have late (y) {f : y.Reply × X.Held × Vault p → Spare} {u} (hu : u ∈ (lawWith (rearBy G γ α)
      ((fun r => (r.1, f r, r.2)) <$> step C C' Q key y (W, V)) t).support) : Sound C C' key γ α u.1.2.2.1 u.1.2.2.2 := by
    obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hu
    exact k₁ y t w hw
  rcases x with z | y | ⟨j, a⟩ | _ | y
  · obtain ⟨w, -, rfl⟩ := mem_lawWith_map.1 hu
    exact h
  · cases y with
    | call y named =>
      simp only [midHost, midMove] at hu
      split_ifs at hu
      · exact late _ hu
      · rw [mem_lawWith_pure.1 hu]; exact h
    | _ => exact late _ hu
  · obtain ⟨w, hw, rfl⟩ := mem_lawWith_map.1 hu
    rw [law_lift, moveWith] at hw
    split_ifs at hw
    · obtain ⟨o, ho, hw⟩ := mem_lawWith_seq.1 hw
      dsimp only at hw
      split_ifs at hw
      · obtain ⟨_, -, hw⟩ := mem_lawWith_seq.1 hw
        obtain ⟨_, -, hw⟩ := mem_lawWith_seq.1 hw
        rw [mem_lawWith_pure.1 hw]
        exact k₂ _ _ _ _ o ho
      · rw [mem_lawWith_pure.1 hw]; exact h
    · rw [mem_lawWith_pure.1 hw]; exact h
  · rw [mem_lawWith_pure.1 hu]; exact h
  · rw [mem_lawWith_pure.1 hu]; exact h

theorem afterStep_of (k : Keeps) (m : Moves) (f : Fixes) (n : Counts) : AfterStep := fun p X C C' Q ε ν key β A test E h h' m' fine calls => by
  refine ⟨f p X C C' Q ν key β A test E fun γ α c e => ?_, n p X C C' β A h h' m' calls⟩
  have sim : MoulinCores.Sim (fun s t => Tied C C' key γ (turned C C' γ α c) s t ∧ Sound C C' key γ (turned C C' γ α c) s.1.2.1 s.1.2.2)
      (left C C' Q ν key E.answer γ (turned C C' γ α c)) (right C C' Q ν key E.answer γ α c) := fun x s t r =>
    (coupled_left_and (m p X C C' Q ε ν key _ E.answer γ α c x fine s t r.1 r.2) (left_keeps k fine Q ν key E.answer γ _ x s r.2)).mono
      (fun _ _ e => ⟨e.1.1, e.1.2, e.2⟩) le_rfl le_rfl
  refine (sim.run A ⟨⟨⟨rfl, rfl⟩, fun j n o e => ?_⟩, (k p X C C' Q ε key _ E.answer γ _ fine).1⟩).mono (fun _ _ e => ⟨e.1, e.2.1.1⟩) le_rfl le_rfl
  cases e

end RobustTables.After
