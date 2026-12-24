import KeyMoves.Proof.BlameRun

/-! # Progress of a resharing -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} {D : Design T} {C : Picks T} {A : Cheats T X} {S : Prop} {z : Move T} {y : Talk T} {e₁ e₂ e₃ : ℝ} {q : ℕ} {w : Stage T X} {j : Role}

theorem ends_loop (hD : D.Ok e₁ e₂ e₃) (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q) (steady : A.Steady) (timely : A.Timely) (m I I') :
    Enacts D C (m * (13 * q + 256)) (fun _ => True) (leadRowsOn D C A z.K z.K' z.source z.g z.ticket z.G z.G' m I I')
      (fun _ w => Reached D C w.2 ∧ Move.Ready { z with I, I' } w.2.1 ∧ #(I \ z.G) + #(I' \ z.G') < m)
      fun _ r w => (∃ R ∈ r, ∀ j ∈ z.G', Stores w.2.1 z.K' R j) ∧ Serving w.2.1 z.K' z.G' z.g := by
  induction m generalizing I I' with
  | zero => exact .pure fun _ _ _ h => absurd h.2.2 (Nat.not_lt_zero _)
  | succ m ih =>
    rw [leadRowsOn, add_mul, one_mul, add_comm]
    have run := ends_run (C := C) (S := True) (z := { z with I, I' }) hD hA fun _ => steady
    refine Enacts.bind (Mid := fun _ _ => True) (Post := fun _ r w => #(I \ z.G) + #(I' \ z.G') < m + 1 ∧ Move.Closed D C A True { z with I, I' } r w)
      ?_ (fun _ _ _ _ _ => trivial) fun ⟨out, R⟩ => ?_
    · by_cases few : #(I \ z.G) + #(I' \ z.G') < m + 1
      · exact run.mono le_rfl (fun _ h => h) (fun _ _ _ h => ⟨h.1, fun _ => h.2.1, fun _ => h.2.1.few⟩) fun _ _ _ h => ⟨few, h⟩
      · exact run.acted.shows fun _ _ _ _ _ h => (few h.2.2).elim
    have none (fair : Fair A z.good (roles I I') out) {j} (g : z.good j = true) : j ∉ out.map (·.1) := fun c =>
      let ⟨u, hu, e⟩ := List.mem_map.1 c; let ⟨_, x, j, late⟩ := (fair u hu).2 (e ▸ g); nomatch late.symm.trans (timely x j)
    cases R with
    | some R => exact .pure fun _ _ _ ⟨_, _, a, fair, h⟩ => ⟨⟨R, rfl, fun j hj => h trivial j hj (none (fair.fair trivial) (good_new.2 hj))⟩, (a trivial).2.1⟩
    | none =>
      refine (ih ..).mono le_rfl (fun _ h => h) (fun _ w _ ⟨few, r, a, fair, ne⟩ => ?_) fun _ _ _ h => h
      obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉⟩ := a trivial
      replace fair := fair.fair trivial
      refine ⟨r, ⟨a₁, a₂, fun i hi => mem_filter.2 ⟨a₃ hi, none fair (good_old.2 hi)⟩, fun i hi => mem_filter.2 ⟨a₄ hi, none fair (good_new.2 hi)⟩, a₅, a₆,
        fun i hi => a₇ i (mem_filter.1 hi).1, fun i hi => a₈ i (mem_filter.1 hi).1, a₉⟩, ?_⟩
      obtain ⟨⟨l, f⟩, hl⟩ := List.exists_mem_of_ne_nil _ (ne trivial timely)
      have m : l ∈ out.map (·.1) := List.mem_map.2 ⟨_, hl, rfl⟩
      have u : I.filter (old · ∉ out.map (·.1)) \ z.G ⊆ I \ z.G := sdiff_subset_sdiff (filter_subset _ _) Subset.rfl
      have v : I'.filter (⟨true, ·⟩ ∉ out.map (·.1)) \ z.G' ⊆ I' \ z.G' := sdiff_subset_sdiff (filter_subset _ _) Subset.rfl
      have := card_le_card u; have := card_le_card v
      obtain ⟨_ | _, l⟩ := l
      · have := card_lt_card ((ssubset_iff_of_subset u).2 ⟨l, mem_sdiff.2 ⟨mem_roles.1 (fair _ hl).1, fun g => none fair (good_old.2 g) m⟩,
          fun c => (mem_filter.1 (mem_sdiff.1 c).1).2 m⟩); omega
      · have := card_lt_card ((ssubset_iff_of_subset v).2 ⟨l, mem_sdiff.2 ⟨mem_roles.1 (fair _ hl).1, fun g => none fair (good_new.2 g) m⟩,
          fun c => (mem_filter.1 (mem_sdiff.1 c).1).2 m⟩); omega
theorem rowsCome : RowsCome := fun T D C e₁ e₂ e₃ q q' m X B pick A hD hC hB hA steady timely hm => by
  refine (thenMove_le (q' := m * (13 * q' + 256)) hD hC hB fun x => (ends_loop hD hA steady timely m _ _).mono le_rfl (fun _ h => h)
    (fun _ w _ ⟨r, h⟩ => ⟨r, h, ?_⟩) fun _ _ _ h t => ⟨h.1, h.2, t⟩).trans (le_of_eq (by push_cast; ring))
  have := h.few; have := few_others h.2.1.2.2.1 h.2.2.2.1 h.2.2.2.2.2.2.2.1; have := hm x; omega

end KeyMoves
