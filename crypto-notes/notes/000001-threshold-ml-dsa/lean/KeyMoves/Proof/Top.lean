import KeyMoves.Proof.RowsRare
import KeyMoves.Proof.LoadsRare
import KeyMoves.Proof.RealMid
import KeyMoves.Proof.KeyMove
import KeyMoves.Proof.Vault
import KeyMoves.Proof.FalseShifts
import KeyMoves.Proof.Ends

/-! # The join of the hops -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {e₁ e₂ e₃ : ℝ} {α β : Type} {q₁ q₂ q₃ : ℕ} {A : Environment T α}

/-- False rows or false shifts are rare, on a table that is large enough for a second program too. -/
theorem both_rare (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (hA : NoDraw A) (h₁ : Law.Calls Act.opensCoin A q₁) (h₂ : Law.Calls Act.weighs A q₂)
    (h₃ : Law.Calls Act.tests A q₃) {G : Tab T β} (hG : NoDraw G) : ∃ I, Covers I (course D C A) ∧ Covers I G ∧ eager I (course D C A)
      (fun b t => ¬ (RowsTrue D C b.2.1.2 (statesOf b) ∧ LoadsTrue D b.2.1.2 t (statesOf b))) ≤ q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃ := by
  classical
  obtain ⟨I₀, h₀⟩ := loads_rare hD hC hA h₂ h₃
  obtain ⟨I₁, c₁⟩ := exists_cover (G := course D C A) (serve_noDraw real_keyed_hosts hA _ _)
  obtain ⟨I₂, c₂⟩ := exists_cover hG
  have c := c₁.mono (J := I₀ ∪ (I₁ ∪ I₂)) (subset_union_left.trans subset_union_right)
  refine ⟨_, c, c₂.mono (subset_union_right.trans subset_union_right), ?_⟩
  rw [add_assoc]
  refine le_trans ?_ ((eager_or _ _).trans (add_le_add (rows_rare hD hC hA h₁ c) (h₀ _ subset_union_left)))
  exact eager_mono fun t b e w => ⟨b, e, by tauto⟩
theorem real_le_mid (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (hA : NoDraw A) (h₁ : Law.Calls Act.opensCoin A q₁) (h₂ : Law.Calls Act.weighs A q₂)
    (h₃ : Law.Calls Act.tests A q₃) (W : α → Prop) : chance (play (keyed (real D C)) ({}, 0) A) (fun r => W r.1) ≤
      chance (play (keyed (midOn D C true false)) (({}, {}), 0) A) (fun r => W r.1) + (q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃) := by
  have hm := keyed_hosts (midOn_hosts (D := D) (C := C) true false)
  obtain ⟨I, c, c', h⟩ := both_rare hD hC hA h₁ h₂ h₃ (serve_noDraw hm hA (({}, {}), 0) [])
  rw [chance_eager real_keyed_hosts hA _ c, chance_eager hm hA _ c']
  refine le_trans (eager_mono fun t b e w => ⟨b, e, ?_⟩) ((eager_or (fun b t => W b.1 ∧ RowsTrue D C b.2.1.2 (statesOf b) ∧
    LoadsTrue D b.2.1.2 t (statesOf b)) _).trans (add_le_add (eager_mono fun t b e w => ?_) h))
  · tauto
  · obtain ⟨xs, a, a₁, -, a₂⟩ := course_val e
    rw [a₁, a₂] at w
    rw [a] at e
    refine ⟨_, follow real_keyed_hosts hm e ?_, w.1⟩
    rw [(keyed_mid hD.names true false t t List.suffix_rfl).2.2, (keyed_real t List.suffix_rfl).2]
    exact real_mid hD hC w.2.1 w.2.2
theorem real_le_ideal (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (hA : NoDraw A) (h₁ : Law.Calls Act.opensCoin A q₁) (h₂ : Law.Calls Act.weighs A q₂)
    (h₃ : Law.Calls Act.tests A q₃) (W : α → Prop) : chance (play (keyed (real D C)) ({}, 0) A) (fun r => W r.1) ≤
      chance (play (keyed (ideal D C)) (({}, {}), 0) A) (fun r => W r.1) + (q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃) := by
  refine (real_le_mid hD hC hA h₁ h₂ h₃ W).trans (add_le_add_left ?_ _)
  rw [← midOn_ideal]
  exact (mid_keys hD hC hA true false W).trans (mid_own hD hC hA false false W)

theorem realizes : Realizes := fun T D C e₁ e₂ e₃ q₁ q₂ q₃ A hD hC h₁ h₂ h₃ => by
  refine abs_sub_le_iff.2 ⟨?_, ?_⟩
  · obtain ⟨A', hA, c, h⟩ := fix_draws (keyed (real D C)) (keyed (ideal D C)) ({}, 0) (({}, {}), 0) (·.1) (·.1) A
    have := real_le_ideal hD hC hA (c _ _ h₁) (c _ _ h₂) (c _ _ h₃) id
    simp only [id] at this
    linarith
  · obtain ⟨A', hA, c, h⟩ := fix_draws (keyed (ideal D C)) (keyed (real D C)) (({}, {}), 0) ({}, 0) (·.1) (·.1) A
    have := real_le_ideal hD hC hA (c _ _ h₁) (c _ _ h₂) (c _ _ h₃) Not
    rw [chance_not, chance_not] at this
    linarith
/-- False points or shifts at any time are rare, beside any result `φ` of the course. -/
theorem false_rare (hD : D.Ok e₁ e₂ e₃) (hC : C.Ok D) (h₁ : Law.Calls Act.opensCoin A q₁) (h₂ : Law.Calls Act.weighs A q₂) (h₃ : Law.Calls Act.tests A q₃)
    (φ : _ → Prop → β) (W : β → Prop) (h : ∀ b r, W (φ b r) → r ∨ ¬ TrueState D C b.2.1.2 (statesOf b)) :
    chance (lazy (fun _ => unif (Val T)) (course D C A >>= fun b => φ b <$> falseShifts D b.2.1.2 (statesOf b)) fun _ => none) W ≤
      q₁ * 128 ^ 2 * e₁ + q₂ * e₂ + q₃ * e₃ := by
  obtain ⟨A', hA, c, le⟩ := fix_draws_then (noting (keyed (real D C))) (({}, 0), []) (fun b => φ b <$> falseShifts D b.2.1.2 (statesOf b)) W A
  have hG : NoDraw (course D C A' >>= fun b => φ b <$> falseShifts D b.2.1.2 (statesOf b)) :=
    noDraw_bind (serve_noDraw real_keyed_hosts hA _ _) fun _ => noDraw_map _ noDraw_falseShifts
  obtain ⟨I, -, c', rare⟩ := both_rare hD hC hA (c _ _ h₁) (c _ _ h₂) (c _ _ h₃) hG
  refine le.trans ((lazy_eager hG c' _).le.trans (le_trans (eager_mono fun t o e w => ?_) rare))
  obtain ⟨b, a, a'⟩ := Option.bind_eq_some_iff.1 ((tabVal_bind ..).symm.trans e)
  obtain ⟨r, a'', rfl⟩ := Option.map_eq_some_iff.1 ((tabVal_map ..).symm.trans a')
  exact ⟨b, a, fun H => (h b r w).elim (H.2.passes (course_trace a) a'') fun n => n (H.1.always (course_trace a))⟩
theorem trueShifts : TrueShifts := fun T D C e₁ e₂ e₃ q₁ q₂ q₃ A hD hC h₁ h₂ h₃ => by
  simpa only [id_map'] using false_rare hD hC h₁ h₂ h₃ (fun _ r => r) id fun _ _ => .inl

end KeyMoves
