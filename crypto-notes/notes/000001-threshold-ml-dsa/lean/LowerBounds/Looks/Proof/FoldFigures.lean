import LowerBounds.Looks.Proof.FoldTables
/-! # The figures for all sharings -/
namespace LowerBounds.Looks
open Finset

theorem factor_thirteen {S : Sets 19 13} {i : Fin 19} (hi : i ∈ S.1) : factor S i ∈ Set.Icc 2.0465 2.0466 := by
  have := thirteen.factor_between thirteen_ok (lo := 2.0465) (hi' := 2.0466) (by decide +kernel) (by decide +kernel) hi
  norm_num at this ⊢
  exact this

theorem factor_seventeen {S : Sets 25 17} {i : Fin 25} (hi : i ∈ S.1) : factor S i ∈ Set.Icc 2.21032 2.2103205 := by
  have := seventeen.factor_between seventeen_ok (lo := 2.21032) (hi' := 2.2103205) (by decide +kernel) (by decide +kernel) hi
  norm_num at this ⊢
  exact this

theorem factor_holds : ClaimFactor :=
  ⟨fun _ _ hi => factor_thirteen hi, fun _ _ hi =>
    ⟨le_trans (by norm_num) (factor_seventeen hi).1, (factor_seventeen hi).2.trans (by norm_num)⟩⟩

theorem tableAll_of (h : ClaimLooks) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (ρ : ℝ) (hρ : 0 < ρ) :
    ∀ T N fs, (T, N, fs) ∈ allRows → ∀ r f, (r, f) ∈ columns.zip fs → ∀ X : Sharing E N T,
      (∀ t ∈ levels N T, X.blur t ≤ t * r * ρ ^ 2) → X.Keeps ρ → f * ρ ^ 2 ≤ X.mean := by
  intro T N fs row r f cell X hb hk
  obtain ⟨k, hk', e⟩ := List.getElem_of_mem cell
  have mem : ((r, f), k) ∈ (columns.zip fs).zipIdx := List.mem_zipIdx_iff_getElem?.2 (by rw [List.getElem?_eq_getElem hk', e])
  simp only [allRows, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at row
  rcases row with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact thirteen.le_mean h (by decide) (by decide) thirteen_ok (thirteen_gives _ mem) X hρ
      (fun t ht => (hb t ht).trans_eq (by push_cast; rfl)) hk
  · exact seventeen.le_mean h (by decide) (by decide) seventeen_ok (seventeen_gives _ mem) X hρ
      (fun t ht => (hb t ht).trans_eq (by push_cast; rfl)) hk

theorem lone_of (h : ClaimLooks) : ClaimLone := fun E _ _ X ρ S i hi hρ hb hk => by
  have a := seventeen.le_mean h (by decide) (by decide) seventeen_ok seventeen_lone X hρ (fun t ht => by
    refine (hb t ht).trans_eq ?_
    rw [ch_eq, ch_eq, sets]
    push_cast
    ring) hk
  have b := (factor_seventeen hi).2
  refine lt_of_lt_of_le (mul_lt_mul_of_pos_right ?_ (by positivity)) a
  norm_num at b ⊢
  linarith

end LowerBounds.Looks
