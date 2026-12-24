import NistP.Scalar.ScheduleFail
import NistP.Scalar.CombThm

/-!
# Schedules that fail: the theorem
-/
namespace NistP.Sched
variable {A : Type*} [AddCommGroup A] {H : A} {n x : ℕ}

theorem Lin.eval_map (env : List ℤ) (l : Lin) :
    Lin.eval (env.map (· • H)) l = Lin.int env l • H := by
  induction l with
  | nil => simp [Lin.eval, Lin.int]
  | cons t l ih =>
    obtain ⟨c, i⟩ := t
    have : (env.map (· • H)).getD i 0 = env.getD i 0 • H := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases env[i]? <;> simp
    rw [Lin.eval, ih, this, Lin.int, add_smul, mul_smul]

theorem failSteps_sound (hH : addOrderOf H = n) {S : Schedule} {T : ℕ → ℕ → A}
    (hT : S.TablesOk H T) (ss : List Step) (env : List ℤ)
    (h : failSteps n S.tables x ss env = true) : ¬ Safe T x (env.map (· • H)) ss := by
  have zero : ∀ v : ℤ, v % n = 0 → v • H = 0 := fun v hv => by
    rw [← addOrderOf_dvd_iff_zsmul_eq_zero, hH]; exact Int.dvd_of_emod_eq_zero hv
  induction ss generalizing env with
  | nil => simp [failSteps] at h
  | cons s ss ih =>
    rw [failSteps] at h
    split at h
    · cases h
    rename_i v hv
    have e : s.eval T x (env.map (· • H)) = v • H := by
      cases s with
      | look tab top low =>
        simp only [Step.int] at hv
        split at hv
        · rename_i hc
          cases hv
          simp only [Step.eval, hT tab hc.1 _ (hc.2 ▸ index_lt x _ low)]
          split <;> simp
        · cases hv
      | _ => cases hv; exact Lin.eval_map _ _
    simp only [forceInt_eq, Bool.or_eq_true, List.any_eq_true, beq_iff_eq, Bool.and_eq_true,
      Bool.not_eq_true'] at h
    rintro ⟨⟨h1, h2⟩, h3⟩
    rcases h with (⟨l, hl, h⟩ | h) | h
    · exact h1 l hl (by rw [Lin.eval_map]; exact zero _ h)
    · exact h2 h.1 (by rw [e]; exact zero _ h.2)
    · rw [e] at h3
      exact ih _ h (by simpa using h3)

/-- STATUS: If `failsAt` holds, then some step of the schedule is exceptional for this `x`, for every
point of order `n` and right tables. -/
theorem Schedule.failsAt_sound {S : Schedule} (h : S.failsAt n x = true) (hH : addOrderOf H = n)
    {T : ℕ → ℕ → A} (hT : S.TablesOk H T) : ¬ S.Safe T x :=
  failSteps_sound hH hT S.steps [] h

/-- The schedule meets an exceptional step for the scalar `k`, `0 < k < n`. -/
def FailsFor (C : Curve) (S : Schedule) (r : Recoding) (k : ℕ) : Prop :=
  0 < k ∧ k < C.n ∧ ∀ (H : C.Point) (T : ℕ → ℕ → C.Point), H ≠ 0 → S.TablesOk H T →
    ¬ S.Safe T (r.x C.n k)

theorem failsFor_of (C : Curve) {S : Schedule} {r : Recoding} {k : ℕ}
    (h : (Nat.blt 0 k && Nat.blt k C.n && S.failsAt C.n (r.x C.n k)) = true) : FailsFor C S r k := by
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact ⟨h.1.1, h.1.2, fun _ _ hH hT => Schedule.failsAt_sound h.2 (C.addOrderOf_eq hH) hT⟩

end NistP.Sched
