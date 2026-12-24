import RobustTables.Proof.CountsMisses
import Common.Tools.Law

/-! # The count of attempts

One family of potentials serves both bounds. It weighs spoiled releases, spent attempts, missing signatures, listed attempts that are not clean and the events
that are left. No move raises it in the mean. -/
noncomputable section
namespace RobustTables
open Common Finset Function Classical
open scoped ENNReal
namespace Luck

/-- The second part of the claim on audited sets, for masses. -/
theorem miss_le_hit (hm : Misses) {A U : Finset ℕ} {a : ℕ} {ρ : ℝ} (hU : U ⊆ A) (h1 : 1 ≤ a) (ha : a ≤ #A) (hρ : (#A - a : ℝ) ≤ ρ * a) :
    (#U : ℝ≥0∞) * mean (subsets A a) (fun K => ind (Disjoint K U)) ≤ .ofReal ρ * mean (subsets A a) (fun K => ind (¬ Disjoint K U)) := by
  have h := (hm A U a hU h1 ha).2
  have hs := mean_ind_add_not (subsets A a) fun K => Disjoint K U
  have t1 := mean_ind_ne_top (subsets A a) fun K => Disjoint K U
  have t2 := mean_ind_ne_top (subsets A a) fun K => ¬ Disjoint K U
  rw [← mean_ind] at h
  generalize mean (subsets A a) (fun K => ind (Disjoint K U)) = M at *
  generalize mean (subsets A a) (fun K => ind (¬ Disjoint K U)) = N at *
  have hr : M.toReal + N.toReal = 1 := by rw [← ENNReal.toReal_add t1 t2, hs]; rfl
  have a0 : (0 : ℝ) < a := by exact_mod_cast h1
  have ha' : (a : ℝ) ≤ #A := by exact_mod_cast ha
  have hq : (#A - a : ℝ) / a ≤ ρ := by rwa [div_le_iff₀ a0]
  have ρ0 : 0 ≤ ρ := (div_nonneg (sub_nonneg.2 ha') a0.le).trans hq
  have key : (#U : ℝ) * M.toReal ≤ ρ * N.toReal := by
    refine h.trans ?_
    rw [show 1 - M.toReal = N.toReal by linarith]
    exact mul_le_mul_of_nonneg_right hq ENNReal.toReal_nonneg
  rw [← ENNReal.ofReal_toReal t1, ← ENNReal.ofReal_toReal t2, ← ENNReal.ofReal_mul ρ0, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  exact ENNReal.ofReal_le_ofReal key

/-- The weights of a potential. -/
structure Weigh where (spoiled spent signed foul events : ℝ≥0∞)
/-- The potential of a score. -/
def Weigh.at (w : Weigh) (r : Rates) (s : Score) : ℝ≥0∞ :=
  w.spoiled * s.spoiled + w.spent * s.spent + w.signed * (r.n - s.signed : ℕ) + w.foul * s.foul + w.events * (r.f - s.events : ℕ)
/-- What the weights must meet. -/
structure Weigh.Fit (w : Weigh) (r : Rates) : Prop where
  batch : w.foul * .ofReal r.ρ ≤ w.events
  clean : w.spent ≤ w.signed * .ofReal (r.pass * r.accept)
  foul : w.spoiled * .ofReal r.pass + w.spent ≤ w.foul
  strike : w.spent * r.longest + w.signed ≤ w.events

theorem cast_sub_succ {n k : ℕ} (h : k < n) : ((n - k : ℕ) : ℝ≥0∞) = (n - (k + 1) : ℕ) + 1 := by
  rw [show n - k = n - (k + 1) + 1 by omega]; push_cast; rfl

variable {w : Weigh} {r : Rates}
theorem batch_le (hm : Misses) (hw : w.Fit r) (A U : Finset ℕ) (a : ℕ) (s : Score) :
    mean (r.stroke (.batch A U a) s) (fun y => w.at r y.2) ≤ w.at r s := by
  rw [Rates.stroke]
  split_ifs with h
  swap
  · exact (mean_pure _ _).le
  obtain ⟨hU, h1, ha, hρ, he⟩ := h
  have hk := miss_le_hit hm hU h1 ha hρ
  have hs := mean_ind_add_not (subsets A a) fun K => Disjoint K U
  set b := w.at r { s with events := s.events + 1 } with hb
  have e0 : w.at r s = b + w.events := by simp only [hb, Weigh.at, cast_sub_succ he]; ring
  refine (mean_map _ _ _).le.trans ?_
  refine (mean_mono _ (g' := fun K => b + (w.events * ind (Disjoint K U) + w.foul * (#U * ind (Disjoint K U)))) fun K _ => ?_).trans ?_
  · by_cases hd : Disjoint K U
    · simp only [hd, if_true, ind_pos, mul_one, hb, Weigh.at, cast_sub_succ he]
      push_cast; exact le_of_eq (by ring)
    · simp only [hd, if_false]; exact le_self_add
  · rw [mean_add, mean_const, mean_add, mean_mul, mean_mul, mean_mul, e0]
    refine add_le_add le_rfl ?_
    calc _ ≤ w.events * mean (subsets A a) (fun K => ind (Disjoint K U)) + w.events * mean (subsets A a) (fun K => ind (¬ Disjoint K U)) := by
          refine add_le_add le_rfl ((mul_le_mul' le_rfl hk).trans ?_)
          rw [← mul_assoc]; exact mul_le_mul' hw.batch le_rfl
      _ = _ := by rw [← mul_add, hs, mul_one]

theorem test_le (hw : w.Fit r) (clean : Bool) (o : PMF (Bool × Bool)) (s : Score) :
    mean (r.stroke (.test clean o) s) (fun y => w.at r y.2) ≤ w.at r s := by
  rw [Rates.stroke]
  by_cases h : s.signed < r.n ∧ (o.toOuterMeasure {y | y.1}).toReal ≤ r.pass ∧
      if clean then r.pass * r.accept ≤ (o (true, true)).toReal else 0 < s.foul
  swap
  · rw [if_neg h]; exact (mean_pure _ _).le
  rw [if_pos h]
  obtain ⟨hn, hp, hc⟩ := h
  refine (mean_map _ _ _).le.trans ?_
  cases clean
  · have hf : 0 < s.foul := by simpa using hc
    set b := w.at r { s with foul := s.foul - 1 } with hb
    have ef : (s.foul : ℝ≥0∞) = (s.foul - 1 : ℕ) + 1 := by
      rw [show s.foul = s.foul - 1 + 1 by omega]; push_cast; rfl
    have e0 : w.at r s = b + w.foul := by simp only [hb, Weigh.at]; rw [ef]; ring
    refine (mean_mono _ (g' := fun y => b + (w.spoiled * ind (y.1 = true) + w.spent)) fun y _ => ?_).trans ?_
    · have hle : ((r.n - (s.signed + 1) : ℕ) : ℝ≥0∞) ≤ (r.n - s.signed : ℕ) := by exact_mod_cast (by omega)
      rcases y with ⟨_ | _, _ | _⟩
      · simp [hb, Weigh.at, ind]; exact le_of_eq (by ring)
      · simp [hb, Weigh.at, ind]; exact le_of_eq (by ring)
      · simp [hb, Weigh.at, ind]; exact le_of_eq (by ring)
      · simp only [hb, Weigh.at, ind, and_self, if_true, Bool.false_eq_true, if_false, not_true, and_false, add_zero, mul_one]
        calc _ ≤ w.spoiled * s.spoiled + w.spent * (s.spent + 1 : ℕ) + w.signed * (r.n - s.signed : ℕ) + w.foul * (s.foul - 1 : ℕ) +
              w.events * (r.f - s.events : ℕ) + w.spoiled := by
              refine le_add_right ?_
              gcongr
          _ = _ := by push_cast; ring
    · rw [mean_add, mean_const, mean_add_const, mean_mul, e0]
      refine add_le_add le_rfl (le_trans (add_le_add (mul_le_mul' le_rfl ?_) le_rfl) hw.foul)
      rw [mean_ind]
      exact (ENNReal.le_ofReal_iff_toReal_le (by rw [← mean_ind]; exact mean_ind_ne_top _ _) (ENNReal.toReal_nonneg.trans hp)).2 hp
  · have hf : r.pass * r.accept ≤ (o (true, true)).toReal := by simpa using hc
    set b := w.at r { s with signed := s.signed + 1 } with hb
    have e0 : w.at r s = b + w.signed := by simp only [hb, Weigh.at, cast_sub_succ hn]; ring
    have hs := mean_ind_add_not o fun y => y = (true, true)
    refine (mean_mono _ (g' := fun y => b + (w.signed * ind (¬ y = (true, true)) + w.spent)) fun y _ => ?_).trans ?_
    · rcases y with ⟨_ | _, _ | _⟩ <;> simp [hb, Weigh.at, ind, cast_sub_succ hn] <;> exact le_of_eq (by ring)
    · rw [mean_add, mean_const, mean_add_const, mean_mul, e0]
      refine add_le_add le_rfl ?_
      calc _ ≤ w.signed * mean o (fun y => ind (¬ y = (true, true))) + w.signed * mean o (fun y => ind (y = (true, true))) := by
            refine add_le_add le_rfl (hw.clean.trans (mul_le_mul' le_rfl ?_))
            rw [mean_ind_eq]; exact ENNReal.ofReal_le_of_le_toReal hf
        _ = _ := by rw [← mul_add, add_comm, hs, mul_one]

theorem strike_le (hw : w.Fit r) (lost : ℕ) (undo : Bool) (s : Score) :
    mean (r.stroke (.strike lost undo) s) (fun y => w.at r y.2) ≤ w.at r s := by
  rw [Rates.stroke]
  refine (mean_pure _ _).le.trans ?_
  by_cases h : lost ≤ r.longest ∧ s.events < r.f
  swap
  · simp only [if_neg h]; rfl
  simp only [if_pos h, Weigh.at, cast_sub_succ h.2]
  have h1 : ((r.n - (s.signed - if undo then 1 else 0) : ℕ) : ℝ≥0∞) ≤ (r.n - s.signed : ℕ) + 1 := by
    exact_mod_cast (by split_ifs <;> omega)
  have h2 : ((s.spent + lost : ℕ) : ℝ≥0∞) ≤ s.spent + r.longest := by exact_mod_cast (by omega)
  calc _ ≤ w.spoiled * s.spoiled + w.spent * (s.spent + r.longest) + w.signed * ((r.n - s.signed : ℕ) + 1) + w.foul * s.foul +
        w.events * (r.f - (s.events + 1) : ℕ) := by gcongr
    _ = w.spoiled * s.spoiled + w.spent * s.spent + w.signed * (r.n - s.signed : ℕ) + w.foul * s.foul +
        w.events * (r.f - (s.events + 1) : ℕ) + (w.spent * r.longest + w.signed) := by ring
    _ ≤ _ := (add_le_add le_rfl hw.strike).trans (le_of_eq (by ring))

/-- The potential at the end is at most the one at the start, in the mean. -/
theorem run_le (hm : Misses) (hw : w.Fit r) (A : Prog Stroke Stroke.Reply Unit) :
    mean (lawWith r.stroke A {}) (fun y => w.at r y.2) ≤ w.signed * r.n + w.events * r.f := by
  refine (mean_lawWith_le_potential (Ψ := w.at r) (fun x s => ?_) A {}).trans (le_of_eq (by simp [Weigh.at]))
  cases x with
  | batch A U a => exact batch_le hm hw A U a s
  | test clean o => exact test_le hw clean o s
  | strike lost undo => exact strike_le hw lost undo s
end Luck
open Luck

theorem spends_of (hm : Misses) : Spends := by
  intro r A hρ hp ha h1
  have hpa : 0 < r.pass * r.accept := mul_pos hp ha
  constructor
  · let w : Weigh := ⟨1, 0, 0, .ofReal r.pass, .ofReal (r.pass * r.ρ)⟩
    have hw : w.Fit r := ⟨(ENNReal.ofReal_mul hp.le).ge, zero_le, by simp [w], by simp [w]⟩
    refine le_trans (mean_mono _ fun y _ => ?_) ((run_le hm hw A).trans (le_of_eq ?_))
    · simp only [Weigh.at, w, one_mul, add_assoc]; exact le_self_add
    · simp only [w, zero_mul, zero_add]
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (mul_nonneg hp.le hρ)]; congr 1; ring
  · have q0 : 0 ≤ 1 / (r.pass * r.accept) := by positivity
    have q1 : 0 ≤ 1 / r.accept := by positivity
    have q2 : 0 ≤ 1 / r.accept * r.ρ := mul_nonneg q1 hρ
    have q3 : (0 : ℝ) ≤ r.longest := Nat.cast_nonneg _
    let w : Weigh := ⟨0, 1, .ofReal (1 / (r.pass * r.accept)), .ofReal (1 / r.accept),
      .ofReal (r.longest + 1 / (r.pass * r.accept) + 1 / r.accept * r.ρ)⟩
    have hw : w.Fit r := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [w]
      · rw [← ENNReal.ofReal_mul q1]; exact ENNReal.ofReal_le_ofReal (by linarith)
      · rw [← ENNReal.ofReal_mul q0, one_div_mul_cancel hpa.ne', ENNReal.ofReal_one]
      · rw [zero_mul, zero_add, ← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by rw [le_div_iff₀ ha]; linarith)
      · rw [one_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_add q3 q0]; exact ENNReal.ofReal_le_ofReal (by linarith)
    refine le_trans (mean_mono _ fun y _ => ?_) ((run_le hm hw A).trans (le_of_eq ?_))
    · simp only [Weigh.at, w, one_mul, zero_mul, zero_add, add_assoc]; exact le_self_add
    · simp only [w]
      rw [← ENNReal.ofReal_natCast r.n, ← ENNReal.ofReal_natCast r.f, ← ENNReal.ofReal_mul q0, ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; field_simp; ring

theorem spends : Spends := spends_of misses

end RobustTables
