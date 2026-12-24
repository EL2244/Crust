import Graupel.Proof.FloodHop
import Graupel.Proof.FloodValue
import Graupel.Proof.TwoFloodRows
namespace Graupel.Proof.Two.Flood
export Graupel (SumRequest NoiseSampler SmudgeStep smudgeBox coined idealSum shownSum)
export Graupel.Proof.Flood (Div chain dev_le draw_place flat_nonneg place plain row seats_le three_le two_le_dev)
end Graupel.Proof.Two.Flood
noncomputable section
namespace Graupel.Proof.Two.Flood
open Classical Finset Function Common Real
open Common.Hop (val)
open scoped ENNReal
variable {S : NoiseSampler} {N T H : ℕ} [NeZero N]

theorem cost_eq (k : SmudgeStep) : (Flood.Step.cost T k) = (1 + 1 / 4096) * (16384 * (SmudgeStep.cap T k) / (2 * k.dev ^ 2) + k.size T * k.flat T) := by
  unfold Step.cost Step.shifts SmudgeStep.sums SmudgeStep.edges SmudgeStep.folds SmudgeStep.samps SmudgeStep.flat; split_ifs <;> ring
theorem cost_nonneg (k : SmudgeStep) : 0 ≤ (Flood.Step.cost T k) := by
  have := flat_nonneg (T := T) k
  have : 0 ≤ (SmudgeStep.cap T k) := by cases k <;> simp only [SmudgeStep.cap] <;> positivity
  rw [cost_eq]; positivity
theorem ask_div (hS : S.Samp) (hN : 2 ^ 10 ≤ N) (hT : T ≤ 128) (x : SumRequest S) (h : x.Fits (SmudgeStep.cap T) T) :
    Div 4096 x.real (x.ideal N) ((Flood.Step.cost T x.step)) := by
  obtain ⟨hn, h1, hη, hm⟩ := h
  have e : (4 : ℝ) * 4096 = 16384 := by norm_num
  have one (i : Fin x.n) : Div 4096 (shownSum fun j => S.distribution _ (x.input i j))
      (coined (each x.η fun _ => S.coin (x.step.draw i)) fun e => idealSum N (x.step.draw i) (S.dev (x.step.draw i)) x.η
        (x.centre i + ∑ j, S.off (x.step.draw i) (e j)))
      ((1 + 1 / 4096) * (16384 * x.shift i ^ 2 / (2 * x.step.dev ^ 2) + x.step.flat T)) := by
    have d := (dev_le x.step i).trans (hS _).1
    have t := three_le (x := x.shift i) d hη
    have c : ∑ j, S.centre _ (x.input i j) = x.centre i + x.shift i := by rw [SumRequest.shift]; ring
    have s := fun j => e ▸ (hS _).2 (x.input i j)
    unfold idealSum
    by_cases k : x.step = .lock
    · have p := (draw_place _ i).2 k
      have := place N hN _ _ _ _ _ _ 4096 _ _ _ _ (by norm_num) (le_trans (by rw [k]; exact le_rfl) d) h1
        (hη.trans (seats_le hT _)) c s
      rw [if_pos k] at t
      simp only [if_pos p]
      exact this.mono (by norm_num) (by rw [e]; gcongr)
    · have := plain _ _ _ _ _ _ 4096 _ _ _ _ (by norm_num) ((two_le_dev _).trans d) h1 (hη.trans (seats_le hT _)) c s
      rw [if_neg k] at t
      simp only [if_neg (mt (draw_place _ i).1 k)]
      exact this.mono (by norm_num) (by rw [e]; gcongr)
  refine (Flood.Div.each (by norm_num) one).mono (by norm_num) ?_
  have := two_le_dev x.step
  have := flat_nonneg (T := T) x.step
  rw [← mul_sum, sum_add_distrib, ← sum_div, ← mul_sum, cost_eq, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  gcongr
def charge (T : ℕ) (n : SmudgeStep → ℕ) : ℝ := n .nonce * (Flood.Step.cost T .nonce) + n .value * (Flood.Step.cost T .value) + n .lock * (Flood.Step.cost T .lock) +
  n .response * (Flood.Step.cost T .response) + n .reshare * (Flood.Step.cost T .reshare)
theorem charge_update (n : SmudgeStep → ℕ) (k : SmudgeStep) : charge T (update n k (n k + 1)) = charge T n + (Flood.Step.cost T k) := by
  cases k <;> simp [charge] <;> ring
theorem charge_le {n : SmudgeStep → ℕ} (h : ∀ k, n k ≤ k.count H) : charge T n ≤ lnR T H := by
  have l (k : SmudgeStep) : n k * (Flood.Step.cost T k) ≤ (k.count H : ℝ) * (Flood.Step.cost T k) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast h k) (cost_nonneg k)
  have := l .nonce; have := l .value; have := l .lock; have := l .response; have := l .reshare
  simp only [SmudgeStep.count, Nat.cast_pow, Nat.cast_ofNat] at *
  unfold charge lnR row; linarith
theorem hop : Hop := fun T H hT S N _ Q σ α R g p fin s a hS hN le a1 a2 => by
  refine chain _ _ _ _ _ _ a _ (fun x t => match x with
      | .inl _ => 0
      | .inr x => if x.Fits (SmudgeStep.cap T) T ∧ t.2 x.step < x.step.count H then (Flood.Step.cost T x.step) else 0)
    (fun t => charge T t.2) (fun t => ∀ k, t.2 k ≤ k.count H) fin p (s, 0) a1 ?_ ?_
    (fun t i => by simpa [charge] using charge_le (T := T) i) le fun _ => Nat.zero_le _
  · rintro (x | x) t -
    · exact Flood.Div.self a1 _
    · simp only [smudgeBox]; split_ifs with c
      · exact ((ask_div hS hN hT x c.1).lower a1 a2).map a1 _
      · exact Flood.Div.self a1 _
  · rintro (x | x) t i r hr
    · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      exact ⟨i, by simp⟩
    · simp only [smudgeBox] at hr ⊢; split_ifs at hr ⊢ with c
      · obtain ⟨u, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
        refine ⟨fun k => ?_, (charge_update _ _).ge⟩
        by_cases e : k = x.step
        · subst e; simpa using c.2
        · simpa [update_of_ne e] using i k
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
        exact ⟨i, by simp⟩
theorem sized : Sized := ⟨(hop 17 _ (by norm_num)).mono totals.1, (hop 128 _ le_rfl).mono totals.2.2.1⟩
end Graupel.Proof.Two.Flood
