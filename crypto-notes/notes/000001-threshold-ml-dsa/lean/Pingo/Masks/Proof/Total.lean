import Pingo.Masks.Statement.Game
import Common.Tools.Hybrid
/-! # Composition with a sure total, and Game 5 from the moments of single entries -/
noncomputable section
namespace Pingo.Masks.Proof
open Common Finset Function Classical
open scoped ENNReal
variable {Q X α σ β : Type} {R : Q → Type}

theorem event_of_renyi {a Λ : ℝ} (ha : 1 < a) {p p' : PMF β} (h : renyi a p p' ≤ .ofReal (Real.exp Λ)) (E : Set β) :
    p.toOuterMeasure E ≤ .ofReal (Real.exp (Λ / a)) * p'.toOuterMeasure E ^ (1 - 1 / a) := by
  have a0 : 0 < a := by linarith
  refine (event_le_renyi ha (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h) E).trans ?_
  rw [one_div, div_eq_mul_inv, Real.exp_mul, ← ENNReal.ofReal_rpow_of_pos (Real.exp_pos _)]
  gcongr

theorem renyi_of_moments {a : ℝ} (ha : 1 < a) {h h' : (x : Q) → σ → PMF (R x × σ)} (p : Prog Q R α) :
    ∀ s Λ, Moments a h h' p s Λ → renyi a (lawWith h p s) (lawWith h' p s) ≤ .ofReal (Real.exp Λ) := by
  induction p with
  | ret r =>
    intro s Λ m
    rw [lawWith_ret, lawWith_ret, renyi_self ha]
    exact ENNReal.one_le_ofReal.2 (Real.one_le_exp m)
  | draw d k ih => intro s Λ m; exact renyi_bind_right ha d fun b hb => ih b s Λ (m b hb)
  | ask x k ih =>
    rintro s Λ ⟨c, hc, m⟩
    refine (renyi_bind_le_mul ha _ _ fun r hr => ih r.1 r.2 _ (m r hr)).trans ?_
    rw [show Λ = c + (Λ - c) by ring, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, add_sub_cancel_left]
    gcongr

theorem sureTotal : SureTotal := fun _ _ _ _ _ _ p s _ Λ ha m =>
  ⟨renyi_of_moments ha p s Λ m, event_of_renyi ha (renyi_of_moments ha p s Λ m)⟩

theorem near_of_le {m : ℕ} {D : ℤ} (h : |D| ≤ 2 ^ (m + 4)) : Near (m + 43) D := by
  rw [Near, show m + 43 = 39 + (m + 4) by omega, pow_add]; gcongr

theorem entry_moment (mo : Moment) (sp : Split) (e : Entry) {a : ℝ} (a2 : 2 ≤ a) (a12 : a ≤ 2 ^ 12)
    (h : |e.D| ≤ 2 ^ (e.m + 4)) : renyi a e.real e.ideal ≤
      .ofReal (Real.exp (a * (a * (0.51 * J * e.square) + e.pieces * 2 ^ (-86.9 : ℝ)))) := by
  obtain ⟨m, D, _ | _⟩ := e
  · refine (mo (m + 43) D a (by omega) (near_of_le h) a2 a12).trans (le_of_eq ?_)
    simp only [Entry.square, Entry.pieces]; congr 2; simp; ring
  · refine (sp.2 (m + 43) D a (by omega) (near_of_le h) a2 a12).trans (le_of_eq ?_)
    simp only [Entry.square, Entry.pieces]; congr 2; simp; ring

theorem moments_of_keeps (mo : Moment) (sp : Split) (hJ : 0 ≤ J) {a : ℝ} (a2 : 2 ≤ a) (a12 : a ≤ 2 ^ 12) (entry : X → Entry)
    (h : (x : Q) → σ → PMF (R x × σ)) (p : Masking Q R X α) : ∀ s N total, Keeps entry h p s N total →
    Moments a (host h fun c => (entry c).real) (host h fun c => (entry c).ideal) p s
      (a * (a * (0.51 * J * total) + N * 2 ^ (-86.9 : ℝ))) := by
  have ha : 1 < a := by linarith
  induction p with
  | ret r => intro s N t (k : 0 ≤ t); show 0 ≤ _; positivity
  | draw d k ih => intro s N t m b hb; exact ih b s N t (m b hb)
  | ask x k ih =>
    intro s N t m
    rcases x with x | c
    · exact ⟨0, by simp [host, renyi_self ha], fun r hr => by simpa using ih r.1 r.2 N t (m r hr)⟩
    · obtain ⟨m1, m2, m3⟩ := m
      refine ⟨_, (renyi_map ha _ _ _).trans (entry_moment mo sp (entry c) a2 a12 m1), fun r hr => ?_⟩
      obtain ⟨v, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
      convert ih v s _ _ (m3 v) using 1
      rw [Nat.cast_sub m2]; ring

theorem game5_of (mo : Moment) (sp : Split) (hJ : 0 ≤ J) : Game5 := by
  intro Q R X σ α entry h p s N t a a2 a12 m
  have ha : 1 < a := by linarith
  have r := renyi_of_moments ha p s _ (moments_of_keeps mo sp hJ a2 a12 entry h p s N t m)
  refine ⟨r, fun E => ?_⟩
  simpa only [mul_div_cancel_left₀ _ (show a ≠ 0 by linarith)] using event_of_renyi ha r E

theorem renyi_masked (g : Game5) (entry : X → Entry) (E : Env Q R) (p : Masking Q R X α) {N : ℕ} {t a : ℝ} (a2 : 2 ≤ a)
    (a12 : a ≤ 2 ^ 12) (m : ∀ s ∈ E.start.support, Keeps entry E.answer p s N t) :
    renyi a ((masked E fun c => (entry c).real).law p) ((masked E fun c => (entry c).ideal).law p) ≤
      .ofReal (Real.exp (a * (a * (0.51 * J * t) + N * 2 ^ (-86.9 : ℝ)))) :=
  have ha : 1 < a := by linarith
  renyi_bind_right ha _ fun s hs => (renyi_map ha ..).trans (g Q R X _ α entry E.answer p s N t a a2 a12 (m s hs)).1

theorem printed_of_renyi {p p' : PMF Prop} {N : ℕ} {c a : ℝ} (a2 : 2 ≤ a) (hN : (N : ℝ) ≤ 2 ^ (77.6 : ℝ))
    (h : renyi a p p' ≤ .ofReal (Real.exp (a * (a * c + N * 2 ^ (-86.9 : ℝ))))) :
    (p True).toReal ≤ Real.exp (a * c + 2 ^ (-9 : ℝ)) * (p' True).toReal ^ (1 - 1 / a) := by
  have ha : 1 < a := by linarith
  refine (toReal_apply_le_renyi ha (Real.exp_pos _).le h True).trans ?_
  have e : (N : ℝ) * 2 ^ (-86.9 : ℝ) ≤ 2 ^ (-9 : ℝ) :=
    calc (N : ℝ) * 2 ^ (-86.9 : ℝ) ≤ 2 ^ (77.6 : ℝ) * 2 ^ (-86.9 : ℝ) := by gcongr
      _ = 2 ^ (77.6 + -86.9 : ℝ) := (Real.rpow_add two_pos ..).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [← Real.exp_mul, mul_one_div, mul_div_cancel_left₀ _ (show a ≠ 0 by linarith)]
  gcongr

theorem printed_of (g : Game5) : Printed := fun _ _ _ entry E p _ _ _ _ _ _ a2 a12 hN m =>
  printed_of_renyi a2 hN (renyi_masked g entry E p a2 a12 m)

theorem inTurn : InTurn := by
  intro m i j h
  rw [start, ← sum_range_succ fun i => width (m i + 43)]
  exact sum_le_sum_of_subset (range_mono h)

end Pingo.Masks.Proof
