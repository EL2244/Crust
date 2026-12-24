import Graupel.Adaptive.Proof.Box
noncomputable section
namespace Graupel.Adaptive
open Classical Finset Function Common
open scoped ENNReal
variable {N : ℕ} {α β γ : Type}

/-- A sum with what is left of it, and the weight of each value of its hidden part. -/
abbrev Entry (N : ℕ) := Value N × ℤ × (ℝ → ℝ≥0∞)
def Value.hid (x : Value N) (V : ℝ) : Value N := { x with e := x.e + V }
def Value.narrow (x : Value N) (V : ℝ) : PMF ℤ := gauss (left x.σ x.υ #x.H) (∑ j ∈ x.H, x.c j + (x.e + V))
def Value.hlink (x : Value N) (V : ℝ) (R : ℤ) (i : Fin N) : PMF ℤ := link x.σ x.υ x.c (x.e + V) x.H R i
def Entry.next (a : Entry N) (i : Fin N) (y : ℤ) : Entry N :=
  (a.1.less i, a.2.1 - y, fun V => a.2.2 V * a.1.hlink V a.2.1 i y)
def fallW (step : Entry N → Fin N → PMF ℤ) (i : Fin N) : List (Entry N) → PMF (List (Option ℤ) × List (Entry N))
  | [] => .pure ([], [])
  | a :: s => if a.1.Falls i then (step a i).bind fun y => (fallW step i s).map fun r => (some y :: r.1, a.next i y :: r.2)
    else (fallW step i s).map fun r => (none :: r.1, a :: r.2)
def boxW (ok : Value N → Prop) (first : Value N → PMF ℤ) (step : Entry N → Fin N → PMF ℤ) :
    (z : Ask N) → List (Entry N) → PMF (z.Reply × List (Entry N))
  | .close x, s => if ok x then (first x).map fun R => (R, (x, R, fun V => x.ν V * x.narrow V R) :: s) else .pure (0, s)
  | .corrupt i, s => fallW step i s
def mixed (a : Entry N) (i : Fin N) : PMF ℤ :=
  let w (y : ℤ) := tsum (a.next i y).2.2
  if h : tsum w ≠ 0 ∧ tsum w ≠ ⊤ then .normalize _ h.1 h.2 else .pure 0

theorem tsum_next (a : Entry N) (i : Fin N) : ∑' y, tsum (a.next i y).2.2 = tsum a.2.2 := by
  simp only [Entry.next]
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left, PMF.tsum_coe, mul_one]
theorem mul_mixed (a : Entry N) (ha : tsum a.2.2 ≠ ⊤) (i : Fin N) (y : ℤ) : tsum a.2.2 * mixed a i y = tsum (a.next i y).2.2 := by
  have e := tsum_next a i
  unfold mixed
  simp only
  split_ifs with h
  · rw [PMF.normalize_apply, ← e, mul_comm, mul_assoc, ENNReal.inv_mul_cancel h.1 h.2, mul_one]
  · have z : ∑' y, tsum (a.next i y).2.2 = 0 := by
      by_contra z
      exact h ⟨z, e ▸ ha⟩
    rw [← e, z, zero_mul, ENNReal.tsum_eq_zero.1 z y]
theorem next_ne_top (a : Entry N) (ha : tsum a.2.2 ≠ ⊤) (i : Fin N) (y : ℤ) : tsum (a.next i y).2.2 ≠ ⊤ :=
  ne_top_of_le_ne_top ha ((ENNReal.le_tsum (f := fun y => tsum (a.next i y).2.2) y).trans (tsum_next a i).le)

def uponW : List (Entry N) → (List (Value N × ℤ) → ℝ≥0∞) → ℝ≥0∞
  | [], G => G []
  | a :: s, G => ∑' V, a.2.2 V * uponW s fun t => G ((a.1.hid V, a.2.1) :: t)
def massW (s : List (Entry N)) : ℝ≥0∞ := (s.map fun a => tsum a.2.2).prod
def Finite (s : List (Entry N)) : Prop := ∀ a ∈ s, tsum a.2.2 ≠ ⊤

theorem tsum_swap (k : β → ℝ≥0∞) (l : γ → ℝ≥0∞) (G : β → γ → ℝ≥0∞) :
    ∑' b, k b * ∑' c, l c * G b c = ∑' c, l c * ∑' b, k b * G b c := by
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]
theorem uponW_tsum (k : β → ℝ≥0∞) : ∀ (s : List (Entry N)) (G : β → List (Value N × ℤ) → ℝ≥0∞),
    uponW s (fun t => ∑' b, k b * G b t) = ∑' b, k b * uponW s (G b)
  | [], _ => rfl
  | a :: s, G => by simp only [uponW, uponW_tsum k s]; exact tsum_swap ..
theorem uponW_const (c : ℝ≥0∞) : ∀ s : List (Entry N), uponW s (fun _ => c) = massW s * c
  | [] => (one_mul c).symm
  | a :: s => by
    simp only [uponW, uponW_const c s, massW, List.map_cons, List.prod_cons, ENNReal.tsum_mul_right, mul_assoc]

theorem uponW_fall (i : Fin N) : ∀ (s : List (Entry N)) (F : List (Option ℤ) × List (Value N × ℤ) → ℝ≥0∞)
    (c : List (Option ℤ) × List (Entry N) → ℝ≥0∞), Finite s →
    (∀ r, Finite r.2 → uponW r.2 (fun u => F (r.1, u)) = massW r.2 * c r) →
    uponW s (fun t => mean (fallAll (fun x => link x.σ x.υ x.c x.e x.H) i t) F) = massW s * mean (fallW mixed i s) c
  | [], F, c, f, h => by simpa [fallAll, fallW, uponW] using h ([], []) f
  | a :: s, F, c, f, h => by
    have fa := f a List.mem_cons_self
    have fs : Finite s := fun b hb => f b (List.mem_cons_of_mem _ hb)
    have ih (o : Option ℤ) (b : Entry N) (fb : tsum b.2.2 ≠ ⊤) := uponW_fall i s
      (fun r => ∑' V, b.2.2 V * F (o :: r.1, (b.1.hid V, b.2.1) :: r.2)) (fun r => tsum b.2.2 * c (o :: r.1, b :: r.2)) fs
      fun r fr => by
        rw [uponW_tsum]
        exact (h (o :: r.1, b :: r.2) (List.forall_mem_cons.2 ⟨fb, fr⟩)).trans (by
          simp only [massW, List.map_cons, List.prod_cons]; ring)
    have key (o : Option ℤ) (b : Entry N) (fb : tsum b.2.2 ≠ ⊤) : ∑' V, b.2.2 V * uponW s (fun t =>
        mean (fallAll (fun x => link x.σ x.υ x.c x.e x.H) i t) fun r => F (o :: r.1, (b.1.hid V, b.2.1) :: r.2)) =
        massW s * (tsum b.2.2 * mean (fallW mixed i s) fun r => c (o :: r.1, b :: r.2)) := by
      rw [← mean_mul, ← ih o b fb, ← uponW_tsum]
      exact congrArg _ (funext fun t => tsum_swap ..)
    have same (V : ℝ) : (a.1.hid V).Falls i = a.1.Falls i := rfl
    by_cases g : a.1.Falls i
    · simp only [uponW, fallAll, fallW, same, if_pos g, mean_bind, mean_map]
      simp only [mean.eq_1 (link _ _ _ _ _ _ _), uponW_tsum]
      rw [mean, ← ENNReal.tsum_mul_left]
      simp only [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun y => ?_
      simp only [← mul_assoc (a.2.2 _)]
      refine (key (some y) (a.next i y) (next_ne_top a fa i y)).trans ?_
      rw [← mul_mixed a fa]
      simp only [massW, List.map_cons, List.prod_cons]
      ring
    · simp only [uponW, fallAll, fallW, same, if_neg g, mean_map]
      refine (key none a fa).trans ?_
      simp only [massW, List.map_cons, List.prod_cons]
      ring

theorem uponW_run (ok : Value N → Prop) (g : α → ℝ≥0∞) (p : Prog (Ask N) Ask.Reply α) : ∀ s : List (Entry N), Finite s →
    uponW s (fun t => mean (lawWith (hiddenBox ok) p t) fun r => g r.1) =
      massW s * mean (lawWith (boxW ok (fun x => x.ν.bind x.narrow) mixed) p s) fun r => g r.1 := by
  induction p with
  | ret a => intro s _; simp only [lawWith_ret, mean_pure, uponW_const]
  | draw d k ih =>
    intro s f
    simp only [lawWith_draw, mean_bind]
    simp only [mean.eq_1 d, uponW_tsum, ih _ s f, ← ENNReal.tsum_mul_left, mul_left_comm]
  | ask z k ih =>
    intro s f
    simp only [lawWith_ask, mean_bind]
    cases z with
    | corrupt i => exact uponW_fall i s _ _ f fun r fr => ih r.1 r.2 fr
    | close x =>
      by_cases h : ok x
      swap
      · simp only [hiddenBox, boxW, if_neg h, mean_pure]; exact ih 0 s f
      simp only [hiddenBox, boxW, if_pos h, mean_map]
      rw [mean]
      simp only [mean_bind, mean_map]
      simp only [mean.eq_1 x.ν, mean.eq_1 (gauss _ _), uponW_tsum]
      simp only [← ENNReal.tsum_mul_left]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun R => ?_
      simp only [← mul_assoc (x.ν _)]
      have e : tsum (fun V => x.ν V * x.narrow V R) = (x.ν.bind x.narrow) R := (PMF.bind_apply ..).symm
      refine (ih R ((x, R, fun V => x.ν V * x.narrow V R) :: s)
        (List.forall_mem_cons.2 ⟨e ▸ PMF.apply_ne_top _ _, f⟩)).trans ?_
      simp only [massW, List.map_cons, List.prod_cons, e]
      ring

theorem result_hidden (ok : Value N → Prop) (p : Prog (Ask N) Ask.Reply α) :
    result (hiddenBox ok) p = result (boxW ok (fun x => x.ν.bind x.narrow) mixed) p :=
  ext_mean fun g => by simpa [result, uponW, massW] using uponW_run ok g p [] fun _ h => by simp at h

theorem fallW_forget (step : Value N → ℤ → Fin N → PMF ℤ) (i : Fin N) : ∀ (s : List (Entry N))
    (c : List (Option ℤ) × List (Value N × ℤ) → ℝ≥0∞),
    mean (fallW (fun a => step a.1 a.2.1) i s) (fun r => c (r.1, r.2.map fun a => (a.1, a.2.1))) =
      mean (fallAll step i (s.map fun a => (a.1, a.2.1))) c
  | [], c => by simp [fallW, fallAll]
  | a :: s, c => by
    by_cases g : a.1.Falls i
    · simp only [fallW, fallAll, List.map_cons, if_pos g, mean_bind, mean_map]
      exact congrArg _ (funext fun y => fallW_forget step i s fun r => c (some y :: r.1, (a.1.less i, a.2.1 - y) :: r.2))
    · simp only [fallW, fallAll, List.map_cons, if_neg g, mean_map]
      exact fallW_forget step i s fun r => c (none :: r.1, (a.1, a.2.1) :: r.2)

theorem result_forget (ok : Value N → Prop) (first : Value N → PMF ℤ) (step : Value N → ℤ → Fin N → PMF ℤ)
    (p : Prog (Ask N) Ask.Reply α) : result (lateBox ok first step) p = result (boxW ok first fun a => step a.1 a.2.1) p := by
  suffices h : ∀ (g : α → ℝ≥0∞) (s : List (Entry N)), mean (lawWith (boxW ok first fun a => step a.1 a.2.1) p s) (fun r => g r.1) =
      mean (lawWith (lateBox ok first step) p (s.map fun a => (a.1, a.2.1))) fun r => g r.1 from
    ext_mean fun g => by simpa [result] using (h g []).symm
  intro g
  induction p with
  | ret a => intro s; simp only [lawWith_ret, mean_pure]
  | draw d k ih => intro s; simp only [lawWith_draw, mean_bind, ih]
  | ask z k ih =>
    intro s
    simp only [lawWith_ask, mean_bind, ih]
    cases z with
    | corrupt i => exact fallW_forget step i s fun r => mean (lawWith (lateBox ok first step) (k r.1) r.2) fun r => g r.1
    | close x => by_cases h : ok x <;> simp [boxW, lateBox, h]

end Graupel.Adaptive
