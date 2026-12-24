import Common.OracleGames.Proof.ReprogramLaw
import Common.Oracle
import Common.Prog
/-! # The game Reprogram: the bound for programs that count their calls -/
noncomputable section
namespace Common.Reprogram
open Classical Function
open scoped ENNReal
variable {X S Y α : Type} [Fintype Y] [Nonempty Y]

/-- A mean of values bounded on the support. -/
theorem mean_le {γ : Type} (p : PMF γ) {a b m : γ → ℝ≥0∞} (c : ℝ≥0∞) (h : ∀ z ∈ p.support, a z ≤ b z + c * m z) :
    ∑' z, p z * a z ≤ ∑' z, p z * b z + c * ∑' z, p z * m z := by
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun z => ?_
  by_cases hz : z ∈ p.support
  · calc p z * a z ≤ p z * (b z + c * m z) := by gcongr; exact h z hz
      _ = _ := by ring
  · rw [(PMF.apply_eq_zero_iff p z).2 hz]; simp
/-- The chance that the drawn point lies in s is at most the size of s times the largest mass. -/
theorem mass_in (p : PMF (X × S)) (s : Finset X) :
    ∑' z, p z * (if z.1 ∈ s then 1 else 0) ≤ s.card * ⨆ x, p.map Prod.fst x := by
  have e (z : X × S) : p z * (if z.1 ∈ s then 1 else 0) = ∑ x ∈ s, if x = z.1 then p z else 0 := by
    rw [Finset.sum_ite_eq']; split <;> simp
  simp only [e]
  rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable, ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun x _ => le_trans (le_of_eq ?_) (le_iSup (fun x => p.map Prod.fst x) x)
  rw [PMF.map_apply]
/-- Forgetting the drawn point moves a chance only if the table has a value there. -/
theorem forget_near (D : Player X S Y α) (a : α) {T : X → Option Y} {s : Finset X} (hT : ∀ x, x ∉ s → T x = none) (x : X) :
    lawForget true D T a ≤ lawForget true D (update T x none) a + (if x ∈ s then 1 else 0) ∧
    lawForget true D (update T x none) a ≤ lawForget true D T a + (if x ∈ s then 1 else 0) := by
  by_cases h : x ∈ s
  · simp only [h, if_true]
    exact ⟨(PMF.coe_le_one _ _).trans le_add_self, (PMF.coe_le_one _ _).trans le_add_self⟩
  · have e : update T x none = T := by rw [← hT x h, update_eq_self]
    simp only [h, if_false, e, add_zero, le_refl, and_self]

theorem near_forget (D : Player X S Y α) (a : α) : ∀ (T : X → Option Y) (s : Finset X) (n N : ℕ),
    (∀ x, x ∉ s → T x = none) → Law.Calls (· matches .ask _) D n → s.card + n ≤ N →
    lawForget false D T a ≤ lawForget true D T a + N * masses D T ∧
    lawForget true D T a ≤ lawForget false D T a + N * masses D T := by
  induction D with
  | ret b => intro T s n N _ _ _; exact ⟨le_self_add, le_self_add⟩
  | draw p k ih =>
    intro T s n N hT hc hN
    simp only [lawForget, masses, PMF.bind_apply]
    exact ⟨mean_le p _ fun b hb => (ih b T s n N hT (hc b hb) hN).1,
      mean_le p _ fun b hb => (ih b T s n N hT (hc b hb) hN).2⟩
  | ask x k ih =>
    intro T s n N hT hc hN
    cases x with
    | ask x =>
      obtain ⟨h1, hc⟩ : 1 ≤ n ∧ ∀ r, Law.Calls (· matches .ask _) (k r) (n - 1) := hc
      cases h : T x with
      | some y =>
        simp only [lawForget, masses, h]
        exact ih y T s (n - 1) N hT (hc y) (by omega)
      | none =>
        simp only [lawForget, masses, h, PMF.bind_apply]
        have step (y : Y) := ih y (update T x (some y)) (insert x s) (n - 1) N
          (fun x' hx' => by
            rw [Finset.mem_insert, not_or] at hx'
            rw [update_of_ne hx'.1, hT x' hx'.2]) (hc y)
          (by have := Finset.card_insert_le x s; omega)
        exact ⟨mean_le _ _ fun y _ => (step y).1, mean_le _ _ fun y _ => (step y).2⟩
    | set p =>
      obtain ⟨-, hc⟩ : 0 ≤ n ∧ ∀ r, Law.Calls (· matches .ask _) (k r) (n - 0) := hc
      simp only [lawForget, masses, PMF.bind_apply, if_true, Bool.false_eq_true, if_false]
      have hs : ∑' z, p z * (if z.1 ∈ s then 1 else 0) ≤ N * ⨆ x, p.map Prod.fst x :=
        (mass_in p s).trans (by gcongr; omega)
      have join {a b m : X × S → ℝ≥0∞} (h : ∀ z, a z ≤ b z + (if z.1 ∈ s then 1 else 0) + N * m z) :
          ∑' z, p z * a z ≤ ∑' z, p z * b z + N * ((⨆ x, p.map Prod.fst x) + ∑' z, p z * m z) := by
        refine (mean_le p _ fun z _ => h z).trans ?_
        simp only [mul_add, ENNReal.tsum_add, ← add_assoc]
        gcongr
      constructor
      · refine join fun z => (ih z T s n N hT (hc z) hN).1.trans ?_
        gcongr
        exact (forget_near (k z) a hT z.1).1
      · refine join fun z => (forget_near (k z) a hT z.1).2.trans ?_
        rw [add_right_comm]
        gcongr
        exact (ih z T s n N hT (hc z) hN).2

theorem ofReal_abs_le {a b c : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h1 : a ≤ b + c) (h2 : b ≤ a + c) :
    ENNReal.ofReal |a.toReal - b.toReal| ≤ c := by
  by_cases hc : c = ⊤
  · exact hc ▸ le_top
  refine ENNReal.ofReal_le_of_le_toReal (abs_sub_le_iff.2 ⟨?_, ?_⟩)
  · have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hb, hc⟩) h1
    rw [ENNReal.toReal_add hb hc] at this; linarith
  · have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ha, hc⟩) h2
    rw [ENNReal.toReal_add ha hc] at this; linarith

theorem countedMean : CountedMean := by
  intro X S Y _ _ D n hc
  have h := near_forget D true (fun _ => none) ∅ n n (fun _ _ => rfl) hc (by simp)
  rw [← forgets, ← forgets] at h
  exact ofReal_abs_le (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) h.1 h.2

theorem mean_le_const {γ : Type} (p : PMF γ) {a : γ → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ z ∈ p.support, a z ≤ c) :
    ∑' z, p z * a z ≤ c := by
  have := mean_le p (b := fun _ => 0) (m := fun _ => 1) c fun z hz => by simpa using h z hz
  simpa [p.tsum_coe] using this

theorem massesLe : MassesLe := by
  intro X S Y α _ _ D ε
  induction D with
  | ret a => intro m T _; exact zero_le
  | draw p k ih => intro m T h; exact mean_le_const p fun b hb => ih b m T (h b hb)
  | ask x k ih =>
    intro m T h
    cases x with
    | ask x =>
      cases e : T x with
      | some y => simp only [masses, e]; exact ih y m T (h y)
      | none => simp only [masses, e]; exact mean_le_const _ fun y _ => ih y m _ (h y)
    | set p =>
      obtain ⟨h0, h1, h2⟩ := h
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [masses]
      calc _ ≤ ε + m * ε := add_le_add (iSup_le h1) (mean_le_const p fun z hz => ih z m T (h2 z hz))
        _ = _ := by push_cast; ring

theorem counted : Counted := by
  intro X S Y _ _ D n m ε hε hc hs
  have h := (countedMean X S Y D n hc).trans (mul_le_mul_right (massesLe X S Y Bool D _ m _ hs) _)
  have e : (n : ℝ≥0∞) * (m * .ofReal ε) = .ofReal (m * n * ε) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ENNReal.ofReal_natCast]
    ring
  rw [e] at h
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h
end Common.Reprogram
