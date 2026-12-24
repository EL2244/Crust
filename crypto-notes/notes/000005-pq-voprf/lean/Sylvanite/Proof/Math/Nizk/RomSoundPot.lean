import Sylvanite.Proof.Math.Nizk.Prob
/-!
Potentials on the log of the lazily sampled random oracle.
-/
open ENNReal
namespace Sylvanite.Nizk
open Privacy

section Ex
variable {α β : Type}

theorem Ex_mono (p : PMF α) {f g : α → ℝ≥0∞} (h : ∀ a, f a ≤ g a) : Ex p f ≤ Ex p g :=
  ENNReal.tsum_le_tsum fun a => by gcongr; exact h a

theorem Ex_const (p : PMF α) (c : ℝ≥0∞) : Ex p (fun _ => c) = c := by
  rw [Ex, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]

theorem Ex_add (p : PMF α) (f g : α → ℝ≥0∞) : Ex p (fun a => f a + g a) = Ex p f + Ex p g := by
  simp only [Ex, mul_add, ENNReal.tsum_add]

theorem Ex_pure (a : α) (f : α → ℝ≥0∞) : Ex (PMF.pure a) f = f a := by
  classical
  rw [Ex, tsum_eq_single a] <;> simp +contextual

theorem Ex_bind (p : PMF α) (q : α → PMF β) (f : β → ℝ≥0∞) :
    Ex (p.bind q) f = Ex p fun a => Ex (q a) f := by
  simp only [Ex, PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact ENNReal.tsum_comm

theorem Ex_map (p : PMF α) (g : α → β) (f : β → ℝ≥0∞) :
    Ex (p.map g) f = Ex p fun a => f (g a) := by
  rw [PMF.map, Ex_bind]; simp [Ex_pure]

open Classical in
theorem Pr_eq_Ex (p : PMF α) (E : α → Prop) : Pr p E = Ex p fun a => if E a then 1 else 0 := by
  rw [Pr_eq_tsum, Ex]; simp

theorem Ex_Pr_comm (p : PMF α) (q : PMF β) (E : α → β → Prop) :
    Ex p (fun a => Pr q (E a)) = Ex q fun b => Pr p (E · b) := by
  simp only [Pr_eq_Ex, Ex, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun a => by ring

end Ex

section Resample
variable {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]

/-- Redrawing one entry of a uniform table gives a uniform table. -/
theorem Pr_resample (k : ι) (E : (ι → X) → Prop) :
    Pr (U (ι → X)) E = Ex (U X) fun x => Pr (U (ι → X)) fun g => E (Function.update g k x) := by
  rw [Ex_Pr_comm]; exact Pr_U_update k E

theorem Pr_mem_le (s : Finset X) (n : ℕ) (h : s.card ≤ n) :
    Pr (U X) (· ∈ s) ≤ n / (Fintype.card X : ℝ≥0∞) := by
  classical
  rw [Pr, PMF.toOuterMeasure_uniformOfFintype_apply]
  gcongr
  simpa using h

end Resample

section Hazard
variable {Q : Type} {R : Q → Type} [DecidableEq Q] {α : Type}

/-- The total weight of the queries in a log. -/
def logWeight (w : Q → ℕ) (L : Log Q R) : ℕ := (L.map fun e => w e.1).sum

/-- If a fresh query of weight `w q` raises the mean of `ψ` by at most `w q * ε` while the log
weighs at most `M`, a program of cost `T` raises it by at most `T * ε`. -/
theorem potential_le (D : ∀ q, PMF (R q)) (w : Q → ℕ) (ψ : Log Q R → ℝ≥0∞) (M : ℕ) (ε : ℝ≥0∞)
    (step : ∀ L q, logWeight w L + w q ≤ M → L.get q = none →
      Ex (D q) (fun r => ψ (⟨q, r⟩ :: L)) ≤ ψ L + w q * ε)
    {c : Comp Q R α} {T : ℕ} (hc : c.Cost w T) (L : Log Q R) (hL : logWeight w L + T ≤ M) :
    Ex (c.run (ro D) L) (fun o => ψ o.2) ≤ ψ L + T * ε := by
  induction hc generalizing L with
  | pure a n => simp [Comp.run, Ex_pure]
  | query q k n _ ih =>
    rw [Comp.run, Ex_bind, ro]
    cases hq : L.get q with
    | some r =>
      simp only [Ex_pure]
      refine (ih r L (by omega)).trans ?_
      gcongr; omega
    | none =>
      simp only [Ex_map]
      refine (Ex_mono _ fun r => ih r _ (by simp [logWeight] at hL ⊢; omega)).trans ?_
      rw [Ex_add, Ex_const]
      refine (add_le_add_left (step L q (by omega) hq) _).trans ?_
      rw [Nat.cast_add, add_mul, add_assoc]
  | sample p k n _ ih =>
    rw [Comp.run, Ex_bind]
    exact (Ex_mono _ fun b => ih b L hL).trans (Ex_const _ _).le

/-- The same for the event that some earlier state of the log has a property that forces
`φ ≥ 1`. -/
theorem ever_le (D : ∀ q, PMF (R q)) (w : Q → ℕ) (φ : Log Q R → ℝ≥0∞) (B : Log Q R → Prop)
    (M : ℕ) (ε : ℝ≥0∞) (hB : ∀ L, B L → 1 ≤ φ L) (h1 : ∀ L, φ L ≤ 1)
    (step : ∀ L q, logWeight w L + w q ≤ M → L.get q = none →
      Ex (D q) (fun r => φ (⟨q, r⟩ :: L)) ≤ φ L + w q * ε)
    {c : Comp Q R α} {T : ℕ} (hc : c.Cost w T) (L : Log Q R) (hL : logWeight w L + T ≤ M)
    (h0 : ∀ L', L' <:+ L → ¬ B L') :
    Pr (c.run (ro D) L) (fun o => ∃ L', L' <:+ o.2 ∧ B L') ≤ φ L + T * ε := by
  classical
  let ψ : Log Q R → ℝ≥0∞ := fun L => if ∃ L', L' <:+ L ∧ B L' then 1 else φ L
  have key := potential_le D w ψ M ε (fun L q hw hq => ?_) hc L hL
  · have e : ψ L = φ L := if_neg fun ⟨L', h, hb⟩ => h0 L' h hb
    rw [e] at key
    refine le_trans ?_ key
    rw [Pr_eq_Ex]
    refine Ex_mono _ fun o => ?_
    simp only [ψ]
    split_ifs <;> simp
  · by_cases h : ∃ L', L' <:+ L ∧ B L'
    · have : ψ L = 1 := if_pos h
      rw [this]
      refine ((Ex_mono _ fun r => ?_).trans (Ex_const _ 1).le).trans le_self_add
      simp only [ψ]; split_ifs; exacts [le_rfl, h1 _]
    · have : ψ L = φ L := if_neg h
      rw [this]
      refine (Ex_mono _ fun r => ?_).trans (step L q hw hq)
      simp only [ψ]
      split_ifs with h'
      · obtain ⟨L', hs, hb⟩ := h'
        rcases List.suffix_cons_iff.1 hs with rfl | hs
        · exact hB _ hb
        · exact absurd ⟨L', hs, hb⟩ h
      · exact le_rfl

end Hazard
end Sylvanite.Nizk
