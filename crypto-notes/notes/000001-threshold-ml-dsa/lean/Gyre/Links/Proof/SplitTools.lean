import Common.Tools.OracleTable
import Common.Tools.Prog
import Common.Tools.Same
/-! # Two general lemmas: unused reads of a random oracle, and secrets that a host reads only once they are shown -/
noncomputable section
namespace Gyre.Links
open Common Classical Function
open scoped ENNReal
variable {Z Q α β σ ι K : Type} {V : Z → Type} {R : Q → Type}

/-- A read whose value is not used changes no test of the result. -/
theorem unused_read (ν : (z : Z) → PMF (V z)) (z : Z) (p : Prog Z V α) (T : Tab V) (φ : α → ℝ≥0∞) :
    mean (ro ν z T) (fun r => mean (lawWith (ro ν) p r.2) fun y => φ y.1) = mean (lawWith (ro ν) p T) fun y => φ y.1 := by
  cases h : T z with
  | some v => rw [ro_some ν h, mean_pure]
  | none => rw [ro_none ν h, mean_map, ro_early ν z p T h (fun _ _ _ => rfl)]

/-- Any program of reads whose result is not used. -/
theorem unused_prog (ν : (z : Z) → PMF (V z)) (c : Prog Z V β) (p : Prog Z V α) (T : Tab V) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro ν) c T) (fun r => mean (lawWith (ro ν) p r.2) fun y => φ y.1) = mean (lawWith (ro ν) p T) fun y => φ y.1 := by
  induction c generalizing T with
  | ret b => simp [lawWith]
  | draw l k ih => simp only [lawWith, mean_bind, ih, mean_const]
  | ask z k ih => simp only [lawWith, mean_bind, ih]; exact unused_read ν z p T φ

/-- Each call may be preceded by reads that are not used. -/
theorem via_unused (ν : (z : Z) → PMF (V z)) (pre : Z → Prog Z V Unit) (p : Prog Z V α) (T : Tab V) (φ : α → ℝ≥0∞) :
    mean (lawWith (ro ν) (p.via fun z => pre z >>= fun _ => call z) T) (fun y => φ y.1) =
      mean (lawWith (ro ν) p T) fun y => φ y.1 := by
  induction p generalizing T with
  | ret b => rfl
  | draw l k ih => simp only [Prog.via, lawWith, mean_bind, ih]
  | ask z k ih =>
    have e : (Prog.ask z k).via (fun z => pre z >>= fun _ => call z) =
        pre z >>= fun _ => call z >>= fun r => (k r).via fun z => pre z >>= fun _ => call z := by
      show (pre z >>= fun _ => call z) >>= _ = _
      rw [bind_assoc]
    rw [e, mean_lawWith_seq, unused_prog ν (pre z), mean_lawWith_call_seq]
    simp only [ih, lawWith, mean_bind]

section Secrets
variable [Fintype (ι → K)] [Nonempty K]
/-- A uniform family may be drawn in two parts. -/
theorem mean_piecewise (S : Set ι) (g : (ι → K) → ℝ≥0∞) :
    mean (unif (ι → K)) g = mean (unif (ι → K)) fun a => mean (unif (ι → K)) fun b => g (S.piecewise a b) := by
  let e : (ι → K) × (ι → K) ≃ (ι → K) × (ι → K) :=
    ⟨fun x => (S.piecewise x.1 x.2, S.piecewise x.2 x.1), fun x => (S.piecewise x.1 x.2, S.piecewise x.2 x.1),
      fun x => by ext i <;> by_cases h : i ∈ S <;> simp [h], fun x => by ext i <;> by_cases h : i ∈ S <;> simp [h]⟩
  rw [← mean_unif_prod (fun x => g (S.piecewise x.1 x.2))]
  have := mean_unif_equiv e fun x => g x.1
  rw [mean_unif_prod (fun x => g x.1)] at this
  simp only [mean_const] at this
  exact this.symm
/-- Let the host read the secrets `κ` only at places that the state after the answer shows. Then a bound on the mean of a test
over the secrets that are not shown at the end holds for the whole run. -/
theorem secrets_le (h : (ι → K) → (x : Q) → σ → PMF (R x × σ)) (S : σ → Set ι) (Inv : σ → Prop)
    (keep : ∀ κ x s, Inv s → ∀ r ∈ (h κ x s).support, Inv r.2 ∧ S s ⊆ S r.2)
    (reads : ∀ κ κ' x s r, Inv s → S s ⊆ S r.2 → (∀ i ∈ S r.2, κ i = κ' i) → h κ x s r = h κ' x s r)
    (F : (ι → K) → α × σ → ℝ≥0∞) (ε : ℝ≥0∞)
    (last : ∀ a s κ₀, Inv s → mean (unif (ι → K)) (fun κ => F ((S s).piecewise κ₀ κ) (a, s)) ≤ ε)
    (p : Prog Q R α) (s : σ) (hs : Inv s) (κ₀ : ι → K) :
    mean (unif (ι → K)) (fun κ => mean (lawWith (h ((S s).piecewise κ₀ κ)) p s) (F ((S s).piecewise κ₀ κ))) ≤ ε := by
  induction p generalizing s κ₀ with
  | ret a => simpa [lawWith] using last a s κ₀ hs
  | draw l k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]
    exact mean_le _ fun b _ => ih b s hs κ₀
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    let W (κ : ι → K) := (S s).piecewise κ₀ κ
    let G (κ : ι → K) (r : R x × σ) := mean (lawWith (h κ) (k r.1) r.2) (F κ)
    have key (r : R x × σ) : mean (unif (ι → K)) (fun κ => h (W κ) x s r * G (W κ) r) ≤
        mean (unif (ι → K)) fun κ => h (W κ) x s r * ε := by
      by_cases hr : Inv r.2 ∧ S s ⊆ S r.2
      · rw [mean_piecewise (S r.2)]
        refine mean_mono _ fun a _ => ?_
        have e (b : ι → K) : W ((S r.2).piecewise a b) = (S r.2).piecewise (W a) b := by
          ext i
          by_cases h1 : i ∈ S s
          · simp [W, h1, hr.2 h1]
          · by_cases h2 : i ∈ S r.2 <;> simp [W, h1, h2]
        have e' (b : ι → K) : h ((S r.2).piecewise (W a) b) x s r = h (W a) x s r :=
          reads _ _ x s r hs hr.2 fun i hi => by simp [hi]
        simp only [e, e', mean_mul]
        gcongr
        exact ih r.1 r.2 hr.1 (W a)
      · refine mean_mono _ fun κ _ => ?_
        have : h (W κ) x s r = 0 := by
          by_contra h0
          exact hr (keep _ x s hs r ((PMF.mem_support_iff _ _).2 h0))
        simp [this]
    show mean _ (fun κ => mean (h (W κ) x s) (G (W κ))) ≤ ε
    calc _ = ∑' r, mean (unif (ι → K)) fun κ => h (W κ) x s r * G (W κ) r := by
          simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
      _ ≤ ∑' r, mean (unif (ι → K)) fun κ => h (W κ) x s r * ε := ENNReal.tsum_le_tsum key
      _ = mean (unif (ι → K)) fun κ => mean (h (W κ) x s) fun _ => ε := by
          simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
      _ = ε := by simp
end Secrets
end Gyre.Links
