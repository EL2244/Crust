import Proof.ManyKeys.Runs
import Proof.Quantum.Hybrid
/-! Rules for quantum programs that run against an oracle fixed by a sample `ω` and the state. -/
open ENNReal Matrix Sylvanite Sylvanite.Quantum Classical
noncomputable section
namespace Upgrade.ManyKeys
open Run
variable {Q Y σ α Ω : Type} {R : Q → Type} {RY : Y → Type} {M : Reg Q} (step : σ → ∀ y, RY y → σ)

def world (O : σ → ∀ q, R q) (ans : σ → ∀ y, RY y) : World R RY σ := ⟨O, fun y s => (ans s y, step s y (ans s y))⟩

variable {step}
theorem ex_sum {ι : Type} [Fintype ι] (μ : PMF Ω) (f : ι → Ω → ℝ≥0∞) : Ex μ (fun ω => ∑ a, f a ω) = ∑ a, Ex μ (f a) := by
  simpa only [tsum_fintype] using ex_tsum μ f
theorem ex_split {ι : Type} (μ : PMF Ω) (a : Ω → ι) (g : Ω → ℝ≥0∞) (f : ι → Ω → ℝ≥0∞) :
    Ex μ (fun ω => g ω * f (a ω) ω) = ∑' b, Ex μ fun ω => (g ω * if a ω = b then 1 else 0) * f b ω := by
  rw [← ex_tsum]; refine ex_congr _ fun ω _ => ?_
  rw [tsum_eq_single (a ω)] <;> simp +contextual [eq_comm]

/-- The weight that the queries put on hidden inputs. -/
theorem hits_le (μ : PMF Ω) (O : Ω → σ → ∀ q, R q) (ans : Ω → σ → ∀ y, RY y) (I : σ → Prop) (rel : σ → Ω → Ω → Prop)
    (fq : Ω → σ → Q → ℝ≥0∞) (fc : Ω → σ → Y → ℝ≥0∞) (w : Y → ℕ) (Λ : Ω → ℝ≥0∞) (keep : ∀ s y a, I s → I (step s y a))
    (anti : ∀ s y a x x', rel (step s y a) x x' → rel s x x' ∧ ans x s y = ans x' s y)
    (same : ∀ s x x', rel s x x' → O x s = O x' s)
    (rq : ∀ s q (g : Ω → ℝ≥0∞), I s → (∀ x y, rel s x y → g x = g y) →
      Ex μ (fun ω => g ω * fq ω s q) ≤ Ex μ fun ω => g ω * Λ ω)
    (rc : ∀ s y (g : Ω → ℝ≥0∞), I s → (∀ x y, rel s x y → g x = g y) →
      Ex μ (fun ω => g ω * fc ω s y) ≤ w y * Ex μ fun ω => g ω * Λ ω)
    {A : Prog R M Y RY α} {n : ℕ} (h : A.Cost (weight 1 w) n) (s : σ) (hs : I s) (ψ) (g : Ω → ℝ≥0∞)
    (hg : ∀ x y, rel s x y → g x = g y) :
    Ex μ (fun ω => g ω * hits (world step (O ω) (ans ω)) (fq ω) (fc ω) A s ψ) ≤ n * Ex μ (fun ω => g ω * Λ ω) * nsq ψ := by
  induction h generalizing s ψ g with
  | pure a n => simp [tot, ex_const]
  | sample p k n _ ih =>
    simp only [tot, ← ex_mul p]
    rw [ex_comm]; exact ex_le_of_le p fun b _ => ih b s hs ψ g hg
  | query x k n _ ih =>
    have fold : ∀ {ι : Type} (a : Ω → ι) (φ : ℝ≥0∞), ∑' b, n * Ex μ (fun ω => (g ω * if a ω = b then 1 else 0) * Λ ω) * φ =
        n * Ex μ (fun ω => g ω * Λ ω) * φ := fun a φ => by
      rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ← ex_split μ a g fun _ => Λ]
    rcases x with (J | q) | y
    · simp only [tot, Finset.mul_sum, ex_sum]
      refine (Finset.sum_le_sum fun i _ => ih i s hs _ g hg).trans_eq ?_
      simp [← Finset.mul_sum, nsq_act, weight]
    · simp only [tot, mul_add, ex_add, weight]
      push_cast; rw [add_mul, add_mul, one_mul]
      refine add_le_add ?_ ?_
      · simp only [mass, nsq, Finset.mul_sum, ex_sum, ← mul_assoc, ex_mul_const]
        refine Finset.sum_le_sum fun b _ => mul_le_mul_left ?_ _
        cases q.at' b with
        | none => simp [ex_const]
        | some x => exact rq s x g hs hg
      · refine (ex_split μ (fun ω => O ω s) g fun H ω => hits (world step (O ω) (ans ω)) (fq ω) (fc ω) (k ()) s
          (permLin (q.σ H) ψ)).trans_le ((ENNReal.tsum_le_tsum fun H => ih () s hs _ _ fun x y r => ?_).trans_eq ?_)
        · rw [hg x y r, same s x y r]
        · simp only [nsq_perm, fold]
    · simp only [tot, mul_add, ex_add, weight, ← mul_assoc, ex_mul_const]
      push_cast; rw [add_mul, add_mul]
      refine add_le_add (mul_le_mul_left (rc s y g hs hg) _) ?_
      refine (ex_split μ (fun ω => ans ω s y) g fun a ω => hits (world step (O ω) (ans ω)) (fq ω) (fc ω) (k a) (step s y a)
        ψ).trans_le ((ENNReal.tsum_le_tsum fun a => ih a _ (keep s y a hs) _ _ fun x x' r => ?_).trans_eq (fold ..))
      rw [hg x x' (anti _ _ _ _ _ r).1, (anti _ _ _ _ _ r).2]

/-- Moving fresh parts of the sample as the run goes on changes nothing. -/
theorem qmoved (μ : PMF Ω) (O : Ω → σ → ∀ q, R q) (ans : Ω → σ → ∀ y, RY y) (eff : σ → Ω → Ω) (effq : σ → Y → Ω → Ω)
    (rel : σ → Ω → Ω → Prop) (inv : ∀ s f, Ex μ (fun ω => f (eff s ω)) = Ex μ f) (nxt : ∀ s q a, eff (step s q a) = effq s q)
    (anti : ∀ s q a x y, rel (step s q a) x y → rel s x y ∧ ans x s q = ans y s q)
    (same : ∀ s x x', rel s x x' → O x s = O x' s) (fresh : ∀ s q ω, rel s (eff s ω) (effq s q ω)) (F : α → σ → ℝ≥0∞)
    (A : Prog R M Y RY α) (s : σ) (ψ) (g : Ω → ℝ≥0∞) (hg : ∀ x y, rel s x y → g x = g y) :
    Ex μ (fun x => g x * fin (world step (O x) (ans x)) F A s ψ) = Ex μ fun ω =>
      g (eff s ω) * fin (world step (fun s => O (eff s ω) s) fun s q => ans (effq s q ω) s q) F A s ψ := by
  induction A generalizing s ψ g with
  | pure a => exact (inv s fun x => g x * (F a s * nsq ψ)).symm
  | sample p k ih =>
    simp only [tot, ← ex_mul p]
    rw [ex_comm, ex_comm μ]; exact ex_congr _ fun b _ => ih b s ψ g hg
  | query x k ih =>
    rcases x with (J | q) | y
    · simp only [tot, Finset.mul_sum, ex_sum]
      exact Finset.sum_congr rfl fun i _ => ih i s _ g hg
    · simp only [tot, Pi.zero_apply, mass_zero, zero_add]
      refine (ex_split μ (fun ω => O ω s) g fun H ω => fin (world step (O ω) (ans ω)) F (k ()) s (permLin (q.σ H) ψ)).trans
        (.trans (tsum_congr fun H => ih () s _ _ fun x y r => ?_) (ex_split μ (fun ω => O (eff s ω) s) _ fun H ω =>
          fin (world step (fun s => O (eff s ω) s) fun s q => ans (effq s q ω) s q) F (k ()) s (permLin (q.σ H) ψ)).symm)
      rw [hg x y r, same s x y r]
    · simp only [tot, Pi.zero_apply, zero_mul, zero_add]
      refine (ex_split μ (fun ω => ans ω s y) g fun a ω => fin (world step (O ω) (ans ω)) F (k a) (step s y a) ψ).trans
        (.trans (tsum_congr fun a => (ih a _ _ _ fun x x' r => ?_).trans ?_) (ex_split μ (fun ω => ans (effq s y ω) s y) _
          fun a ω => fin (world step (fun s => O (eff s ω) s) fun s q => ans (effq s q ω) s q) F (k a) (step s y a) ψ).symm)
      · rw [hg x x' (anti _ _ _ _ _ r).1, (anti _ _ _ _ _ r).2]
      · simp only [nxt, hg _ _ (fresh s y _)]

theorem weighted' (t : NNReal) (ht : 0 < t) (u : ℝ≥0∞) (hu : u ≤ 1) (x y : ℂ) :
    u * ‖x‖ₑ ^ 2 ≤ (1 + t : NNReal) * u * ‖y‖ₑ ^ 2 + (1 + t⁻¹ : NNReal) * ‖x - y‖ₑ ^ 2 := by
  have h : ‖x‖₊ ^ 2 ≤ (1 + t) * ‖y‖₊ ^ 2 + (1 + t⁻¹) * ‖x - y‖₊ ^ 2 := by
    have a : ‖x‖ ≤ ‖y‖ + ‖x - y‖ := by simpa using norm_add_le y (x - y)
    have p : (0 : ℝ) < t := ht
    have b : 2 * ‖y‖ * ‖x - y‖ ≤ t * ‖y‖ ^ 2 + (t : ℝ)⁻¹ * ‖x - y‖ ^ 2 := by
      have := mul_nonneg (inv_nonneg.2 p.le) (sq_nonneg (t * ‖y‖ - ‖x - y‖))
      have e : (t : ℝ)⁻¹ * (t * ‖y‖ - ‖x - y‖) ^ 2 = t * ‖y‖ ^ 2 + (t : ℝ)⁻¹ * ‖x - y‖ ^ 2 - 2 * ‖y‖ * ‖x - y‖ := by
        field_simp; ring
      linarith
    have := pow_le_pow_left₀ (norm_nonneg _) a 2
    rw [← NNReal.coe_le_coe]; push_cast; nlinarith
  have h' : ‖x‖ₑ ^ 2 ≤ (1 + t : NNReal) * ‖y‖ₑ ^ 2 + (1 + t⁻¹ : NNReal) * ‖x - y‖ₑ ^ 2 := by
    simp only [enorm]; exact_mod_cast h
  refine (mul_le_mul_right h' u).trans ?_
  rw [mul_add, mul_left_comm, mul_assoc]
  exact add_le_add_right (mul_le_of_le_one_left' hu) _

theorem rt_of_weighted {P P' E : ℝ≥0∞}
    (h : ∀ t : NNReal, 0 < t → P ≤ (1 + t : NNReal) * P' + (1 + t⁻¹ : NNReal) * E) : rt P ≤ rt P' + rt E := by
  refine ENNReal.le_of_forall_pos_le_add fun ε p lt => ?_
  obtain ⟨a, b⟩ := ENNReal.add_lt_top.1 lt
  rw [← rt_sq P', ← rt_sq E] at h
  generalize rt P' = x at *; generalize rt E = y at *
  lift x to NNReal using a.ne; lift y to NNReal using b.ne
  have e : 0 < ε / 2 := by positivity
  refine rt_le_of_le_sq ((h ((y + ε / 2) / (x + ε / 2)) (by positivity)).trans ?_)
  have : (1 + (y + ε / 2) / (x + ε / 2)) * x ^ 2 + (1 + ((y + ε / 2) / (x + ε / 2))⁻¹) * y ^ 2 ≤ (x + y + ε) ^ 2 :=
    calc _ ≤ (1 + (y + ε / 2) / (x + ε / 2)) * (x + ε / 2) ^ 2 + (1 + ((y + ε / 2) / (x + ε / 2))⁻¹) * (y + ε / 2) ^ 2 := by
          gcongr <;> exact le_self_add
      _ = _ := by field_simp; ring
  exact_mod_cast this

/-- The hybrid bound for square roots, either way. -/
theorem hybrid_rt {X X' : World R RY σ} {w : Y → ℕ} {u : α → σ → ℝ≥0∞} {fq fc} (hu : ∀ a s, u a s ≤ 1)
    (hq : ∀ s x, X.O s x ≠ X'.O s x → 1 ≤ fq s x) (hc : ∀ s y, X.g y s ≠ X'.g y s → 1 ≤ fc s y ∧ 1 ≤ w y)
    {A : Prog R M Y RY α} {n : ℕ} (h : A.Cost (weight 1 w) n) (s : σ) (ψ : Vec M.W) :
    rt (fin X u A s ψ) ≤ rt (fin X' u A s ψ) + rt (4 * n * hits X' fq fc A s ψ) ∧
    rt (fin X' u A s ψ) ≤ rt (fin X u A s ψ) + rt (4 * n * hits X' fq fc A s ψ) := by
  refine ⟨rt_of_weighted fun t p => ?_, rt_of_weighted fun t p => ?_⟩
  · have := hybrid (u := u) (u' := 0) (v := 0) (v' := fun a s => (1 + t : NNReal) * u a s) (C := (1 + t⁻¹ : NNReal)) hq hc
      (fun a s x y => by simpa using weighted' t p _ (hu a s) x y) h s ψ
    rwa [fin_zero, fin_zero, add_zero, zero_add, fin_mul] at this
  · have := hybrid (u := 0) (u' := u) (v := fun a s => (1 + t : NNReal) * u a s) (v' := 0) (C := (1 + t⁻¹ : NNReal)) hq hc
      (fun a s x y => by rw [enorm_sub_rev]; simpa using weighted' t p _ (hu a s) y x) h s ψ
    rwa [fin_zero, fin_zero, add_zero, zero_add, fin_mul] at this
end Upgrade.ManyKeys
