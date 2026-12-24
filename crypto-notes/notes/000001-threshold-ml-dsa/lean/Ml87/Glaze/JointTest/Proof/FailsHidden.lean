import Ml87.Glaze.Common.Tools.Law
-- A copy of `JointTest.Proof.FailsHidden`, cut to what is used here, with no constant changed.
/-! # Three rules for runs under a host: up to a first step, with a hidden value, and seen from one part of the state -/
noncomputable section
namespace JointTest.Proof
open Common Function Classical
open scoped ENNReal
variable {Q U σ τ D W α : Type} {R : Q → Type} {V : U → Type} (h : (x : Q) → σ → PMF (R x × σ)) (φ : σ → ℝ≥0∞)

/-- The mean of `φ` at the end of a run. -/
def worth (u : Prog Q R α) (s : σ) : ℝ≥0∞ := mean (lawWith h u s) fun r => φ r.2
variable {h φ} {b : ℝ≥0∞}
/-- The state holds a value `d` with the weights `p d * c d`. Each call leaves it unread, or the bound holds after the call. -/
theorem hidden_le (p : PMF D) (c : D → ℝ≥0∞) (put : σ → D → σ) (Mid : σ → Prop) (last : ∀ s, Mid s → ∀ d, φ (put s d) = 0)
    (step : ∀ x s, Mid s → (∃ q : PMF (R x × σ), (∀ r ∈ q.support, Mid r.2) ∧ ∀ d, h x (put s d) = q.map fun r => (r.1, put r.2 d)) ∨
      ∀ f : R x → Prog Q R α, mean p (fun d => c d * mean (h x (put s d)) fun r => worth h φ (f r.1) r.2) ≤ b)
    (u : Prog Q R α) {s : σ} (hs : Mid s) : mean p (fun d => c d * worth h φ u (put s d)) ≤ b := by
  induction u generalizing s with
  | ret a => simp only [worth, lawWith, mean_pure, last s hs, mul_zero, mean_const, zero_le]
  | draw q k ih =>
    simp only [worth, lawWith, mean_bind, ← mean_mul] at ih ⊢
    rw [mean_comm]; exact mean_le _ fun a _ => ih a hs
  | ask x k ih =>
    rcases step x s hs with ⟨q, keep, e⟩ | le
    · simp only [worth, lawWith, mean_bind, e, mean_map, ← mean_mul] at ih ⊢
      rw [mean_comm]; exact mean_le _ fun r hr => ih r.1 (keep r hr)
    · simpa only [worth, lawWith, mean_bind] using le k
/-- Each call keeps `Pre`, or the bound holds after the call. -/
theorem until_le (Pre : σ → Prop) (last : ∀ s, Pre s → φ s = 0)
    (step : ∀ x s, Pre s → (∀ r ∈ (h x s).support, Pre r.2) ∨
      ∀ f : R x → Prog Q R α, mean (h x s) (fun r => worth h φ (f r.1) r.2) ≤ b)
    (u : Prog Q R α) {s : σ} (hs : Pre s) : worth h φ u s ≤ b := by
  have := hidden_le (b := b) (PMF.pure ()) (fun _ => 1) (fun s _ => s) Pre (fun s hs _ => last s hs) (fun x s hs =>
    (step x s hs).imp (fun keep => ⟨_, keep, fun _ => (PMF.map_id _).symm⟩) fun le f => by simpa using le f) u hs
  simpa using this
/-- If each call acts on a part of the state through the host `g`, so does each run. -/
theorem focus (g : (y : U) → τ → PMF (V y × τ)) (put : σ → τ → σ)
    (step : ∀ x s, ∃ p : Prog U V (R x × σ), ∀ z, h x (put s z) = (lawWith g p z).map fun r => (r.1.1, put r.1.2 r.2))
    (A : Prog Q R α) (s : σ) :
    ∃ u : Prog U V (α × σ), ∀ z, lawWith h A (put s z) = (lawWith g u z).map fun r => (r.1.1, put r.1.2 r.2) := by
  choose route e using step
  refine ⟨A.serve route s, ?_⟩
  induction A generalizing s with
  | ret a => intro z; simp only [Prog.serve, lawWith, PMF.pure_map]
  | draw p k ih => intro z; simp only [Prog.serve, lawWith, PMF.map_bind, ih]
  | ask x k ih =>
    intro z
    rw [Prog.serve, ← bind_eq, lawWith_seq, lawWith, e, PMF.bind_map, PMF.map_bind]
    exact congrArg _ (funext fun r => ih r.1.1 r.1.2 r.2)
theorem mean_split_shown (p : PMF D) (f : D → W) (G : W → D → ℝ≥0∞) :
    mean p (fun d => G (f d) d) = ∑' w, mean p fun d => ind (f d = w) * G w d := by
  unfold mean
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun d => ?_
  simp only [ENNReal.tsum_mul_left]
  rw [tsum_eq_single (f d) fun w hw => by rw [ind_neg hw.symm, zero_mul], ind_pos rfl, one_mul]
theorem lawWith_each_hidden {n : ℕ} (f : Fin n → Prog Q R α) (v : Fin n → α) (s : σ) (e : ∀ i, lawWith h (f i) s = .pure (v i, s)) :
    lawWith h (each n f) s = .pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih _ (fun i => v i.succ) fun i => e _, PMF.pure_bind, lawWith_pure]
    exact congrArg (fun v => PMF.pure (v, s)) (Fin.cons_self_tail v)
end JointTest.Proof
