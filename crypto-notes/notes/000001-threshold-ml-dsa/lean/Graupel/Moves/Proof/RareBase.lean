import Common.Hops.Proof.Eval
import Common.Hops.Proof.On
import Common.Tools.Mean
/-! # Runs on fixed tables, and values that are drawn anew

A host with no draw is a function once the tables are fixed. A bound at each table holds for drawn tables, also if one
value is drawn anew on the left. So an event that names one value, and that a second run foretells without this value, is
rare. -/
noncomputable section
namespace Graupel.Reshare.Moves.Rare
open Classical Finset Function Common Common.Hop MeasureTheory
open scoped ENNReal
variable {Q Z σ τ α β ι K : Type} {R : Q → Type} {V : Z → Type}

/-- The mean of φ at the last state, when the function f answers the calls. -/
def walk (f : (x : Q) → σ → R x × σ) (φ : σ → ℝ≥0∞) : Prog Q R α → σ → ℝ≥0∞
  | .ret _, s => φ s
  | .draw q k, s => mean q fun b => walk f φ (k b) s
  | .ask x k, s => walk f φ (k (f x s).1) (f x s).2
/-- The host h on the tables g. -/
def ev (g : (z : Z) → V z) (h : (x : Q) → σ → Prog Z V (R x × σ)) (x : Q) (s : σ) : R x × σ := eval g (h x s)
/-- The same mean on drawn tables. -/
def run (ν : (z : Z) → PMF (V z)) (h : (x : Q) → σ → Prog Z V (R x × σ)) (p : Prog Q R α) (s : σ) (φ : σ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lazy ν (p.serve h s) fun _ => none) fun r => φ r.2
section
variable {f : (x : Q) → σ → R x × σ} {φ φ' : σ → ℝ≥0∞}
theorem walk_mono (h : ∀ s, φ s ≤ φ' s) (p : Prog Q R α) (s) : walk f φ p s ≤ walk f φ' p s := by
  induction p generalizing s with
  | ret a => exact h s
  | draw q k ih => exact mean_mono _ fun b _ => ih b s
  | ask x k ih => exact ih ..
theorem walk_const (c : ℝ≥0∞) (p : Prog Q R α) (s) : walk f (fun _ => c) p s = c := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => simp only [walk, ih, mean_const]
  | ask x k ih => exact ih ..
theorem walk_le (c : ℝ≥0∞) (h : ∀ s, φ s ≤ c) (p : Prog Q R α) (s) : walk f φ p s ≤ c := (walk_mono h p s).trans (walk_const ..).le
/-- A mean over values passes into the run. -/
theorem mean_walk (q : PMF β) (ψ : β → σ → ℝ≥0∞) (p : Prog Q R α) (s) :
    mean q (fun y => walk f (ψ y) p s) = walk f (fun s => mean q (ψ · s)) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q' k ih => simp only [walk, ← ih]; exact mean_comm ..
  | ask x k ih => exact ih ..
theorem walk_add (p : Prog Q R α) (s) : walk f (fun s => φ s + φ' s) p s = walk f φ p s + walk f φ' p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => simp only [walk, ih, mean_add]
  | ask x k ih => exact ih ..
theorem walk_mul (c : ℝ≥0∞) (p : Prog Q R α) (s) : walk f (fun s => c * φ s) p s = c * walk f φ p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => simp only [walk, ih, mean_mul]
  | ask x k ih => exact ih ..
/-- A value of at least c on a set of states that all steps keep. -/
theorem le_walk {c : ℝ≥0∞} (W : σ → Prop) (keep : ∀ x s, W s → W (f x s).2) (h : ∀ s, W s → c ≤ φ s) (p : Prog Q R α) (s) (w : W s) :
    c ≤ walk f φ p s := by
  induction p generalizing s with
  | ret a => exact h s w
  | draw q k ih => exact le_mean _ fun b _ => ih b s w
  | ask x k ih => exact ih _ _ (keep x s w)
/-- A host whose state maps onto the state of another. -/
theorem walk_abs {f' : (x : Q) → τ → R x × τ} (a : τ → σ) (h : ∀ x t, f x (a t) = ((f' x t).1, a (f' x t).2)) (p : Prog Q R α) (t) :
    walk f φ p (a t) = walk f' (fun t => φ (a t)) p t := by
  induction p generalizing t with
  | ret a => rfl
  | draw q k ih => simp only [walk, ih]
  | ask x k ih => simp only [walk, h, ih]
end
variable {ν : (z : Z) → PMF (V z)} {h : (x : Q) → σ → Prog Z V (R x × σ)} {h' : (x : Q) → τ → Prog Z V (R x × τ)}
  {φ : σ → ℝ≥0∞} {φ' : τ → ℝ≥0∞} {p p' : Prog Q R α}
theorem fixed_walk (n : ∀ x s, NoDraw (h x s)) (g) (p : Prog Q R α) (s) :
    mean (fixed g (p.serve h s)) (fun r => φ r.2) = walk (ev g h) φ p s := by
  induction p generalizing s with
  | ret a => exact mean_pure ..
  | draw q k ih => exact (mean_bind ..).trans (congrArg _ (funext fun b => ih b s))
  | ask x k ih =>
    refine (congrArg (mean · _) (fixed_bind g (h x s) _)).trans ?_
    rw [fixed_eval g (n x s), PMF.pure_bind]; exact ih ..
theorem run_mono {ψ : σ → ℝ≥0∞} (e : ∀ s, φ s ≤ ψ s) (s) : run ν h p s φ ≤ run ν h p s ψ := mean_mono _ fun _ _ => e _
theorem run_tsum (ψ : ι → σ → ℝ≥0∞) (s) : run ν h p s (fun s => ∑' i, ψ i s) = ∑' i, run ν h p s (ψ i) := by
  simp only [run, mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
theorem run_add {ψ : σ → ℝ≥0∞} (s) : run ν h p s (fun s => φ s + ψ s) = run ν h p s φ + run ν h p s ψ := mean_add ..
theorem run_mul (c : ℝ≥0∞) (s) : run ν h p s (fun s => c * φ s) = c * run ν h p s φ := mean_mul ..
theorem run_const (c : ℝ≥0∞) (s) : run ν h p s (fun _ => c) = c := mean_const ..
variable [∀ z, Countable (V z)] (n : ∀ x s, NoDraw (h x s)) (n' : ∀ x t, NoDraw (h' x t))
include n n'
/-- A bound at each table holds for drawn tables. -/
theorem run_le {s t} (e : ∀ g, walk (ev g h) φ p s ≤ walk (ev g h') φ' p' t) : run ν h p s φ ≤ run ν h' p' t φ' :=
  averaged _ _ _ _ ν _ _ _ _ fun g => (fixed_walk n g p s).trans_le ((e g).trans_eq (fixed_walk n' g p' t).symm)
/-- The same if the value at z is drawn anew on the left. -/
theorem run_redraw {s t} (z : Z) (e : ∀ g, mean (ν z) (fun y => walk (ev (update g z y) h) φ p s) ≤ walk (ev g h') φ' p' t) :
    run ν h p s φ ≤ run ν h' p' t φ' := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  have c (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
  have m := measurable_fixed (p.serve h s) fun r => φ r.2
  have u (y) : Measurable fun g : (z : Z) → V z => avg (fixed (update g z y) (p.serve h s)) fun r => φ r.2 :=
    m.comp (measurable_update'.comp (measurable_id.prodMk measurable_const))
  change avg _ _ ≤ avg _ _
  rw [lazy_eq_integral, lazy_eq_integral, lintegral_redraw ν z (fun _ g => avg (fixed (cover (fun _ => none) g) _) _) fun _ => m]
  simp only [c, ← lintegral_const_mul _ (u _)]
  rw [← lintegral_tsum fun y => ((u y).const_mul _).aemeasurable]
  refine lintegral_mono fun g => ?_
  simp only [Hop.avg_eq_mean, fixed_walk n, fixed_walk n']
  exact e g
omit n' in
theorem run_le_const {s} {c : ℝ≥0∞} (e : ∀ g, walk (ev g h) φ p s ≤ c) : run ν h p s φ ≤ c :=
  (run_le n n fun g => (e g).trans (walk_const c p s).ge).trans (run_const c s).le
omit n n' [∀ z, Countable (V z)] in
theorem mean_redraw [Fintype ι] [Fintype K] [Nonempty K] (i : ι) (F : (ι → K) → ℝ≥0∞) :
    mean (unif (ι → K)) F = mean (unif (ι → K)) fun f => mean (unif K) fun y => F (update f i y) := by
  let e : (ι → K) × K ≃ (ι → K) × K := ⟨fun x => (update x.1 i x.2, x.1 i), fun x => (update x.1 i x.2, x.1 i),
    fun x => by simp, fun x => by simp⟩
  refine Eq.trans ?_ ((mean_unif_equiv e fun x => F x.1).symm.trans (mean_unif_prod _))
  simp only [mean_unif_prod, mean_const]
/-- **Bets.** Each target is a value of the first draw or of the tables. If the left run, with the target drawn anew, has at
most the weight that the right run puts on it, then the sums over all targets compare. -/
theorem bets [Fintype ι] [Fintype K] [Nonempty K] (s : (ι → K) → σ) (t : (ι → K) → τ) (φ : ι ⊕ Z → σ → ℝ≥0∞) (φ' : ι ⊕ Z → τ → ℝ≥0∞)
    (early : ∀ f g i, mean (unif K) (fun y => walk (ev g h) (φ (.inl i)) p (s (update f i y))) ≤ walk (ev g h') (φ' (.inl i)) p' (t f))
    (late : ∀ f g z, mean (ν z) (fun y => walk (ev (update g z y) h) (φ (.inr z)) p (s f)) ≤ walk (ev g h') (φ' (.inr z)) p' (t f)) :
    mean (unif (ι → K)) (fun f => run ν h p (s f) fun s => ∑' x, φ x s) ≤
      mean (unif (ι → K)) fun f => run ν h' p' (t f) fun t => ∑' x, φ' x t := by
  have sw {γ : Type} (P : PMF γ) (a : ι ⊕ Z → γ → ℝ≥0∞) : mean P (fun f => ∑' x, a x f) = ∑' x, mean P (a x) := by
    simp only [mean, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
  simp only [run_tsum, sw]
  refine ENNReal.tsum_le_tsum fun x => ?_
  rcases x with i | z
  · rw [mean_redraw i]
    refine mean_mono _ fun f _ => ?_
    have := averaged _ _ _ _ ν (sample (unif K) >>= fun y => p.serve h (s (update f i y))) (p'.serve h' (t f))
      (fun r => φ (.inl i) r.2) (fun r => φ' (.inl i) r.2) fun g => by
        refine le_trans (le_of_eq ?_) ((early f g i).trans_eq (fixed_walk n' g p' _).symm)
        exact (mean_bind ..).trans (congrArg _ (funext fun y => fixed_walk n g p _))
    exact le_trans (le_of_eq (mean_bind ..).symm) this
  · exact mean_mono _ fun f _ => run_redraw n n' z (late f · z)
end Graupel.Reshare.Moves.Rare
