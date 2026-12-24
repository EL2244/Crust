import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawSim
import Common.Tools.Prog
import Rime.Mldsa87.Proof.Figures.Bridge
open Common.Hop
noncomputable section
namespace Rime.Mldsa87.Ideal.Flipping
open Classical Function Shared.Games Common
open scoped ENNReal
variable {I Q α β Z σ : Type} {R : Q → Type} {V : Z → Type}

theorem avg_play (g : (z : Z) → V z) (f : Prog Z V (I × σ)) (h : (x : Q) → σ → Prog Z V (R x × σ))
    (l : α → σ → Prog Z V β) (A : I → Prog Q R α) (φ : β → ℝ≥0∞) :
    avg (fixed g (play f h l A)) φ = avg (fixed g f) fun y =>
      val (fun x s => fixed g (h x s)) (fun a s => avg (fixed g (l a s)) φ) (A y.1) y.2 := by
  have run (p : Prog Q R α) (s : σ) : avg (fixed g (p.serve h s >>= fun r => l r.1 r.2)) φ =
      val (fun x s => fixed g (h x s)) (fun a s => avg (fixed g (l a s)) φ) p s := by
    induction p generalizing s with
    | ret a => rw [val_ret]; rfl
    | draw q k ih =>
      rw [val_draw]
      exact (avg_bind _ _ _).trans (congrArg (avg q) (funext fun b => ih b s))
    | ask x k ih =>
      rw [val_ask]
      rw [show (Prog.serve h (Prog.ask x k) s >>= fun r => l r.1 r.2) =
        h x s >>= (fun a => Prog.serve h (k a.1) a.2 >>= fun r => l r.1 r.2) from Law.bind_assoc (h x s) _ _,
        fixed_bind, avg_bind]
      exact congrArg (avg (fixed g (h x s))) (funext fun r => ih r.1 r.2)
  rw [play, fixed_bind, avg_bind]
  unfold avg
  exact tsum_congr fun y => congrArg _ (run _ _)
theorem lazy_avg_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (p' : Prog Z V β) (T T' : Tab V)
    (φ : α → ℝ≥0∞) (φ' : β → ℝ≥0∞)
    (h : ∀ g, avg (fixed (cover T g) p) φ ≤ avg (fixed (cover T' g) p') φ') : avg (lazy ν p T) φ ≤ avg (lazy ν p' T') φ' := by
  let : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  rw [lazy_eq_integral, lazy_eq_integral]
  exact MeasureTheory.lintegral_mono h
theorem lazy_avg_eq [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (p' : Prog Z V β) (T T' : Tab V)
    (φ : α → ℝ≥0∞) (φ' : β → ℝ≥0∞)
    (h : ∀ g, avg (fixed (cover T g) p) φ = avg (fixed (cover T' g) p') φ') : avg (lazy ν p T) φ = avg (lazy ν p' T') φ' :=
  le_antisymm (lazy_avg_le ν p p' T T' φ φ' fun g => (h g).le) (lazy_avg_le ν p' p T' T φ' φ fun g => (h g).ge)
theorem cover_none (g : (z : Z) → V z) : cover (fun _ => none) g = g := rfl
theorem cover_update (z : Z) (v : V z) (g : (z : Z) → V z) :
    cover (update (fun _ => none) z (some v)) g = update g z v := by
  funext y
  by_cases e : y = z
  · subst e; simp [cover]
  · simp [cover, e]
theorem avg_lazy_cell (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (z : Z) (φ : α → ℝ≥0∞) :
    avg (lazy ν p fun _ => none) φ = avg (ν z) fun v => avg (lazy ν p (update (fun _ => none) z (some v))) φ := by
  rw [← fill (ν := ν) p (T := fun _ => none) (z := z) rfl, avg_bind]
  rfl

variable {ι κ N : Type} [Fintype N] [Nonempty N] [Fintype (ι → κ → N)] [Nonempty (ι → κ → N)]
def put (v : ι → κ → N) (k : ι) (i : κ) (c : N) : ι → κ → N := update v k (update (v k) i c)
theorem avg_put (k : ι) (i : κ) (F : (ι → κ → N) → ℝ≥0∞) :
    avg (unif (ι → κ → N)) F = avg (unif (ι → κ → N)) fun v => avg (unif N) fun c => F (put v k i c) := by
  let e : (ι → κ → N) × N ≃ (ι → κ → N) × N := Involutive.toPerm (fun w => (put w.1 k i w.2, w.1 k i)) fun w => by
    simp only [put]; ext <;> simp
  have two (ψ : (ι → κ → N) × N → ℝ≥0∞) : avg (unif (ι → κ → N)) (fun v => avg (unif N) fun c => ψ (v, c)) =
      ∑ w, (Fintype.card (ι → κ → N) : ℝ≥0∞)⁻¹ * ((Fintype.card N : ℝ≥0∞)⁻¹ * ψ w) := by
    simp only [avg, tsum_fintype, PMF.uniformOfFintype_apply, Fintype.sum_prod_type, Finset.mul_sum]
  rw [two fun w => F (put w.1 k i w.2)]
  have s := e.sum_comp fun w => (Fintype.card (ι → κ → N) : ℝ≥0∞)⁻¹ * ((Fintype.card N : ℝ≥0∞)⁻¹ * F w.1)
  have c : (Fintype.card N : ℝ≥0∞) * (Fintype.card N : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by exact_mod_cast Fintype.card_ne_zero) (ENNReal.natCast_ne_top _)
  have s' : ∑ w : (ι → κ → N) × N, (Fintype.card (ι → κ → N) : ℝ≥0∞)⁻¹ * ((Fintype.card N : ℝ≥0∞)⁻¹ *
      F (put w.1 k i w.2)) = ∑ w : (ι → κ → N) × N, (Fintype.card (ι → κ → N) : ℝ≥0∞)⁻¹ * ((Fintype.card N : ℝ≥0∞)⁻¹ * F w.1) := s
  rw [s', Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, avg, tsum_fintype, PMF.uniformOfFintype_apply]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [mul_left_comm, ← mul_assoc (Fintype.card N : ℝ≥0∞), c, one_mul]
theorem flip_mean (k : ι) (i : κ) (heads : N → Bool) (A B : (ι → κ → N) → ℝ≥0∞)
    (zero : ∀ v c, ¬ heads c → A (put v k i c) = 0)
    (le : ∀ v c c', heads c → ¬ heads c' → A (put v k i c) ≤ B (put v k i c')) :
    avg (unif N) (fun c => if heads c then 0 else 1) * avg (unif (ι → κ → N)) A ≤
      avg (unif N) (fun c => if heads c then 1 else 0) * avg (unif (ι → κ → N)) B := by
  have key (a b : N → ℝ≥0∞) (za : ∀ c, ¬ heads c → a c = 0) (ab : ∀ c c', heads c → ¬ heads c' → a c ≤ b c') :
      (∑ c', unif N c' * (if heads c' then 0 else 1)) * (∑ c, unif N c * a c) ≤
        (∑ c, unif N c * (if heads c then 1 else 0)) * (∑ c', unif N c' * b c') := by
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun c' _ => ?_
    by_cases h' : heads c'
    · simp [h']
    by_cases h : heads c
    · have h'' : heads c' = false := Bool.not_eq_true _ |>.mp h'
      simp only [h, h'', if_true, Bool.false_eq_true, if_false, mul_one]
      calc unif N c' * (unif N c * a c) = unif N c * (unif N c' * a c) := mul_left_comm ..
        _ ≤ _ := mul_le_mul' le_rfl (mul_le_mul' le_rfl (ab c c' h h'))
    · simp [za c h]
  have pt (v : ι → κ → N) : avg (unif N) (fun c => if heads c then 0 else 1) * avg (unif N) (fun c => A (put v k i c)) ≤
      avg (unif N) (fun c => if heads c then 1 else 0) * avg (unif N) (fun c => B (put v k i c)) := by
    simp only [avg, tsum_fintype]
    exact key _ _ (zero v) (le v)
  have ml (c : ℝ≥0∞) (f : (ι → κ → N) → ℝ≥0∞) : c * avg (unif (ι → κ → N)) f = avg (unif (ι → κ → N)) fun x => c * f x := by
    unfold avg; rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun x => mul_left_comm ..
  rw [avg_put k i A, avg_put k i B, ml, ml]
  exact avg_le_avg fun v _ => pt v
end Rime.Mldsa87.Ideal.Flipping
