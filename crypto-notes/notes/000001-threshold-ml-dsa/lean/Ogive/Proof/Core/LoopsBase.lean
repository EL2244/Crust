import Ogive.Proof.Core.Base
/-! # A guarded game against an unguarded one, with a factor and an error that the state holds -/
noncomputable section
namespace Ogive.Core
open Classical Function Common Common.Hop
open scoped ENNReal
variable {ρ : Row} {M : Model ρ} {σ β : Type}

theorem run_le (G : Bytes → Out) {Even Even' : Table → Prop} {dealt : σ → Bool} {host host' : Start → (c : Call M) → σ → P (c.Reply × σ)}
    {last : Start → Bytes × Sig → σ → P Bool} (w : Start) (Inv : σ → Prop) (K Ψ : σ → ℝ≥0∞) (one : ∀ s, 1 ≤ K s)
    (step : ∀ c s, Inv s → Fair Even w (dealt s) c → ∀ F F' : c.Reply × σ → ℝ≥0∞, (∀ y, F' y ≤ 1) →
      (∀ y, Inv y.2 → F y ≤ K y.2 * (F' y + Ψ y.2)) → mean (fixed G (host w c s)) F ≤ K s * (mean (fixed G (host' w c s)) F' + Ψ s))
    (p : Prog (Call M) Call.Reply (Bytes × Sig)) (s : σ) (hs : Inv s) :
    fixed G (run Even true dealt host last w p s) true ≤ K s * (fixed G (run Even' false dealt host' last w p s) true + Ψ s) := by
  induction p generalizing s with
  | ret o => exact le_self_add.trans (le_mul_of_one_le_left' (one s))
  | draw q k ih =>
    refine (bind_true _ _).trans_le ((mean_mono q fun b _ => ih b s hs).trans_eq ?_)
    rw [mean_mul, mean_add_const]
    exact congrArg (fun t => K s * (t + Ψ s)) (bind_true _ _).symm
  | ask c k ih =>
    rw [run, run, if_pos (show false = true → _ by simp)]
    split_ifs with h
    · rw [fixed_bind, fixed_bind, bind_true, bind_true]
      exact step c s hs (h rfl) _ _ (fun _ => PMF.coe_le_one _ _) fun y hy => ih y.1 y.2 hy
    · exact (show (PMF.pure false) true = 0 by simp).trans_le zero_le
/-- A step that both games share and that does not raise the factor or the error. -/
theorem same_le {q : PMF β} {F F' K Ψ : β → ℝ≥0∞} {k ψ : ℝ≥0∞} (h : ∀ y ∈ q.support, F y ≤ K y * (F' y + Ψ y) ∧ K y ≤ k) (m : mean q Ψ ≤ ψ) :
    mean q F ≤ k * (mean q F' + ψ) := by
  refine (mean_mono q (g' := fun y => k * (F' y + Ψ y)) fun y hy => (h y hy).1.trans (mul_le_mul_left (h y hy).2 _)).trans ?_
  rw [mean_mul, mean_add]
  gcongr
theorem sum_set {α N : Type} [AddCommMonoid N] (f : α → N) {l : List α} {j : ℕ} {a : α} (h : l[j]? = some a) (b : α) :
    ((l.set j b).map f).sum + f a = (l.map f).sum + f b := by
  induction l generalizing j with
  | nil => cases h
  | cons x l ih =>
    cases j with
    | zero => cases h; simp only [List.set_cons_zero, List.map_cons, List.sum_cons]; abel
    | succ j => simp only [List.set_cons_succ, List.map_cons, List.sum_cons, add_assoc]; rw [ih h]
theorem fixed_sample (G : Bytes → Out) (q : PMF β) : fixed G (sample q : P β) = q := PMF.bind_pure q
end Ogive.Core
