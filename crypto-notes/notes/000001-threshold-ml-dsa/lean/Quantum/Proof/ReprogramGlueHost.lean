import Quantum.Proof.ReprogramPlan
import Quantum.Proof.ReprogramCellsSim
import Common.Prog
import Common.Oracle
/-! # Chances and masses of ReprogramMany as means under hosts -/
noncomputable section
namespace Quantum.Reset
open Classical Common Function
open scoped ENNReal
variable {Q X D Y α β σ : Type} {R : Q → Type}

variable (h : (x : Q) → σ → PMF (R x × σ)) (s : σ) (φ : α × σ → ℝ≥0∞)
theorem mean_ret' (a : α) : mean h (.ret a) s φ = φ (a, s) := tsum_pure _ _
theorem mean_draw' (p : PMF β) (k : β → Prog Q R α) : mean h (.draw p k) s φ = ∑' b, p b * mean h (k b) s φ := tsum_bind _ _ _
theorem mean_ask' (x : Q) (k : R x → Prog Q R α) : mean h (.ask x k) s φ = ∑' r, h x s r * mean h (k r.1) r.2 φ :=
  tsum_bind _ _ _
variable [Fintype Y] [Nonempty Y]
/-- The game of world b, which also sums top over the calls of set. -/
def game (b : Bool) : (x : ReprogramMany.Call X D) → (X → Option Y) × ℝ≥0∞ → PMF (x.Reply Y × (X → Option Y) × ℝ≥0∞)
  | .ask x, s => match s.1 x with
    | some y => .pure (y, s)
    | none => (unif Y).map fun y => (y, update s.1 x (some y), s.2)
  | .set p, s => p.map fun z => (z, (fun x => if b ∧ x ∈ z.1 then none else s.1 x), s.2 + top p)
theorem law_mean (b : Bool) (P : ReprogramMany.Player X D Y α) (T c) (φ : α → ℝ≥0∞) :
    ∑' a, ReprogramMany.law b P T a * φ a = mean (game b) P (T, c) fun y => φ y.1 := by
  induction P generalizing T c with
  | ret a => rw [mean_ret']; exact tsum_pure _ _
  | draw p k ih => rw [mean_draw', ReprogramMany.law, tsum_bind]; exact tsum_congr fun x => by rw [ih]
  | ask x k ih =>
    rw [mean_ask']
    cases x with
    | ask x =>
      cases e : T x with
      | some y => simp only [ReprogramMany.law, game, e]; rw [tsum_pure, ih]
      | none => simp only [ReprogramMany.law, game, e]; rw [tsum_bind, tsum_map]; exact tsum_congr fun x => by rw [ih]
    | set p => simp only [ReprogramMany.law, game]; rw [tsum_bind, tsum_map]; exact tsum_congr fun x => by rw [ih]
theorem tsum_add_const (p : PMF β) (f : β → ℝ≥0∞) (c) : ∑' b, p b * (f b + c) = ∑' b, p b * f b + c := by
  simp only [mul_add]; rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, p.tsum_coe, one_mul]
theorem masses_mean (P : ReprogramMany.Player X D Y α) (T c) :
    masses P T + c = mean (game false) P (T, c) fun y => y.2.2 := by
  induction P generalizing T c with
  | ret a => rw [mean_ret']; exact zero_add _
  | draw p k ih => rw [mean_draw', masses, ← tsum_add_const]; exact tsum_congr fun x => by rw [ih]
  | ask x k ih =>
    rw [mean_ask']
    cases x with
    | ask x =>
      cases e : T x with
      | some y => simp only [masses, game, e]; rw [tsum_pure, ih]
      | none => simp only [masses, game, e]; rw [tsum_map, ← tsum_add_const]; exact tsum_congr fun x => by rw [ih]
    | set p =>
      simp only [masses, game]
      rw [tsum_map, add_comm (top p), add_assoc, add_comm (top p), ← tsum_add_const]
      exact tsum_congr fun x => by rw [ih]; simp
theorem hit_mean (b : Bool) (P : ReprogramMany.Player X D Y α) (E : α → Bool) :
    hit b P E = mean (game b) P (fun _ => none, 0) fun y => if E y.1 then 1 else 0 := law_mean b P _ 0 _
theorem masses_mean_zero (P : ReprogramMany.Player X D Y α) :
    masses P (fun _ => none) = mean (game false) P (fun _ => none, 0) fun y => y.2.2 := by
  rw [← masses_mean, add_zero]
theorem hit_id (b : Bool) (P : ReprogramMany.Player X D Y Bool) : hit b P id = ReprogramMany.law b P (fun _ => none) true := by
  rw [hit, tsum_fintype]; simp
end Quantum.Reset
