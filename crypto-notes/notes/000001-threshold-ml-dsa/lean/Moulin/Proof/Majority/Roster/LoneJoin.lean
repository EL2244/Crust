import Common.Hops.Proof.Eval
import Common.OracleGames.Proof.RulePass
import Common.Tools.Prog
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import Moulin.Proof.Engine.Inner
import Moulin.Proof.Majority.Link.ComCoin
noncomputable section
namespace MoulinUnaided.Whole.KeyStore
open Classical Finset
open Common (Near)

theorem near_join {a b c x e x' e' : ℝ} (h : Near a b x e) (h' : Near b c x' e') (he : 0 ≤ e) (hx' : 0 ≤ x') (hc : 0 ≤ c + e') :
    Near a c (x + x') (e + e') := by
  unfold Near at *
  have h1 : √(b + e) ≤ √(c + (e + e')) + x' := by
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    have h2 : b ≤ (√(c + e') + x') ^ 2 := (Real.sqrt_le_iff.1 h').2
    have h3 : √(c + e') ≤ √(c + (e + e')) := Real.sqrt_le_sqrt (by linarith)
    have h4 := Real.sq_sqrt hc
    have h5 := Real.sq_sqrt (show 0 ≤ c + (e + e') by linarith)
    nlinarith [Real.sqrt_nonneg (c + e')]
  linarith
theorem near_of_le {a b e : ℝ} (h : a ≤ e + b) : Near a b 0 e := by
  unfold Near
  rw [add_zero]
  exact Real.sqrt_le_sqrt (by linarith)
theorem near_chain (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) {x : ℝ} (hx : 0 ≤ x) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n) (N : ℕ)
    (h : ∀ n < N, Near (f n) (f (n + 1)) x (e n)) : Near (f 0) (f N) (N * x) (∑ n ∈ range N, e n) := by
  induction N with
  | zero => simpa using near_of_le (a := f 0) (b := f 0) (e := 0) (by simp)
  | succ N ih =>
    rw [sum_range_succ, Nat.cast_succ, add_mul, one_mul]
    exact near_join (ih fun n hn => h n (Nat.lt_succ_of_lt hn)) (h N N.lt_succ_self) (sum_nonneg fun n _ => he n) hx
      (add_nonneg (hf _) (he _))
theorem join_numbers {w p₀ y x e x' e' : ℝ} {f g pl : ℕ → ℝ} {N : ℕ} (hf : ∀ n, 0 ≤ f n) (hp : ∀ n, 0 ≤ pl n) (h₀ : 0 ≤ p₀)
    (hy : 0 ≤ y) (hx : 0 ≤ x) (he : 0 ≤ e) (hx' : 0 ≤ x') (he' : 0 ≤ e') (a : w ≤ p₀ + f 0) (b : ∀ n < N, Near (f n) (g n) x e)
    (c : ∀ n < N, g n ≤ pl n + f (n + 1)) (d : Near (f N) y x' e') :
    Near w y (N * x + x') (p₀ + ∑ n ∈ range N, pl n + N * e + e') := by
  have s : 0 ≤ ∑ n ∈ range N, (e + pl n) := sum_nonneg fun n _ => add_nonneg he (hp n)
  have mid := near_chain f hf hx (fun n => e + pl n) (fun n => add_nonneg he (hp n)) N fun n hn => by
    simpa only [add_zero] using near_join (b n hn) (near_of_le (c n hn)) he le_rfl (add_nonneg (hf _) (hp n))
  have b2 := near_join (near_of_le a) (near_join mid d s hx' (add_nonneg hy he')) h₀ (by positivity) (add_nonneg hy (add_nonneg s he'))
  refine b2.mono (zero_add _).le (le_of_eq ?_)
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  ring
theorem learning_nonneg {x} : 0 ≤ Moulin.Engine.learning 64 LatticeCommit.p 6 142 x := abs_nonneg _
end MoulinUnaided.Whole.KeyStore
