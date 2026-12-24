import Model.Sign.NonceMoments
import Model.Sign.RealReject
set_option linter.unusedSectionVars false
namespace Sig.Nonce
open Lean.Grind Real Exp NP
open Had (Hmix Hmix_hadamard)
open Noise (mul_le_mul4 mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

noncomputable def κ : ℝ := 1 + 6 / 10 ^ 8
noncomputable def Cc : ℝ := 13 / 10 ^ 11

structure MgfFacts : Prop where
  le : ∀ τ, mgf τ ≤ exp (κ * uOf τ)
  near : ∀ τ, uOf τ ≤ 1 / 100 →
    exp (uOf τ) * (1 - Cc * (uOf τ * uOf τ)) ≤ mgf τ ∧ mgf τ ≤ exp (uOf τ) * (1 + Cc * (uOf τ * uOf τ))

theorem mgfFacts : MgfFacts := ⟨mgf_le, mgf_near⟩

noncomputable def lin (n : Nat) (a : Nat → ℝ) (x : Nat → Int) : ℝ := sumTo n (fun k => a k * (x k : ℝ))

noncomputable def prodF : Nat → (Nat → ℝ) → ℝ
  | 0, _ => 1
  | n + 1, f => f 0 * prodF n (fun i => f (i + 1))

theorem mgf_prod (n : Nat) (τ : Nat → ℝ) :
    expPow enR n (fun e => exp (lin n τ (e.getD · 0))) = prodF n (fun l => mgf (τ l)) := by
  induction n generalizing τ with
  | zero => show exp (lin 0 τ _) = 1; rw [lin, sumTo_zero, exp_zero]
  | succ n ih =>
    show enR (fun x => expPow enR n (fun l => exp (lin (n + 1) τ ((x :: l).getD · 0)))) = mgf (τ 0) * _
    have e : (fun x : Int => expPow enR n (fun l => exp (lin (n + 1) τ ((x :: l).getD · 0))))
        = fun x : Int => prodF n (fun l => mgf (τ (l + 1))) * exp (τ 0 * (x : ℝ)) := by
      funext x
      rw [← ih (fun i => τ (i + 1)), CommSemiring.mul_comm, ← (mean_en.pow n).smul]
      congr 1; funext l
      rw [← exp_add, lin, sumTo_succ']; rfl
    rw [e, mean_en.smul, CommSemiring.mul_comm]; rfl

theorem prodF_le_exp (n : Nat) (f g : Nat → ℝ) (h : ∀ l, l < n → 0 ≤ f l ∧ f l ≤ exp (g l)) :
    0 ≤ prodF n f ∧ prodF n f ≤ exp (sumTo n g) := by
  induction n generalizing f g with
  | zero => rw [sumTo_zero, exp_zero]; unfold prodF; grind
  | succ n ih =>
    have a := ih (fun i => f (i + 1)) (fun i => g (i + 1)) (fun l hl => h _ (by omega))
    have b := h 0 (by omega)
    rw [sumTo_succ', exp_add]
    exact ⟨mul_nonneg' b.1 a.1, mul_le_mul4 b.1 b.2 a.1 a.2⟩

theorem mgf_pos (τ : ℝ) : 0 ≤ mgf τ := by
  have := mean_en.mono (fun _ => 0) (fun x => exp (τ * (x : ℝ))) (fun x => Std.le_of_lt (exp_pos _))
  rwa [mean_en.const] at this

theorem sq_nonneg' (a : ℝ) : 0 ≤ a * a := by
  have := OrderedRing.sq_nonneg (a := a); rwa [Semiring.pow_two] at this

theorem term_le_sum (n : Nat) (f : Nat → ℝ) (h : ∀ l, l < n → 0 ≤ f l) {k : Nat} (hk : k < n) : f k ≤ sumTo n f := by
  have := sumTo_le (n := n) (f := fun l => if l = k then f k else 0) (g := f) (fun l hl => by
    split
    · next e => rw [e]; exact Std.le_refl _
    · exact h l hl)
  rwa [sumTo_single n k _ hk (fun l _ hl => if_neg hl), if_pos rfl] at this

noncomputable def tauOf (a : Nat → ℝ) (o : Nat → Int) (l : Nat) : ℝ :=
  sumTo 11264 (fun k => a k * (o k : ℝ) * ((Hmix k l : Int) : ℝ))

theorem lin_block (a : Nat → ℝ) (o e : Nat → Int) : lin 11264 a (xBlock o e) = lin 11264 (tauOf a o) e := by
  unfold lin tauOf
  rw [sumTo_congr (g := fun k => sumTo 11264 (fun l => a k * (o k : ℝ) * ((Hmix k l : Int) : ℝ) * (e l : ℝ)))
    (fun k _ => by
      rw [xBlock, xMixed, Ring.intCast_mul, intCast_sumTo, ← sumTo_mul_left, ← sumTo_mul_left]
      exact sumTo_congr (fun l _ => by rw [Ring.intCast_mul]; grind)), sumTo_comm]
  exact sumTo_congr (fun l _ => sumTo_mul_right _ _ _)

noncomputable def UOf (a : Nat → ℝ) : ℝ := 236216914560 * sumTo 11264 (fun k => a k * a k)

theorem sum_uOf (a : Nat → ℝ) (o : Nat → Int) (ho : ∀ k, k < 11264 → IsSign (o k)) :
    sumTo 11264 (fun l => uOf (tauOf a o l)) = UOf a := by
  have h1 : sumTo 11264 (fun l => tauOf a o l * tauOf a o l) = sumTo 11264 (fun k => sumTo 11264 (fun k' =>
      a k * (o k : ℝ) * (a k' * (o k' : ℝ)) * ((sumTo 11264 (fun l => Hmix k l * Hmix k' l) : Int) : ℝ))) := by
    rw [sumTo_congr (g := fun l => sumTo 11264 (fun k => sumTo 11264 (fun k' =>
        a k * (o k : ℝ) * (a k' * (o k' : ℝ)) * ((Hmix k l * Hmix k' l : Int) : ℝ)))) (fun l _ => by
      rw [tauOf, ← sumTo_mul_right]
      apply sumTo_congr; intro k _
      rw [← sumTo_mul_left]
      exact sumTo_congr (fun k' _ => by rw [Ring.intCast_mul]; grind)), sumTo_comm]
    apply sumTo_congr; intro k _
    rw [sumTo_comm]
    exact sumTo_congr (fun k' _ => by rw [intCast_sumTo, sumTo_mul_left])
  have h2 : sumTo 11264 (fun l => tauOf a o l * tauOf a o l) = 11264 * sumTo 11264 (fun k => a k * a k) := by
    rw [h1, ← sumTo_mul_left]
    apply sumTo_congr; intro k hk
    rw [sumTo_single _ k _ hk (fun k' hk' hne => by
      rw [← isum_eq_sumTo, (Hmix_hadamard k k' hk hk').2, if_neg (by omega), Ring.intCast_zero]; grind),
      ← isum_eq_sumTo, (Hmix_hadamard k k hk hk).2, if_pos rfl, Ring.intCast_ofNat]
    rcases ho k hk with e | e <;> rw [e]
    · rw [Ring.intCast_one]; grind
    · rw [Ring.intCast_neg_one]; grind
  rw [sumTo_congr (g := fun l => 167767695 / 8 * (tauOf a o l * tauOf a o l)) (fun l _ => by unfold uOf; grind),
    sumTo_mul_left, h2, UOf]
  grind

theorem block_eq (a : Nat → ℝ) : blockR (fun x => exp (lin 11264 a x))
    = expPow sgnR 11264 (fun o => prodF 11264 (fun l => mgf (tauOf a (o.getD · 0) l))) := by
  unfold blockR
  rw [signs_comm (mean_en.pow 11264).toLinExp]
  congr 1; funext o
  rw [← mgf_prod]
  congr 1; funext e
  exact congrArg exp (lin_block _ _ _)

theorem signs_getD {o : List Int} (hl : o.length = 11264) (hs : ∀ x ∈ o, IsSign x) :
    ∀ k, k < 11264 → IsSign (o.getD k 0) := fun k hk => by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  exact hs _ (List.getElem_mem _)

variable (h : MgfFacts)
include h

theorem block_mgf_le (a : Nat → ℝ) : blockR (fun x => exp (lin 11264 a x)) ≤ exp (κ * UOf a) := by
  rw [block_eq, ← (mean_sgn.pow 11264).const (exp (κ * UOf a))]
  apply expPow_mono_supp IsSign sgnR_mono; intro o hl hs
  have := (prodF_le_exp 11264 _ (fun l => κ * uOf (tauOf a (o.getD · 0) l)) (fun l _ => ⟨mgf_pos _, h.le _⟩)).2
  rwa [sumTo_mul_left, sum_uOf a _ (signs_getD hl hs)] at this

end Sig.Nonce
