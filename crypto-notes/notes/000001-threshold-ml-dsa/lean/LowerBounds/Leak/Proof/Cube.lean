import LowerBounds.Leak.Proof.Signs
/-! # Bounded differences over the signs of a challenge

`avgL l f c` is the mean of `f` over all ways to turn the signs of `c` at the places in `l`. A fair distribution gives `f`
and `avgL l f` the same sum. If turning the sign at `e` moves `f` by at most `2 d e`, then the mean of `exp f` is at most
`exp (mean f + ∑ (d e)²/2)` (McDiarmid's lemma). -/
noncomputable section
namespace LowerBounds.Leak
open Classical Finset Common
attribute [local irreducible] Ball
variable {ν : PMF Poly} {τ : ℕ}

theorem flip_comm (e f : Fin 256) (c : Poly) : flip e (flip f c) = flip f (flip e c) := by
  funext g
  by_cases h : e = f
  · rw [h]
  by_cases a : g = e
  · subst a; rw [flip_same, flip_ne h, flip_ne h, flip_same]
  by_cases b : g = f
  · subst b; rw [flip_same, flip_ne a, flip_ne a, flip_same]
  · rw [flip_ne a, flip_ne b, flip_ne b, flip_ne a]
theorem flip_of_zero {e : Fin 256} {c : Poly} (h : c e = 0) : flip e c = c := by
  funext g; by_cases a : g = e
  · subst a; rw [flip_same, h]; rfl
  · rw [flip_ne a]

/-- The mean of `f` over the signs at the places in the list. -/
def avgL : List (Fin 256) → (Poly → ℝ) → Poly → ℝ
  | [], f, c => f c
  | e :: l, f, c => (avgL l f c + avgL l f (flip e c)) / 2

theorem Ec_avgL (hν : Fair ν) (f : Poly → ℝ) : ∀ l, Ec ν τ (avgL l f) = Ec ν τ f
  | [] => rfl
  | e :: l => by
    have h : avgL (e :: l) f = fun c => 1 / 2 * (avgL l f c + avgL l f (flip e c)) := by
      funext c; rw [avgL]; ring
    rw [h, Ec_mul, Ec_add, Ec_flip hν e (avgL l f), Ec_avgL hν f l]; ring

theorem avgL_flip (e : Fin 256) (f : Poly → ℝ) : ∀ l c, avgL l f (flip e c) = avgL l (fun c => f (flip e c)) c
  | [], _ => rfl
  | e' :: l, c => by rw [avgL, avgL, flip_comm, avgL_flip e f l, avgL_flip e f l]

theorem avgL_lin (a b k : ℝ) (f g : Poly → ℝ) : ∀ l c,
    avgL l (fun c => a * f c + b * g c + k) c = a * avgL l f c + b * avgL l g c + k
  | [], _ => rfl
  | e :: l, c => by simp only [avgL, avgL_lin a b k f g l]; ring

theorem avgL_sum {ι : Type} (s : Finset ι) (f : ι → Poly → ℝ) : ∀ l c,
    avgL l (fun c => ∑ i ∈ s, f i c) c = ∑ i ∈ s, avgL l (f i) c
  | [], _ => rfl
  | e :: l, c => by simp only [avgL, avgL_sum s f l, ← sum_add_distrib, sum_div]

theorem avgL_inv {e : Fin 256} (f : Poly → ℝ) : ∀ l c, e ∈ l → avgL l f (flip e c) = avgL l f c
  | e' :: l, c, h => by
    by_cases a : e = e'
    · subst a; rw [avgL, avgL, flip_flip, add_comm]
    · have h' : e ∈ l := (List.mem_cons.1 h).resolve_left a
      rw [avgL, avgL, flip_comm, avgL_inv f l _ h', avgL_inv f l _ h']

section Orbit
variable {I : Poly → Prop} (hI : ∀ e c, I c → I (flip e c))
include hI

theorem avgL_mono {f g : Poly → ℝ} (h : ∀ c, I c → f c ≤ g c) : ∀ l c, I c → avgL l f c ≤ avgL l g c
  | [], c, hc => h c hc
  | e :: l, c, hc => by
    have := avgL_mono h l c hc
    have := avgL_mono h l _ (hI e c hc)
    rw [avgL, avgL]; linarith

/-- A lower bound on the mean over one sign is a lower bound on the mean over all signs. -/
theorem le_avgL {e : Fin 256} {f : Poly → ℝ} {k : ℝ} (h : ∀ c, I c → 2 * k ≤ f c + f (flip e c)) {l : List (Fin 256)}
    (he : e ∈ l) {c : Poly} (hc : I c) : k ≤ avgL l f c := by
  have h1 := avgL_mono hI (f := fun c => 0 * f c + 0 * f c + 2 * k) (g := fun c => 1 * f c + 1 * f (flip e c) + 0)
    (fun c hc => by linarith [h c hc]) l c hc
  rw [avgL_lin, avgL_lin, ← avgL_flip, avgL_inv f l c he] at h1
  linarith

theorem mcdiarmid {f : Poly → ℝ} {d : Fin 256 → ℝ} (h : ∀ e c, I c → f c - f (flip e c) ≤ 2 * d e) :
    ∀ l c, I c → avgL l (fun c => Real.exp (f c)) c ≤ Real.exp (avgL l f c + (l.map fun e => d e ^ 2 / 2).sum)
  | [], c, _ => by simp [avgL]
  | e :: l, c, hc => by
    have hd : ∀ c, I c → avgL l f c - avgL l f (flip e c) ≤ 2 * d e := fun c hc => by
      have h1 := avgL_mono hI (f := fun c => 1 * f c + -1 * f (flip e c) + 0) (g := fun c => 0 * f c + 0 * f c + 2 * d e)
        (fun c hc => by linarith [h e c hc]) l c hc
      rw [avgL_lin, avgL_lin, ← avgL_flip] at h1
      linarith
    have h1 := hd c hc
    have h2 := hd _ (hI e c hc)
    rw [flip_flip] at h2
    have h3 := mcdiarmid h l c hc
    have h4 := mcdiarmid h l _ (hI e c hc)
    rw [avgL, avgL, List.map_cons, List.sum_cons]
    set a := avgL l f c
    set b := avgL l f (flip e c)
    set D := (l.map fun e => d e ^ 2 / 2).sum
    have h5 := Real.cosh_le_exp_half_sq ((a - b) / 2)
    have h6 : ((a - b) / 2) ^ 2 ≤ d e ^ 2 := sq_le_sq' (by linarith) (by linarith)
    calc _ ≤ (Real.exp (a + D) + Real.exp (b + D)) / 2 := by linarith
      _ = Real.exp ((a + b) / 2 + D) * Real.cosh ((a - b) / 2) := by
        rw [Real.cosh_eq, mul_div_assoc', mul_add, ← Real.exp_add, ← Real.exp_add]; ring_nf
      _ ≤ Real.exp ((a + b) / 2 + D) * Real.exp (d e ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (h5.trans (Real.exp_le_exp.2 (by linarith))) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; ring_nf
end Orbit

end LowerBounds.Leak
