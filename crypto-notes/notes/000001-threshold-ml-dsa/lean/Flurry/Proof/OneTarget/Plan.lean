import Flurry.Statement.OneTarget
import Flurry.Proof.StrongTop
import Flurry.Proof.SetupPlan
/-! # One target for all keys: the steps, and the bound from them -/
noncomputable section
open Common
namespace Flurry.OneTarget
open Classical Finset Function Strong Setup
open scoped ENNReal
variable {G : Setting} {w : ℕ}

/-- One key turns uniform. On a true key the machine refuses no call, and on an ideal key a refusal loses. -/
def Leaks : Prop := ∀ (G : Setting) eS a1 a2, G.Fit eS → G.Keeps a1 a2 → ∀ (E : Event G) (𝒜 : Attacker G) τ,
  (alone (mixed · τ) (won E) 𝒜).toReal ≤ (G.machine a1 a2).chance True (toLeak E 𝒜 τ) ∧
  (∀ A t, Law.Calls (idle G.N) (toLeak E 𝒜 τ A t) 0) ∧
  (G.machine a1 a2).chance False (toLeak E 𝒜 τ) ≤ (alone (mixed · (τ + 1)) (won E) 𝒜).toReal
/-- All keys are uniform: equal public keys, the planted keys and the solution. -/
def Ends : Prop := ∀ (G : Setting) (w : ℕ) (𝒜 : Player G (Many G w)), #G.C < G.T → 0 < G.P →
  (alone (mixed · G.U) (won Past) (wrap 𝒜)).toReal ≤ World.rom.stmsis65 (toSis 𝒜) + G.U / 2 ^ 190 + G.U ^ 3 / 2 ^ 15357

/-- A chain of steps with a factor. -/
theorem telescope {P x : ℕ → ℝ} {a b : ℝ} (a0 : 0 ≤ a) (b0 : 0 ≤ b) (h : ∀ τ, P τ ≤ a * (x τ + b * P (τ + 1))) (n : ℕ) :
    P 0 ≤ ∑ τ ∈ range n, (a * b) ^ τ * a * x τ + (a * b) ^ n * P n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := mul_le_mul_of_nonneg_left (h n) (pow_nonneg (mul_nonneg a0 b0) n)
    rw [sum_range_succ, pow_succ]; linarith
theorem tail (hL : Leaks) (hB : Bridge) (hN : Ends) {eS : ℝ} {W : Widths} (fit : G.Fit eS) (hW : W.Fit G)
    (𝒜 : Player G (Many G w)) : (alone trueKey (won Past) (wrap 𝒜)).toReal ≤ keyTerms W 𝒜 := by
  have r0 (v) : 0 ≤ rounding v := (Real.exp_pos _).le
  have e : trueKey = (mixed · 0) := by funext A i r s; simp only [trueKey, mixed, Nat.not_lt_zero, if_false]
  have t := telescope (P := fun τ => (alone (mixed · τ) (won Past) (wrap 𝒜)).toReal)
    (x := fun τ => mlweG W.σ1 W.σ2 (toKey W.a1 W.a2 W.σ1 W.σ2 Past (wrap 𝒜) τ)) (r0 (W.cap + 1)) (r0 W.cap) (fun τ => by
      obtain ⟨l1, l2, l3⟩ := hL G eS _ _ fit hW.1 Past (wrap 𝒜) τ
      exact l1.trans ((hB _ hW.1.1 _ _ hW.2.1 _ _ hW.2.2 _ l2).trans (mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (mul_le_mul_of_nonneg_left l3 (r0 _))) (r0 _)))) G.U
  rw [e]
  exact t.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hN G w 𝒜 fit.few.1 fit.small.2)
    (pow_nonneg (mul_nonneg (r0 _) (r0 _)) _)))
theorem idealBound_of (s : Top.Steps) (hL : Leaks) (hB : Bridge) (hN : Ends) : IdealBound :=
  fun _ _ _ fit hW _ 𝒜 _ _ _ _ hs hr => (split 𝒜).trans (add_le_add le_rfl (Top.chain (wrap 𝒜) s.split s.collides s.pairs
    s.rebases s.tags s.guards s.dealing s.masking s.veils s.unread s.redraws s.factors s.laws s.stores s.sets s.pools s.deferral
    s.smoothed s.wide Past fit (sends_wrap hs) (Top.resists (obeys_wrap hs hr) ..) (tail hL hB hN fit hW 𝒜)))
theorem unforgeable_of (hF : Forges) (hS : Stricts) (hH : Hybrids) (hI : Ideals) (hC : Counts) (hB : IdealBound) :
    Unforgeable := by
  intro G eS W fit hW I _ K S qI ap bd w 𝒜 qS qD v r mv hr
  obtain ⟨c1, c2⟩ := hC G I K S qI w 𝒜 qS qD v r (by have := fit.few; omega) bd mv hr
  have := hF G I K S qI w 𝒜 fit.few.1 ap bd; have := hS G I K S qI w 𝒜 ap bd; have := hH G I K S qI w 𝒜 bd
  have := le_hashing (p := hybrid S 𝒜 fun _ => True) ENNReal.toReal_nonneg (hI G I K S qI w 𝒜 qS qD v r (by have := fit.few; omega) bd mv hr)
    (hB G eS W fit hW w _ _ _ _ _ c1 c2)
  simp only [bound, sum_add_distrib, sum_const, nsmul_eq_mul]; linarith
theorem adversaries_of (h : Unforgeable) : Adversaries := fun G eS W fit hW I _ K S qI ap bd w qS qD v q =>
  ⟨fun 𝒜 mv c => h G eS W fit hW I K S qI ap bd w 𝒜 qS qD v _ mv ((Hop.rulesMeet _ _ _ _ _).1 𝒜 q c),
    fun 𝒜 d n c mv => h G eS W fit hW I K S qI ap bd w _ qS qD v _ mv ((Hop.rulesMeet _ _ _ _ _).2 𝒜 q d n c)⟩
end Flurry.OneTarget
