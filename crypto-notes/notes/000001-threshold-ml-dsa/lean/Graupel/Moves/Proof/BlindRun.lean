import Common.Hops.Proof.On
import Common.Tools.Renyi
/-! # Swaps that the state counts: a chain rule for Rényi sums along a run, and the step to a ratio with an error -/
noncomputable section
namespace Graupel.Reshare.Moves.Blind
open Classical Function Common Common.Hop Real
open scoped ENNReal
variable {I Q Z α β σ : Type} {R : Q → Type} {V : Z → Type}

theorem fixed_leaves (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) : ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b m; rwa [(PMF.mem_support_pure_iff _ _).1 m]
  | draw d k ih => intro b m; obtain ⟨c, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m; exact ih c (h c) b m
  | ask z k ih => exact ih _ (h _)
variable {h h' : (x : Q) → σ → Prog Z V (R x × σ)} {bad : Q → Bool} {Inv : σ → Prop} {left : σ → ℕ} {a : ℝ} {ρ : ℝ≥0∞}
/-- An answer that makes c swaps costs ρ ^ c and lowers the count of swaps that are left by c. -/
def Swaps (h h' : (x : Q) → σ → Prog Z V (R x × σ)) (bad : Q → Bool) (Inv : σ → Prop) (left : σ → ℕ) (a : ℝ) (ρ : ℝ≥0∞) : Prop :=
  ∀ x s, ¬ bad x → Inv s → ∃ c, (∀ g, renyi a (fixed g (h x s)) (fixed g (h' x s)) ≤ ρ ^ c) ∧
    Leaves (fun r => Inv r.2 ∧ left r.2 + c ≤ left s) (h x s)
theorem renyi_serve (ha : 1 < a) (r1 : 1 ≤ ρ) (step : Swaps h h' bad Inv left a ρ) (g) (l : α → σ → Prog Z V β) (p : Prog Q R α) :
    ∀ s, p.Calls bad 0 → Inv s → renyi a (fixed g (p.serve h s >>= fun r => l r.1 r.2))
      (fixed g (p.serve h' s >>= fun r => l r.1 r.2)) ≤ ρ ^ left s := by
  induction p with
  | ret b => exact fun s _ _ => (renyi_self ha _).trans_le (one_le_pow₀ r1)
  | draw d k ih => exact fun s c i => renyi_bind_right ha d fun b _ => ih b s (c b) i
  | ask x k ih =>
    intro s c i
    obtain ⟨n, cost, keep⟩ := step x s (fun b => by simpa [b] using c.1) i
    have e (h : (x : Q) → σ → Prog Z V (R x × σ)) : fixed g ((Prog.ask x k).serve h s >>= fun r => l r.1 r.2) =
        (fixed g (h x s)).bind fun r => fixed g ((k r.1).serve h r.2 >>= fun r => l r.1 r.2) :=
      (congrArg (fixed g) (Law.bind_assoc (h x s) _ _)).trans (fixed_bind ..)
    obtain ⟨y, m⟩ := (fixed g (h x s)).support_nonempty
    have room := (fixed_leaves g keep y m).2
    rw [e, e, ← Nat.add_sub_cancel' (show n ≤ left s by omega), pow_add]
    refine (renyi_bind_le_mul ha _ _ fun r m => ?_).trans (mul_le_mul_left (cost g) _)
    have u := fixed_leaves g keep r m
    exact (ih r.1 r.2 (by simpa using c.2 r.1) u.1).trans (pow_le_pow_right₀ r1 (by omega))
/-- A Rényi sum of at most ε k ^ n at the order n + 1 bounds each mass by the factor k and the error ε. -/
theorem le_of_renyi {p q : PMF β} {n : ℕ} (n0 : 0 < n) {k ε : ℝ} (k0 : 0 < k) (e0 : 0 < ε)
    (b : renyi (n + 1) p q ≤ .ofReal (ε * k ^ n)) (x : β) : p x ≤ .ofReal k * q x + .ofReal ε := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have := toReal_apply_le_renyi (by linarith) (by positivity) b x
  have q0 : 0 ≤ (q x).toReal := ENNReal.toReal_nonneg
  have w : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  have y := geom_mean_le_arith_mean2_weighted (w₁ := 1 / (n + 1)) (w₂ := 1 - 1 / (n + 1)) (p₁ := ε) (p₂ := k * (q x).toReal)
    (by positivity) (by linarith) e0.le (by positivity) (by ring)
  rw [mul_rpow e0.le (by positivity), ← rpow_natCast, ← rpow_mul k0.le,
    show n * (1 / ((n : ℝ) + 1)) = 1 - 1 / (n + 1) by field_simp; ring, mul_assoc, ← mul_rpow k0.le q0] at this
  rw [← ENNReal.ofReal_toReal (p.apply_ne_top x), ← ENNReal.ofReal_toReal (q.apply_ne_top x), ← ENNReal.ofReal_mul k0.le,
    ← ENNReal.ofReal_add (by positivity) e0.le]
  refine ENNReal.ofReal_le_ofReal ((this.trans y).trans ?_)
  have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  nlinarith [mul_nonneg k0.le q0]
/-- The same for the chance in two games that differ in their hosts alone. -/
theorem chance_le_swaps [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {n N : ℕ} (n0 : 0 < n) (r1 : 1 ≤ ρ)
    (step : Swaps h h' bad Inv left (n + 1) ρ) {f : Prog Z V (I × σ)} (first : Leaves (fun y => Inv y.2 ∧ left y.2 ≤ N) f)
    {k ε : ℝ} (k0 : 0 < k) (e0 : 0 < ε) (b : ρ ^ N ≤ .ofReal (ε * k ^ n)) (l : α → σ → Prog Z V Bool) (A : I → Prog Q R α)
    (c : ∀ i, (A i).Calls bad 0) : (Game.on ν f h l).chance A ≤ k * (Game.on ν f h' l).chance A + ε := by
  have ha : (1 : ℝ) < n + 1 := by simpa using n0
  have := lazy_le ν (play f h l A) (play f h' l A) (pure false) (.ofReal k) (.ofReal ε) fun g => by
    refine (le_of_renyi n0 k0 e0 ?_ true).trans (add_le_add le_self_add le_rfl)
    rw [play, play, fixed_bind, fixed_bind]
    refine (renyi_bind_right ha _ fun y m => ?_).trans b
    have u := fixed_leaves g first y m
    exact (renyi_serve ha r1 step g l _ _ (c _) u.1).trans (pow_le_pow_right₀ r1 u.2)
  rw [chance_on, chance_on, ← ENNReal.toReal_ofReal k0.le, ← ENNReal.toReal_ofReal e0.le]
  exact toReal_le_mul_add (PMF.apply_ne_top _ _) ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top (by simpa [lazy_pure] using this)
end Graupel.Reshare.Moves.Blind
