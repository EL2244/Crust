import Common.Tools.Given
import Common.Tools.Renyi
/-! # Many adaptive swaps

Two hosts answer a program's calls. They agree on the calls that `o` does not mark, and on each marked call their
answers lie within `ε` in distance, within the factor `k`, or within Rényi divergence `r`. A program that makes at most
`N` marked calls then sees outputs within `N ε`, `k^N` or `r^N`. An invariant on states, which the first host keeps,
restricts the states at which the bound is needed. -/
noncomputable section
namespace Common
open Classical Finset Function
open scoped ENNReal
variable {Q α σ : Type} {R : Q → Type} {h h' : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} {Inv : σ → Prop}

theorem lawWith_ret (h : (x : Q) → σ → PMF (R x × σ)) (a : α) (s : σ) : lawWith h (.ret a) s = .pure (a, s) := rfl
theorem lawWith_draw (h : (x : Q) → σ → PMF (R x × σ)) {β : Type} (d : PMF β) (k : β → Prog Q R α) (s : σ) :
    lawWith h (.draw d k) s = d.bind fun b => lawWith h (k b) s := rfl
theorem lawWith_ask (h : (x : Q) → σ → PMF (R x × σ)) (x : Q) (k : R x → Prog Q R α) (s : σ) :
    lawWith h (.ask x k) s = (h x s).bind fun r => lawWith h (k r.1) r.2 := rfl
/-- The first host keeps the invariant along the whole run. -/
theorem lawWith_keeps (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α) :
    ∀ s, Inv s → ∀ r ∈ (lawWith h p s).support, Inv r.2 := by
  induction p with
  | ret a => intro s i r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact i
  | draw d k ih => intro s i r hr; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b s i r hb
  | ask x k ih =>
    intro s i r hr; obtain ⟨y, hy, hb⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih _ _ (keep x s i y hy) r hb

variable (keep : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (same : ∀ x s, Inv s → ¬ o x → h x s = h' x s)
include keep same

theorem excess_lawWith {ε : ℝ≥0∞} (hε : ∀ x s, Inv s → o x → excess (h x s) (h' x s) ≤ ε) (p : Prog Q R α) :
    ∀ N s, Law.Calls o p N → Inv s → excess (lawWith h p s) (lawWith h' p s) ≤ N * ε := by
  induction p with
  | ret a => intro N s _ _; simp [lawWith_ret]
  | draw d k ih =>
    intro N s c i
    rw [lawWith_draw, lawWith_draw]
    simpa using excess_bind_le_add d d fun b hb => ih b N s (c b hb) i
  | ask x k ih =>
    intro N s c i
    rw [lawWith_ask, lawWith_ask]
    by_cases m : o x
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := c.1; simp [m] at this; omega⟩
      refine (excess_bind_le_add _ _ fun r hr => ih r.1 n r.2 (by simpa [m] using c.2 r.1) (keep x s i r hr)).trans ?_
      rw [Nat.cast_succ, add_mul, one_mul, add_comm]; gcongr; exact hε x s i m
    · rw [same x s i m]
      simpa using excess_bind_le_add (h' x s) (h' x s) fun r hr =>
        ih r.1 N r.2 (by simpa [m] using c.2 r.1) (keep x s i r (same x s i m ▸ hr))
theorem statDist_lawWith {ε : ℝ} (e : 0 ≤ ε) (hε : ∀ x s, Inv s → o x → statDist (h x s) (h' x s) ≤ ε) (p : Prog Q R α)
    (N : ℕ) (s : σ) (c : Law.Calls o p N) (i : Inv s) : statDist (lawWith h p s) (lawWith h' p s) ≤ N * ε := by
  rw [statDist_le_iff (by positivity), ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  exact excess_lawWith keep same (fun x s i m => excess_le_ofReal (hε x s i m)) p N s c i
theorem ratioLe_lawWith {k : ℝ≥0∞} (k1 : 1 ≤ k) (hk : ∀ x s, Inv s → o x → RatioLe k (h x s) (h' x s)) (p : Prog Q R α) :
    ∀ N s, Law.Calls o p N → Inv s → RatioLe (k ^ N) (lawWith h p s) (lawWith h' p s) := by
  induction p with
  | ret a => intro N s _ _; exact RatioLe.of_eq rfl (one_le_pow₀ k1)
  | draw d k ih =>
    intro N s c i
    rw [lawWith_draw, lawWith_draw]
    exact RatioLe.bind_right d fun b hb => ih b N s (c b hb) i
  | ask x f ih =>
    intro N s c i
    rw [lawWith_ask, lawWith_ask]
    by_cases m : o x
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := c.1; simp [m] at this; omega⟩
      rw [pow_succ']
      exact (hk x s i m).bind fun r hr => ih r.1 n r.2 (by simpa [m] using c.2 r.1) (keep x s i r hr)
    · rw [same x s i m]
      exact RatioLe.bind_right _ fun r hr => ih r.1 N r.2 (by simpa [m] using c.2 r.1) (keep x s i r (same x s i m ▸ hr))
theorem renyi_lawWith {a : ℝ} (ha : 1 < a) {r : ℝ≥0∞} (r1 : 1 ≤ r)
    (hr : ∀ x s, Inv s → o x → renyi a (h x s) (h' x s) ≤ r) (p : Prog Q R α) :
    ∀ N s, Law.Calls o p N → Inv s → renyi a (lawWith h p s) (lawWith h' p s) ≤ r ^ N := by
  induction p with
  | ret a' => intro N s _ _; rw [lawWith_ret, lawWith_ret, renyi_self ha]; exact one_le_pow₀ r1
  | draw d k ih =>
    intro N s c i
    rw [lawWith_draw, lawWith_draw]
    exact renyi_bind_right ha d fun b hb => ih b N s (c b hb) i
  | ask x f ih =>
    intro N s c i
    rw [lawWith_ask, lawWith_ask]
    by_cases m : o x
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := c.1; simp [m] at this; omega⟩
      rw [pow_succ']
      exact (renyi_bind_le_mul ha _ _ fun y hy => ih y.1 n y.2 (by simpa [m] using c.2 y.1) (keep x s i y hy)).trans
        (by gcongr; exact hr x s i m)
    · rw [same x s i m]
      exact renyi_bind_right ha _ fun y hy => ih y.1 N y.2 (by simpa [m] using c.2 y.1) (keep x s i y (same x s i m ▸ hy))
end Common
