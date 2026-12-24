import Common.OracleGames.Statement.HidePlain
import Common.Prog
import Common.Dist
import Common.Tools.Mean

/-!
# An adversary with draws may be taken with none

Two games run one program p against handlers of their own, each from a law on its first state, and pay a value of at
most 1 at the end. le_of_pure says that a bound between the two values that holds for every program that fixes each
draw of p to a value of its support holds for p itself. Such a program makes no draw and keeps each bound on calls. So a
proof that compares two games with tables drawn ahead may take the adversary as a function of its view.
-/

noncomputable section
namespace Common.Join
open Function
open scoped ENNReal Classical

variable {Q α σ σ' ι : Type} {R : Q → Type}

/-- The second program is the first with each draw fixed to a value of its support. -/
def Resolves : Prog Q R α → Prog Q R α → Prop
  | .ret a, p' => p' = .ret a
  | .draw p k, p' => ∃ b ∈ p.support, Resolves (k b) p'
  | .ask x k, p' => ∃ k', p' = .ask x k' ∧ ∀ r, Resolves (k r) (k' r)

theorem Resolves.plain {p p' : Prog Q R α} (h : Resolves p p') : p'.Plain := by
  induction p generalizing p' with
  | ret a => cases h; trivial
  | draw p k ih => obtain ⟨b, -, hb⟩ := h; exact ih b hb
  | ask x k ih => obtain ⟨k', rfl, hk⟩ := h; exact fun r => ih r (hk r)

theorem value_le_one {h : (x : Q) → σ → PMF (R x × σ)} {g : α → σ → ℝ≥0∞} (hg : ∀ a s, g a s ≤ 1) (p : Prog Q R α)
    (s : σ) : value h g p s ≤ 1 := by
  induction p generalizing s with
  | ret a => exact hg a s
  | draw p k ih => exact mean_le _ fun b _ => ih b s
  | ask x k ih => exact mean_le _ fun r _ => ih r.1 r.2

/-- The value from weights μ on the first state. -/
def weighted (h : (x : Q) → σ → PMF (R x × σ)) (g : α → σ → ℝ≥0∞) (μ : σ → ℝ≥0∞) (p : Prog Q R α) : ℝ≥0∞ :=
  ∑' s, μ s * value h g p s

section One
variable {h : (x : Q) → σ → PMF (R x × σ)} {g : α → σ → ℝ≥0∞} {μ : σ → ℝ≥0∞}

theorem weighted_le (hg : ∀ a s, g a s ≤ 1) (p : Prog Q R α) : weighted h g μ p ≤ ∑' s, μ s :=
  ENNReal.tsum_le_tsum fun s => mul_le_of_le_one_right' (value_le_one hg p s)

theorem weighted_draw {β : Type} (p : PMF β) (k : β → Prog Q R α) :
    weighted h g μ (.draw p k) = mean p fun b => weighted h g μ (k b) := by
  simp only [weighted, value, mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  simp only [mul_left_comm]

/-- The weights on the states after the call x gave the answer r. -/
def after (h : (x : Q) → σ → PMF (R x × σ)) (μ : σ → ℝ≥0∞) (x : Q) (r : R x) (s' : σ) : ℝ≥0∞ :=
  ∑' s, μ s * h x s (r, s')

theorem weighted_ask (x : Q) (k : R x → Prog Q R α) :
    weighted h g μ (.ask x k) = ∑' r, weighted h g (after h μ x r) (k r) := by
  simp only [weighted, value, mean, after, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm, ENNReal.tsum_prod']
  simp only [mul_assoc]

theorem after_le (x : Q) (r : R x) : ∑' s', after h μ x r s' ≤ ∑' s, μ s := by
  simp only [after]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun s => ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_of_le_one_right' ?_
  rw [← (h x s).tsum_coe]
  exact ENNReal.tsum_comp_le_tsum_of_injective (Prod.mk_right_injective r) (h x s)

end One

/-- Some value of a law's support is at least as good as the mean for a difference of two bounded functions. -/
theorem exists_ge_mean {β : Type} (p : PMF β) (u v : β → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ⊤) (hu : ∀ b, u b ≤ c)
    (hv : ∀ b, v b ≤ c) : ∃ b ∈ p.support, mean p u + v b ≤ u b + mean p v := by
  by_contra hall
  push Not at hall
  obtain ⟨b0, hb0⟩ := p.support_nonempty
  have hu' : mean p u ≠ ⊤ := ne_top_of_le_ne_top hc (mean_le _ fun b _ => hu b)
  have hv' : mean p v ≠ ⊤ := ne_top_of_le_ne_top hc (mean_le _ fun b _ => hv b)
  have e1 : mean p (fun b => u b + mean p v) = mean p u + mean p v := by rw [mean_add, mean_const]
  have e2 : mean p (fun b => mean p u + v b) = mean p u + mean p v := by rw [mean_add, mean_const]
  have hlt : mean p (fun b => u b + mean p v) < mean p (fun b => mean p u + v b) := by
    refine ENNReal.tsum_lt_tsum (i := b0) (by change mean p _ ≠ ⊤; rw [e1]; finiteness) (fun b => ?_) ?_
    · by_cases hb : b ∈ p.support
      · exact mul_le_mul_right (hall b hb).le _
      · rw [(p.apply_eq_zero_iff b).2 hb, zero_mul, zero_mul]
    · exact ENNReal.mul_lt_mul_right ((p.mem_support_iff b0).1 hb0) (p.apply_ne_top b0) (hall b0 hb0)
  rw [e1, e2] at hlt
  exact lt_irrefl _ hlt

variable {h : (x : Q) → σ → PMF (R x × σ)} {g : α → σ → ℝ≥0∞} {h' : (x : Q) → σ' → PMF (R x × σ')}
  {g' : α → σ' → ℝ≥0∞}

/-- Some program with the draws fixed gains at least as much in the first game, against the second, as p does. -/
theorem exists_resolves (hg : ∀ a s, g a s ≤ 1) (hg' : ∀ a s, g' a s ≤ 1) (p : Prog Q R α) (μ : σ → ℝ≥0∞)
    (μ' : σ' → ℝ≥0∞) (hμ : ∑' s, μ s ≠ ⊤) (hμ' : ∑' s, μ' s ≠ ⊤) :
    ∃ p', Resolves p p' ∧ weighted h g μ p + weighted h' g' μ' p' ≤ weighted h g μ p' + weighted h' g' μ' p := by
  induction p generalizing μ μ' with
  | ret a => exact ⟨_, rfl, le_rfl⟩
  | draw p k ih =>
    obtain ⟨b, hb, h1⟩ := exists_ge_mean p (fun b => weighted h g μ (k b)) (fun b => weighted h' g' μ' (k b))
      (c := ∑' s, μ s + ∑' s, μ' s) (by finiteness) (fun b => (weighted_le hg _).trans le_self_add)
      (fun b => (weighted_le hg' _).trans le_add_self)
    obtain ⟨p', hp', h2⟩ := ih b μ μ' hμ hμ'
    refine ⟨p', ⟨b, hb, hp'⟩, ?_⟩
    rw [weighted_draw, weighted_draw]
    have f1 : weighted h g μ (k b) ≠ ⊤ := ne_top_of_le_ne_top hμ (weighted_le hg _)
    have f2 : weighted h' g' μ' (k b) ≠ ⊤ := ne_top_of_le_ne_top hμ' (weighted_le hg' _)
    refine (ENNReal.add_le_add_iff_right (a := weighted h g μ (k b) + weighted h' g' μ' (k b)) (by finiteness)).1 ?_
    refine le_trans (le_of_eq ?_) (le_trans (add_le_add h1 h2) (le_of_eq ?_)) <;> ring
  | ask x k ih =>
    choose k' hk' hle using fun r => ih r (after h μ x r) (after h' μ' x r)
      (ne_top_of_le_ne_top hμ (after_le x r)) (ne_top_of_le_ne_top hμ' (after_le x r))
    refine ⟨.ask x k', ⟨k', rfl, hk'⟩, ?_⟩
    simp only [weighted_ask, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum hle

/-- The program p a reads the value a, which each game draws with its first state. A bound between the two games that
holds for every family of programs with the draws fixed holds for p. -/
theorem le_of_pure (hg : ∀ a s, g a s ≤ 1) (hg' : ∀ a s, g' a s ≤ 1) (ν : PMF (ι × σ)) (ν' : PMF (ι × σ'))
    (p : ι → Prog Q R α) (c : ℝ≥0∞)
    (hp : ∀ p' : ι → Prog Q R α, (∀ a, Resolves (p a) (p' a)) →
      mean ν (fun y => value h g (p' y.1) y.2) ≤ mean ν' (fun y => value h' g' (p' y.1) y.2) + c) :
    mean ν (fun y => value h g (p y.1) y.2) ≤ mean ν' (fun y => value h' g' (p y.1) y.2) + c := by
  have fin : ∀ {τ : Type} (ν : PMF (ι × τ)) (a : ι), ∑' s, ν (a, s) ≠ ⊤ := fun ν a =>
    ne_top_of_le_ne_top (ν.tsum_coe_ne_top) (ENNReal.tsum_comp_le_tsum_of_injective (Prod.mk_right_injective a) ν)
  choose p' hp' hle using fun a => exists_resolves (h := h) (h' := h') hg hg' (p a) (fun s => ν (a, s))
    (fun s => ν' (a, s)) (fin ν a) (fin ν' a)
  have e : ∀ q : ι → Prog Q R α,
      mean ν (fun y => value h g (q y.1) y.2) = ∑' a, weighted h g (fun s => ν (a, s)) (q a) := fun q =>
    ENNReal.tsum_prod'
  have e' : ∀ q : ι → Prog Q R α,
      mean ν' (fun y => value h' g' (q y.1) y.2) = ∑' a, weighted h' g' (fun s => ν' (a, s)) (q a) := fun q =>
    ENNReal.tsum_prod'
  have h1 : mean ν (fun y => value h g (p y.1) y.2) + mean ν' (fun y => value h' g' (p' y.1) y.2) ≤
      mean ν (fun y => value h g (p' y.1) y.2) + mean ν' (fun y => value h' g' (p y.1) y.2) := by
    simp only [e, e', ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum hle
  have f : mean ν' (fun y => value h' g' (p' y.1) y.2) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun y _ => value_le_one hg' _ _)
  refine (ENNReal.add_le_add_iff_right f).1 (h1.trans ((add_le_add_left (hp p' hp') _).trans (le_of_eq ?_)))
  ring

/-- A bound on one game that holds for every family of programs with the draws fixed holds for p. -/
theorem le_const_of_pure (hg : ∀ a s, g a s ≤ 1) (ν : PMF (ι × σ)) (p : ι → Prog Q R α) (c : ℝ≥0∞)
    (hp : ∀ p' : ι → Prog Q R α, (∀ a, Resolves (p a) (p' a)) → mean ν (fun y => value h g (p' y.1) y.2) ≤ c) :
    mean ν (fun y => value h g (p y.1) y.2) ≤ c := by
  have z : ∀ (q : Prog Q R α) (s : σ), value h (fun _ _ => 0) q s = 0 := fun q => by
    induction q with
    | ret a => exact fun _ => rfl
    | draw p k ih => intro s; simp only [value, ih, mean_const]
    | ask x k ih => intro s; simp only [value, ih, mean_const]
  have := le_of_pure (h := h) (h' := h) (g' := fun _ _ => 0) hg (fun _ _ => zero_le_one) ν ν p c fun p' hp' => by
    simpa only [z, mean_const, zero_add] using hp p' hp'
  simpa only [z, mean_const, zero_add] using this

end Common.Join
