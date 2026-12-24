import MoulinHelped.Adaptive.Proof.LiesPlan
/-! # General lemmas on values: families of states, callers that keep rules, and cuts -/
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.Liar
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Adaptive.Brief (Trail Caller Hosts Ruled Fits)
open MoulinHelped.Adaptive.Gap (Obeys)
open scoped ENNReal
variable {G : Setup} {Q α σ τ : Type} {R : Q → Type}

section
variable {P : Trail G → Brief.Ask G → Prop} {E : α → Trail G → Prop} {h : Hosts G σ} {h' : Hosts G τ}
theorem ruled_of (A : Caller G α) : ∀ l, Obeys P A l E → Ruled P A l := by
  induction A with
  | ret a => exact fun _ _ => trivial
  | draw p k ih => exact fun l o y hy => ih y l (o y hy)
  | ask x k ih => exact fun l o => ⟨o.1, fun r hr => ih r _ (o.2 r hr)⟩
/-- Payoffs are compared on the states that a caller can reach. -/
theorem val_obeys_le {fin fin' : α → σ → ℝ≥0∞} (Inv : Trail G → σ → Prop)
    (keep : ∀ l t x, Inv l t → P l x → ∀ r ∈ (h x t).support, Fits x r.1 ∧ Inv ((x, r.1.isSome) :: l) r.2)
    (last : ∀ a l t, Inv l t → E a l → fin a t ≤ fin' a t) (A : Caller G α) :
    ∀ l t, Obeys P A l E → Inv l t → Hop.val h fin A t ≤ Hop.val h fin' A t := by
  induction A with
  | ret a => intro l t o i; rw [val_ret, val_ret]; exact last a l t i o
  | draw q k ih => intro l t o i; rw [val_draw, val_draw]; exact Up.mean_mono _ fun b hb => ih b l t (o b hb) i
  | ask x k ih =>
    intro l t o i; rw [val_ask, val_ask]
    exact Up.mean_mono _ fun r hr => ih r.1 _ r.2 (o.2 _ (keep l t x i o.1 r hr).1) (keep l t x i o.1 r hr).2
/-- A family of states on the left has the value of one state on the right, where dead states on the left are worth nothing. -/
theorem val_family_live {fin : α → σ → ℝ≥0∞} (K : τ → PMF σ) (Inv : Trail G → τ → Prop) (Dead : σ → Prop)
    (dead : ∀ A s, Dead s → Hop.val h fin A s = 0)
    (keep : ∀ l t x, Inv l t → P l x → ∀ r ∈ (h' x t).support, Fits x r.1 ∧ Inv ((x, r.1.isSome) :: l) r.2)
    (step : ∀ l t x (F : Option Vals × σ → ℝ≥0∞), Inv l t → P l x → (∀ r s, Dead s → F (r, s) = 0) →
      avg (K t) (fun s => avg (h x s) F) = avg (h' x t) fun r => avg (K r.2) fun s => F (r.1, s))
    (A : Caller G α) : ∀ l t, Ruled P A l → Inv l t → avg (K t) (Hop.val h fin A) = Hop.val h' (fun a t => avg (K t) (fin a)) A t := by
  induction A with
  | ret a => intro l t _ _; simp only [funext (val_ret h fin a), val_ret]
  | draw q k ih =>
    intro l t o i; simp only [funext (val_draw h fin q k), val_draw]
    rw [Up.mean_comm]; exact Up.mean_congr _ fun b hb => ih b l t (o b hb) i
  | ask x k ih =>
    intro l t o i; simp only [funext (val_ask h fin x k), val_ask]
    rw [step l t x _ i o.1 fun _ s d => dead _ s d]
    exact Up.mean_congr _ fun r hr => ih r.1 _ r.2 (o.2 _ (keep l t x i o.1 r hr).1) (keep l t x i o.1 r hr).2
end

variable {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_mul (c : ℝ≥0∞) (p : Prog Q R α) : ∀ s, Hop.val h (fun a s => c * fin a s) p s = c * Hop.val h fin p s := by
  induction p with
  | ret a => intro s; rw [val_ret, val_ret]
  | draw q k ih => intro s; simp only [val_draw, ih, Up.mean_mul]
  | ask x k ih => intro s; simp only [val_ask, ih, Up.mean_mul]
theorem val_plus (f f' : α → σ → ℝ≥0∞) (p : Prog Q R α) : ∀ s, Hop.val h (fun a s => f a s + f' a s) p s = Hop.val h f p s + Hop.val h f' p s := by
  induction p with
  | ret a => intro s; rw [val_ret, val_ret, val_ret]
  | draw q k ih => intro s; simp only [val_draw, ih, Up.mean_add]
  | ask x k ih => intro s; simp only [val_ask, ih, Up.mean_add]
theorem val_mono {f f' : α → σ → ℝ≥0∞} (e : ∀ a s, f a s ≤ f' a s) (p : Prog Q R α) (s : σ) : Hop.val h f p s ≤ Hop.val h f' p s :=
  Up.mean_mono _ fun _ _ => e _ _
/-- From a dead state on, the payoff is θ. -/
theorem val_fixed (θ : ℝ≥0∞) (Dead : σ → Prop) (last : ∀ a s, Dead s → fin a s = θ) (stays : ∀ x s, Dead s → ∀ r ∈ (h x s).support, Dead r.2)
    (p : Prog Q R α) : ∀ s, Dead s → Hop.val h fin p s = θ := by
  induction p with
  | ret a => intro s d; rw [val_ret, last a s d]
  | draw q k ih => intro s d; rw [val_draw]; exact (Up.mean_congr _ fun b _ => ih b s d).trans (Up.mean_const ..)
  | ask x k ih => intro s d; rw [val_ask]; exact (Up.mean_congr _ fun r hr => ih r.1 r.2 (stays x s d r hr)).trans (Up.mean_const ..)
/-- A relation between live states, where both sides die together. -/
theorem val_le_both (θ : ℝ≥0∞) (Rel : σ → τ → Prop) (Dead : σ → Prop) (Dead' : τ → Prop) (dead : ∀ p s, Dead s → Hop.val h fin p s = θ)
    (dead' : ∀ p t, Dead' t → Hop.val h' fin' p t = θ) (both : ∀ s t, Rel s t → (Dead s ↔ Dead' t))
    (last : ∀ a s t, Rel s t → ¬ Dead s → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → ¬ Dead s → (∀ r r' s' t', Dead s' → Dead' t' → F (r, s') ≤ F' (r', t')) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → Hop.val h fin p s ≤ Hop.val h' fin' p t := by
  induction p with
  | ret a =>
    intro s t r
    by_cases d : Dead s
    · rw [dead _ s d, dead' _ t ((both s t r).1 d)]
    · rw [val_ret, val_ret]; exact last a s t r d
  | draw q k ih => intro s t r; rw [val_draw, val_draw]; exact Up.mean_mono _ fun b _ => ih b s t r
  | ask x k ih =>
    intro s t r
    by_cases d : Dead s
    · rw [dead _ s d, dead' _ t ((both s t r).1 d)]
    · rw [val_ask, val_ask]
      exact step x s t _ _ r d (fun r r' s' t' d d' => ((dead _ s' d).trans (dead' _ t' d').symm).le) fun r s' t' => ih r s' t'
/-- An inequality for the complements turns around. -/
theorem val_turn {β Q' : Type} {R' : Q' → Type} {k : (x : Q') → τ → PMF (R' x × τ)} {f : β → τ → ℝ≥0∞} {p : Prog Q R α} {p' : Prog Q' R' β} {s t}
    (one : ∀ a s, fin a s ≤ 1) (one' : ∀ a t, f a t ≤ 1)
    (e : Hop.val h (fun a s => 1 - fin a s) p s ≤ Hop.val k (fun a t => 1 - f a t) p' t) : Hop.val k f p' t ≤ Hop.val h fin p s := by
  have l : Hop.val h (fun a s => 1 - fin a s) p s + Hop.val h fin p s = 1 := by
    rw [← val_plus]; simp only [tsub_add_cancel_of_le (one _ _)]; exact Up.mean_const ..
  have r : Hop.val k (fun a t => 1 - f a t) p' t + Hop.val k f p' t = 1 := by
    rw [← val_plus]; simp only [tsub_add_cancel_of_le (one' _ _)]; exact Up.mean_const ..
  have fin' : Hop.val k (fun a t => 1 - f a t) p' t ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (le_self_add.trans_eq r)
  exact (ENNReal.add_le_add_iff_left fin').1 (r.trans_le (l.ge.trans (add_le_add_left e _)))

/-- The program up to its move number n, which it gives out. -/
def cutAt : ℕ → Prog Q R α → Prog Q R (Option Q)
  | _, .ret _ => .ret none
  | n, .draw p k => .draw p fun b => cutAt n (k b)
  | 0, .ask x _ => .ret (some x)
  | n + 1, .ask x k => .ask x fun r => cutAt n (k r)
/-- The sum of j over all moves. -/
def along (h : (x : Q) → σ → PMF (R x × σ)) (j : Q → σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) : ℝ≥0∞ :=
  ∑' n, Hop.val h (fun o z => o.elim 0 (j · z)) (cutAt n p) s
theorem mean_tsum {β ι : Type} (p : PMF β) (f : ι → β → ℝ≥0∞) : avg p (fun b => ∑' i, f i b) = ∑' i, avg p (f i) := by
  simp only [avg, ← ENNReal.tsum_mul_left]; exact ENNReal.tsum_comm
variable {j : Q → σ → ℝ≥0∞}
theorem along_ret (a : α) (s : σ) : along h j (.ret a : Prog Q R α) s = 0 := by simp only [along, cutAt, val_ret, Option.elim, tsum_zero]
theorem along_draw {β : Type} (q : PMF β) (k : β → Prog Q R α) (s : σ) : along h j (.draw q k) s = avg q fun b => along h j (k b) s := by
  simp only [along, cutAt, val_draw, mean_tsum]
theorem along_ask (x : Q) (k : R x → Prog Q R α) (s : σ) : along h j (.ask x k) s = j x s + avg (h x s) fun r => along h j (k r.1) r.2 := by
  refine (tsum_eq_zero_add' (f := fun n => Hop.val h (fun o z => o.elim 0 (j · z)) (cutAt n (.ask x k)) s) ENNReal.summable).trans ?_
  simp only [along, cutAt, val_ret, val_ask, mean_tsum, Option.elim]
theorem val_le_along (I : σ → Prop) (Φ : σ → ℝ≥0∞) (last : ∀ a s, I s → fin a s ≤ Φ s)
    (step : ∀ x s, I s → ∀ r ∈ (h x s).support, I r.2 ∧ Φ r.2 ≤ Φ s + j x s) (p : Prog Q R α) :
    ∀ s, I s → Hop.val h fin p s ≤ Φ s + along h j p s := by
  induction p with
  | ret a => intro s i; rw [val_ret]; exact (last a s i).trans le_self_add
  | draw q k ih =>
    intro s i; rw [val_draw, along_draw, ← Up.mean_const q (Φ s), ← Up.mean_add]; exact Up.mean_mono _ fun b _ => ih b s i
  | ask x k ih =>
    intro s i
    rw [val_ask, along_ask, ← add_assoc, ← Up.mean_const (h x s) (Φ s + j x s), ← Up.mean_add]
    exact Up.mean_mono _ fun r hr => (ih r.1 r.2 (step x s i r hr).1).trans (add_le_add_left (step x s i r hr).2 _)
theorem along_le (Ψ : σ → ℝ≥0∞) (step : ∀ x s, ∀ r ∈ (h x s).support, Ψ r.2 + j x s ≤ Ψ s) (p : Prog Q R α) : ∀ s, along h j p s ≤ Ψ s := by
  induction p with
  | ret a => intro s; rw [along_ret]; exact zero_le
  | draw q k ih => intro s; rw [along_draw]; exact Up.mean_le _ fun b _ => ih b s
  | ask x k ih =>
    intro s
    rw [along_ask, ← Up.mean_const (h x s) (j x s), ← Up.mean_add]
    exact Up.mean_le _ fun r hr => ((add_le_add_right (ih r.1 r.2) _).trans_eq (add_comm ..)).trans (step x s r hr)
end MoulinHelped.Adaptive.Liar
