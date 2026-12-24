import Common.Tools.Law
import Common.Tools.StatDist
/-! # Two rules for the value of a run

The first rule compares two hosts that agree up to one step. The second splits the value of a run on a hidden value `y` into
a part for the runs that read `y` and a part for the runs that see only a view of `y` and then hand out a piece. -/
noncomputable section
namespace ExactSeeds.Proof.Detach
open Classical Common
open scoped ENNReal
variable {Q α σ τ Y V K : Type} {R : Q → Type}

/-- The mean of a test on the result and the last state. -/
def val (h : (x : Q) → σ → PMF (R x × σ)) (φ : α × σ → ℝ≥0∞) (p : Prog Q R α) (s : σ) : ℝ≥0∞ := mean (lawWith h p s) φ

section Val
variable (h : (x : Q) → σ → PMF (R x × σ)) (φ : α × σ → ℝ≥0∞)
theorem val_ret (a : α) (s : σ) : val h φ (.ret a) s = φ (a, s) := mean_pure _ _
theorem val_draw {β : Type} (l : PMF β) (k : β → Prog Q R α) (s : σ) :
    val h φ (.draw l k) s = mean l fun b => val h φ (k b) s := mean_bind _ _ _
theorem val_ask (x : Q) (k : R x → Prog Q R α) (s : σ) :
    val h φ (.ask x k) s = mean (h x s) fun r => val h φ (k r.1) r.2 := mean_bind _ _ _
theorem val_le_one (h1 : ∀ r, φ r ≤ 1) (p : Prog Q R α) (s : σ) : val h φ p s ≤ 1 := mean_le_one _ h1
end Val

/-- Two hosts agree and keep an invariant, except at steps from which the two values differ by at most `e`. Then the values
of whole runs differ by at most `e`. -/
theorem val_le_until {h h' : (x : Q) → σ → PMF (R x × σ)} {φ : α × σ → ℝ≥0∞} {Inv : σ → Prop} {e : ℝ≥0∞}
    (hs : ∀ x s, Inv s → (h x s = h' x s ∧ ∀ r ∈ (h x s).support, Inv r.2) ∨
      ∀ k, val h φ (.ask x k) s ≤ val h' φ (.ask x k) s + e)
    (p : Prog Q R α) {s : σ} (hi : Inv s) : val h φ p s ≤ val h' φ p s + e := by
  induction p generalizing s with
  | ret a => exact le_self_add
  | draw l k ih => rw [val_draw, val_draw, ← mean_add_const]; exact mean_mono _ fun b _ => ih b hi
  | ask x k ih =>
    rcases hs x s hi with ⟨e1, e2⟩ | e1
    · rw [val_ask, val_ask, ← e1, ← mean_add_const]; exact mean_mono _ fun r hr => ih r.1 (e2 r hr)
    · exact e1 k

/-- `F ρ y` is a value on the hidden `y`, in a game that hands out a piece drawn from `ρ y`. It is the sum of a part that does
not read `ρ` and the mean, over the piece, of a part that reads `y` through its view alone. -/
def Splits (vw : Y → V) (F : (Y → PMF K) → Y → ℝ≥0∞) : Prop :=
  ∃ (N : Y → ℝ≥0∞) (C : V → K → ℝ≥0∞), (∀ v κ, C v κ ≤ 1) ∧ ∀ ρ y, F ρ y = N y + mean (ρ y) (C (vw y))

theorem Splits.left {vw : Y → V} {F : (Y → PMF K) → Y → ℝ≥0∞} (N : Y → ℝ≥0∞) (h : ∀ ρ y, F ρ y = N y) : Splits vw F :=
  ⟨N, fun _ _ => 0, fun _ _ => zero_le, fun ρ y => by rw [h, mean_const, add_zero]⟩
theorem Splits.right {vw : Y → V} {F : (Y → PMF K) → Y → ℝ≥0∞} (C : K → ℝ≥0∞) (h1 : ∀ κ, C κ ≤ 1)
    (h : ∀ ρ y, F ρ y = mean (ρ y) C) : Splits vw F :=
  ⟨fun _ => 0, fun _ => C, fun _ => h1, fun ρ y => by rw [h, zero_add]⟩
/-- A step whose distribution reads the view alone keeps the split. -/
theorem Splits.bind {β : Type} {vw : Y → V} (u : V → PMF β) {P : β → Prop} (hu : ∀ v, ∀ b ∈ (u v).support, P b)
    {F : β → (Y → PMF K) → Y → ℝ≥0∞} (h : ∀ b, P b → Splits vw (F b)) :
    Splits vw fun ρ y => mean (u (vw y)) fun b => F b ρ y := by
  have h' (b : β) : ∃ (N : Y → ℝ≥0∞) (C : V → K → ℝ≥0∞), (∀ v κ, C v κ ≤ 1) ∧
      (P b → ∀ ρ y, F b ρ y = N y + mean (ρ y) (C (vw y))) := by
    by_cases hb : P b
    · obtain ⟨N, C, h1, h2⟩ := h b hb; exact ⟨N, C, h1, fun _ => h2⟩
    · exact ⟨fun _ => 0, fun _ _ => 0, fun _ _ => zero_le, fun hb' => absurd hb' hb⟩
  choose N C h1 h2 using h'
  refine ⟨fun y => mean (u (vw y)) fun b => N b y, fun v κ => mean (u v) fun b => C b v κ,
    fun v κ => mean_le_one _ fun b => h1 b v κ, fun ρ y => ?_⟩
  rw [mean_comm (ρ y), ← mean_add]
  exact mean_congr _ fun b hb => h2 b (hu _ b hb) ρ y

/-- Let each step from an open state read the view alone and lead to open states, or let the value from that step on split.
Then the value of each run from an open state splits. -/
theorem splits_run {vw : Y → V} {h : (Y → PMF K) → (x : Q) → σ → PMF (R x × σ)} {φ : α × σ → ℝ≥0∞} {plug : Y → τ → σ}
    {Open : τ → Prop}
    (hs : ∀ x t, Open t → (∃ u : V → PMF (R x × τ), (∀ v, ∀ r ∈ (u v).support, Open r.2) ∧
        ∀ ρ y, h ρ x (plug y t) = (u (vw y)).map fun r => (r.1, plug y r.2)) ∨
      ∀ k, Splits vw fun ρ y => val (h ρ) φ (.ask x k) (plug y t))
    (p : Prog Q R α) {t : τ} (ht : Open t) : Splits vw fun ρ y => val (h ρ) φ p (plug y t) := by
  induction p generalizing t with
  | ret a => exact .left (fun y => φ (a, plug y t)) fun _ _ => val_ret _ _ _ _
  | draw l k ih =>
    simp only [val_draw]
    exact Splits.bind (fun _ => l) (P := fun _ => True) (fun _ _ _ => trivial) fun b _ => ih b ht
  | ask x k ih =>
    rcases hs x t ht with ⟨u, u1, u2⟩ | e
    · simp only [val_ask, u2, mean_map]
      exact Splits.bind u (P := fun r => Open r.2) u1 fun r hr => ih r.1 hr
    · exact e k

/-- The true piece `kp y` against a fresh piece from `ν`: the values differ by at most twice the distance between the pair
of piece and view and a pair of a piece from `ν` and an independent view. -/
theorem Splits.le {vw : Y → V} {F : (Y → PMF K) → Y → ℝ≥0∞} (h : Splits vw F) (μ : PMF Y) (kp : Y → K) (ν : PMF K)
    (ω : PMF V) : mean μ (F fun y => .pure (kp y)) ≤ mean μ (F fun _ => ν) +
      2 * excess (μ.map fun y => (kp y, vw y)) (ν.bind fun κ => ω.map (κ, ·)) := by
  obtain ⟨N, C, h1, h2⟩ := h
  set real := μ.map fun y => (kp y, vw y)
  set mid := ν.bind fun κ => ω.map (κ, ·)
  have a := mean_le_add_excess real mid (φ := fun z => C z.2 z.1) fun z => h1 _ _
  have b := mean_le_add_excess mid real (φ := fun z => mean ν (C z.2)) fun z => mean_le_one _ (h1 _)
  have c : mean mid (fun z => C z.2 z.1) = mean mid fun z => mean ν (C z.2) := by
    simp only [mid, mean_bind, mean_map, mean_const]; exact mean_comm _ _ _
  rw [excess_comm] at b
  rw [funext (h2 _), funext (h2 _), mean_add, mean_add, add_assoc, two_mul, ← add_assoc (mean μ _) (excess _ _)]
  simp only [mean_pure]
  gcongr
  simp only [real, mean_map] at a b
  exact a.trans (by rw [c]; gcongr)
end ExactSeeds.Proof.Detach
