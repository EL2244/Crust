import Common.Tools.Law
import Common.Tools.StatDist
/-! Runs that stay good, and one-sided comparison of two hosts along links. -/
noncomputable section
namespace Pingo.Engine.Proof
open Common Function Classical
open scoped ENNReal
variable {Q α σ τ Z : Type} {R : Q → Type}

/-- The mean of `g` over the runs whose states are all good. -/
def val (h : (x : Q) → σ → PMF (R x × σ)) (Good : σ → Prop) (g : α → ℝ≥0∞) : Prog Q R α → σ → ℝ≥0∞
  | .ret a, _ => g a
  | .draw p k, s => mean p fun b => val h Good g (k b) s
  | .ask x k, s => mean (h x s) fun r => ind (Good r.2) * val h Good g (k r.1) r.2

theorem val_true (h : (x : Q) → σ → PMF (R x × σ)) (g : α → ℝ≥0∞) (p : Prog Q R α) (s : σ) :
    val h (fun _ => True) g p s = mean (lawWith h p s) fun r => g r.1 := by
  induction p generalizing s with
  | ret a => simp [val, lawWith]
  | draw p k ih => simp only [val, lawWith, mean_bind, ih]
  | ask x k ih => simp only [val, lawWith, mean_bind, ih, ind_pos trivial, one_mul]

theorem val_le_one {h : (x : Q) → σ → PMF (R x × σ)} {Good : σ → Prop} {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1)
    (p : Prog Q R α) (s : σ) : val h Good g p s ≤ 1 := by
  induction p generalizing s with
  | ret a => exact hg a
  | draw p k ih => exact mean_le_one _ fun b => ih b s
  | ask x k ih => exact mean_le_one _ fun r => (mul_le_mul' (ind_le_one _) (ih _ _)).trans (by simp)

/-- A step of two hosts along links. A link `z` names a distribution on the states of each host, and a potential. -/
def Step (h : (x : Q) → σ → PMF (R x × σ)) (h' : (x : Q) → τ → PMF (R x × τ)) (Good : σ → Prop) (Good' : τ → Prop)
    (left : Z → PMF σ) (right : Z → PMF τ) (x : Q) (z : Z) (c : ℝ≥0∞) (c' : Z → ℝ≥0∞) : Prop :=
  ∀ (u : R x → σ → ℝ≥0∞) (u' : R x → τ → ℝ≥0∞), (∀ a s, u a s ≤ 1) →
    (∀ a z', mean (left z') (u a) ≤ mean (right z') (u' a) + c' z') →
    mean (left z) (fun s => mean (h x s) fun r => ind (Good r.2) * u r.1 r.2) ≤
      mean (right z) (fun t => mean (h' x t) fun r => ind (Good' r.2) * u' r.1 r.2) + c

/-- If each step keeps the links within the potential, so does a whole run, with two counts of calls. -/
theorem link {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Good : σ → Prop} {Good' : τ → Prop}
    {left : Z → PMF σ} {right : Z → PMF τ} {o o' : Q → Bool} {Φ : Z → ℕ → ℕ → ℝ≥0∞}
    (step : ∀ x z m n, (o x).toNat ≤ m → (o' x).toNat ≤ n →
      Step h h' Good Good' left right x z (Φ z m n) fun z' => Φ z' (m - (o x).toNat) (n - (o' x).toNat))
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (p : Prog Q R α) {m n : ℕ} (hm : p.Calls o m) (hn : p.Calls o' n) (z : Z) :
    mean (left z) (val h Good g p) ≤ mean (right z) (val h' Good' g p) + Φ z m n := by
  induction p generalizing z m n with
  | ret a => simp only [val, mean_const]; exact le_self_add
  | draw p k ih =>
    show mean (left z) (fun s => mean p fun b => val h Good g (k b) s) ≤
      mean (right z) (fun s => mean p fun b => val h' Good' g (k b) s) + _
    rw [mean_comm (left z), mean_comm (right z), ← mean_add_const]
    exact mean_mono _ fun b _ => ih b (hm b) (hn b) z
  | ask x k ih =>
    exact step x z m n hm.1 hn.1 (fun a => val h Good g (k a)) (fun a => val h' Good' g (k a))
      (fun a s => val_le_one hg _ _) fun a z' => ih a (hm.2 a) (hn.2 a) z'

/-- The same with no counts and no loss. -/
theorem link_exact {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Good : σ → Prop}
    {Good' : τ → Prop} {left : Z → PMF σ} {right : Z → PMF τ}
    (step : ∀ x z, Step h h' Good Good' left right x z 0 fun _ => 0)
    {g : α → ℝ≥0∞} (hg : ∀ a, g a ≤ 1) (p : Prog Q R α) (z : Z) :
    mean (left z) (val h Good g p) ≤ mean (right z) (val h' Good' g p) := by
  have none : ∀ p : Prog Q R α, p.Calls (fun _ => false) 0 := fun p => by
    induction p with
    | ret a => trivial
    | draw p k ih => exact ih
    | ask x k ih => exact ⟨le_rfl, ih⟩
  simpa using link (Φ := fun _ _ _ => 0) (o := fun _ => false) (o' := fun _ => false)
    (fun x z _ _ _ _ => step x z) hg p (none p) (none p) z

/-- A family of hosts as one host that keeps the index. -/
def family {Ω : Type} (h : Ω → (x : Q) → σ → PMF (R x × σ)) (x : Q) (s : σ × Ω) : PMF (R x × σ × Ω) :=
  (h s.2 x s.1).map fun r => (r.1, r.2, s.2)

theorem val_family {Ω : Type} (h : Ω → (x : Q) → σ → PMF (R x × σ)) (Good : σ → Prop) (g : α → ℝ≥0∞) (p : Prog Q R α)
    (s : σ) (ω : Ω) : val (family h) (fun s => Good s.1) g p (s, ω) = val (h ω) Good g p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => simp only [val, ih]
  | ask x k ih => simp only [val, family, mean_map, ih]

end Pingo.Engine.Proof
