import KeyMoves.Statement.Claims
import Common.Tools.Law

/-! # The draws of an environment can be fixed -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
open scoped ENNReal

section
variable {Q S S' α : Type} {R : Q → Type} (H : (x : Q) → S → PMF (R x × S)) (φ : α × S → ℝ≥0∞) (w : S → ℝ≥0∞)
/-- The mean of `φ` over runs, from first states with the weights `w`. -/
def worth (A : Prog Q R α) : ℝ≥0∞ := ∑' s, w s * mean (lawWith H A s) φ
/-- The weights after a call that got the reply `r`. -/
def weightsAfter (x : Q) (r : R x) (s₁ : S) : ℝ≥0∞ := ∑' s, w s * H x s (r, s₁)
theorem worth_draw {β : Type} (p : PMF β) (f : β → Prog Q R α) : worth H φ w (.draw p f) = mean p fun b => worth H φ w (f b) := by
  simp only [worth, lawWith, mean_bind]
  unfold mean
  simp only [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  exact tsum_congr fun b => tsum_congr fun s => tsum_congr fun z => by ring
theorem worth_ask (x : Q) (f : R x → Prog Q R α) : worth H φ w (.ask x f) = ∑' r, worth H φ (weightsAfter H w x r) (f r) := by
  simp only [worth, lawWith, mean_bind, weightsAfter]
  have key (v : R x × S → ℝ≥0∞) : ∑' s, w s * mean (H x s) v = ∑' r, ∑' s₁, (∑' s, w s * H x s (r, s₁)) * v (r, s₁) := by
    rw [← ENNReal.tsum_prod' (f := fun z : R x × S => (∑' s, w s * H x s z) * v z)]
    simp only [mean, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right, mul_assoc]
    exact ENNReal.tsum_comm
  exact key _
theorem weightsAfter_le (x : Q) (r : R x) : ∑' s, weightsAfter H w x r s ≤ ∑' s, w s := by
  simp only [weightsAfter]
  rw [ENNReal.tsum_comm]
  refine ENNReal.tsum_le_tsum fun s => ?_
  rw [ENNReal.tsum_mul_left]
  refine mul_le_of_le_one_right' ?_
  rw [← (H x s).tsum_coe]
  exact ENNReal.tsum_comp_le_tsum_of_injective (f := fun s₁ => (r, s₁)) (fun a b e => (Prod.ext_iff.1 e).2) _
theorem worth_le (hφ : ∀ z, φ z ≤ 1) (A : Prog Q R α) : worth H φ w A ≤ ∑' s, w s :=
  ENNReal.tsum_le_tsum fun _ => mul_le_of_le_one_right' (mean_le_one _ hφ)

theorem exists_gap {β : Type} (p : PMF β) (v v' : β → ℝ≥0∞) (h : mean p v ≠ ⊤) (h' : mean p v' ≠ ⊤) :
    ∃ b ∈ p.support, mean p v + v' b ≤ v b + mean p v' := by
  by_contra hn
  push Not at hn
  obtain ⟨b, hb⟩ := p.support_nonempty
  have e : mean p (fun b => v b + mean p v') = mean p fun b => mean p v + v' b := by simp only [mean_add, mean_const]
  refine absurd e (ENNReal.tsum_lt_tsum (i := b) ?_ (fun a => ?_) ?_).ne
  · show mean p _ ≠ ⊤
    simp only [mean_add, mean_const]; exact ENNReal.add_ne_top.2 ⟨h, h'⟩
  · by_cases ha : a ∈ p.support
    · exact mul_le_mul_right (hn a ha).le _
    · simp [not_not.1 (mt (PMF.mem_support_iff _ _).2 ha)]
  · exact ENNReal.mul_lt_mul_right ((PMF.mem_support_iff _ _).1 hb) (p.apply_ne_top b) (hn b hb)

theorem fix_worth (H' : (x : Q) → S' → PMF (R x × S')) (φ' : α × S' → ℝ≥0∞) (hφ : ∀ z, φ z ≤ 1) (hφ' : ∀ z, φ' z ≤ 1) (A : Prog Q R α)
    (w' : S' → ℝ≥0∞) (hw : ∑' s, w s ≠ ⊤) (hw' : ∑' s, w' s ≠ ⊤) : ∃ A' : Prog Q R α, NoDraw A' ∧ (∀ m q, Law.Calls m A q → Law.Calls m A' q) ∧
      worth H φ w A + worth H' φ' w' A' ≤ worth H φ w A' + worth H' φ' w' A := by
  induction A generalizing w w' with
  | ret a => exact ⟨.ret a, trivial, fun _ _ h => h, le_rfl⟩
  | draw p f ih =>
    have fin (A) := ne_top_of_le_ne_top hw (worth_le H φ w hφ A)
    have fin' (A) := ne_top_of_le_ne_top hw' (worth_le H' φ' w' hφ' A)
    obtain ⟨b, hb, e⟩ := exists_gap p (fun b => worth H φ w (f b)) (fun b => worth H' φ' w' (f b)) (worth_draw H φ w p f ▸ fin _)
      (worth_draw H' φ' w' p f ▸ fin' _)
    obtain ⟨A', h1, h2, h3⟩ := ih b w w' hw hw'
    refine ⟨A', h1, fun m q h => h2 m q (h b hb), ?_⟩
    rw [worth_draw, worth_draw, ← ENNReal.add_le_add_iff_right (ENNReal.add_ne_top.2 ⟨fin (f b), fin' (f b)⟩)]
    exact (le_of_eq (by ring)).trans ((add_le_add e h3).trans (le_of_eq (by ring)))
  | ask x f ih =>
    choose g h1 h2 h3 using fun r => ih r (weightsAfter H w x r) (weightsAfter H' w' x r) (ne_top_of_le_ne_top hw (weightsAfter_le ..))
      (ne_top_of_le_ne_top hw' (weightsAfter_le ..))
    refine ⟨.ask x g, h1, fun m q h => ⟨h.1, fun r => h2 r m _ (h.2 r)⟩, ?_⟩
    simp only [worth_ask, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum h3
end

variable {T : Sorts} {α σ σ' : Type}
theorem chance_eq_mean {X : Type} (p : PMF X) (W : X → Prop) : chance p W = (mean p fun x => ind (W x)).toReal := by rw [mean_ind, chance]
theorem chance_worth (h : Act T → σ → Tab T (Reply T × σ)) (s : σ) (W : α × σ → Prop) (A : Environment T α) :
    chance (play h s A) W = (worth (under (Env.random fun _ : Pos T => unif (Val T)).answer h) (fun r => ind (W (r.1, r.2.1)))
      (PMF.pure (s, fun _ => none)) A).toReal := by
  rw [chance_eq_mean, play, lazy_eq_lawWith, mean_map]
  exact congrArg _ ((mean_lawWith_serve _ h A s _ _).trans (mean_pure _ fun z => mean (lawWith _ A z) _).symm)
/-- The draws of an environment can be fixed so that a gap between two worlds does not shrink. -/
theorem fix_draws (h : Act T → σ → Tab T (Reply T × σ)) (h' : Act T → σ' → Tab T (Reply T × σ')) (s : σ) (s' : σ') (W : α × σ → Prop) (W' : α × σ' → Prop)
    (A : Environment T α) : ∃ A' : Environment T α, NoDraw A' ∧ (∀ m q, Law.Calls m A q → Law.Calls m A' q) ∧
      chance (play h s A) W - chance (play h' s' A) W' ≤ chance (play h s A') W - chance (play h' s' A') W' := by
  have one {X : Type} (p : PMF X) : ∑' x, p x ≠ ⊤ := by rw [p.tsum_coe]; exact ENNReal.one_ne_top
  obtain ⟨A', h1, h2, h3⟩ := fix_worth (under (Env.random fun _ : Pos T => unif (Val T)).answer h) (fun r => ind (W (r.1, r.2.1)))
    (PMF.pure (s, fun _ => none)) (under (Env.random fun _ : Pos T => unif (Val T)).answer h') (fun r => ind (W' (r.1, r.2.1)))
    (fun _ => ind_le_one _) (fun _ => ind_le_one _) A (PMF.pure (s', fun _ => none)) (one _) (one _)
  refine ⟨A', h1, h2, ?_⟩
  simp only [chance_worth]
  have fin {S : Type} (H : (x : Act T) → S → PMF (Reply T × S)) (P : α × S → Prop) (p : PMF S) (A) : worth H (fun r => ind (P r)) p A ≠ ⊤ :=
    ne_top_of_le_ne_top (one p) (worth_le H _ _ (fun _ => ind_le_one _) A)
  have key {a b c d : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (hc : c ≠ ⊤) (hd : d ≠ ⊤) (e : a + b ≤ c + d) : a.toReal - d.toReal ≤ c.toReal - b.toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hc, hd⟩) e
    rw [ENNReal.toReal_add ha hb, ENNReal.toReal_add hc hd] at this
    linarith
  exact key (fin _ _ _ _) (fin _ _ _ _) (fin _ _ _ _) (fin _ _ _ _) h3

end KeyMoves
