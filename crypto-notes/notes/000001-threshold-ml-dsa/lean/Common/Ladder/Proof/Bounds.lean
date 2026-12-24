import Common.Ladder.Statement.Further
import Common.Ladder.Proof.Law
/-! # Looser bounds make the search problems no harder -/
noncomputable section
namespace Common.Ladder
open Classical

theorem win_pure_mono {Q σ : Type} {R : Q → Type} (h : (x : Q) → σ → PMF (R x × σ)) {a b : Prop} (e : a → b) (s : σ) :
    win h (pure a) s ≤ win h (pure b) s := by
  rw [win_pure, win_pure]; split_ifs with h1 h2
  exacts [le_rfl, absurd (e h1) h2, zero_le, le_rfl]
theorem msis_mono (W : World) {b₁ b₂ b₁' b₂' : ℕ} (h1 : b₁ ≤ b₁') (h2 : b₂ ≤ b₂') (B) :
    W.msis b₁ b₂ B ≤ W.msis b₁' b₂' B :=
  pr_mono _ fun _ => win_bind_mono _ _ _ fun _ _ => win_bind_mono _ _ _ fun _ _ =>
    win_pure_mono _ (fun h => ⟨h.1, h.2.1, h.2.2.1.trans h1, h.2.2.2.trans h2⟩) _
theorem stmsis_mono (W : World) {b₁ b₂ b₁' b₂' : ℕ} (h1 : b₁ ≤ b₁') (h2 : b₂ ≤ b₂') (B) :
    W.stmsis b₁ b₂ B ≤ W.stmsis b₁' b₂' B :=
  pr_mono _ fun _ => win_bind_mono _ _ _ fun _ _ => win_bind_mono _ _ _ fun _ _ => win_bind_mono _ _ _ fun _ _ =>
    win_bind_mono _ _ _ fun _ _ => win_pure_mono _ (fun h => ⟨h.1, h.2.1.trans h1, h.2.2.trans h2⟩) _
theorem bounds : Bounds := fun W =>
  ⟨fun _ _ _ _ h1 h2 => ⟨msis_mono W h1 h2, stmsis_mono W h1 h2⟩, msis_mono W (by norm_num) (by norm_num),
    fun _ _ _ _ _ h => pr_mono _ fun _ => win_bind_mono _ _ _ fun _ _ => win_bind_mono _ _ _ fun _ _ =>
      win_bind_mono _ _ _ fun _ _ => win_pure_mono _ (fun v => ⟨v.1, v.2.trans h⟩) _⟩
end Common.Ladder
