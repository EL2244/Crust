import LowerBounds.Rounds.Witness.Triangle
/-! # A scheme on the whole oracle that meets the hypotheses of `FreshLevel65`

The commitment is public before the message, and the response is an echo of the challenge. -/
noncomputable section
namespace LowerBounds.Rounds.Witness
open Classical Function Finset LowerBounds.Oracle
variable (M W Y : Type) [Inhabited W]

def published : Whole Unit Unit Unit M W Y Y Y 1 where
  setup _ := .ret ()
  view _ := ()
  fmt _ := ⟨id, fun c z => if z = c then some default else none⟩
  session _ μ := .ask () (μ, default) fun y => .ret (some (y, y))
  setup_calls _ _ := Nat.zero_le _
  session_calls _ _ _ := le_rfl

def publishedList : (published M W Y).Lister 1 1 where
  prog _ μ := .ask () (μ, default) fun y => .ret [(default, y)]
  calls _ _ _ := le_rfl
  size _ _ _ := le_rfl
  queried _ μ H e he := by
    obtain rfl : e = (default, H (μ, default)) := by simpa [Tree.run] using he
    simp [Tree.tr]

variable [Fintype M] [Nonempty M] [Fintype W] [Fintype Y] [Nonempty Y]

theorem published_ends : Whole.ends (publishedList M W Y) (same _ W Y _) = 1 := by
  rw [Whole.ends, pr_eq, ← avg_const (α := M × Unit × (M → W → Y)) 1]
  congr 1; funext ⟨μ, ω, H⟩
  have h : ((published M W Y).fmt ()).Lands (H μ) (some (H μ default, H μ default)) default :=
    ⟨H μ default, rfl, by simp [published]⟩
  exact ind_pos ⟨default, h, same_moves _ h, by simp [publishedList, Tree.run, uncurry]⟩

/-- **The bound is not empty.** With a commitment that is public before the message, $K = L = P = p = 1$, and the birthday
forger costs under $2^{192}$ calls for each success. -/
theorem published_falls (hM : 2 ^ 512 ≤ Fintype.card M) (hY : Fintype.card Y = ballSize 49) :
    let m := requests 1 1 (Fintype.card Unit) (ballSize 49)
    let m' := targets 1 1 (Fintype.card Unit) (ballSize 49)
    (2 * (1 : ℕ) + m * (1 : ℕ) + m' : ℝ) <
      2 ^ 192 * Whole.success (publishedList M W Y) (same _ W Y _) m m' := by
  have hc : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  refine fresh_level65 _ _ _ M W Y Y Y Unit 1 1 1 _ (publishedList M W Y) (same _ W Y _) 1 hM (fun _ c => ?_)
    one_pos le_rfl Nat.one_le_two_pow one_pos (published_ends M W Y).ge ?_
  · have := balanced W Y (fun c z => if z = c then some default else none) c
    rw [← hY]
    exact ⟨le_trans (div_le_div_of_nonneg_right (by norm_num) hc.le) this.1,
      this.2.trans (div_le_div_of_nonneg_right (by norm_num) hc.le)⟩
  · simpa using Real.one_le_rpow one_le_two (by norm_num : (0 : ℝ) ≤ 154.6)

end LowerBounds.Rounds.Witness
