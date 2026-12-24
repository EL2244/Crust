import GyreHelped.Statement.Prep
import GyreHelped.Proof.View
import GyreHelped.Proof.Rare
import GyreHelped.Proof.Widens
import Wrapped.Main
import Common.Ladder.Main
/-! # helped Gyre as a wrapped preprocessing, and its bound

The four properties that `Wrapped` asks of a preprocessing are the properties of one attempt: `oneMass` (Fit),
`uniformView` (Uniform), `rare` (Rare), and the definition of the attempt (Masks), which reads its masks only through
`b = A m - m'`. So `Wrapped.claim` gives the bound with ideal preprocessing. By `widens`, each term of decision MLWE
at the masks' distribution is a term of ML-DSA-65's own MLWE instance, for a distinguisher that adds a fresh widening to
its sample (rung 2). -/
noncomputable section
namespace GyreHelped
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open Gyre.Online (View Shown cOf)
open scoped BigOperators ENNReal

theorem chal_eq (H : Bytes → Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : Wrapped.chal H mu w1 = cOf H mu w1 := rfl

/-- **Fit** for the instance: `oneMass`. -/
theorem prep_fit : prep.Fit := by
  intro H A s d g a mu x σ h1 h2
  exact oneMass H A s d mu x σ ⟨h1, h2⟩

/-- **Uniform** for the instance: `uniformView`. -/
theorem prep_uniform : prep.Uniform := by
  intro H A s d g a mu
  exact uniformView H A s d mu

/-- **Rare** for the instance: `rare`. -/
theorem prep_rare : prep.Rare := by
  intro d g t cf
  exact rare d t cf

/-- **Masks** for the instance: the attempt draws `e = (m, -m')` and runs the view on `image A e = A m - m'`, and a rejected
attempt opens nothing. -/
theorem prep_masks : prep.Masks := by
  intro H A s d g a mu
  refine ⟨ext_mean fun φ => ?_, fun r hr hn => ?_⟩
  · change mean ((law (attempt (fixedHash H) A s d mu)).map fun r => (r.1.1, r.2.isSome)) φ =
      mean ((maskKey.bind fun e => (law (view (fixedHash H) A s (image A e) d mu)).map Prod.fst).map
        fun v => (v, decide (Passes d (image A s) (Wrapped.chal H mu v.1) v))) φ
    simp only [mean_map, mean_bind, law_attempt, law_view, mean_pure]
    refine congrArg _ (funext fun e => congrArg _ (funext fun xi => congrArg _ (funext fun u => ?_)))
    simp only [tryOut, viewOf, chal_eq]
    split_ifs with hp <;> simp_all
  · change r ∈ (law (attempt (fixedHash H) A s d mu)).support at hr
    rw [law_attempt] at hr
    simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨e, -, xi, -, u, -, rfl⟩ := hr
    simp only [tryOut] at hn ⊢
    split_ifs at hn ⊢
    simp_all

/-- **Unforgeability with ideal preprocessing**, by `Wrapped.claim`. -/
theorem unforgeable : Unforgeable := by
  intro H expandA N L B hN hL
  exact Wrapped.claim prep prep_masks prep_uniform prep_fit prep_rare H expandA N L B hN hL

theorem unforgeable65_of (h : Unforgeable) : Unforgeable65 := by
  intro H expandA N L B hN hL
  have e : ∀ D, (World.plain H expandA).mlwe maskKey D = (World.plain H expandA).mlwe65 (Ladder.widenM widening D) :=
    fun D => by rw [widens]; exact Common.Ladder.Main.convolution.2 _ _ _ D
  have := h H expandA N L B hN hL
  simpa only [e] using this

/-- **Unforgeability against ML-DSA-65's own MLWE**, proved. -/
theorem unforgeable65 : Unforgeable65 := unforgeable65_of unforgeable
end GyreHelped
