import Freshet.Dealing.Statement.Joined
import Freshet.Dealing.Proof.Trace
import Freshet.Dealing.Proof.Bare
/-! # The plan of the proof of `Simulates`

The proof splits in four.
1. **Vouches** (`VouchStep`). A forgery whose card carries no honest vouch of its string forges that party's identity key.
2. **Agreement until a bad event** (`AgreeStep`). On a run with no bad event, a forgery with an honest vouch is a win of the
   views game with no name in the digests (`Proof.Bare`), under the first layer of `toViews`: the two games can be coupled move by move, since everything that the reduction does
   differently lies behind a value that the adversary has not yet called (a seed, an opening, a master, a header's
   input, a table digest) or behind a mask.
3. **The bad events are rare** (`BadStep`): at most `lossDeal` less `Q²/2^512`.
4. **Names** (`NamingStep`, `PlayingDraws`). The second layer of `toViews` loses at most `Q²/2^512`.

The bad events are read at the end of a run of the lazy game (`Proof.Trace`): `badR`, where the real run parts from
the lazy one (a hidden value met before the lazy run draws it, or an honest link's salt), and `badL`, where the reduction
parts from the lazy run (false rows, table digests, a corrupt opening that no call gave in time).
-/
noncomputable section
namespace Freshet.Dealing
open Common ShortLived Classical Finset Function

variable {G : Setting}
/-! ## The agreement step, in two -/
/-- **The real game to the lazy game**: they agree until the bad event of the real run, read in the lazy run (`badR`). -/
def RealToLazy : Prop := ∀ (G : Setting), G.Fit → ∀ (𝒜 : Adversary G),
  chance 𝒜 (fun e => e.Forged ∧ e.Vouched) ≤ lazyChance 𝒜 (fun e => e.Forged ∧ e.Vouched) + lazyChanceTO 𝒜 badR
/-- **The lazy game to the views game under the first layer**: they agree until the lazy run's bad event. -/
def LazyToViews : Prop := ∀ (G : Setting), G.Fit → ∀ (𝒜 : Adversary G),
  lazyChance 𝒜 (fun e => e.Forged ∧ e.Vouched) ≤ bareChance (playing 𝒜) + lazyChanceT 𝒜 badL

/-! ## The steps -/
/-- **Vouches.** -/
def VouchStep : Prop := ∀ (G : Setting), G.Fit → ∀ (𝒜 : Adversary G),
  chance 𝒜 Ending.Forged ≤ forged 𝒜 + chance 𝒜 (fun e => e.Forged ∧ e.Vouched)
/-- **Agreement until the bad events.** -/
def AgreeStep : Prop := ∀ (G : Setting), G.Fit → ∀ (𝒜 : Adversary G),
  chance 𝒜 (fun e => e.Forged ∧ e.Vouched) ≤
    bareChance (playing 𝒜) + (lazyChanceTO 𝒜 badR + lazyChanceT 𝒜 badL)
/-- **The bad events are rare**, for an adversary with at most `qh` calls of oracles and `qm` other moves. -/
def BadStep : Prop := ∀ (G : Setting), G.Fit → ∀ (𝒜 : Adversary G) (qh qm : ℕ), (∀ i, (𝒜 i).Calls Move.isHash qh) →
  (∀ i, (𝒜 i).Calls (fun x => !Move.isHash x) qm) →
  lazyChanceTO 𝒜 badR + lazyChanceT 𝒜 badL + ((qh + qm * G.perMove : ℕ) : ℝ) ^ 2 / 2 ^ 512 ≤ lossDeal G (qh + qm * G.perMove)
theorem agree_of (h1 : RealToLazy) (h2 : LazyToViews) : AgreeStep := by
  intro G fit 𝒜
  have a := h1 G fit 𝒜
  have b := h2 G fit 𝒜
  linarith
/-- The steps give `Simulates`. -/
theorem simulates_of (h1 : VouchStep) (h2 : AgreeStep) (h3 : BadStep) (h4 : NamingStep) (h5 : PlayingDraws) : Simulates := by
  intro G fit 𝒜 qh qm hh hm
  have a := h1 G fit 𝒜
  have b := h2 G fit 𝒜
  have c := h3 G fit 𝒜 qh qm hh hm
  have d := h4 G (playing 𝒜) _ (h5 G 𝒜 qh qm hh hm)
  have hK : G.K + 3 ≤ G.perMove := by
    have h0 : G.K ≤ G.V := Nat.le_mul_of_pos_right _ fit.1.2.2.2.2.2.2.2.1
    exact le_trans (by omega : _ ≤ G.V + G.K * G.D + 8) (Nat.le_mul_of_pos_left _ (by positivity))
  have hn : qh + (G.K + 3) * qm ≤ qh + qm * G.perMove := by rw [Nat.mul_comm]; gcongr
  have e : ((qh + (G.K + 3) * qm : ℕ) : ℝ) ^ 2 / 2 ^ 512 ≤ ((qh + qm * G.perMove : ℕ) : ℝ) ^ 2 / 2 ^ 512 := by gcongr
  unfold toViews
  linarith
end Freshet.Dealing
