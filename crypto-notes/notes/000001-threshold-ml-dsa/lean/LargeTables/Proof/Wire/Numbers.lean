import LargeTables.Statement.Wire.Translator
import Common.Tools.Same

/-! # The bounds on messages, from the translation and the bounds over the ideal steps -/
noncomputable section
namespace LargeTables.Wire
open Common Common.KeyOnly Finset Function Classical Moulin.Sampler
open MoulinTables (Row)
open MoulinCores (bits smoothFactor)

theorem calls_moving (s : Shown) {p : Profile} (C : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) {h m g : ℕ} (hA : A.Calls h m g) :
    (moving (pure 0) A).Calls h m g := by
  have := ((s p Unit C Q).1 (exactNoise p.dev · 0) (pure 0) 1 1 (beside (pure ())) (pure ()) (fun _ => A)
    (fun a x => by show _ ≤ _ * ((PMF.pure 0).bind _) x; rw [PMF.pure_bind]; simp) (fun x => by simp)).2 h m g fun _ => hA
  have e : () ∈ (pure () : PMF Unit).support := by rw [show (pure () : PMF _) = PMF.pure () from rfl]; simp
  exact ⟨this.1 () e, this.2.1 () e, this.2.2 () e⟩

theorem onMessages_of (t : Translates) (c : TranslatorCalls) (s : Shown) (u : Unforgeable) : UnforgeableOnMessages :=
  fun p R C C' Q A h h' m ok hR hC hf hQ calls => by
    have a := t p R C C' Q Unit (exactNoise p.dev · 0) (beside (pure ())) (fun _ => A) h h' m ok hR hC hf fun _ => calls
    rw [(s p Unit C Q).2] at a
    have b := u p C Q _ _ _ _ ok ((card_le_card hC).trans hf.le) hQ (calls_moving s C Q _ (c p R C C' Q _ A h h' m calls))
    dsimp only
    linarith

theorem three_le_dev {p : Profile} (ok : p.Ok) : 3 ≤ p.dev.1 ∧ 3 ≤ p.dev.2 := by
  have s₁ : 0 ≤ Row.three.smooth₁ := by simp only [Row.smooth₁]; positivity
  have s₂ : 0 ≤ Row.three.smooth₂ := by simp only [Row.smooth₂]; positivity
  have t₁ : p.T₁ ≤ 256 := by
    rw [← (ok.panels 0).1 0]; exact (card_le_univ _).trans (by simpa using ok.sizes.1)
  have t₂ : p.T₂ ≤ 256 := by
    rw [← (ok.panels 0).2 0]; exact (card_le_univ _).trans (by simpa using ok.sizes.1)
  have u₁ : ((p.T₁ - p.f : ℕ) : ℝ) ≤ 256 := by exact_mod_cast (Nat.sub_le _ _).trans t₁
  have u₂ : ((p.T₂ - p.f : ℕ) : ℝ) ≤ 256 := by exact_mod_cast (Nat.sub_le _ _).trans t₂
  obtain ⟨d₁, d₂, w₁, w₂⟩ := ok.widths
  constructor
  · by_contra! l
    have : p.dev.1 ^ 2 ≤ 9 := by nlinarith
    nlinarith [mul_le_mul u₁ this (by positivity) (by norm_num : (0 : ℝ) ≤ 256)]
  · by_contra! l
    have : p.dev.2 ^ 2 ≤ 9 := by nlinarith
    nlinarith [mul_le_mul u₂ this (by positivity) (by norm_num : (0 : ℝ) ≤ 256)]

theorem numbers_of (t : Translates) (c : TranslatorCalls) (s : Shown) (n : Noise) (u : InNumbers) : NumbersOnMessages :=
  fun p R d C C' Q W start fake F₀ A h h' m a ok hR fit dev hC hf hQ ratio calls => by
    have three := three_le_dev ok
    have under : Under p.dev (drawn d) roundings (Real.exp (bits 88.4)) := dev ▸ n d fit (dev ▸ three.1) (dev ▸ three.2)
    obtain ⟨b, cnt⟩ := (s p W C Q).1 (drawn d) roundings _ F₀ start fake (fun w => translate C Q C' (A w)) under ratio
    have cB := cnt h (17 * m) m fun w => c p R C C' Q _ (A w) h h' m (calls w)
    refine ⟨cB, ?_⟩
    have e := t p R C C' Q W (drawn d) start A h h' m ok hR hC hf calls
    have f := u p C Q _ _ _ _ a ok ((card_le_card hC).trans hf.le) hQ cB
    have pos : 0 ≤ F₀ := by
      by_contra! l
      obtain ⟨x, hx⟩ := start.support_nonempty
      have := ratio x
      rw [ENNReal.ofReal_of_nonpos l.le, zero_mul] at this
      exact hx (le_antisymm this zero_le)
    rw [← Real.exp_nat_mul] at b
    push_cast at b
    have g := mul_le_mul_of_nonneg_left f (mul_nonneg pos (Real.exp_pos (Q * p.N * bits 88.4)).le)
    linarith

end LargeTables.Wire
