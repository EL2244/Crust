import Wrapped.Main
import Nunatak.Proof.Wrapped
import Gyre.Online.Proof.Top
import Gyre.Online.Proof.LawView
import Gyre.Online.Proof.LawCount
import Gyre.Online.Proof.RateFail
/-! # Gyre's online signer as a wrapped preprocessing

A nonce of the Gyre circuit carries nothing, and each attempt draws its masks and its other values when its message comes,
so Gyre's signer has the form of the wrapped game with `Kn` and `Pub` trivial. What the adversary names for an attempt is
the opened value `D`; the whole view is shown when the message comes, and an accepted attempt's mask when it is opened.
The four properties are Gyre's own lemmas: `Gyre.Online.oneMass` (Fit), `Gyre.Online.uniformView` (Uniform), the count of
passing views behind `Gyre.Online.viewRate_bound` (Rare), and the definition of Gyre's attempt (Masks). The claim below is on the wrapped game. Gyre's own game
has the same bound, with ML-DSA-65's MLWE for the masks' term, in `Gyre.Online.unforgeable`. -/
noncomputable section
namespace Wrapped
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- Gyre's online signer's preprocessing and attempt. -/
abbrev gyrePrep : Prep where
  Kn := Unit
  Pub := Unit
  Arg := Vec 6 Fq
  View := Gyre.Online.View
  Rel := Vec 5 ℤ
  Early := Gyre.Online.View
  Late := Unit
  pub _ := PMF.pure ()
  zero := 0
  early v := v
  late _ := ()
  high v := v.1
  Passes _ _ := Gyre.Online.Passes
  masks := Gyre.Online.masks.map fun m => (m.1, -m.2)
  view H A s _ _ d mu b := (law (Gyre.Online.view (fixedHash H) A s b d mu)).map Prod.fst
  real H A s _ _ d mu := law (Gyre.Online.attempt (fixedHash H) A s d mu)
  fit H A t _ _ _ σ := law (Gyre.Online.fit (fixedHash H) A t σ)

theorem chal_gyre (H : Bytes → Out) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) : chal H mu w1 = Gyre.Online.cOf H mu w1 := rfl

theorem gyre_fit : gyrePrep.Fit := by
  intro H A s k g d mu x σ h1 h2
  exact Gyre.Online.oneMass H A s d mu x σ ⟨h1, h2⟩

theorem gyre_uniform : gyrePrep.Uniform := by
  intro H A s k g d mu
  have h := Gyre.Online.uniformView H A s 0 d mu
  simp only [add_zero] at h
  change (unif (Vec 6 Fq)).bind (fun b => (law (Gyre.Online.view (fixedHash H) A s b d mu)).map Prod.fst) = unif _
  refine ext_mean fun φ => ?_
  have e := congrArg (mean · fun o : Gyre.Online.View × Bytes × (Fin 256 → ℤ) => φ o.1) h
  simp only [mean_bind, mean_map] at e ⊢
  exact e

theorem gyre_rare : gyrePrep.Rare := by
  intro _ _ t cf
  let E (x : Fq) : Prop := 8 * 196 ≤ x.val ∧ x.val < q - 8 * 196
  let F (w : ZMod 16) (x : Fq) : Prop := -261683 ≤ (((x.val + w.val) / 16 : ℕ) : ℤ) - 261880 ∧
    (((x.val + w.val) / 16 : ℕ) : ℤ) - 261880 ≤ 261682
  have h1 : mean (unif (Vec 5 Fq)) (fun p => ind (∀ i, E (p i))) = ((8377281 : ℕ) / (q : ℕ)) ^ 1280 := by
    rw [unif_pi, Gyre.Online.mean_each_all _ fun _ => E]
    simp only [E, Gyre.Online.psi_rate, prod_const, card_univ, Fintype.card_fin]
  have h2 (w : Vec 6 (ZMod 16)) :
      mean (unif (Vec 6 Fq)) (fun p => ind (∀ k, F (w k) (p k))) = ((8373856 : ℕ) / (q : ℕ)) ^ 1536 := by
    rw [unif_pi, Gyre.Online.mean_each_all _ fun k => F (w k)]
    simp only [F, Gyre.Online.window_rate, prod_const, card_univ, Fintype.card_fin]
  rw [← mean_ind]
  calc mean (unif Gyre.Online.View) (fun v => ind (Gyre.Online.Passes t (cf v) v))
        ≤ mean (unif Gyre.Online.View) fun v => ind (∀ i, E (v.2.1 i)) * ind (∀ k, F (v.1 k) (v.2.2 k)) :=
        mean_mono _ fun v _ => by rw [← ind_and]; exact ind_mono fun h => ⟨h.1, h.2.1⟩
    _ = ((8377281 : ℕ) / (q : ℕ)) ^ 1280 * ((8373856 : ℕ) / (q : ℕ)) ^ 1536 := by
      rw [mean_unif_prod]
      refine (congrArg _ (funext fun w => ?_)).trans (mean_const _ _)
      rw [mean_unif_prod]
      simp only [mean_mul, h2, mean_mul_const, h1]
    _ ≤ .ofReal (19 / 100) := by
      rw [Gyre.Online.ofReal_ratio _ _ (by norm_num [q]), Gyre.Online.ofReal_ratio _ _ (by norm_num [q]),
        ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (by simpa only [Nat.cast_ofNat] using Gyre.Online.viewRate_le)
    _ = 19 / 100 := by rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp

theorem gyre_masks : gyrePrep.Masks := by
  intro H A s k g d mu
  refine ⟨ext_mean fun φ => ?_, fun r hr hn => ?_⟩
  · change mean ((law (Gyre.Online.attempt (fixedHash H) A s d mu)).map fun r => (r.1.1, r.2.isSome)) φ =
      mean (((Gyre.Online.masks.map fun m => (m.1, -m.2)).bind fun e =>
        (law (Gyre.Online.view (fixedHash H) A s (image A e) d mu)).map Prod.fst).map
          fun v => (v, decide (Gyre.Online.Passes (image A s) (chal H mu v.1) v))) φ
    simp only [mean_map, mean_bind, Gyre.Online.law_attempt, Gyre.Online.law_view, mean_pure]
    refine congrArg _ (funext fun m => congrArg _ (funext fun xi => congrArg _ (funext fun u => ?_)))
    simp only [Gyre.Online.tryOut, Gyre.Online.maskSample, Gyre.Online.viewOf]
    simp only [chal_gyre]
    split_ifs with hp <;> simp_all
  · change r ∈ (law (Gyre.Online.attempt (fixedHash H) A s d mu)).support at hr
    rw [Gyre.Online.law_attempt] at hr
    simp only [PMF.mem_support_bind_iff, PMF.support_pure, Set.mem_singleton_iff] at hr
    obtain ⟨m, -, xi, -, u, -, rfl⟩ := hr
    simp only [Gyre.Online.tryOut] at hn ⊢
    split_ifs at hn ⊢
    simp_all

/-- **Gyre's preprocessing has the wrapped form**, so the wrapped claim holds for it. -/
theorem gyre_claim (H : Bytes → Out) (expandA : Rho → Mat) (N L : ℕ) (B : gyrePrep.Forger H expandA)
    (hN : gyrePrep.Starts H expandA B N) (hL : 6 ≤ L) :
    (World.plain H expandA).Pr (gyrePrep.game H expandA B) ≤ (World.plain H expandA).euf65 true L (gyrePrep.toStock H expandA L B) +
      ∑ τ ∈ range N, (World.plain H expandA).mlwe gyrePrep.masks (gyrePrep.test H expandA L B τ) +
      N * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + N / 2 ^ 299 :=
  claim gyrePrep gyre_masks gyre_uniform gyre_fit gyre_rare H expandA N L B hN hL
end Wrapped
