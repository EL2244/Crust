import Ogive.Proof.Attempt.LocalReal
import Rime.Proof.Figures.Smooth
/-! # The ideal attempt of three signers: the hidden nonces become one summed response -/
noncomputable section
namespace Ogive.Local
open Classical Function Common Real Three
open Finset hiding image
open scoped ENNReal
open Rime (Challenge)
open Rime.Constants (Good ec wide onCoset RealPair)
open AllLive (shift)
open RimeCapped (coin)
variable {h : ℕ}

theorem centre_eq (c : Challenge) (X : Fin h → Pair) {sp s : Pair} (e : ∑ j, X j = sp + 3 • s) :
    ∑ j, third c (X j) + (fun i => ((shift c s).1 i : ℝ), fun i => ((shift c s).2 i : ℝ)) = third c sp := by
  have key {n : ℕ} (Y : Fin h → Vec n ℤ) (a b : Vec n ℤ) (e : ∑ j, Y j = a + 3 • b) (i) :
      ∑ j, -((scale c (Y j) i : ℤ) : ℝ) / 3 + (scale c b i : ℤ) = -((scale c a i : ℤ) : ℝ) / 3 := by
    have : ∑ j, scale c (Y j) i = scale c a i + 3 * scale c b i := by
      rw [← Finset.sum_apply, ← scale_sum, e, scale_add, show 3 • b = (3 : ℤ) • b from rfl, scale_smul]; rfl
    rw [← sum_div, sum_neg_distrib, ← Int.cast_sum, this]; push_cast; ring
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · rw [Prod.fst_add, Prod.fst_sum, Pi.add_apply, Finset.sum_apply]
    exact key (fun j => (X j).1) sp.1 s.1 (by rw [← Prod.fst_sum, e]; rfl) i
  · rw [Prod.snd_add, Prod.snd_sum, Pi.add_apply, Finset.sum_apply]
    exact key (fun j => (X j).2) sp.2 s.2 (by rw [← Prod.snd_sum, e]; rfl) i
/-- The sum of h vectors on cosets, moved by c s. -/
theorem peeled (mv : Moves) {A : Mat} (hA : Good A) {V : ℕ} (hV : 2 * 1183 ^ 2 ≤ V) (h1 : 1 ≤ h) (c : Challenge) (X : Fin h → Pair)
    {sp s : Pair} (e : ∑ j, X j = sp + 3 • s) (w : Fin h → Vec 6 Fq) :
    RatioLe (.ofReal ec ^ h) ((each h fun j => onCoset A (wide 1 V (third c (X j))) (w j)).map fun y => ∑ j, y j + shift c s)
      (onCoset A (wide h V (third c sp)) (scale c (image A s) + ∑ j, w j)) := by
  have p : RatioLe _ _ _ := Rime.Constants.peel A V hA hV h h1 (fun j => third c (X j)) w
  have q := p.map (· + shift c s)
  rw [PMF.map_comp, ← PMF.monad_map_eq_map _ (onCoset ..), mv A h V _ _ _ h1 (by omega), centre_eq c X e, add_comm (∑ j, w j)] at q
  exact image_scale A c s ▸ q

variable {Γ : Setting} {A : Mat} (r : Γ.Party → Pair) (s : Pair) (k : Kind Γ) (x : Known Γ) (c : Challenge) {e : Fin h → Fin 3}
theorem idealPart_fst (star : Vec 6 Fq) :
    (Core.idealPart (M := model Γ) A r star k x c).map Prod.fst = Core.Sim.values (hiddenSet k.1) := by
  refine ext_mean fun g => ?_
  simp only [Core.idealPart, mean_map, mean_bind', mean_pure', mean_const]; rfl
theorem ideal_le (mv : Moves) (sh : Shapes) (hA : Good A) (hV : 2 * 1183 ^ 2 ≤ Γ.ρ.V) (L : Lists (hiddenSet k.1) e) (hh : #(hiddenSet k.1) = h)
    (hs : Sound A k.1 x) : RatioLe (.ofReal ec ^ h)
      ((idealAttempt Γ.ρ A c (fun j => triple (update r Γ.u s) k.1 (e j)) (knownCount A r k.1 x c)).map (shown Γ.ρ c e s))
      (Core.idealPart (M := model Γ) A r (image A s) k x c) := by
  have h1 : 1 ≤ h := hh ▸ card_pos.2 ⟨_, (sh Γ k).1⟩
  have sum := (L.sum_eq _).symm.trans ((sh Γ k).2.2 r s).2
  refine ratioLe_of_means fun φ _ => ?_
  simp only [idealAttempt, Core.idealPart, model, hh, if_pos hs, values_eq L, L.sum_eq, L.spread_at, mean_map, mean_bind', mean_pure', ← mean_mul]
  refine mean_mono _ fun v _ => mean_mono _ fun b _ => ?_
  have := (peeled mv hA hV h1 c _ sum fun j => Γ.ρ.point (v j)).mean_le fun z => φ (spread e v, if b then some z.1 else none)
  rw [mean_map, ← mean_mul] at this
  refine le_of_eq_of_le (mean_congr _ fun y _ => ?_) this
  cases b <;> rfl
/-- If a known draw fails, both attempts miss. -/
theorem realPart_off (hs : ¬ Sound A k.1 x) : Core.realPart (exact Γ) A r s k x c =
    (Core.valuesOf (M := model Γ) A k <$> Core.nonces (exact Γ) A k).map (·, none) := by
  refine ext_mean fun g => ?_
  unfold Core.realPart
  rw [mean_map, mean_map', mean_bind']
  simp only [exact, Three.laws, if_neg hs, mean_bind', mean_pure']; rfl
theorem idealPart_off (star : Vec 6 Fq) (hs : ¬ Sound A k.1 x) : Core.idealPart (M := model Γ) A r star k x c =
    (Core.Sim.values (hiddenSet k.1)).map (·, none) := by
  refine ext_mean fun g => ?_
  simp only [Core.idealPart, model, if_neg hs, mean_map, mean_bind', mean_pure', RimeCapped.mean_coin le_rfl zero_le_one, ENNReal.ofReal_zero,
    zero_mul, zero_add, sub_zero, ENNReal.ofReal_one, one_mul, Bool.false_eq_true, if_false, mean_const]
theorem realPart_fst : (Core.realPart (exact Γ) A r s k x c).map Prod.fst =
    Core.valuesOf (M := model Γ) A k <$> Core.nonces (exact Γ) A k := by
  refine ext_mean fun g => ?_
  simp only [Core.realPart, mean_map, mean_map', mean_bind', mean_pure', mean_const]
/-- The values of the hidden nonces are nearly uniform. -/
theorem values_le (gd : GridDraws) (hV : 1183 ^ 2 < Γ.ρ.V) (gr : Γ.ρ.Gridded) (hA : Good A) :
    RatioLe (.ofReal (ec ^ 3)) (Core.valuesOf (M := model Γ) A k <$> Core.nonces (exact Γ) A k) (Core.Sim.values (hiddenSet k.1)) := by
  have one : RatioLe (.ofReal ec) ((Γ.ρ.exactNonce A).map fun y => Γ.ρ.value (image A y)) (unif _) := by
    have := (gd Γ.ρ A hV gr hA 1 0 0 le_rfl).1.1
    simp only [sub_zero] at this
    exact this
  have e := each_map (fun i => if i ∈ hiddenSet k.1 then Γ.ρ.exactNonce A else pure 0)
    fun i y => if i ∈ hiddenSet k.1 then Γ.ρ.value (image A y) else 0
  rw [ENNReal.ofReal_pow (zero_le_one.trans one_le_ec)]
  refine (congrArg (RatioLe _ · _) e).mp (ratioLe_each_pow 3 fun i => ?_)
  split_ifs
  · exact one
  · exact .of_eq (PMF.pure_map _ _) (ENNReal.one_le_ofReal.2 one_le_ec)
end Ogive.Local
