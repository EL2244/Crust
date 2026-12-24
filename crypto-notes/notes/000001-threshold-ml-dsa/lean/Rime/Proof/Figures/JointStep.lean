import Rime.Proof.Figures.Joint
import Rime.Proof.Figures.PlanMore
import Rime.Proof.Figures.Three
open Common
noncomputable section
namespace Rime.Constants
open Classical Shared.Games Real Rime.Core
open scoped ENNReal
variable {α β : Type}
def fateEquiv : Fate ≃ Pair ⊕ B 8 ⊕ Unit where
  toFun | .accept Z => .inl Z | .excuse U => .inr (.inl U) | .mark => .inr (.inr ())
  invFun | .inl Z => .accept Z | .inr (.inl U) => .excuse U | .inr (.inr _) => .mark
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | _ | _ <;> rfl
theorem tsum_sum' (f : α ⊕ β → ℝ≥0∞) : ∑' x, f x = ∑' a, f (.inl a) + ∑' b, f (.inr b) :=
  Summable.tsum_sum ENNReal.summable ENNReal.summable
theorem tsum_fate (f : Fate → ℝ≥0∞) : ∑' x, f x = ∑' Z, f (.accept Z) + ∑' U, f (.excuse U) + f .mark := by
  rw [← fateEquiv.symm.tsum_eq, tsum_sum', tsum_sum', tsum_fintype (f := fun u : Unit => _), Fintype.sum_unique, add_assoc]
  rfl
theorem step_cases (v : Verdict) (a e m : β) :
    realStep.match_1 (fun _ => β) v (fun _ => a) (fun _ => e) (fun _ => m) = byVerdict a e m v := by cases v <;> rfl
theorem realStep_eq {P : Place} (h : P.Phi < 2 ^ 64) (A : Mat) (s : Pair) (c : Challenge) (w : Vec 6 Fq) :
    realStep P A s c w = (onCoset A (wide 1 P.V 0) w).bind fun x => (verdictLaw P c (scaled s) x).bind
      (byVerdict (PMF.pure (.accept (shift c s x))) ((excused P).map .excuse) (PMF.pure .mark)) := by
  unfold realStep
  simp only [step_cases]
  exact congrArg _ (funext fun x => rule_late h c (scaled s) x _ _ _)
def back (c : Challenge) (s z : Pair) : Pair := (z.1 - scale c s.1, z.2 - scale c s.2)
def backEquiv (c : Challenge) (s : Pair) : Pair ≃ Pair :=
  ⟨back c s, shift c s, fun z => by simp [back, shift], fun z => by simp [back, shift]⟩
section
variable (x : PMF Pair) (k : Pair → PMF Verdict) (e : PMF (B 8)) (c : Challenge) (s : Pair)
def fates : PMF Fate := x.bind fun y => (k y).bind (byVerdict (PMF.pure (.accept (shift c s y))) (e.map .excuse) (PMF.pure .mark))
theorem excuse_apply (U : B 8) : e.map Fate.excuse (.excuse U) = e U := map_inj_apply (fun _ _ => Fate.excuse.inj) e U
theorem fates_accept (Z : Pair) : fates x k e c s (.accept Z) = x (back c s Z) * k (back c s Z) .accept := by
  rw [fates, PMF.bind_apply, tsum_eq_single (back c s Z)]
  · have : shift c s (back c s Z) = Z := (backEquiv c s).left_inv Z
    simp [tsum_verdict, byVerdict, this]
  · intro y hy
    have : Z ≠ shift c s y := fun h => hy (by rw [h]; exact ((backEquiv c s).right_inv y).symm)
    simp [tsum_verdict, byVerdict, this]
theorem fates_excuse (U : B 8) : fates x k e c s (.excuse U) = x.bind k .excuse * e U := by
  rw [fates, PMF.bind_apply, PMF.bind_apply, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [PMF.bind_apply, tsum_verdict]
  simp only [byVerdict, excuse_apply]
  simp [mul_assoc]
theorem fates_mark : fates x k e c s .mark = x.bind k .mark := by
  rw [fates, PMF.bind_apply, PMF.bind_apply]
  refine tsum_congr fun y => ?_
  rw [PMF.bind_apply, tsum_verdict]
  simp [byVerdict]
end
theorem ideal_apply (P : Place) (A : Mat) (u : Vec 6 Fq) {m : ℝ} (hm : 0 ≤ m) (h : 0 < 1 - 1 / placeM P - m) :
    let I := idealStep P (m / (1 - 1 / placeM P)) A u
    (∀ Z, I (.accept Z) = .ofReal (1 / placeM P) * onCoset A (wide 1 P.V 0) u Z) ∧
    (∀ U, I (.excuse U) = .ofReal (1 - 1 / placeM P - m) * excused P U) ∧ I .mark = .ofReal m := by
  intro I
  have ha : 0 ≤ 1 / placeM P := by unfold placeM; positivity
  generalize hq : onCoset A (wide 1 P.V 0) u = q
  generalize hb : 1 / placeM P = a at *
  have h1 : 0 < 1 - a := by linarith
  have hr : m / (1 - a) ≤ 1 := by rw [div_le_one h1]; linarith
  have hr0 : 0 ≤ m / (1 - a) := by positivity
  have e (v : Fate) : I v = .ofReal (1 - a) * (.ofReal (1 - m / (1 - a)) * (excused P).map Fate.excuse v +
      .ofReal (m / (1 - a)) * (PMF.pure Fate.mark : PMF Fate) v) + .ofReal a * q.map Fate.accept v := by
    simp only [I, idealStep, declined, hb, hq]
    rw [PMF.bind_apply, tsum_bool, coin_true (by linarith), coin_false ha (by linarith), PMF.bind_apply, tsum_bool,
      coin_true hr, coin_false hr0 hr]
    rfl
  refine ⟨fun Z => ?_, fun U => ?_, ?_⟩
  · rw [e, map_inj_apply (fun _ _ => Fate.accept.inj)]; simp
  · rw [e, excuse_apply]
    have : ENNReal.ofReal (1 - a) * .ofReal (1 - m / (1 - a)) = .ofReal (1 - a - m) := by
      rw [← ENNReal.ofReal_mul h1.le]; congr 1; field_simp
    simp [← this, mul_assoc]
  · have : ENNReal.ofReal (1 - a) * .ofReal (m / (1 - a)) = .ofReal m := by
      rw [← ENNReal.ofReal_mul h1.le]; congr 1; field_simp
    rw [e]; simp [this]
theorem term_mul {a : ℝ} {p q p' q' : ℝ≥0∞} (hp : p ≠ ∞) (hq : q ≠ ∞) (hp' : p' ≠ ∞) (hq' : q' ≠ ∞) :
    (p * p') ^ a * (q * q') ^ (1 - a) = p ^ a * q ^ (1 - a) * (p' ^ a * q' ^ (1 - a)) := by
  rw [ENNReal.mul_rpow_of_ne_top hp hp', ENNReal.mul_rpow_of_ne_top hq hq']; ring
theorem moment_self_le {a : ℝ} (ha : 0 < a) (p : PMF α) : moment a p p ≤ 1 := by
  rw [← p.tsum_coe]
  refine ENNReal.tsum_le_tsum fun x => ?_
  by_cases h : p x = 0
  · simp [h, ha]
  · rw [← ENNReal.rpow_add _ _ h (p.apply_ne_top x)]; simp
theorem step : Step := by
  intro ℓ hℓ P hP A s c w u a m y f r ha hm hq hy hf hr x k hF h0 hle hR
  have hM : 0 < placeM P := exp_pos _
  have ha0 : 0 < a := by linarith
  obtain ⟨i1, i2, i3⟩ := ideal_apply P A u hm.le hq
  obtain ⟨t1, t2, t3⟩ := three_apply (a := 1 / placeM P) (by positivity) hm.le hq
  have eR : realStep P A s c w = fates x k (excused P) c s := realStep_eq (phi_lt ℓ hℓ P hP) A s c w
  rw [moment, tsum_verdict, t1, t2, t3] at hF
  rw [eR, moment, tsum_fate]
  simp only [i1, i2, i3, fates_accept, fates_excuse, fates_mark]
  generalize onCoset A (wide 1 P.V 0) u = q at *
  set Ta := x.bind k .accept ^ a * ENNReal.ofReal (1 / placeM P) ^ (1 - a) with hTa
  have top := (x.bind k).apply_ne_top
  have acc : ∑' Z, (x (back c s Z) * k (back c s Z) .accept) ^ a * (ENNReal.ofReal (1 / placeM P) * q Z) ^ (1 - a) ≤
      Ta * (1 + .ofReal r) := by
    refine le_of_eq_of_le ?_ (mul_le_mul' le_rfl hR)
    rw [moment, ← (backEquiv c s).tsum_eq fun z => after x k (· = .accept) z ^ a * _ ^ (1 - a), ← ENNReal.tsum_mul_left]
    refine tsum_congr fun Z => ?_
    have e1 : (q.map fun z => (z.1 - scale c s.1, z.2 - scale c s.2)) (backEquiv c s Z) = q Z :=
      map_inj_apply (backEquiv c s).injective q Z
    have e2 : x (back c s Z) * k (back c s Z) .accept = x.bind k .accept * after x k (· = .accept) (backEquiv c s Z) := by
      rw [after_apply h0, ← mul_assoc, ENNReal.mul_inv_cancel h0 (top _), one_mul]; rfl
    rw [e1, e2, term_mul (top _) ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  have exc : ∑' U, (x.bind k .excuse * excused P U) ^ a * (ENNReal.ofReal (1 - 1 / placeM P - m) * excused P U) ^ (1 - a) ≤
      x.bind k .excuse ^ a * ENNReal.ofReal (1 - 1 / placeM P - m) ^ (1 - a) := by
    simp only [term_mul (top _) ENNReal.ofReal_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    rw [ENNReal.tsum_mul_left]
    exact mul_le_of_le_one_right' (moment_self_le ha0 _)
  have hT : Ta ≤ .ofReal ((1 + y) ^ a / placeM P) := by
    refine (mul_le_mul' (ENNReal.rpow_le_rpow hle ha0.le) le_rfl).trans (le_of_eq ?_)
    rw [rpow_ofReal ha0.le (by positivity) (by positivity), div_rpow (by positivity) hM.le, div_rpow zero_le_one hM.le,
      one_rpow, rpow_sub hM, rpow_one]
    have : 0 < placeM P ^ a := rpow_pos_of_pos hM a
    congr 1; field_simp
  calc _ ≤ Ta * (1 + .ofReal r) + x.bind k .excuse ^ a * ENNReal.ofReal (1 - 1 / placeM P - m) ^ (1 - a) +
        x.bind k .mark ^ a * ENNReal.ofReal m ^ (1 - a) := add_le_add (add_le_add acc exc) le_rfl
    _ = (Ta + x.bind k .excuse ^ a * ENNReal.ofReal (1 - 1 / placeM P - m) ^ (1 - a) +
        x.bind k .mark ^ a * ENNReal.ofReal m ^ (1 - a)) + Ta * .ofReal r := by ring
    _ ≤ 1 + .ofReal f + .ofReal ((1 + y) ^ a / placeM P) * .ofReal r := add_le_add hF (mul_le_mul' hT le_rfl)
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hf,
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1; ring
end Rime.Constants
