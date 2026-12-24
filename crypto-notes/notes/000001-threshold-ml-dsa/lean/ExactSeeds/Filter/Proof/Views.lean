import ExactSeeds.Filter.Statement.Online
import ExactSeeds.Filter.Proof.Rates
import ExactSeeds.Filter.Proof.Moment
import ExactSeeds.Proof.One
/-! # Plain views as functions of a draw and a mask -/
noncomputable section
namespace ExactSeeds.Filter.Proof
open Classical Finset ExactSeeds.Proof
open Common hiding law
open Online (Setting opening)
open ExactSeeds.Proof.One (Draw lowPart opened cuts shiftW shiftY sigOn KeyGood)
open LowerBounds.Exact (law Plain fixedHash cAt ctAt law_bind law_pure law_map law_sample law_sample_bind)
open scoped BigOperators ENNReal
attribute [local irreducible] Banded doubt tops sampleInBall scale leakW leakY

/-! ## Masses -/

/-- A draw with the hidden summand of a gate. -/
def gated (d : PMF Draw) : PMF (Draw × Gate) := d.bind fun z => (unif Gate).map (z, ·)
theorem mean_gated (d : PMF Draw) (g : Draw × Gate → ℝ≥0∞) : mean (gated d) g = mean d fun z => mean (unif Gate) fun m => g (z, m) := by
  simp only [gated, mean_bind, mean_map]
/-- The mass of the points of `E` that `f` sends to `v`. -/
def mass {α V : Type} (P : PMF α) (E : α → Prop) (f : α → V) (v : V) : ℝ≥0∞ := mean P fun z => ind (E z) * ind (f z = v)
theorem tsum_mass {α V : Type} (P : PMF α) (E : α → Prop) (f : α → V) (φ : V → ℝ≥0∞) :
    ∑' v, φ v * mass P E f v = mean P fun z => ind (E z) * φ (f z) := by
  simp only [mass, mean, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  refine tsum_congr fun z => ?_
  rw [tsum_eq_single (f z) fun v n => by rw [ind_neg (Ne.symm n)]; simp, ind_pos rfl]; ring
theorem mass_le_one {α V : Type} (P : PMF α) (E : α → Prop) (f : α → V) (v : V) : mass P E f v ≤ 1 :=
  mean_le_one _ fun _ => mul_le_one' (ind_le_one _) (ind_le_one _)

/-- The nonce on `Y'` is the nonce on `Y` given no place in the hole. -/
theorem short_scaled {r : ℕ} (hr : r ≤ 196) (n : ℕ) (g : Vec n ℤ → ℝ≥0∞) :
    mean (nonce n) (fun y => ind (∀ i, ¬ HoleY r (y i)) * g y) = .ofReal ((1 - 2 * r / 1048576) ^ (n * 256)) * mean (short r n) g := by
  have key (g : Vec n ℤ → ℝ≥0∞) : mean (nonce n) (fun y => ind (∀ i, ¬ HoleY r (y i)) * g y) =
      ((1048575 - 2 * r : ℕ) + 1) ^ (n * 256) / ((1048575 : ℕ) + 1) ^ (n * 256) * mean (short r n) g := by
    rw [One.mean_box, One.mean_box, scaled_div (by simp) (by simp), sum_ind_mul]
    refine congrArg (fun s => (∑ u ∈ s, g u) / _) (ext fun u => ?_)
    rw [mem_filter, One.mem_boxSet, One.mem_boxSet, ← forall_and]
    refine forall_congr' fun i => ⟨fun h => ?_, fun h => ?_⟩
    · have := (outside r _ (by omega) (by omega) (by omega)).1 h.2; omega
    · exact ⟨by omega, (outside r _ (by omega) (by omega) (by omega)).2 (by omega)⟩
  have one := key fun _ => 1
  simp only [mul_one, mean_const] at one
  rw [key, ← one, ← ofReal_pr, part_out hr]

/-! ## Views -/

/-- The summands as integers. -/
def sums {f : ℕ} (named : Named f) : Tops → Vec 6 ℤ := fun a k => (named a k).val
theorem sums_range {S : Setting} (named : Named S.f) (a k) : 0 ≤ sums named a k ∧ sums named a k ≤ S.f * 1023 := by
  have := (named a k).2
  unfold sums; omega
/-- The view is accepted. -/
def Acc (v : View) : Prop := v.sig ≠ none
variable (S : Setting) (t : Vec 6 Fq) (c : Tops → Chal) (named : Named S.f)
/-- The view in which the low part `u` opens under the mask `m`. -/
def openAt (a : Tops) (k : Chal) (u : Vec 6 ℤ) (sig : Option Sig) (m : Gate) : View :=
  (a, .opened (opened S t a k u true (sums named a) m).1 (opened S t a k u true (sums named a) m).2 sig)
theorem law_opens (a : Tops) (k : Chal) (u : Vec 6 ℤ) (sig : Option Sig) :
    law (opens S t named a k u sig : Plain View) = (unif Gate).map (openAt S t named a k u sig) := by
  simp only [opens, opening, law_map, law_sample_bind, law_pure, PMF.map_bind, PMF.pure_map]
  refine congrArg _ (funext fun m => ?_)
  simp only [Function.comp, openAt, opened, sums]
  congr
/-- The plain view of a draw and a mask, under the shifts `eW` and `eY`. -/
def viewOn (eW : Tops → Vec 6 ℤ) (eY : Tops → Vec 5 ℤ) (sig : Draw → Sig) (z : Draw × Gate) : View :=
  let a := tops z.1.2
  if ¬ AllPass (leakW z.1.2 (eW a)) then (a, .refusedW) else if ¬ S.σ.ClearY (leakY z.1.1 (eY a)) then (a, .refusedY)
  else openAt S t named a (c a) (lowPart z.1.2 (eW a)) (if Few t a (c a) (lowPart z.1.2 (eW a)) then some (sig z.1) else none) z.2
variable {S t c named} {eW : Tops → Vec 6 ℤ} {eY : Tops → Vec 5 ℤ} {sig sig' : Draw → Sig}
theorem acc_viewOn {z : Draw × Gate} : Acc (viewOn S t c named eW eY sig z) ↔ AllPass (leakW z.1.2 (eW (tops z.1.2))) ∧
    S.σ.ClearY (leakY z.1.1 (eY (tops z.1.2))) ∧ Few t (tops z.1.2) (c (tops z.1.2)) (lowPart z.1.2 (eW (tops z.1.2))) := by
  unfold viewOn
  dsimp only
  split_ifs <;> simp [Acc, View.sig, openAt, *]
section Finer
variable {x x' : Draw} {m m' : Gate} {D : Tops → Vec 6 (Finset ℤ)}
theorem stays_of_finer {ρ : Row} (hr : ρ.r ≤ 196) (h : finer D x m = finer D x' m') (hx : Stays S.σ ρ x) : Stays S.σ ρ x' := by
  refine ⟨fun i c => ?_, fun b => ⟨fun k c => ?_, fun k c => ?_, One.leakW_of_finer h 0 ▸ (hx.2 b).2.2⟩⟩
  · have hi : (if kindY (x.1 i) = .far then none else some (x.1 i)) = if kindY (x'.1 i) = .far then none else some (x'.1 i) :=
      congrFun (congrArg (·.1) h) i
    have n : kindY (x'.1 i) ≠ .far := by
      unfold HoleY at c; unfold kindY
      split_ifs <;> first | omega | simp
    rw [if_neg n] at hi
    split_ifs at hi
    exact hx.1 i (Option.some.inj hi ▸ c)
  all_goals
    have s := One.sum_of_finer h k
    have o := (outW_iff hr).1 ⟨(hx.2 b).1 k, (hx.2 b).2.1 k⟩
    have b' := (m' k).2
    have o' : ρ.r ≤ kappa (x'.2 k) ∧ kappa (x'.2 k) ≤ 523775 - ρ.r := by
      rcases One.mask_of_finer h k with q | ⟨q, -⟩
      · rw [q] at s; omega
      · simp only [G] at q; omega
  exacts [((outW_iff hr).2 o').1 c, ((outW_iff hr).2 o').2 c]
theorem view_of_finer (he : ∀ a k, |eW a k| ≤ 196) (h : finer (cuts S.B t c eW (sums named)) x m = finer (cuts S.B t c eW (sums named)) x' m')
    (n : ¬ Acc (viewOn S t c named eW eY sig (x, m))) : viewOn S t c named eW eY sig (x, m) = viewOn S t c named eW eY sig (x', m') := by
  rw [acc_viewOn] at n
  simp only [viewOn, ← One.tops_of_finer h, ← One.leakW_of_finer h, ← One.leakY_of_finer h] at n ⊢
  split_ifs with p q f f' f'
  · exact absurd ⟨p, q, f⟩ n
  · exact absurd ⟨p, q, f⟩ n
  · exact absurd ((One.few_of_finer lowTest he (sums_range named) h p).2 f') f
  · simp only [openAt, One.opened_of_finer h true _ fun _ => rfl]
  · rfl
  · rfl
end Finer
/-- A test on views that are not accepted has nearly the same mean in the real and in the middle run. -/
theorem wide_views {ρ : Row} (hr : ρ.r ≤ 196) (A : Mat) (he : ∀ a k, |eW a k| ≤ 196) (φ : View → ℝ≥0∞) (h1 : ∀ v, φ v ≤ 1) (h0 : ∀ v, Acc v → φ v = 0) :
    mean (gated (realDraw A)) (fun z => ind (Stays S.σ ρ z.1) * φ (viewOn S t c named eW eY sig z)) ≤
      mean (gated middleDraw) (fun z => ind (Stays S.σ ρ z.1) * φ (viewOn S t c named eW eY sig z)) + .ofReal (wide S.B A) := by
  rw [mean_gated, mean_gated]
  refine (One.mean_wide A (One.card_cuts S.B t c eW (sums named)) (fun x m => ind (Stays S.σ ρ x) * φ (viewOn S t c named eW eY sig (x, m)))
    (fun _ _ => mul_le_one' (ind_le_one _) (h1 _)) fun x m x' m' h => ?_).1
  rw [ind_congr ⟨stays_of_finer hr h, stays_of_finer hr h.symm⟩]
  by_cases n : Acc (viewOn S t c named eW eY sig (x, m))
  · by_cases n' : Acc (viewOn S t c named eW eY sig (x', m'))
    · rw [h0 _ n, h0 _ n']
    · rw [view_of_finer he h.symm n']
  · rw [view_of_finer he h n]
theorem wide_stays {ρ : Row} (hr : ρ.r ≤ 196) (S : Setting) (A : Mat) :
    mean middleDraw (fun x => ind (Stays S.σ ρ x)) ≤ mean (realDraw A) (fun x => ind (Stays S.σ ρ x)) + .ofReal (wide S.B A) := by
  simpa only [mean_const] using (One.mean_wide A (B := S.B) (D := fun _ _ => ∅) (fun _ _ => Nat.zero_le _) (fun x _ => ind (Stays S.σ ρ x))
    (fun _ _ => ind_le_one _) fun x m x' m' h => ind_congr ⟨stays_of_finer hr h, stays_of_finer hr h.symm⟩).2

theorem law_branch {p q : Prop} {v v' : View} {P : Plain View} {g : Gate → View} (h : law P = (unif Gate).map g) :
    law (if ¬ p then pure v else if ¬ q then pure v' else P) = (unif Gate).map fun m => if ¬ p then v else if ¬ q then v' else g m := by
  split_ifs
  exacts [h, (law_pure _).trans (PMF.map_const _ _).symm, (law_pure _).trans (PMF.map_const _ _).symm]
variable (H : Bytes → Out) (S) (A : Mat) (s : Pair) (mu : Bytes) (named)
/-- The plain view under the key. -/
abbrev keyView := viewOn S (image A s) (cAt H mu) named (shiftW H s mu) (shiftY H s mu) (sigOn H A s mu)
theorem law_plain (y : Vec 5 ℤ) : law (plain (fixedHash H) S A s mu named y) =
    (unif Gate).map fun m => keyView S named H A s mu ((y, A.app (modq y)), m) := by
  simp only [plain, challengeOf_fixed, LowerBounds.Exact.prog_pure_bind]
  exact law_branch (law_opens ..)
theorem law_accepted (σ : Sig) : law (accepted (fixedHash H) S A t named σ) = (unif Gate).map (openAt S t named
    (One.planOf H A t σ).w1 (One.planOf H A t σ).c (One.planOf H A t σ).u (some σ)) := by
  simp only [accepted, fixedHash, LowerBounds.Exact.prog_pure_bind, law_opens, One.planOf]
variable {s} in
/-- On a kept draw, an accepted view is the view of the signature of the stock pass. -/
theorem accepted_le {ρ : Row} (hb : ρ.both = true) (k1 : size s.1 ≤ 4) (k2 : size s.2 ≤ 4) {v : View} (hv : Acc v) :
    mass (gated (realDraw A)) (fun z => Stays S.σ ρ z.1) (keyView S named H A s mu) v ≤
      mean (law (Stock.attempt (fixedHash H) 55 A s mu)) fun o => o.elim 0 fun σ => law (accepted (fixedHash H) S A (image A s) named σ) v := by
  rw [mass, mean_gated, split, law_sample_bind, mean_bind, realDraw, mean_map']
  refine mean_mono _ fun y hy => ?_
  by_cases g : Stays S.σ ρ (y, A.app (modq y)) ∧ KeyGood H S A s mu (y, A.app (modq y))
  · rw [One.pass_of_good lowTest countRule exact k1 k2 (nonce_range hy) g.2, law_pure, mean_pure, Option.elim_some, law_accepted,
      One.planOf_good lowTest k2 g.2, ← mean_ind_eq, mean_map]
    refine mean_mono _ fun m _ => (mul_le_of_le_one_left' (ind_le_one _)).trans (ind_mono fun e => e ▸ ?_)
    simp only [keyView, viewOn, One.planOn]
    rw [if_neg (not_not.2 (show AllPass _ from g.2.1.2)), if_neg (not_not.2 g.2.2.1), if_pos (show Few _ _ _ _ from g.2.2.2)]
  · refine le_trans (le_of_eq ((mean_congr _ fun m _ => ?_).trans (mean_const _ 0))) zero_le
    rw [← ind_and]
    refine ind_neg fun ⟨k, e⟩ => g ⟨k, ?_⟩
    obtain ⟨a, b, c⟩ := acc_viewOn.1 (e ▸ hv)
    exact ⟨⟨near_leakW _ 0 _ ▸ (k.2 hb).2.2, a⟩, b, c⟩
variable (t) (ρ : Row)
/-- The view with no shift, and the uncapped view. -/
abbrev zeroView := viewOn S t (cAt H mu) named 0 0 fun _ => ⟨[], 0, fun _ => false⟩
def freeView (z : Draw × Gate) : View := openAt S t named (tops z.1.2) (cAt H mu (tops z.1.2)) (lowPart z.1.2 0) none z.2
def Spills (x : Draw) : Prop := (AllPass (leakW x.2 0) ∧ AllPass (leakY x.1 0) ∧ S.σ.Over (leakW x.2 0) (leakY x.1 0)) ∧
  ¬ Few t (tops x.2) (cAt H mu (tops x.2)) (lowPart x.2 0)
theorem mean_refusing (φ : View → ℝ≥0∞) : 2 * mean (law (refusing (fixedHash H) S ρ t mu named)) (fun o => o.elim 0 φ) =
    mean (gated middleDraw) (fun z => ind (Stays S.σ ρ z.1 ∧ ¬ Acc (zeroView S t named H mu z)) * φ (zeroView S t named H mu z)) +
      mean (gated middleDraw) fun z => ind (Spills S t H mu z.1) * φ (freeView S t named H mu z) := by
  rw [mean_gated, mean_gated, ← mean_add, refusing, law_sample_bind, mean_bind, ← mean_mul]
  refine congrArg _ (funext fun ⟨y, w⟩ => ?_)
  simp only [challengeOf_fixed, LowerBounds.Exact.prog_pure_bind, law_sample_bind, mean_bind, One.mean_bool, Bool.false_eq_true, if_false, if_true,
    acc_viewOn, Spills, freeView, zeroView, viewOn, Pi.zero_apply, ← One.lowPart_zero]
  rw [show sampleInBall (H (take 48 (H (mu ++ w1Encode (tops w))))) = cAt H mu (tops w) from rfl]
  generalize cAt H mu (tops w) = k
  generalize Stays S.σ ρ (y, w) = p₁
  generalize AllPass (leakW w 0) = p₂
  generalize S.σ.ClearY (leakY y 0) = p₃
  generalize AllPass (leakY y 0) = p₄
  generalize S.σ.Over (leakW w 0) (leakY y 0) = p₅
  generalize Few t (tops w) k (lowPart w 0) = p₆
  congr 1
  · by_cases p₁ <;> by_cases p₂ <;> by_cases p₃ <;> by_cases p₆ <;> simp [law_map, law_opens, Acc, View.sig, openAt, *]
  · by_cases p₂ <;> by_cases p₄ <;> by_cases p₅ <;> by_cases p₆ <;> simp [law_map, law_opens, *]
end ExactSeeds.Filter.Proof
