import Graupel.Adaptive.Keygen.Proof.Back.Upper
import Graupel.Adaptive.Keygen.Proof.Mirrors.Step
/-! # The way back: the true code of h with its offset sends the messages of a party with moved secrets -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Back.Mirror
open Classical Finset Function Common
open Graupel.Keygen.Whole (Place Digit Target Bare Form Draw Made Padded View Public Lead Others Same Tuple tuple
  standIn rowsOf pairOf sameForms sameUploads)
open Graupel.Keygen.Whole.Messages Graupel.Keygen.Whole.Cells
open Graupel.Keygen.Whole.Mirror (Sound share_same share_congr on_same check_same factor_congr factor_second factor_third whole_row)
open Moulin (Fp)
attribute [local irreducible] rowsUnderSk rowsUnderOk Keygen.Whole.places Keygen.Whole.group
variable {P : Public} {δ : Place → ℤ} (κ : Made) (f : Draw)

/-- Two forms of h, with the sums w and w' of all shares, send the same messages once o joins the first message of the first. -/
structure Match (P : Public) (L L' : Lead) (w w' : Keygen.Whole.Held) (o : Padded) : Prop where
  rows : L.draw.rows P.table = L'.draw.rows P.table
  projected : L.draw.projected P.bits = L'.draw.projected P.bits
  share : ∀ ι v X one, Sound P ι v →
    v.share (w + X) L.draw.own one ι + (if ι = 23 then o else 0) = v.share (w' + X) L'.draw.own one ι

/-! ## The draws with moved digit masks -/
variable (P δ) in
/-- The values and draws of h with the moved secrets. -/
def shifted : Lead := ⟨κ.value + δ, 1, lessened P δ f⟩
theorem join_digit (t : Target) (w : ZMod t.p) (n : Digit → ℤ) (e : ∀ k, n ⟨t, k⟩ = Keygen.Checks.digit w.valMinAbs k) :
    Keygen.Whole.join n t = w.valMinAbs := by
  rw [← Keygen.Checks.digits_sum _ _ (Keygen.Checks.valMinAbs_small (modulus_pos t) w), Keygen.Whole.join]
  exact sum_congr rfl fun k _ => by rw [e]
theorem join_lessened (t : Target) :
    ((Keygen.Whole.join (lessened P δ f).n t : ℤ) : ZMod t.p) = (Keygen.Whole.join f.n t : ℤ) := by
  have a := join_digit t (∑ p, t.weight P.table P.bits P.weights (.secret p) * δ p) (digitsOn P δ) fun _ => rfl
  have e : Keygen.Whole.join (lessened P δ f).n t + Keygen.Whole.join (fun d => ∑ p, P.digits d (.secret p) * δ p) t =
      Keygen.Whole.join f.n t + Keygen.Whole.join (digitsOn P δ) t := by
    rw [← join_add, ← join_add]
    exact congrArg (Keygen.Whole.join · t) (funext fun d => sub_add_cancel ..)
  have := congrArg (Int.cast : ℤ → ZMod t.p) e
  rw [Int.cast_add, Int.cast_add, join_digits, a, ZMod.coe_valMinAbs] at this
  exact add_right_cancel this
theorem own_digit (d : Digit) : (lessened P δ f).own (.bare (.digit d)) =
    f.own (.bare (.digit d)) + digitsOn P δ d - ∑ p, P.digits d (.secret p) * δ p := by
  show Keygen.Whole.lowered _ _ d = Keygen.Whole.lowered _ _ d + _ - _
  simp only [Keygen.Whole.lowered, join_lessened]
  show f.n d + _ - _ - _ = _
  ring
/-- The bare masks of the true run, less what h takes from them. -/
def raised (P : Public) (δ : Place → ℤ) (R : Others) : Others :=
  { R with bare := fun | .digit d => R.bare (.digit d) + digitsOn P δ d | x => R.bare x }
variable (only : ∀ p, (∀ i, p ≠ .s2 i) → δ p = 0)
include only
theorem dealt_lessened : (lessened P δ f).dealt = f.dealt := by
  refine Prod.ext rfl (funext fun l => funext fun c => congrArg Int.cast (sum_congr rfl fun k _ => congrArg _ ?_))
  have w (p : Place) : (Target.shares l c).weight P.table P.bits P.weights (.secret p) = 0 ∨ δ p = 0 := by
    cases p
    case ok => exact .inr (only _ nofun)
    all_goals exact .inl rfl
  have zero (w : ZMod (Target.shares l c).p) (e : w = 0) (k) : Keygen.Checks.digit w.valMinAbs k = 0 := by
    rw [e, ZMod.valMinAbs_zero, digit_zero]
  have a : digitsOn P δ ⟨.shares l c, k⟩ = 0 := zero _
    (sum_eq_zero fun p _ => (w p).elim (fun e => by rw [e, zero_mul]) fun e => by rw [e, Int.cast_zero, mul_zero]) _
  have b : ∑ p, P.digits ⟨.shares l c, k⟩ (.secret p) * δ p = 0 := sum_eq_zero fun p _ => (w p).elim
    (fun e => (congrArg (· * δ p) (zero _ e k)).trans (zero_mul _)) fun e => by rw [e, mul_zero]
  show f.n _ + _ - _ = _
  rw [a, b, add_zero, sub_zero]
omit only in
/-- The difference of the two sums of all shares. -/
def apart (P : Public) (δ : Place → ℤ) : Keygen.Whole.Cell → ℤ
  | .secret p => δ p | .bare (.digit d) => -∑ p, P.digits d (.secret p) * δ p | _ => 0
omit only in
theorem whole_apart (bit : κ.bit = 1) (ω R c) : ((shifted P δ κ f).whole ω R).1 c =
    ((Keygen.Whole.real κ f).whole ω (raised P δ R)).1 c + apart P δ c := by
  rcases c with p | b | (i | r | r | d | k)
  · exact Int.cast_add ..
  · show (1 : Fin 2 → Fp) b = κ.bit b + (0 : ℤ)
    rw [bit, Int.cast_zero, add_zero]
  case digit =>
    show R.bare _ + ((lessened P δ f).own (.bare (.digit d)) : ℤ) = R.bare _ + (digitsOn P δ d : ℤ) + (f.own _ : ℤ) + (-_ : ℤ)
    rw [own_digit]; push_cast; ring
  all_goals exact (add_zero _).symm.trans (congrArg _ Int.cast_zero.symm)
theorem factor_apart (φ : Form) : ∑ c, φ.factor P.table P.bits P.weights c * apart P δ c = 0 := by
  have auto (k) : apart P δ (.secret (.auto k)) = 0 := only _ fun _ e => Place.noConfusion e
  rcases φ with b | r | r | d
  · exact sum_eq_zero fun c _ => by rcases c with _ | _ | _ <;> first | exact zero_mul _ | exact mul_zero _
  · exact sum_eq_zero fun c _ => by rcases c with _ | _ | (_ | _ | _ | _ | _) <;> first | exact zero_mul _ | exact mul_zero _
  · refine sum_eq_zero fun c _ => ?_
    rcases c with p | _ | (_ | _ | _ | _ | _)
    · cases p
      case auto => exact mul_eq_zero_of_right _ (auto _)
      all_goals exact zero_mul _
    all_goals first | exact zero_mul _ | exact mul_zero _
  · obtain ⟨-, -, -, e⟩ := digits_zero P d
    show ∑ c, (P.digits d c + if c = .bare (.digit d) then 1 else 0) * apart P δ c = _
    simp only [add_mul, sum_add_distrib, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    simp only [sum_cell, sum_bare, apart, e, zero_mul, mul_zero, sum_const_zero, add_zero, add_neg_cancel]
theorem forms_apart (bit : κ.bit = 1) (ω R) (φ : Form) :
    ∑ c, (φ.factor P.table P.bits P.weights c : Fp) * ((Keygen.Whole.real κ f).whole ω (raised P δ R)).1 c =
      ∑ c, (φ.factor P.table P.bits P.weights c : Fp) * ((shifted P δ κ f).whole ω R).1 c := by
  simp only [whole_apart κ f bit, mul_add, sum_add_distrib, ← Int.cast_mul, ← Int.cast_sum, factor_apart only, Int.cast_zero, add_zero]
omit only in
theorem rest_same (ω R) (X : Keygen.Whole.Held) :
    ((Keygen.Whole.real κ f).whole ω (raised P δ R) + X).2.2 = ((shifted P δ κ f).whole ω R + X).2.2 :=
  have e (L : Lead) (R : Others) : (L.whole ω R + X).2.2 = (ω, fun k r => (R.small k r, fun a => ω k r a • R.small k r)) + X.2.2 := rfl
  (e _ _).trans (e _ R).symm
omit only in
theorem opened_shifted (bit : κ.bit = 1) (ω R) (X : Keygen.Whole.Held) (c) :
    ((Keygen.Whole.real κ f).whole ω (raised P δ R) + X).1 c - f.own c + (offset P δ).1 c =
      ((shifted P δ κ f).whole ω R + X).1 c - (lessened P δ f).own c := by
  have : (offset P δ).1 c - f.own c = apart P δ c - (lessened P δ f).own c := by
    rcases c with p | b | (i | r | r | d | k)
    case digit =>
      rw [own_digit]
      show -(digitsOn P δ d : Fp) - _ = ((-_ : ℤ) : Fp) - _
      push_cast; ring
    case secret => rfl
    all_goals exact congrArg (· - _) Int.cast_zero.symm
  rw [Prod.fst_add, Prod.fst_add, Pi.add_apply, Pi.add_apply, whole_apart κ f bit]
  linear_combination this
theorem share_shifted (bit : κ.bit = 1) (ω R) {ι : ℕ} {v : View} (hv : Sound P ι v) (X : Keygen.Whole.Held) (one : Fp) :
    v.share ((Keygen.Whole.real κ f).whole ω (raised P δ R) + X) f.own one ι + (if ι = 23 then offset P δ else 0) =
      v.share ((shifted P δ κ f).whole ω R + X) (lessened P δ f).own one ι := by
  have all (l : 28 ≤ ι) (φ : Form) : φ.factor v.table v.bits v.weights = φ.factor P.table P.bits P.weights := by
    rw [hv.bits (by omega), hv.weights l]; exact factor_congr (T' := P.table) (hv.table (by omega)) ..
  have rest := rest_same (P := P) (δ := δ) κ f ω R X
  have opened := opened_shifted (P := P) (δ := δ) κ f bit ω R X
  have check : ι = 31 → v.check ((Keygen.Whole.real κ f).whole ω (raised P δ R) + X) = v.check ((shifted P δ κ f).whole ω R + X) :=
    fun e => by
      unfold View.check
      rw [rest, whole_row, whole_row]
      refine congrArg₂ (· + ·) ?_ rfl
      exact check_same (fun (φ : Form) c => (φ.factor v.table v.bits v.weights c : Fp)) v.factors _ R.key X.2.1 fun φ => by
        rw [all (by omega)]; exact forms_apart κ f only bit ω R φ
  have form (φ : Form) (e : φ.factor v.table v.bits v.weights = φ.factor P.table P.bits P.weights) :
      v.form φ (((Keygen.Whole.real κ f).whole ω (raised P δ R) + X).1 + one • v.shift) one =
        v.form φ (((shifted P δ κ f).whole ω R + X).1 + one • v.shift) one := by
    rw [Prod.fst_add, Prod.fst_add, add_assoc, add_assoc]
    exact on_same v φ _ _ (by rw [e]; exact forms_apart κ f only bit ω R φ)
  have second (e : ι = 26) (r) := form (.second r) (by rw [hv.bits e.ge]; exact factor_second ..)
  have third (e : ι = 26) (r) := form (.third r) (by rw [hv.bits e.ge]; exact factor_third ..)
  have digit (e : ι = 28) (d) := form (.digit d) (all e.ge _)
  generalize (Keygen.Whole.real κ f).whole ω (raised P δ R) + X = w at *
  generalize (shifted P δ κ f).whole ω R + X = w' at *
  by_cases first : ι = 23
  · subst first
    rw [if_pos rfl]
    exact Prod.ext (funext opened) (Prod.ext ((add_zero _).trans (congrArg (·.1 0) rest)) (add_zero _))
  rw [if_neg first, add_zero]
  unfold View.share
  split <;> first | exact absurd rfl first | simp only [rest, second, third, digit, check]
/-- The true code of h matches each stand-in that has the vectors of the party with moved secrets. -/
theorem matched (bit : κ.bit = 1) {L' : Lead} (hS : Same P (shifted P δ κ f) L') (ω R) :
    Match P (Keygen.Whole.real κ f) L' ((Keygen.Whole.real κ f).whole ω (raised P δ R)) (L'.whole ω R) (offset P δ) :=
  ⟨(sameUploads P _ _ hS).1, (sameUploads P _ _ hS).2.1, fun _ _ X one hv =>
    (share_shifted κ f only bit ω R hv X one).trans (share_same sameForms sameUploads hS ω R hv X one)⟩
omit only

/-! ## The stand-in for the target -/
variable {t : Table}
theorem moved_only (A t s) (p : Place) (e : ∀ i, p ≠ .s2 i) : moved A t s p = 0 := by
  cases p
  case s2 => exact (e _ rfl).elim
  all_goals rfl
theorem image_target (A : Mat) (y : Vec 6 Fq) : image A (pairOf (κ.value + moved A y κ.s)) = y := by
  have e (z : Place → ℤ) : pairOf (κ.value + z) = κ.s + pairOf z := rfl
  have e' : pairOf (moved A y κ.s) = (0, fun i => ((y - image A κ.s) i).valMinAbs) :=
    Prod.ext (funext fun _ => rfl) (funext fun _ => by simp only [pairOf, moved])
  rw [e, e', image_add]
  have : image A (0, fun i => ((y - image A κ.s) i).valMinAbs) = y - image A κ.s := by
    show A.app (modq 0) + modq _ = _
    rw [modq_zero, app_zero, zero_add]
    generalize y - image A κ.s = z
    exact funext fun i => ZMod.coe_valMinAbs (z i)
  rw [this, add_sub_cancel]
theorem same_target (e : P.A = t.A) : let X := tuple P (target t κ) (lessened P (moved t.A t.t κ.s) f)
    Same P (shifted P (moved t.A t.t κ.s) κ f) (standIn P X.toSeen (rowsOf P X (target t κ)) t.t) :=
  ⟨(seen_standIn ..).symm, (rows_standIn ..).symm, ((congrArg (image · _) e).trans (image_target κ t.A t.t)).trans
    (key_standIn ..).symm, rfl⟩

/-! ## The total Γ -/
theorem centre_small (b : Keygen.Whole.Bounded κ.value) (k) : |round (gammaCentre κ.s k)| ≤ 2 ^ 30 := by
  have a : |κ.value (.auto k)| ≤ 2 ^ 20 := by
    have low := b.low
    have rest := sum_nonneg (s := {k | k ≠ 0}) fun (k : Fin 128) _ => sq_nonneg (κ.value (.auto k))
    have key := b.key
    by_cases z : k = 0
    · rw [z, abs_of_nonneg (by omega)]; omega
    · have := single_le_sum (f := fun k : Fin 128 => κ.value (.auto k) ^ 2) (fun _ _ => sq_nonneg _)
        (show k ∈ ({k | k ≠ 0} : Finset _) from mem_filter.2 ⟨mem_univ _, z⟩)
      exact abs_le_of_sq_le_sq (by omega) (by norm_num)
  have g : |gammaFactor| ≤ 5 := by unfold gammaFactor; norm_num [abs_le, P4, q]
  have c : |gammaCentre κ.s k| ≤ 5 * (49 * 2 ^ 20) := by
    show |gammaFactor * (((if k = 0 then 49 else 2) * κ.value (.auto k) : ℤ) : ℝ)| ≤ _
    rw [abs_mul]
    refine mul_le_mul g ?_ (abs_nonneg _) (by norm_num)
    have : |(if k = 0 then 49 else 2) * κ.value (.auto k)| ≤ 49 * 2 ^ 20 := by
      rw [abs_mul]; exact mul_le_mul (by split_ifs <;> norm_num) a (abs_nonneg _) (by norm_num)
    exact_mod_cast this
  have := abs_sub_round (gammaCentre κ.s k)
  have : |(round (gammaCentre κ.s k) : ℝ)| ≤ 2 ^ 30 := by
    rw [abs_le] at *; constructor <;> linarith [c.1, c.2]
  exact_mod_cast this
theorem total_eq (b : Keygen.Whole.Bounded κ.value) (x : Place → ℤ) (R : Others) (ω k k') (v : View)
    (short : ∑ k, (((tuple P x (lessened P δ f)).gamma + Keygen.Whole.drift (tuple P x (lessened P δ f)).toSeen R v) k -
      round (gammaCentre κ.s k)) ^ 2 ≤ 11900 ^ 2) :
    (tuple P x (lessened P δ f)).gamma + Keygen.Whole.drift (tuple P x (lessened P δ f)).toSeen R v =
      totalOf ⟨κ, fun y => (raised P δ R).bare y + f.own (.bare y), ω, k, k'⟩ v := by
  funext i
  have near := abs_le_of_sq_le_sq ((single_le_sum (f := fun k => (_ : ℤ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans short)
    (by norm_num)
  have c := centre_small κ b i
  generalize e : ((tuple P x (lessened P δ f)).gamma + Keygen.Whole.drift (tuple P x (lessened P δ f)).toSeen R v) i = y at near
  have cast : (y : Fp) = R.bare (.gamma i) + f.gamma i + v.shift (.bare (.gamma i)) := by
    rw [← e]
    show ((f.gamma i + Keygen.Whole.nearGamma _ i + (_ : Fp).valMinAbs : ℤ) : Fp) = _
    rw [Int.cast_add, Int.cast_add, ZMod.coe_valMinAbs]
    show _ + (Keygen.Whole.nearGamma (Keygen.Whole.autoOf (x - f.mask)) i : Fp) +
      (_ - (Keygen.Whole.nearGamma (Keygen.Whole.autoOf (x - f.mask)) i : Fp)) = _
    ring
  show y = (R.bare (.gamma i) + (f.gamma i : Fp) + _).valMinAbs
  rw [← cast]
  refine ((ZMod.valMinAbs_spec _ _).2 ⟨rfl, ?_⟩).symm
  rw [abs_le] at near c
  constructor <;> (simp only [Moulin.P]; push_cast; omega)
end Graupel.Adaptive.Keygen.Back.Mirror
