import Graupel.Proof.OneMore.EndUnseen
import Graupel.Statement.OneMore.Game
open Common.Hop Graupel.Proof.Hops
/-! # Graupel: almost every table gives good challenges at about the mean rate -/
noncomputable section
namespace Graupel.Proof.Sign.Once
open Classical Function Common Graupel.Proof.Hops.Tool Graupel.LastMessage Graupel.LastMessage.End
open Graupel.Proof.Games
open Graupel.OneMore (mend single)
open Common.Hop (val)
open Graupel.Proof.Figures (coin)
open Graupel.Proof.Hops.Core (avg_bind' avg_mul avg_add muOf highOf length_muOf)
open Common (length_take64 length_take48)
open scoped ENNReal
attribute [local irreducible] Signer.least offsetPoint firstGood
open Graupel.Key (Mixed bothLaw ask)
open MeasureTheory

def good (a : Out) : ℝ≥0∞ := if GoodChallenge (sampleInBall a) then 1 else 0
theorem good_le (a) : good a ≤ 1 := by unfold good; split_ifs; exacts [le_rfl, zero_le]
/-- The mean rate, and the rate at the table v. -/
def rate : ℝ≥0∞ := avg (unif Out) good
def rateAt (v : Bytes → Out) : ℝ≥0∞ := avg (unif Out) fun o => good (v (take 48 o))
theorem rate_eq : rate.toReal = Graupel.filterRate := congrArg _ ((congrArg _ (funext fun a => by
  unfold good; congr)).trans (SetAt.chance_avg ..).symm)
theorem avg_all {α : Type} (p : PMF α) (P : α → Prop) (n : ℕ) :
    avg (each n fun _ => p) (fun u => if ∀ i, P (u i) then 1 else 0) = (avg p fun a => if P a then 1 else 0) ^ n := by
  induction n with
  | zero => exact (avg_pure ..).trans (by simp)
  | succ n ih =>
    show avg (p.bind fun a => (each n fun _ => p).bind fun w => PMF.pure (Fin.cons (α := fun _ => α) a w)) _ = _
    simp only [avg_bind', avg_pure, Fin.forall_fin_succ, Fin.cons_zero, Fin.cons_succ]
    rw [pow_succ, ← ih, ← avg_mul]
    refine congrArg _ (funext fun a => ?_)
    by_cases h : P a <;> simp only [h, true_and, false_and, if_true, if_false, mul_one, mul_zero, avg_const]
theorem lucky_of {G : (z : Inner) → z.Ans} (h : .ofReal 0.0349 ≤ rateAt (truth G)) : Lucky G := by
  have split : avg (unif Out) (fun o => if ¬ GoodChallenge (sampleInBall (truth G (take 48 o))) then 1 else 0) + rateAt (truth G) = 1 := by
    rw [rateAt, ← avg_add]
    refine (congrArg _ (funext fun o => ?_)).trans (avg_const _ 1)
    unfold good; split_ifs <;> simp
  have miss : avg (unif Out) (fun o => if ¬ GoodChallenge (sampleInBall (truth G (take 48 o))) then 1 else 0) ≤ .ofReal 0.9651 := by
    refine (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := 0.0349))).1 ((add_le_add_right h _).trans (split.trans_le ?_))
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have all := avg_all (unif Out) (fun o => ¬ GoodChallenge (sampleInBall (truth G (take 48 o)))) 16
  have same : avg values (fun u => if firstGood (ballsOf (truth G) u) = none then 1 else 0) = avg (each 16 fun _ => unif Out)
      fun u => if ∀ i, ¬ GoodChallenge (sampleInBall (truth G (take 48 (u i)))) then 1 else 0 :=
    congrArg (avg values) (funext fun u => if_congr pick_none rfl rfl)
  refine (same.trans (by convert all)).trans_le ((pow_le_pow_left' miss 16).trans ?_)
  · rw [← ENNReal.ofReal_pow (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by norm_num [most])
/-- One test of the table at a uniform point. -/
def probe : Mixed Bool := sample (unif Out) >>= fun o => (fun a => decide (GoodChallenge (sampleInBall a))) <$> ask (take 48 o)
def probes : Mixed Bool := probe >>= fun a => (a && ·) <$> probe
theorem ind_good (a) : indB (decide (GoodChallenge (sampleInBall a))) = good a := by unfold good indB; simp
theorem fixed_probe (g : (z : Bytes ⊕ Inner) → Both z) (F : Bool → ℝ≥0∞) :
    avg (fixed g probe) F = avg (unif Out) fun o => F (decide (GoodChallenge (sampleInBall (g (.inl (take 48 o)))))) :=
  (avg_bind' ..).trans (congrArg _ (funext fun _ => avg_pure ..))
theorem fixed_one (g) : avg (fixed g probe) indB = rateAt (truth (inside g)) := by
  simp only [fixed_probe, ind_good]; rfl
theorem fixed_two (g) : avg (fixed g probes) indB = rateAt (truth (inside g)) * rateAt (truth (inside g)) := by
  have both (a b : Bool) : indB (a && b) = indB a * indB b := by cases a <;> cases b <;> simp [indB]
  rw [probes, fixed_bind, avg_bind']
  simp only [fixed_map, Core.avg_map, both, avg_mul, fixed_one]
  simp only [mul_comm _ (rateAt _), avg_mul, fixed_one]
theorem same_head (o : Out) : avg (unif Out) (fun o' => if take 48 o' = take 48 o then 1 else 0) ≤ .ofReal (1 / 2 ^ 384) := by
  have law : (unif Out).map short = unif (Fin 48 → Fin 256) :=
    (Text.map_first' (n := 48) (by decide)).trans Text.unif_pi.symm
  have head (o : Out) : take 48 o = List.ofFn (short o) := List.ext_getElem
    (by simp only [take, List.length_take, List.length_ofFn]; rfl) fun i _ _ => by
      simp only [take, short, List.getElem_take, List.getElem_ofFn]; rfl
  simp only [head, List.ofFn_inj]
  rw [← Core.avg_map (unif Out) short fun y => if y = short o then 1 else 0, law]
  simp only [avg, mul_ite, mul_one, mul_zero]
  rw [tsum_ite_eq, PMF.uniformOfFintype_apply, one_div,
    ENNReal.ofReal_inv_of_pos (pow_pos two_pos _), ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  simp only [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [show ((256 : ℕ) : ℝ≥0∞) = 2 ^ 8 by norm_num, ← pow_mul]
theorem lazy_probe (T : Tab Both) (F : Bool → ℝ≥0∞) (k : Bool → Mixed Bool) : avg (lazy bothLaw (probe >>= k) T) F =
    avg (unif Out) fun o => avg (lazy bothLaw (.ask (.inl (take 48 o)) fun a => k (decide (GoodChallenge (sampleInBall a)))) T) F :=
  avg_bind' ..
theorem lazy_one : avg (lazy bothLaw probe fun _ => none) indB = rate := by
  rw [← bind_pure probe, lazy_probe]
  refine (congrArg _ (funext fun o => ?_)).trans (avg_const _ rate)
  rw [lazy_ask_none _ rfl, avg_bind']
  exact congrArg _ (funext fun a => (avg_pure ..).trans (ind_good a))
theorem lazy_two : avg (lazy bothLaw probes fun _ => none) indB ≤ rate * rate + .ofReal (1 / 2 ^ 384) := by
  rw [probes, lazy_probe]
  refine (avg_le_avg fun o _ => ?_).trans (avg_const ..).le
  rw [lazy_ask_none _ rfl, avg_bind']
  refine le_trans (avg_le_avg (F' := fun a => rate * good a + .ofReal (1 / 2 ^ 384)) fun a _ => ?_) ?_
  swap; · rw [avg_add, avg_mul, avg_const]; rfl
  rw [map_eq_pure_bind, lazy_probe]
  refine le_trans (avg_le_avg (F' := fun o' => rate * good a + if take 48 o' = take 48 o then 1 else 0) fun o' _ => ?_) ?_
  swap; · rw [avg_add, avg_const]; exact add_le_add_right (same_head o) _
  split_ifs with e
  · exact le_add_left (Hyb.avg_le_one _ fun b => by unfold indB; split_ifs; exacts [le_rfl, zero_le])
  · rw [lazy_ask_none _ (by simp [e]), avg_bind', add_zero, mul_comm, rate, ← avg_mul]
    refine avg_le_avg fun b _ => ((avg_pure ..).trans ?_).le
    rw [← ind_good, ← ind_good]
    cases decide (GoodChallenge (sampleInBall a)) <;> cases decide (GoodChallenge (sampleInBall b)) <;> simp [indB]
theorem spread {x y : ℝ≥0∞} (x1 : x ≤ 1) (y1 : y ≤ 1) (h : 0.035 ≤ y.toReal) (P : Prop) (low : ¬ P → x < .ofReal 0.0349) :
    (if P then 0 else 1) + .ofReal (2 * 10 ^ 8) * y * x ≤ .ofReal (10 ^ 8) * (x * x) + .ofReal (10 ^ 8) * (y * y) := by
  obtain ⟨a, a0, rfl⟩ : ∃ a, 0 ≤ a ∧ x = .ofReal a :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top x1)).symm⟩
  obtain ⟨b, b0, rfl⟩ : ∃ b, 0 ≤ b ∧ y = .ofReal b :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top y1)).symm⟩
  rw [ENNReal.toReal_ofReal b0] at h
  rw [← ENNReal.ofReal_mul a0, ← ENNReal.ofReal_mul b0, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  split_ifs with p
  · rw [zero_add]; exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (a - b)])
  · have := (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).1 (low p)
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      have gap : (0.0001 : ℝ) ≤ b - a := by linarith
      nlinarith [mul_le_mul gap gap (by norm_num) (by linarith)])
set_option exponentiation.threshold 400 in
/-- A bound at each table with a fair rate holds for drawn tables, but for 2 ^ (-300). -/
theorem lazy_luck (fair : 0.035 ≤ Graupel.filterRate) (p p' p'' : Mixed Bool) (c d : ℝ≥0∞)
    (h : ∀ g, Lucky (inside g) → fixed g p true ≤ c * fixed g p' true + fixed g p'' true + d) :
    lazy bothLaw p (fun _ => none) true ≤ c * lazy bothLaw p' (fun _ => none) true + lazy bothLaw p'' (fun _ => none) true +
      (d + .ofReal (1 / 2 ^ 300)) := by
  have : ∀ z, Countable (Both z) := by rintro (_ | z) <;> infer_instance
  let : ∀ z, MeasurableSpace (Both z) := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (Both z) := fun _ => ⟨fun _ => trivial⟩
  have e (g : (z : Bytes ⊕ Inner) → Both z) : cover (fun _ => none) g = g := rfl
  have r1 : rate ≤ 1 := Hyb.avg_le_one _ good_le
  have one := lazy_one; have two := lazy_two
  have each (g) : avg (fixed g p) indB + .ofReal (2 * 10 ^ 8) * rate * avg (fixed g probe) indB ≤
      (c * avg (fixed g p') indB + avg (fixed g p'') indB + d) +
        (.ofReal (10 ^ 8) * avg (fixed g probes) indB + .ofReal (10 ^ 8) * (rate * rate)) := by
    have s := spread (x := rateAt (truth (inside g))) (Hyb.avg_le_one _ fun _ => good_le _) r1 (rate_eq ▸ fair) (Lucky (inside g))
      fun n => not_le.1 fun l => n (lucky_of l)
    rw [fixed_one, fixed_two]
    refine le_trans ?_ (add_le_add_right s _)
    rw [← add_assoc]
    refine add_le_add_left ?_ _
    simp only [avg_true]
    split_ifs with l
    exacts [le_add_right (h g l), le_add_left (PMF.coe_le_one ..)]
  have all := lintegral_mono (μ := whole bothLaw) each
  rw [lintegral_add_left (measurable_fixed p _), lintegral_const_mul _ (measurable_fixed probe _),
    lintegral_add_right _ (((measurable_fixed probes _).const_mul _).add_const _),
    lintegral_add_right _ measurable_const, lintegral_add_right _ (measurable_fixed p'' _),
    lintegral_const_mul _ (measurable_fixed p' _), lintegral_add_right _ measurable_const,
    lintegral_const_mul _ (measurable_fixed probes _), lintegral_const, lintegral_const, measure_univ, mul_one, mul_one] at all
  simp only [← avg_true, lazy_eq_integral, e] at one two ⊢
  rw [one] at all
  have top : .ofReal (2 * 10 ^ 8) * rate * rate ≠ ⊤ :=
    have r := ne_top_of_le_ne_top ENNReal.one_ne_top r1
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top r) r
  refine (ENNReal.add_le_add_iff_right top).1 (all.trans ?_)
  rw [← add_assoc _ d, add_assoc _ (ENNReal.ofReal (1 / 2 ^ 300))]
  refine add_le_add_right ((add_le_add_left (mul_le_mul_right two _) _).trans ?_) _
  rw [mul_add, add_comm (_ * (rate * rate)), add_assoc, ← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity), mul_assoc,
    ← two_mul, ← ENNReal.ofReal_mul (by positivity)]
  exact add_le_add_left (ENNReal.ofReal_le_ofReal (by norm_num)) _
end Graupel.Proof.Sign.Once
