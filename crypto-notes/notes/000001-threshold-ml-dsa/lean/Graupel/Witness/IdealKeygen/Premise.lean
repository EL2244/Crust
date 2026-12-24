import Graupel.Witness.Delivery.EveryBlock
import Graupel.Witness.IdealKeygen.Spec
import Graupel.Witness.RunBase
import Graupel.Witness.Tamper.Correct
import Graupel.Proof.Top.OutBase
import Graupel.Proof.Top.RowSeed
open Graupel.Proof Graupel.Rejection
/-! # Graupel after the ideal key generation: the witnesses on the premise and on the draw -/
noncomputable section
namespace Graupel.IdealKeygen.Control
open Classical Finset Common
open Graupel.Proof.Noise Graupel.Proof.Noise.Tail
open Graupel.Reshare.Range (chance_mono chance_or chance_exists_le chance_eq)
open Graupel.Tamper (Change Near NormLe ShortRows ShortBy above)
open Graupel.Tamper.Premise (size_iff quiet_iff seed_iff)
open scoped ENNReal
set_option maxRecDepth 100000
attribute [local irreducible] rowsUnderSk rowsUnderOk

/-! ## The circuit -/
theorem tilted {s : Pair} (hs : s ∈ testedKey.support) {γ : Gamma} (h : ∑ k, (γ k - gammaCentre s k) ^ 2 ≤ 12230 ^ 2) :
    Tilted γ := fun c hc => by
  have off := Fit.offset_le_of hc h (d := 3855300) (by norm_num) (by norm_num)
  rw [Fit.gammaOffset, abs_mul, abs_of_pos Gamma.slope_pos, mul_le_mul_iff_right₀ Gamma.slope_pos] at off
  simp only [mul_sub, sum_sub_distrib, Plan.energy_centre hc] at off
  have top := Plan.energy_le hc (Plan.given_meets ⟨0, Plan.zero_passes⟩ hs)
  have low : (0 : ℝ) ≤ Plan.energy c s := by unfold Plan.energy; positivity
  have bar : 0 ≤ gammaFactor ∧ gammaFactor ≤ 4.24 := by norm_num [gammaFactor, q]
  have cap := Reshare.Range.nat_le_rpow 125000000 269 10 (e := 26.9) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at cap ⊢
  rw [abs_le] at off ⊢
  constructor <;> nlinarith [mul_le_mul bar.2 top low (by norm_num), mul_nonneg bar.1 low]
theorem circuit : Circuit := fun E runs alike => by
  have none {β : Type} (p : PMF β) : Reshare.Range.chance p (fun _ => False) = 0 := by simp [Reshare.Range.chance]
  have sk : Reshare.Range.chance (skSecrets 284.3) (fun x => ¬ Inside (RingSk.element x.1)) =
      Reshare.Range.chance (partsOf sparseTernary) fun v => ¬ Inside (RingSk.element v) := by
    simp only [chance_eq, skSecrets, mean_bind', mean_pure', mean_const]
  refine Tamper.Premise.lifted ((keys_le (E := engine) (F := fun x => ¬ Inside (RingSk.element x.1)) (G := fun _ => False) (G' := fun _ => False)
    fun κ drawn ⟨b, Γ, w, near, pass, bad⟩ => ?_).trans ((add_le_add (add_le_add (add_le_add (sk.trans_le (le_trans
      (chance_mono _ fun v _ h => ?_) ((chance_or ..).trans (add_le_add peak ((chance_or ..).trans (add_le_add line heavy)))))) second)
        (none _).le) (none _).le).trans ?_))
  rotate_left 2
  · by_contra c
    simp only [not_or, not_not, not_exists, not_lt] at c
    refine bad (Evaluator.right_of alike (Evaluator.promises runs ⟨tilted drawn.1 near, fun e G => ?_⟩))
    exact phased _ _ _ (Keys.below { above κ with table := fill b (above κ).table, Γ, sk := (κ.x.1, w) }) e G c.1 c.2.1
      (fun b => (seed_iff _).1 (pass.2.1 b)) (short _ drawn.1).1 ((quiet_iff ..).1 pass.1) ((quiet_iff ..).1 pass.2.2.1)
  · simpa only [Inside, not_and_or, not_forall, not_le] using h
  rw [show (-131 : ℝ) = (2 : ℕ) + -133 by norm_num, Real.rpow_add two_pos, Real.rpow_natCast, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  exact le_of_eq (by ring)
theorem met : Met := let ⟨E, runs, alike, passes, _⟩ := Evaluator.met; ⟨E, runs, alike, passes, circuit E runs alike⟩
theorem metBlind : MetBlind := by
  obtain ⟨E, ⟨value, same, C, bounds, fits, test, runs⟩, alike, passes, -⟩ := Evaluator.met
  let z (t : Table) := seeded 0 t
  let E' : Evaluator := { E with
    eval t := E.eval (z t), ctValue t := E.ctValue (z t), ctReject t := E.ctReject (z t)
    valueAt _ t := E.ctValue (z t), rejectAt _ t := E.ctReject (z t), switch _ := Table.timesLockSecret }
  have runs' : E'.RunsCircuit := ⟨fun t => value (z t), fun t => same (z t), C, bounds, fits, test,
    fun T α p => runs { T with seed := 0 } α p⟩
  have alike' : E'.Alike := ⟨fun _ => rfl, fun _ => rfl, fun _ => rfl⟩
  exact ⟨E', runs', alike', fun t => passes (z t), fun _ _ => ⟨rfl, fun _ => ⟨rfl, rfl, rfl⟩⟩, circuit _ runs' alike'⟩
theorem everyBlock : EveryBlock := by
  refine ⟨Luck.Every.searching, fun _ => trivial, Luck.Every.searching_alike,
    le_trans (MeasureTheory.measure_mono ?_) Luck.Every.rare⟩
  rintro κ ⟨b, Γ, w, near, ⟨main, seeds, side, ⟨v, short, key⟩, zeros, -⟩, bad⟩ ⟨dealt, binds⟩
  obtain ⟨v', short', zero⟩ := zeros 0
  have one {v : Coefficients} (h : ∑ k, v k ^ 2 ≤ 42200 ^ 2) (k) : |v k| ≤ 42200 :=
    abs_le.2 (abs_le_of_sq_le_sq' ((single_le_sum (fun _ _ => sq_nonneg _) (mem_univ k)).trans h) (by norm_num))
  have back {R : Type} [CommRing R] (b a m : R) : b = -a + (b + a - m) + m := by ring
  refine bad (Luck.Every.searching_right (Luck.Every.secretsOf_eq ⟨dealt.key, fun k => Luck.Every.gamma_near dealt.key k ?_, dealt.sk,
    fun b a k => (Luck.Every.coef_le (B := 2665796) ((size_iff (by norm_num) _).1 (seeds b)) a k).trans (by norm_num), dealt.ok, dealt.image,
    ⟨_, (quiet_iff ..).1 main, back ..⟩, _, (quiet_iff ..).1 side, ⟨v, one short, key⟩, ⟨v', one short', zero⟩, back ..⟩ binds))
  exact abs_le.2 (abs_le_of_sq_le_sq' ((single_le_sum (f := fun k => ((Γ k : ℝ) - gammaCentre κ.s k) ^ 2) (fun _ _ => sq_nonneg _)
    (mem_univ k)).trans near) (by norm_num))
theorem dealt_near {κ : Keys} (m : κ ∈ keyGenDist.support) (d : Near) :
    ∑ k, (((κ.Γ + d.1) k : ℤ) - gammaCentre κ.s k) ^ 2 ≤ (12230 : ℝ) ^ 2 := by
  have sure (g) : Graupel.Control.Sure g keyGen fun κ => κ.Γ ∈ (roundedGamma (gammaCentre κ.s)).support :=
    fun _ _ _ _ _ _ _ h _ _ _ _ _ _ _ _ _ _ => h
  have h := Graupel.Control.law_sure Oracle.dist sure κ (Out.law_random Oracle.dist keyGen ▸ m)
  have near : ∑ k, (d.1 k : ℝ) ^ 2 ≤ 11900 ^ 2 := by exact_mod_cast d.2
  have one (k) : (((κ.Γ + d.1) k : ℤ) - gammaCentre κ.s k) ^ 2 ≤ 37 * 27 ^ 2 + 37 / 36 * (d.1 k : ℝ) ^ 2 := by
    have := sq_le_sq' (abs_le.1 (Plan.cut_meets (Plan.each_meets h k))).1 (abs_le.1 (Plan.cut_meets (Plan.each_meets h k))).2
    rw [Pi.add_apply, Int.cast_add]
    nlinarith [sq_nonneg (36 * ((κ.Γ k : ℝ) - gammaCentre κ.s k) - d.1 k)]
  refine (sum_le_sum fun k _ => one k).trans ?_
  rw [sum_add_distrib, sum_const, ← mul_sum, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; linarith
theorem wider : Wider := fun _ _ h => by
  refine le_trans (PMF.toOuterMeasure_mono _ ?_) h
  exact fun κ ⟨⟨d, u⟩, m⟩ => ⟨(κ.table.bodiesSk + d.sk, κ.table.bodiesOk + d.ok), _, κ.sk.2 + d.seed, dealt_near m d.gamma, u⟩
theorem needed : Needed := fun E passes ε less h => by
  refine Tamper.Premise.noModel E passes ε less (le_trans (PMF.toOuterMeasure_mono _ ?_) h)
  exact fun κ ⟨⟨d, u⟩, m⟩ => ⟨(κ.table.bodiesSk + d.sk, κ.table.bodiesOk + d.ok), _, κ.sk.2 + d.seed, dealt_near m d.gamma, u⟩

/-! ## The draw -/
/-- Each seed has values on 0 to 768. -/
theorem small_seed (K : GeneratorSeed) : ∃ v : Fin 3 → Parts, seedOf (0, v) = K ∧ ∀ b a k, |v b a k| ≤ 768 := by
  obtain ⟨v, rfl⟩ := Rows.slots_held.2.2.1 0 K
  refine ⟨fun b a k => v b a k % 769, (Rows.key_iff ..).2 fun b => ⟨Rows.five tpBar * RingSk.element fun a k => v b a k / 769, ?_⟩,
    fun b a k => by dsimp only; exact abs_le.2 ⟨by omega, by omega⟩⟩
  rw [← mul_assoc, Rows.tp_bar]
  simp only [RingSk.element, partsValue, mul_sum, ← sum_sub_distrib, zsmul_eq_mul, ← sub_mul, ← mul_assoc]
  refine sum_congr rfl fun a _ => sum_congr rfl fun k _ => ?_
  rw [Int.emod_def]; push_cast; ring
theorem seed_short {v e : Parts} (hv : ∀ a k, |v a k| ≤ 768) (he : Rows.size e ≤ 1600) : NormLe 2665796 (v + partsMul tp e) := by
  have he := (size_iff (b := 1600) (by norm_num) e).2 (by exact_mod_cast he)
  have one (k) : ∑ a, (v + partsMul tp e) a k ^ 2 ≤ 8 * 768 ^ 2 + 20000 * ∑ a, e a k ^ 2 := by
    have s (a) := sq_le_sq' (abs_le.1 (hv a k)).1 (abs_le.1 (hv a k)).2
    simp only [Pi.add_apply, partsMul, show ∀ y, zeta5Mul tp y = _ from Rows.times_TP, Fin.sum_univ_four, Matrix.cons_val]
    have sq (x p q r : ℤ) : (x + (p + q + r)) ^ 2 ≤ 2 * x ^ 2 + 6 * (p ^ 2 + q ^ 2 + r ^ 2) := by
      nlinarith [sq_nonneg (x - (p + q + r)), sq_nonneg (p - q), sq_nonneg (p - r), sq_nonneg (q - r)]
    nlinarith [sq (v 0 k) (9 * e 0 k) (-25 * e 1 k) (25 * e 2 k), sq (v 1 k) (-16 * e 1 k) (25 * e 2 k) (-25 * e 3 k),
      sq (v 2 k) (25 * e 0 k) (9 * e 2 k) (-25 * e 3 k), sq (v 3 k) (25 * e 0 k) (-25 * e 1 k) (-16 * e 3 k), s 0, s 1, s 2, s 3,
      sq_nonneg (e 0 k), sq_nonneg (e 1 k), sq_nonneg (e 2 k), sq_nonneg (e 3 k)]
  rw [NormLe, sum_comm] at he ⊢
  refine (sum_le_sum fun k _ => one k).trans ?_
  rw [sum_add_distrib, sum_const, ← mul_sum, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast; linarith
/-- The unit of the tails. -/
abbrev tiny : ℝ≥0∞ := .ofReal (2 ^ (-1000 : ℝ))
theorem long_rows (l : List Row) : Reshare.Range.chance (narrowErrors l) (¬ ShortRows l ·) ≤ l.length * tiny := by
  rw [narrowErrors, Seal.wrap_eq, Weights.chance_map]
  refine le_trans (chance_mono _ fun e m h => ?_) ((chance_exists_le _ (fun i (e : Fin l.length → Parts) => 42200 < Rows.size (e i))
    _ fun i => (chance_at (fun i : Fin l.length => narrowError l[i]) i (42200 < Rows.size ·)).trans_le ?_).trans_eq
      (by rw [Fintype.card_fin]))
  · by_contra c
    refine h ((quiet_iff ..).2 fun i => ⟨e i, not_lt.1 fun k => c ⟨i, k⟩, fun ⟨b, k⟩ => ?_, rfl⟩)
    have := Up.Sums.Wit.of_each m i
    rw [narrowError, k] at this
    exact (PMF.mem_support_pure_iff ..).1 this
  · unfold narrowError
    split
    · rw [chance_eq, mean_pure', ind, if_neg (by simp [Rows.size])]; exact zero_le
    · exact norm_tail (by norm_num) (by norm_num)
theorem long_row {β : Type} (f : Coefficients → β) :
    Reshare.Range.chance ((coefficientsOf (gauss 3.2)).map f) (¬ ShortBy f ·) ≤ tiny := by
  rw [Weights.chance_map, ← chance_at (fun _ : Fin 4 => coefficientsOf (gauss 3.2)) 0 fun v => ¬ ShortBy f (f v)]
  refine le_trans (chance_mono _ fun v _ h => not_le.1 fun u => h ⟨v 0, ?_, rfl⟩) (norm_tail (B := 42200) (by norm_num) (by norm_num))
  exact (single_le_sum (f := fun a => ∑ k, v a k ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ 0)).trans
    ((size_iff (b := 42200) (by norm_num) v).2 (by exact_mod_cast u))
theorem long_ok : Reshare.Range.chance narrowOk.noise (fun e => ¬ ShortRows _ e.1 ∨ ¬ ShortBy ringElement e.2.1 ∨
    (∃ j, ¬ ShortBy ringElement (e.2.2.1 j)) ∨ ∃ r, ¬ ShortBy LockRing.element (e.2.2.2 r)) ≤ 30 * tiny := by
  have many {β : Type} (n) (f : Coefficients → β) : Reshare.Range.chance (each n fun _ => (coefficientsOf (gauss 3.2)).map f)
      (fun z => ∃ j, ¬ ShortBy f (z j)) ≤ n * tiny :=
    (chance_exists_le _ _ _ fun j => (chance_at _ j (¬ ShortBy f ·)).trans_le (long_row f)).trans_eq (by rw [Fintype.card_fin])
  refine (chance_or ..).trans ((add_le_add (le_of_eq_of_le ?_ (long_rows rowsUnderOk)) ((chance_or ..).trans (add_le_add
    (le_of_eq_of_le ?_ (long_row ringElement)) ((chance_or ..).trans (add_le_add (le_of_eq_of_le ?_ (many 3 ringElement))
      (le_of_eq_of_le ?_ (many 20 LockRing.element))))))).trans_eq ?_)
  iterate 4 simp only [chance_eq, mean_bind', mean_pure', mean_const, mean_map]
  rw [Two.Rows.counts_held.2.2.2.1]; push_cast; ring
theorem three {α β γ β' γ' δ : Type} (p : PMF α) (q : PMF β) (r : PMF γ) {f : α → β → β'} {f' : α → γ → γ'} {k : α → β' → γ' → δ}
    {B : δ → Prop} {F : α → Prop} {G : β → Prop} {H : γ → Prop} (h : ∀ a b c, B (k a (f a b) (f' a c)) → F a ∨ G b ∨ H c) :
    mean (p >>= fun a => q.map (f a) >>= fun b => r.map (f' a) >>= fun c => pure (k a b c)) (fun x => ind (B x)) ≤
      Reshare.Range.chance p F + (Reshare.Range.chance q G + Reshare.Range.chance r H) := by
  simp only [chance_eq, mean_bind', mean_map, mean_pure']
  refine (mean_mono _ fun a _ => mean_mono _ fun b _ => mean_mono _ fun c _ => (ind_mono (h a b c)).trans
    ((ind_or_le ..).trans (add_le_add_right (ind_or_le ..) _))).trans_eq ?_
  simp only [mean_add, mean_const]
theorem drawable : Drawable := fun centre => by
  choose v seed small using small_seed
  let c : Choice := ⟨centre, (unif GeneratorSeed).map v, by rw [PMF.map_comp]; exact (congrArg (PMF.map · _) (funext seed)).trans (PMF.map_id _)⟩
  have seeds : Reshare.Range.chance c.values (fun w => ∃ b, ¬ NormLe 2665796 (w b)) ≤ 3 * tiny := by
    simp only [chance_eq, Choice.values, c, mean_bind, mean_map]
    refine (mean_mono _ fun K _ => ?_).trans_eq (mean_const ..)
    rw [← chance_eq]
    exact (chance_mono _ fun e _ => .imp fun b h => not_le.1 fun u => h (seed_short (small K b) u)).trans ((chance_exists_le _ _ _
      fun b => (chance_at _ b (1600 < Rows.size ·)).trans_le (norm_tail (by norm_num) (by norm_num))).trans_eq (by rw [Fintype.card_fin]; rfl))
  refine ⟨c, rfl, fun κ => le_trans (b := 3 * tiny + (42 * tiny + 30 * tiny)) (le_trans ?_ (add_le_add seeds (add_le_add
    ((long_rows rowsUnderSk).trans_eq (by rw [Two.Rows.counts_held.1.1]; rfl)) long_ok))) ?_⟩
  · refine (chance_eq _ fun κ' => ¬ Tamper.Short κ').trans_le ((mean_bind' ..).trans_le ((mean_mono _ fun Γ _ => ?_).trans_eq (mean_const ..)))
    refine three _ _ _ fun w e e' bad => ?_
    by_contra u
    simp only [not_or, not_not, not_exists] at u
    have back {R : Type} [CommRing R] (a e m : R) : -a + e + m + a - m = e := by ring
    refine bad ?_
    simp only [Tamper.Short, fill, back]
    exact ⟨u.2.1, u.1, u.2.2⟩
  rw [show (-993 : ℝ) = (7 : ℕ) + -1000 by norm_num, Real.rpow_add two_pos, Real.rpow_natCast, ENNReal.ofReal_mul (by norm_num)]
  refine le_of_eq_of_le (b := 75 * tiny) (by ring) (mul_le_mul_left ?_ _)
  rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]; norm_num
theorem within : Within := fun c κ => by
  have short {v : Parts} (hv : ∀ a k, |v a k| ≤ 5735) : NormLe 2665796 v := by
    have one (a k) : v a k ^ 2 ≤ 5735 ^ 2 := sq_le_sq' (abs_le.1 (hv a k)).1 (abs_le.1 (hv a k)).2
    refine (sum_le_sum fun a _ => sum_le_sum fun k _ => one a k).trans ?_
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  have seeds : Reshare.Range.chance c.values (fun _ => False) ≤ 3 * tiny := by
    rw [chance_eq]; simp only [ind, if_false, mean_const]; exact zero_le
  refine le_trans (b := 3 * tiny + (42 * tiny + 30 * tiny)) (le_trans ?_ (add_le_add seeds (add_le_add
    ((long_rows rowsUnderSk).trans_eq (by rw [Two.Rows.counts_held.1.1]; rfl)) long_ok))) ?_
  · refine (chance_eq _ fun κ' => (∀ b a k, |κ'.sk.2 b a k| ≤ 5735) ∧ ¬ Tamper.Short κ').trans_le
      ((mean_bind' ..).trans_le ((mean_mono _ fun Γ _ => ?_).trans_eq (mean_const ..)))
    refine three _ _ _ fun w e e' bad => ?_
    by_contra u
    simp only [not_or, not_not, not_exists] at u
    have back {R : Type} [CommRing R] (a e m : R) : -a + e + m + a - m = e := by ring
    refine bad.2 ?_
    simp only [Tamper.Short, fill, back]
    exact ⟨u.2.1, fun b => short (bad.1 b), u.2.2⟩
  rw [show (-993 : ℝ) = (7 : ℕ) + -1000 by norm_num, Real.rpow_add two_pos, Real.rpow_natCast, ENNReal.ofReal_mul (by norm_num)]
  refine le_of_eq_of_le (b := 75 * tiny) (by ring) (mul_le_mul_left ?_ _)
  rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]; norm_num
theorem samplers : Samplers := fun centre rep h rest => by
  have one (K) (r : Fin 3 → Parts) : seedOf (0, fun b => rep K b + partsMul tp (r b)) = K := by
    refine Eq.trans ((Rows.key_iff _ (0, rep K)).2 fun b => ?_) (h K)
    dsimp only
    rw [Rows.elt_add, Rows.elt_times, add_sub_cancel_left]
    exact Dvd.intro _ rfl
  have u : ((unif GeneratorSeed).bind fun K => (rest K).map fun r b => rep K b + partsMul tp (r b)).map (fun v => seedOf (0, v)) =
      unif GeneratorSeed := by
    simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, one]
    exact (congrArg _ (funext fun K => PMF.map_const _ K)).trans (PMF.bind_pure _)
  exact ⟨⟨centre, _, u⟩, rfl, rfl⟩
theorem near (f : Fin 128 → ℝ) (m : Gamma) (hf : ∀ k, |f k| ≤ 1 / 2) (h : ∑ k, (f k + m k) ^ 2 ≤ (11894 : ℝ) ^ 2) : ∃ d : Near, d.1 = m := by
  refine ⟨⟨m, ?_⟩, rfl⟩
  have one (k) : (m k : ℝ) ^ 2 ≤ 2101 / 2100 * (f k + m k) ^ 2 + 2101 * (1 / 2) ^ 2 := by
    have := sq_le_sq' (abs_le.1 (hf k)).1 (abs_le.1 (hf k)).2
    nlinarith [sq_nonneg ((f k + m k) + 2100 * f k)]
  have : ∑ k, (m k : ℝ) ^ 2 ≤ 11900 ^ 2 := by
    refine (sum_le_sum fun k _ => one k).trans ?_
    rw [sum_add_distrib, sum_const, ← mul_sum, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast; linarith
  exact_mod_cast this
theorem fits : Fits := fun x m h => by
  have half (k) : |x k - round (x k)| ≤ 1 / 2 := abs_sub_round _
  obtain ⟨d, e⟩ := near (fun k => x k - round (x k)) (fun k => round (x k) + m k) half (by
    refine le_of_eq_of_le (sum_congr rfl fun k _ => ?_) h; push_cast; ring)
  exact ⟨⟨fun k => x k - round (x k), fun k => (half k).trans (by norm_num)⟩, fun k => round (x k), d, fun k => by simp, e⟩
end Graupel.IdealKeygen.Control
