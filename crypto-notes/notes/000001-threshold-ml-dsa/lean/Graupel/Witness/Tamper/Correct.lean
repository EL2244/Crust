import Graupel.Proof.Tamper.Gate
import Graupel.Proof.Tamper.Mirrors
import Graupel.Witness.Builds.Rounding
import Graupel.Witness.Delivery.EveryUnique
import Graupel.Witness.Tamper.CorrectSpec
open Graupel.Proof Graupel.Rejection
/-! # Graupel after a tampered key generation: the witnesses for the premise and for the test -/
noncomputable section
namespace Graupel.Tamper.Premise
open Classical Finset Common
open Graupel.Proof.Noise Graupel.Proof.Noise.Tail
open Graupel.Reshare.Range (chance_mono chance_or chance_exists_le)
open Graupel.Proof.Rows (elt_add elt_times elt_zero)
open scoped ENNReal
set_option maxRecDepth 100000
attribute [local irreducible] rowsUnderSk rowsUnderOk

/-! ## The circuit -/
theorem size_iff {b : ℤ} (hb : 0 ≤ b) (v : Parts) : NormLe b v ↔ Rows.size v ≤ b := by
  rw [Rows.size, Real.sqrt_le_left (by exact_mod_cast hb), NormLe]
  norm_cast
theorem quiet_iff (l : List Row) (e : RowValues l) : ShortRows l e ↔ Quiet l e := by
  simp only [ShortRows, Quiet, size_iff (show (0 : ℤ) ≤ 42200 by norm_num), Int.cast_ofNat]
theorem seed_iff (v : Parts) : NormLe 2665796 v ↔ Rows.size v ≤ Noise.prf := by
  rw [size_iff (by norm_num), Noise.prf]; norm_num
theorem tilted {s : Pair} (hs : s ∈ testedKey.support) {γ : Gamma} (h : γ ∈ (roundedGamma (gammaCentre s)).support) (d : Near) :
    Tilted (γ + d.1) := fun c hc => by
  have off := Fit.offset_le_of hc (Phase.moved_near h d) (d := 3855300) (by norm_num) (by norm_num)
  rw [Fit.gammaOffset, abs_mul, abs_of_pos Gamma.slope_pos, mul_le_mul_iff_right₀ Gamma.slope_pos] at off
  simp only [mul_sub, sum_sub_distrib, Plan.energy_centre hc] at off
  have top := Plan.energy_le hc (Plan.given_meets ⟨0, Plan.zero_passes⟩ hs)
  have low : (0 : ℝ) ≤ Plan.energy c s := by unfold Plan.energy; positivity
  have bar : 0 ≤ gammaFactor ∧ gammaFactor ≤ 4.24 := by norm_num [gammaFactor, q]
  have cap := Reshare.Range.nat_le_rpow 125000000 269 10 (e := 26.9) (by norm_num) (by norm_num) (by decide +kernel)
  push_cast at cap ⊢
  rw [abs_le] at off ⊢
  constructor <;> nlinarith [mul_le_mul bar.2 top low (by norm_num), mul_nonneg bar.1 low]
/-- A bound on the keys of the game below is one on the dealer's keys. -/
theorem lifted {B : Keys → Prop} {e : ℝ≥0∞} (h : Reshare.Range.chance (Two.Actual.keys engine) (fun κ => B (above κ)) ≤ e) :
    keyGenDist.toOuterMeasure {κ | B κ} ≤ e := by
  refine le_trans ?_ h
  rw [← keyGenLaw_below, Reshare.Range.chance, PMF.toOuterMeasure_map_apply]
  exact le_rfl
/-- Outside a rare set of keys, each change that passes leaves keys on which the circuit keeps its promises. -/
theorem fine_rare : keyGenDist.toOuterMeasure {κ | ∃ d : Change, Short (d.moved κ) ∧ ¬ Fine (d.moved κ).below} ≤
    .ofReal (2 ^ (-130.91 : ℝ)) := by
  refine lifted ((keys_le (E := engine) fun κ drawn ⟨d, pass, bad⟩ => ?_).trans (draws_le peak heavy second line))
  by_contra c
  simp only [not_or, not_not, not_exists, not_lt] at c
  refine bad ⟨tilted drawn.1 drawn.2 d.gamma, fun e G => ?_⟩
  exact phased _ _ _ (d.moved (above κ)).below e G c.1.1 c.2.1 (fun b => (seed_iff _).1 (pass.2.1 b)) (short _ drawn.1).1
    ((quiet_iff ..).1 pass.1) ((quiet_iff ..).1 pass.2.2.1)
theorem circuit : Circuit := fun _ runs alike => fine_rare.trans' (MeasureTheory.measure_mono fun _ ⟨d, pass, bad⟩ =>
  ⟨d, pass, fun fine => bad (Evaluator.right_of alike (Evaluator.promises runs fine))⟩)
theorem brief {κ : Keys} (m : κ ∈ keyGenDist.support) {d : Change} (pass : Short (d.moved κ)) : Builds.Brief (d.moved κ) :=
  ⟨Control.law_sure Oracle.dist (fun _ => Builds.sure_short) κ (Out.law_random Oracle.dist keyGen ▸ m),
    (Short.low (E := Live.inClear) 1 1 ∅ (κ := (d.moved κ).below) pass).2⟩
open Graupel.Builds in
theorem near {E : Evaluator} (runs : EachRuns E) (δ) (pos : 0 ≤ δ) (far : keyGenDist.toOuterMeasure
    {κ | ∃ d : Change, Short (d.moved κ) ∧ ¬ Multiplies E (2 ^ (-108 : ℝ)) (d.moved κ)} ≤ .ofReal δ) :
    Correct E (2 ^ (-130.91 : ℝ) + δ) := by
  rw [Correct, ENNReal.ofReal_add (by positivity) pos]
  refine ((MeasureTheory.measure_union_le _ _).trans (add_le_add fine_rare far)).trans'
    (PMF.toOuterMeasure_mono _ fun κ ⟨⟨d, pass, bad⟩, m⟩ => ?_)
  by_contra no
  obtain ⟨fine, mul⟩ := not_or.1 no
  have kept i := Evaluator.promises (runs i) (by_contra fun u => fine ⟨d, pass, u⟩)
  refine bad ⟨(kept 0).cert, fun α k c i hp hc => ?_, fun α k c v' i j _ _ => ?_⟩
  · have := (kept i).const α k c hp hc
    rw [← q6] at this
    exact this
  intro ct
  have := within_sub ((by_contra fun u => mul ⟨d, pass, u⟩ : Multiplies ..) i j ct) (exact_near (brief m pass) j ct)
    (by positivity) (by positivity)
  rw [← map_sub, sub_sub_sub_cancel_right] at this
  refine within_mono this (by positivity) ((add_le_add le_rfl (two_le (b := -108) (by norm_num))).trans_eq ?_)
  rw [← two_mul, show (-107 : ℝ) = 1 + -108 by norm_num, Real.rpow_add two_pos, Real.rpow_one]
open Graupel.Builds in
theorem builds : Premise.Builds := fun E runs => ⟨near runs, fun D => by
  have := near (E := rough E D) (fun i => let ⟨v, a, C, b, f, w⟩ := runs i; ⟨v, a, C, b, f, w⟩) 0 le_rfl (le_of_eq (by
    rw [ENNReal.ofReal_zero, PMF.toOuterMeasure_apply_eq_zero_iff, Set.disjoint_left]
    rintro κ m ⟨d, pass, bad⟩
    refine bad fun i j ct => ?_
    rw [show (rough E D).switch i = if i ∈ D then roughProduct else Table.timesLockSecret from rfl]
    split_ifs
    exacts [within_mono (rough_near (brief m pass) j ct) (by positivity) (two_le (by norm_num)),
      within_mono (exact_near (brief m pass) j ct) (by positivity) (two_le (by norm_num))]))
  rwa [add_zero] at this⟩
theorem met : Met := let ⟨E, runs, alike, passes, _⟩ := Evaluator.met; ⟨E, runs, alike, passes, circuit E runs alike⟩

/-! ## The dealer's own keys -/
/-- The errors have norm at most 2,300, and the seed values at most 150,000. -/
def Tight (κ : Keys) : Prop :=
  let e := κ.table.bodiesOk + κ.table.halvesOk * rowsOk.into κ.ok - payloadOk κ.sk κ.s.1 κ.g κ.ok
  ShortRows _ (κ.table.bodiesSk + κ.table.halvesSk * rowsSk.into κ.sk - payloadSk κ.sk κ.s κ.Γ) 2300 ∧
  (∀ b, NormLe 150000 (κ.sk.2 b)) ∧ ShortRows _ e.1 2300 ∧ ShortBy ringElement e.2.1 2300 ∧
  (∀ j, ShortBy ringElement (e.2.2.1 j) 2300) ∧ ∀ r, ShortBy LockRing.element (e.2.2.2 r) 2300
theorem one_row {β : Type} {f : rowsOk.R → β} {g : Coefficients → β} (law : rowsOk.noise.map f = Keep.Noise.law.map g) :
    Reshare.Range.chance rowsOk.noise (fun e => ¬ ShortBy g (f e) 2300) ≤ .ofReal (2 ^ (-1000 : ℝ)) := by
  refine (Weights.chance_map rowsOk.noise f (¬ ShortBy g · 2300)).symm.trans_le ?_
  rw [law, Weights.chance_map]
  refine ((chance_mono _ fun v _ l => not_le.1 fun u => l ⟨v, ?_, rfl⟩).trans Keep.Noise.row_tail).trans
    (ENNReal.ofReal_le_ofReal ?_)
  · rw [Real.rpow_def_of_pos two_pos, Real.exp_le_exp]; linarith [Real.log_two_lt_d9]
  · have := (Bind.norm_sq v).ge.trans (pow_le_pow_left₀ (Bind.norm_nonneg' _) u 2)
    exact_mod_cast this.trans (show _ ≤ (2300 : ℝ) ^ 2 by norm_num)
theorem all_rows (l : List Row) :
    Reshare.Range.chance (rowErrors l) (¬ ShortRows l · 2300) ≤ l.length * .ofReal (2 ^ (-1000 : ℝ)) := by
  rw [rowErrors, Weights.chance_map]
  refine le_trans (chance_mono _ fun e m h => ?_) ((chance_exists_le _ (fun i (e : Fin l.length → Parts) => 2300 < Rows.size (e i))
    _ fun i => (chance_at (fun i : Fin l.length => l[i].error) i (2300 < Rows.size ·)).trans_le ?_).trans_eq
      (by rw [Fintype.card_fin]))
  · by_contra c
    refine h fun i => ⟨e i, (size_iff (by norm_num) _).2 (by simpa using not_lt.1 fun k => c ⟨i, k⟩), fun ⟨b, k⟩ => ?_, rfl⟩
    have := Up.Sums.Wit.of_each m i
    rw [Row.error, k] at this
    exact (PMF.mem_support_pure_iff ..).1 this
  · unfold Row.error
    split
    · refine le_of_eq_of_le ((PMF.toOuterMeasure_pure_apply ..).trans (if_neg ?_)) zero_le
      simp [Rows.size]
    · exact norm_tail (by norm_num) (by norm_num)
theorem tight : keyGenDist.toOuterMeasure {κ | ¬ Tight κ} ≤ .ofReal (2 ^ (-993 : ℝ)) := by
  refine lifted ((keys_le (E := engine) (F := fun x => ∃ b, 150000 < Rows.size (x.2 b)) (F' := fun _ => False)
    (G := (¬ ShortRows rowsUnderSk · 2300)) (G' := fun e : rowsOk.R => ¬ ShortRows rowsUnderOk e.1 2300 ∨
      ¬ ShortBy ringElement e.2.1 2300 ∨ (∃ j, ¬ ShortBy ringElement (zeroRows e j) 2300) ∨
      ∃ r, ¬ ShortBy LockRing.element (e.2.2.2 r) 2300) fun κ _ bad => ?_).trans ?_)
  · by_contra c
    simp only [not_or, not_not, not_exists, not_lt] at c
    exact bad ⟨c.2.2.1, fun b => (size_iff (by norm_num) _).2 ((c.1 b).trans_eq (by norm_num)), c.2.2.2⟩
  have seeds : Reshare.Range.chance (skSecrets 284.3) (fun x => ∃ b, 150000 < Rows.size (x.2 b)) ≤ 3 * .ofReal (2 ^ (-1000 : ℝ)) := by
    have : Reshare.Range.chance (skSecrets 284.3) (fun x => ∃ b, 150000 < Rows.size (x.2 b)) =
        Reshare.Range.chance (each 3 fun _ => partsOf (gauss 284.3)) fun w => ∃ b, 150000 < Rows.size (w b) := by
      simp only [Reshare.Range.chance_eq, skSecrets, mean_bind', mean_pure', mean_const]
    exact this.trans_le ((chance_exists_le _ _ _ fun b => (chance_at _ b (150000 < Rows.size ·)).trans_le
      (norm_tail (by norm_num) (by norm_num))).trans_eq (by simp))
  have side : Reshare.Range.chance rowsOk.noise (fun e => ¬ ShortRows rowsUnderOk e.1 2300) =
      Reshare.Range.chance (rowErrors rowsUnderOk) (¬ ShortRows rowsUnderOk · 2300) := by
    simp only [Reshare.Range.chance_eq, mean_bind', mean_pure', mean_const]
  have none : Reshare.Range.chance (coefficientsOf ternary) (fun _ => False) = 0 := by simp [Reshare.Range.chance]
  refine (add_le_add (add_le_add (add_le_add seeds none.le) (all_rows rowsUnderSk)) ((chance_or ..).trans (add_le_add
    (side.trans_le (all_rows _)) ((chance_or ..).trans (add_le_add (one_row Two.Actual.noise_key) ((chance_or ..).trans (add_le_add
      (chance_exists_le _ _ _ fun r => one_row (Two.Actual.noise_zero r))
      (chance_exists_le _ _ _ fun r => one_row (Two.Actual.noise_lock r))))))))).trans ?_
  rw [Two.Rows.counts_held.1.1, Two.Rows.counts_held.2.2.2.1, show (-993 : ℝ) = (7 : ℕ) + -1000 by norm_num, Real.rpow_add two_pos,
    Real.rpow_natCast, ENNReal.ofReal_mul (by norm_num), Fintype.card_fin, Fintype.card_fin]
  generalize ENNReal.ofReal (2 ^ (-1000 : ℝ)) = x
  refine le_of_eq_of_le (b := 75 * x) (by push_cast; ring) (mul_le_mul_left ?_ _)
  rw [ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]; norm_num

/-! ## Changes that pass -/
theorem limb_moved (r : Row) (x : SkSecret) (m s γ g p) :
    r.limb (x.1, x.2 + m) s (γ + g) p = r.limb x s γ p + r.limb (0, m) 0 g p := by
  have a (i) : keyRowSum i 0 = 0 := by
    funext a k; simp [keyRowSum, Rows.poly_zero, polyConj]
  have b : padded (γ + g) = padded γ + padded g := by funext k; simp only [padded, Pi.add_apply]; split_ifs <;> simp
  have c (m) : RingSk.image m 0 = 0 := by simp [RingSk.image, partsValue]
  unfold Row.limb
  cases r.kind <;> simp [elt_zero, elt_times, elt_add, a, b, c, Pi.single_add, mul_add, add_mul, add_comm]
theorem payload_moved (x : SkSecret) (m s γ g) : payloadSk (x.1, x.2 + m) s (γ + g) = payloadSk x s γ + payloadSk (0, m) 0 g := by
  funext i
  simp only [payloadSk, Pi.add_apply, Row.payload, ← map_add, ← List.sum_map_add, ← mul_add, ← limb_moved]
theorem payload_kept (x : SkSecret) (m s g ok) : payloadOk (x.1, x.2 + m) s g ok = payloadOk x s g ok := by
  refine congrArg (· + _ + _) (congrArg (·, _) (funext fun i => Seed.payload_off (fun ⟨b, e⟩ => ?_) ..))
  have : ∀ r ∈ rowsUnderOk, r.kind = .switch := by unfold rowsUnderOk; exact fun r h => by simpa using (List.mem_filter.1 h).2
  cases (this _ (List.getElem_mem i.2)).symm.trans e
/-- The errors after the change: the old ones, and the added values less the payloads of the moves. -/
theorem short_moved (κ : Keys) (d : Change) : Short (d.moved κ) ↔
    let e := κ.table.bodiesOk + κ.table.halvesOk * rowsOk.into κ.ok - payloadOk κ.sk κ.s.1 κ.g κ.ok + d.ok
    ShortRows _ (κ.table.bodiesSk + κ.table.halvesSk * rowsSk.into κ.sk - payloadSk κ.sk κ.s κ.Γ +
      (d.sk - payloadSk (0, d.seed) 0 d.gamma)) ∧ (∀ b, NormLe 2665796 (κ.sk.2 b + d.seed b)) ∧ ShortRows _ e.1 ∧
    ShortBy ringElement e.2.1 ∧ (∀ j, ShortBy ringElement (e.2.2.1 j)) ∧ ∀ r, ShortBy LockRing.element (e.2.2.2 r) := by
  unfold Short Change.moved Change.table
  dsimp only
  rw [payload_moved, payload_kept, add_right_comm, add_sub_add_comm, add_right_comm _ d.ok, add_sub_right_comm _ d.ok]
  rfl
theorem triangle {ι : Type} [Fintype ι] {u v : ι → ℤ} {a b c : ℤ} (hu : ∑ i, u i ^ 2 ≤ a ^ 2) (hv : ∑ i, v i ^ 2 ≤ b ^ 2)
    (pos : 0 ≤ a * b) (sum : a + b = c) : ∑ i, (u + v) i ^ 2 ≤ c ^ 2 := by
  have cross := (abs_le.2 (abs_le_of_sq_le_sq' ((sum_mul_sq_le_sq_mul_sq univ u v).trans ((mul_le_mul hu hv
    (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)).trans_eq (mul_pow ..).symm)) pos)).trans' (le_abs_self _)
  simp only [Pi.add_apply, add_sq, sum_add_distrib, mul_assoc, ← mul_sum, ← sum]
  linarith
theorem norm_add {u v : Parts} {a b c : ℤ} (hu : NormLe a u) (hv : NormLe b v) (pos : 0 ≤ a * b) (sum : a + b ≤ c) (low : 0 ≤ a + b) :
    NormLe c (u + v) := by
  unfold NormLe at *
  rw [← Fintype.sum_prod_type'] at *
  exact (triangle hu hv pos rfl).trans (pow_le_pow_left₀ low sum 2)
theorem rows_add {l : List Row} {e e' : RowValues l} (h : ShortRows l e 2300) (h' : ShortRows l e' 39900) : ShortRows l (e + e') :=
  fun i => let ⟨v, a, z, x⟩ := h i; let ⟨v', a', z', x'⟩ := h' i
    ⟨v + v', norm_add a a' (by norm_num) (by norm_num) (by norm_num), fun k => by rw [z k, z' k, add_zero],
      by rw [Pi.add_apply, x, x', elt_add, map_add]⟩
theorem by_add {β : Type} [Add β] {f : Coefficients → β} (add : ∀ u v, f (u + v) = f u + f v) {e e' : β} :
    ShortBy f e 2300 → ShortBy f e' 39900 → ShortBy f (e + e')
  | ⟨v, a, x⟩, ⟨v', a', x'⟩ => ⟨v + v', triangle a a' (by norm_num) (by norm_num), by rw [x, x', add]⟩
theorem adds : Adds := by
  refine tight.trans' (MeasureTheory.measure_mono fun κ ⟨d, mild, bad⟩ (low : Tight κ) => bad ((short_moved κ d).2 ?_))
  exact ⟨rows_add low.1 mild.1, fun b => norm_add (low.2.1 b) (mild.2.1 b) (by norm_num) (by norm_num) (by norm_num),
    rows_add low.2.2.1 mild.2.2.1, by_add Bind.red_add low.2.2.2.1 mild.2.2.2.1,
    fun j => by_add Bind.red_add (low.2.2.2.2.1 j) (mild.2.2.2.2.1 j),
    fun r => by_add cut8_add (low.2.2.2.2.2 r) (mild.2.2.2.2.2 r)⟩
theorem moves : Moves := fun κ d sk ok pass seeds => (short_moved κ d).2 (by
  rw [sk, ok, sub_self, add_zero, add_zero]; exact ⟨pass.1, seeds, pass.2.2⟩)
/-- A change that adds the payloads of its moves on the rows under sk, and short errors on other rows, is mild. -/
theorem mild_of {d : Change} {u v : Coefficients} (sk : d.sk = payloadSk (0, d.seed) 0 d.gamma) (ok : d.ok = (0, ringElement u,
    fun _ => ringElement v, fun _ => LockRing.element v)) (seed : ∀ b, NormLe 2500000 (d.seed b)) (short : ∑ k, u k ^ 2 ≤ 39900 ^ 2)
    (short' : ∑ k, v k ^ 2 ≤ 39900 ^ 2) : Mild d := by
  have zero (l : List Row) : ShortRows l 0 39900 := fun i => ⟨0, by simp [NormLe], fun _ => rfl, by rw [elt_zero, map_zero]; rfl⟩
  rw [Mild, sk, ok, sub_self]
  exact ⟨zero _, seed, zero _, ⟨u, short, rfl⟩, fun _ => ⟨v, short', rfl⟩, fun _ => ⟨v, short', rfl⟩⟩
/-- The change that moves the name of Γ by g and nothing else. -/
def alone (g : Near) : Change := ⟨0, 0, 0, g, false, 0, 0, none⟩
def still : Near := ⟨0, by simp⟩
theorem moved_still (κ : Keys) : (alone still).moved κ = κ := by simp [alone, still, Change.moved, Change.table]
theorem dealt : Dealt := by
  refine LE.le.trans' adds (MeasureTheory.measure_mono fun κ bad => ⟨alone still, mild_of (u := 0) (v := 0) ?_ ?_
    (fun _ => by simp [alone, NormLe]) (by simp) (by simp), (moved_still κ).symm ▸ bad⟩)
  · exact Eq.symm (by simpa using payload_moved 0 0 0 0 0 : payloadSk 0 0 0 = 0)
  · simp only [Bind.red_zero, Two.Rows.cut8_zero]; rfl
theorem wider : Wider := fun E ε pos h => by
  rw [Evaluator.Correct, ENNReal.ofReal_add pos (by positivity)]
  refine le_trans (MeasureTheory.measure_mono fun κ bad => ?_) ((MeasureTheory.measure_union_le _ _).trans (add_le_add h dealt))
  by_cases pass : Short κ
  exacts [.inl ⟨alone still, (moved_still κ).symm ▸ ⟨pass, bad⟩⟩, .inr pass]

/-! ## The two rules for the seed -/
theorem centred (x : rowsSk.R) : ∃ m, Centred x m := by
  have one : ∀ i j : Fin rowsUnderSk.length, ∀ b : Fin 3, rowsUnderSk[i].kind = .seed b → rowsUnderSk[j].kind = .seed b → i = j := by
    unfold rowsUnderSk; decide +kernel
  have odd : ∀ r ∈ rowsUnderSk, r.Q % 2 = 1 := by unfold rowsUnderSk; decide +kernel
  have each (i : Fin rowsUnderSk.length) : ∃ v : Parts, RingSk.reduce _ Rows.tp * x i = RingSk.reduce _ (RingSk.element v) ∧
      ∀ a k, 2 * |v a k| < rowsUnderSk[i].Q := by
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (RingSk.reduce _ Rows.tp * x i)
    obtain ⟨u, rfl⟩ := Rows.elt_surjective y
    refine ⟨fun a k => (u a k : ZMod rowsUnderSk[i].Q).valMinAbs, hy.symm.trans ((Rows.cut_elt_iff ..).2 fun a k =>
      (ZMod.intCast_eq_intCast_iff ..).1 (ZMod.coe_valMinAbs _).symm), fun a k => ?_⟩
    have o : rowsUnderSk[i].Q % 2 = 1 := odd _ (List.getElem_mem i.2)
    have := ZMod.natAbs_valMinAbs_le (u a k : ZMod rowsUnderSk[i].Q)
    show 2 * |(u a k : ZMod rowsUnderSk[i].Q).valMinAbs| < _
    rw [Int.abs_eq_natAbs]
    generalize (u a k : ZMod rowsUnderSk[i].Q).valMinAbs.natAbs = n at *
    clear hy
    generalize rowsUnderSk[i].Q = q at *
    omega
  choose v hv using each
  refine ⟨fun b => if h : ∃ i : Fin rowsUnderSk.length, rowsUnderSk[i].kind = .seed b then v h.choose else 0, fun i b kind => ?_⟩
  have ex : ∃ i : Fin rowsUnderSk.length, rowsUnderSk[i].kind = .seed b := ⟨i, kind⟩
  simp only [dif_pos ex, one _ _ b ex.choose_spec kind]
  exact hv i
open Graupel.Luck.Every (seed_row coef_le zero_of_dvd abs_sub_le_add) in
theorem seedRule : SeedRule := ⟨centred, fun κ d h => by
  have coef {v : Parts} (u : NormLe 2665796 v) (a k) : |v a k| ≤ 2665796 := coef_le (B := 2665796) ((size_iff (by norm_num) _).1 u) a k
  have big (i : Fin rowsUnderSk.length) (b) (kind : rowsUnderSk[i].kind = .seed b) : (2 : ℤ) ^ 25 ≤ rowsUnderSk[i].Q := by
    have all : ∀ r ∈ rowsUnderSk, 2 ^ 25 ≤ r.Q := by unfold rowsUnderSk; decide +kernel
    exact_mod_cast all _ (List.getElem_mem i.2)
  have held (i : Fin rowsUnderSk.length) := Two.Rows.phases_held _ (List.mem_of_mem_filter (p := (·.kind ≠ .switch))
    (show rowsUnderSk[i] ∈ _ by have := List.getElem_mem i.2; unfold rowsUnderSk at this ⊢; exact this))
  have none {κ : Keys} (h : Short κ) (i : Fin rowsUnderSk.length) (b) (kind : rowsUnderSk[i].kind = .seed b) :
      RingSk.reduce _ Rows.tp * (κ.table.bodiesSk + κ.table.halvesSk * rowsSk.into κ.sk) i =
        RingSk.reduce _ (RingSk.element (κ.sk.2 b)) := by
    obtain ⟨v, -, z, e⟩ := h.1 i
    rw [z ⟨b, kind⟩, elt_zero, map_zero, Pi.sub_apply, sub_eq_zero] at e
    exact (congrArg _ e).trans (((held i).2 ..).1 b kind).1
  have split (i : Fin rowsUnderSk.length) : ((d.moved κ).table.bodiesSk + (d.moved κ).table.halvesSk * rowsSk.into (d.moved κ).sk) i =
      (κ.table.bodiesSk + κ.table.halvesSk * rowsSk.into κ.sk) i + d.sk i := add_right_comm ..
  have sum (b) : RingSk.element ((d.moved κ).sk.2 b) = RingSk.element (κ.sk.2 b) + RingSk.element (d.seed b) := elt_add ..
  refine ⟨fun h' => ⟨fun i b kind => ⟨?_, fun a k => ?_⟩, fun i b kind => ⟨h'.2.1 b, none h' i b kind⟩⟩, fun c i b w kind ⟨short, e⟩ => ?_⟩
  · have := none h' i b kind
    rwa [split, mul_add, none h i b kind, sum, map_add, add_right_inj] at this
  · have := abs_sub_le_add (coef (h'.2.1 b) a k) (coef (h.2.1 b) a k)
    rw [show (d.moved κ).sk.2 b a k - κ.sk.2 b a k = d.seed b a k from add_sub_cancel_left ..] at this
    linarith [big i b kind]
  · have one := e
    rw [split, mul_add, none h i b kind, (c i b kind).1, ← map_add, ← sum] at one
    obtain rfl : w = (d.moved κ).sk.2 b := funext₂ fun a k => sub_eq_zero.1 (zero_of_dvd ((Rows.cut_elt_iff ..).1 one a k).dvd (by
      have := (c i b kind).2 a k
      have x := abs_le.1 (coef short a k); have y := abs_le.1 (coef (h.2.1 b) a k); have z := big i b kind
      rw [show (d.moved κ).sk.2 b a k = κ.sk.2 b a k + d.seed b a k from rfl, abs_lt]
      have := le_abs_self (d.seed b a k); have := neg_abs_le (d.seed b a k)
      omega))
    exact ⟨rfl, (held i).1.mul_left_cancel (e.trans (((held i).2 ..).1 b kind).1.symm)⟩⟩
theorem noSearch : NoSearch := fun b => by
  have least {M : ℕ} [NeZero M] {x y : ℤ} (e : (x : ZMod M) = y) : (x : ZMod M).valMinAbs ^ 2 ≤ y ^ 2 :=
    Int.natAbs_le_iff_sq_le.1 (ZMod.natAbs_min_of_le_div_two M _ _ ((ZMod.coe_valMinAbs _).trans e) (ZMod.natAbs_valMinAbs_le _))
  have by' {β : Type} {f : Coefficients → β} {M : ℕ} [NeZero M] (iff : ∀ v w, f v = f w ↔ ∀ k, (v k : ZMod M) = w k) (v) :
      ShortBy f (f v) b ↔ ∑ k, (v k : ZMod M).valMinAbs ^ 2 ≤ b ^ 2 :=
    ⟨fun ⟨w, h, e⟩ => (sum_le_sum fun k _ => least ((iff v w).1 e k)).trans h,
      fun h => ⟨_, h, (iff ..).2 fun _ => (ZMod.coe_valMinAbs _).symm⟩⟩
  have : NeZero lockModulus := ⟨by decide +kernel⟩
  refine ⟨fun M _ v => ⟨fun ⟨w, h, e⟩ => (sum_le_sum fun a _ => sum_le_sum fun k _ => least
      ((ZMod.intCast_eq_intCast_iff ..).2 ((Rows.cut_elt_iff ..).1 e a k))).trans h, fun h => ⟨_, h, (Rows.cut_elt_iff ..).2
      fun a k => (ZMod.intCast_eq_intCast_iff ..).1 (ZMod.coe_valMinAbs _).symm⟩⟩, by' fun v w => ?_, by' Two.Rows.cut8_iff⟩
  rw [← coefficients.injective.eq_iff, Actual.coef_red, Actual.coef_red, funext_iff]
theorem changes : Changes := ⟨dealt, adds, moves, seedRule, noSearch⟩

/-! ## The premise with the test cut -/
theorem first_near {y : RQ} {r cap B : ℝ} (h : HoldsConstant y r cap B) (c0 : 0 ≤ cap) (B0 : 0 ≤ B) :
    ∃ e, |e| ≤ cap + B / 16 ∧ EqModOne (coefficients y 0) (r + e) := by
  obtain ⟨v, J, N, sum, near1, size⟩ := h
  rw [finsum_eq_sum_of_fintype, ← Two.Rows.wide_sq] at size
  have pos : 0 < realQ := by norm_num [realQ]
  have size := le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg B0 pos.le) size
  have near2 := Two.Actual.within_first (Two.Actual.within_red (u := N) (b := B / 16) (by linarith [Two.Rows.le_wide N]))
  obtain ⟨e1, b1, a1⟩ := Actual.Wit.Within.«at» near1 c0 0
  obtain ⟨e2, b2, a2⟩ := Actual.Wit.Within.«at» near2 (by positivity) 0
  have scalar (y : ZQ) : coefficients (algebraMap ZQ RQ y) 0 = y := by
    rw [Algebra.algebraMap_eq_smul_one, map_smul, Pi.smul_apply, Actual.coef_one, smul_eq_mul, mul_one]
  have none : coefficients (junk J) 0 = 0 := (Two.Actual.junk_met (H := Two.Actual.Wit.idle lowBand
    bandDamping) (t := 0) (n := 0) (bad := ∅) J).1
  refine ⟨e1 + e2, (abs_add_le ..).trans (add_le_add b1 b2), ?_⟩
  rw [sum, map_add, map_add, Pi.add_apply, Pi.add_apply, scalar, none, add_zero, ← add_assoc, ← zero_add e2]
  exact a1.add a2
/-- The move of Γ by 1 at its first entry. -/
def unit : Near := ⟨Pi.single 0 1, by simp [Pi.single_apply]⟩
theorem ratio_unit (x c s γ) : logRatio x c s (γ + unit.1) = logRatio x c s (γ + still.1) - 1 := by
  simp [logRatio, unit, still, mul_add, sum_add_distrib, Pi.single_apply, show autocorrelation c 0 = 1 from rfl, sub_sub]
/-- Two values that differ by 1 modulo P ^ 4 are far apart as fractions modulo 1. -/
theorem apart (X z : ℤ) {e e' : ℝ} (b : |e| ≤ 2 / 2 ^ 100) (b' : |e'| ≤ 2 / 2 ^ 100) :
    ((modP4 X).val : ℝ) / P4 + e ≠ (modP4 (X - 1)).val / P4 + e' + z := fun h => by
  have cast (Y : ℤ) : ((modP4 Y).val : ℝ) = (Y % 349707832321 : ℤ) := by
    rw [← Int.cast_natCast]; exact congrArg _ (Int.toNat_of_nonneg (Int.emod_nonneg Y (by decide)))
  rw [cast, cast, show ((P4 : ℕ) : ℝ) = 349707832321 by norm_num [P4, P]] at h
  rw [abs_le] at b b'
  have up : (X % 349707832321 - (X - 1) % 349707832321 - 349707832321 * z : ℤ) < 1 := by
    rw [← Int.cast_lt (R := ℝ)]; push_cast at h ⊢; linarith
  have down : -1 < (X % 349707832321 - (X - 1) % 349707832321 - 349707832321 * z : ℤ) := by
    rw [← Int.cast_lt (R := ℝ)]; push_cast at h ⊢; linarith
  omega
theorem noModel : NoModel := fun E passes => by
  have wrong (κ : Keys) : ∃ d : Change, ¬ E.Right (d.moved κ) := by
    by_contra! right
    obtain ⟨α, p⟩ := passes ((alone still).table κ.table)
    have tiny (x : ℝ) (h : x ≤ -100) : (2 : ℝ) ^ x ≤ 1 / 2 ^ 100 :=
      (Real.rpow_le_rpow_of_exponent_le one_le_two (h.trans_eq (show _ = -((100 : ℕ) : ℝ) by norm_num))).trans_eq (by
        rw [Real.rpow_neg zero_le_two, Real.rpow_natCast, one_div])
    have room : (0 : ℝ) ≤ 2 ^ (-101.49 : ℝ) - 1 / Q := by
      rw [q6, sub_nonneg]
      refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le one_le_two (show -((102 : ℕ) : ℝ) ≤ _ by norm_num))
      rw [Real.rpow_neg zero_le_two, Real.rpow_natCast]; norm_num [realQ]
    have read (g : Near) := first_near ((right (alone g)).test α 0 _ 0 p Sign.cok_chal).1 room (by positivity)
    obtain ⟨e, b, a⟩ := read still
    obtain ⟨e', b', a'⟩ := read unit
    obtain ⟨z, hz⟩ := a.differ a'
    have cap : (2 ^ (-101.49 : ℝ) - 1 / Q + 2 ^ (-118.55 : ℝ) / 16 : ℝ) ≤ 2 / 2 ^ 100 := by
      linarith [tiny (-101.49) (by norm_num), tiny (-118.55) (by norm_num), show (0 : ℝ) ≤ 1 / Q by positivity,
        show (0 : ℝ) ≤ 1 / 2 ^ 100 by positivity]
    refine apart _ z (b.trans cap) (b'.trans cap) (hz.trans ?_)
    refine congrArg (fun y => ((modP4 y).val : ℝ) / P4 + e' + z) ?_
    simp only [alone, Change.moved, ratio_unit]
    ring
  exact fun _ less => Actual.Wit.always wrong less
theorem evaluators : Evaluators := ⟨circuit, met, builds, wider, noModel⟩
end Graupel.Tamper.Premise
