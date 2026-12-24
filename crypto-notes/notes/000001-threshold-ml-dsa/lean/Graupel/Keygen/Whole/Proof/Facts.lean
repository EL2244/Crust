import Graupel.Keygen.Whole.Proof.Tested
import Graupel.Keygen.Whole.Proof.Made
import Common.Tools.Ring
/-! # Key generation: a true upload gives a fine table -/
noncomputable section
namespace Graupel.Keygen.Whole
open Classical Finset Function Common
open Checks (P' Upload centred lenSq)
open Moulin (Fp)
open Projection (normSq)
open Read Moduli
attribute [local irreducible] rowsUnderSk rowsUnderOk places group RingSk.element RingOk.element

namespace TrueUpload
/-! ## General steps -/
theorem centred_eq {M : ℕ} {z : ℤ} (h : 2 * |z| < M) : (z : ZMod M).valMinAbs = z := by
  have := abs_nonneg z
  have : NeZero M := ⟨by omega⟩
  exact (ZMod.valMinAbs_spec ..).2 ⟨rfl, by have := neg_abs_le z; omega, by have := le_abs_self z; omega⟩
theorem units {ι M : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup M] (φ : (ι → ℤ) →+ M) (x : ι → ℤ) :
    ∑ i, x i • φ (Pi.single i 1) = φ x := by
  simp only [← map_zsmul, ← map_sum, ← pi_eq_sum_univ']
/-- An additive map of the secrets and Γ, by its values on the unit vectors of an upload. -/
theorem units₂ {M : Type} [AddCommGroup M] (φ : (Place → ℤ) × Gamma →+ M) (x : Place → ℤ) (γ : Gamma) :
    ∑ i : Fin 222784 ⊕ Fin 128, i.elim (fun i => x (places.symm i)) γ •
      φ (i.elim (fun i => Pi.single (places.symm i) 1) 0, i.elim 0 (Pi.single · 1)) = φ (x, γ) := by
  rw [Fintype.sum_sum_type, ← Prod.fst_add_snd (x, γ), map_add]
  exact congrArg₂ (· + ·) ((places.symm.sum_comp fun p => x p • φ (Pi.single p 1, 0)).trans (units (φ.comp (.inl ..)) x))
    (units (φ.comp (.inr ..)) γ)
theorem image_units (A : Mat) (x : Place → ℤ) (r) :
    ∑ i, image A (pairOf (Pi.single (places.symm i) 1)) r * x (places.symm i) = image A (pairOf x) r := by
  rw [places.symm.sum_comp fun p => image A (pairOf (Pi.single p 1)) r * x p]
  exact (sum_congr rfl fun i _ => (mul_comm ..).trans (zsmul_eq_mul ..).symm).trans
    (units (.mk' (fun x => image A (pairOf x) r) fun x y => by
      rw [show pairOf (x + y) = pairOf x + pairOf y from rfl, Common.image_add, Pi.add_apply]) x)
theorem sum_flat (v : Parts) (g : ℤ → ℤ) : ∑ j, g (flat v j) = ∑ a, ∑ k, g (v a k) :=
  ((finProdFinEquiv (m := 4) (n := 15360)).symm.sum_comp fun y => g (v y.1 y.2)).trans (Fintype.sum_prod_type _)
theorem sum_padded (t : Fin 128 → ℤ) (g : ℤ → ℤ) (h : g 0 = 0) : ∑ j, g (Checks.padded t j) = ∑ k, g (t k) := by
  refine (Fintype.sum_of_injective (Fin.castLE (by norm_num)) (Fin.castLE_injective _) _ _ (fun j n => ?_) fun k => ?_).symm
  · rw [Checks.padded, dif_neg fun l => n ⟨⟨j, l⟩, rfl⟩, h]
  · simp only [Checks.padded, Fin.val_castLE, k.2, dif_pos]
theorem part_le (v : Parts) (a) : ∑ k, v a k ^ 2 ≤ ∑ a, ∑ k, v a k ^ 2 :=
  single_le_sum (f := fun a => ∑ k, v a k ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a)
theorem abs_le_of {ι : Type} [Fintype ι] {v : ι → ℤ} {b : ℤ} (hb : 0 ≤ b) (h : ∑ i, v i ^ 2 ≤ b ^ 2) (i) : |v i| ≤ b :=
  abs_le_of_sq_le_sq ((single_le_sum (f := fun i => v i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)).trans h) hb
/-- A bound that is scaled by T / 128 holds with no scale. -/
theorem unscaled {T : ℕ} (hT : T ≤ 128) {b n : ℤ} (hb : 0 ≤ b) (h : ¬ T * b ≤ 128 * n) : n ≤ b := by
  have : (T : ℤ) * b ≤ 128 * b := mul_le_mul_of_nonneg_right (by exact_mod_cast hT) hb
  omega

/-! ## The vector a and Γ -/
theorem auto_sq {x : Place → ℤ} (h : Bounded x) : ∑ k, x (.auto k) ^ 2 ≤ 524288 ^ 2 := by
  have key := h.key
  have low := h.low
  have pos : 0 ≤ ∑ k with k ≠ 0, x (.auto k) ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have top : x (.auto 0) ^ 2 ≤ 479661 ^ 2 := pow_le_pow_left₀ (by omega) (by omega) 2
  rw [filter_ne'] at key pos
  rw [← add_sum_erase _ _ (mem_univ (0 : Fin 128))]
  omega
theorem factor_near (k : Fin 128) :
    ((weight k : ℝ) / 2 ^ 24 - gammaFactor * (if k = 0 then 49 else 2 : ℤ)) ^ 2 ≤ 1 / 2 ^ 50 := by
  unfold weight gammaFactor
  split_ifs <;> norm_num [q]
theorem near_bar {x : Place → ℤ} (h : Bounded x) {Γ : Gamma} (t : ∑ k, (2 ^ 24 * Γ k - weight k * x (.auto k)) ^ 2 ≤ 2 ^ 75) :
    ∑ k, (Γ k - bar x k) ^ 2 ≤ 11586 ^ 2 := by
  have one (k) : (Γ k - bar x k) ^ 2 ≤ 10001 / 10000 / 2 ^ 48 * ((2 ^ 24 * Γ k - weight k * x (.auto k)) ^ 2 : ℤ) +
      10001 / 2 ^ 50 * (x (.auto k) ^ 2 : ℤ) := by
    have := mul_le_mul_of_nonneg_right (factor_near k) (sq_nonneg (x (.auto k) : ℝ))
    rw [bar, Int.cast_mul]
    generalize ((if k = 0 then 49 else 2 : ℤ) : ℝ) = c at *
    push_cast
    nlinarith [sq_nonneg ((Γ k - weight k / 2 ^ 24 * x (.auto k) : ℝ) / 100 -
      100 * ((weight k / 2 ^ 24 - gammaFactor * c) * x (.auto k)))]
  refine (sum_le_sum fun k _ => one k).trans ?_
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, ← Int.cast_sum, ← Int.cast_sum]
  have t := (Int.cast_le (R := ℝ)).2 t
  have a := (Int.cast_le (R := ℝ)).2 (auto_sq h)
  refine (add_le_add (mul_le_mul_of_nonneg_left t (by norm_num)) (mul_le_mul_of_nonneg_left a (by norm_num))).trans ?_
  norm_num

/-! ## The errors of an upload -/
section
variable {U : Upload layout} {T : Table} {x : Place → ℤ} {Γ : Gamma} (ct : U.ct = (upload T).ct) (lin : U.lin = (upload T).lin)
  (values : U.values = Sum.elim (fun i => x (places.symm i)) Γ)
include ct lin values
theorem error_tie {b : Fin 55} (h : group b = none) : U.error b = tie Γ (autoOf x) := by
  funext j
  have := units₂ (.mk' (fun z => tie z.2 (autoOf z.1) j) fun z z' => by
    simp only [tie, Checks.padded, autoOf, Prod.fst_add, Prod.snd_add, Pi.add_apply]; split_ifs <;> ring) x Γ
  simp only [Upload.error, ct, lin, values, upload, h, Option.elim_none, Pi.zero_apply, neg_mul, sum_neg_distrib, zero_sub, neg_neg]
  exact (sum_congr rfl fun i _ => mul_comm ..).trans this
theorem error_group {b : Fin 55} {g : Group} (h : group b = some g) (j) : (U.error b j : ZMod g.primes.prod) =
    flat (g.read ((T.bodiesSk, T.bodiesOk) - phi x T Γ 0)) j := by
  have := units₂ (.mk' (fun z => readHom g (phi z.1 T z.2 0) ⟨j / 15360, by omega⟩ ⟨j % 15360, by omega⟩) fun z z' => by
    rw [← Pi.add_apply, ← Pi.add_apply, ← map_add, ← phi_add, add_zero]; rfl) x Γ
  simp only [Upload.error, ct, lin, values, upload, h, Option.elim_some, flat, Int.cast_sub, Int.cast_sum, Int.cast_mul,
    ← readHom_apply, map_sub, Pi.sub_apply]
  exact congrArg _ ((sum_congr rfl fun i _ => (mul_comm ..).trans (zsmul_eq_mul ..).symm).trans this)
end
/-- The centred coefficients of the rows y. -/
def errorsOf (y : Halves) : Errors := fun g a k => (g.read y a k : ZMod g.primes.prod).valMinAbs
theorem cast_errors (y : Halves) (g a k) : (errorsOf y g a k : ZMod g.primes.prod) = readHom g y a k := by
  have : NeZero g.primes.prod := ⟨by have := (of_group g).2; omega⟩
  exact ZMod.coe_valMinAbs _
theorem rows_errors (T : Table) (y : Halves) : y = phi 0 T 0 (errorsOf y).seeds + (errorsOf y).rows :=
  eq_of_holds (fun g => (read_iff g y _).1 fun a k => (ZMod.intCast_eq_intCast_iff ..).1 (cast_errors y g a k).symm)
    fun g => holds_rows g T _
/-- A seed row does not read Γ. -/
theorem seed_row {i : Fin rowsUnderSk.length} {b} (h : rowsUnderSk[i].kind = .seed b) (x T γ γ' w) :
    (phi x T γ w).1 i = (phi x T γ' w).1 i := by
  simp only [phi, Row.payload, Row.limb, h]
/-- The move of the seed values leads from the own errors to the centred errors of the table. -/
theorem seeds_moved (x : Place → ℤ) (v : View) (γ γ' : Gamma) (e : Errors) (own : ∀ g : Group, g.Seed → ∀ a k, |e g a k| ≤ 5735) :
    let e' := errorsOf ((v.table.bodiesSk, v.table.bodiesOk) - phi x v.table γ' 0)
    (∀ g : Group, g.Seed → ∀ a k, |e' g a k| ≤ 2665511) → e.seeds + seedMove (phi x v.table γ e.seeds + e.rows) v = e'.seeds := by
  intro e' short
  funext b a k
  obtain ⟨i, hi, kind, -⟩ := Groups.exists_seed b
  have seed := (Groups.seed_sk i).2 ⟨b, kind⟩
  have same : (Group.sk i).read ((v.table.bodiesSk, v.table.bodiesOk) - (phi x v.table γ e.seeds + e.rows)) =
      (Group.sk i).read ((v.table.bodiesSk, v.table.bodiesOk) - (phi x v.table γ' e.seeds + e.rows)) := by
    simp only [Group.read, Prod.fst_sub, Prod.fst_add, Pi.sub_apply, Pi.add_apply, seed_row kind x v.table γ γ']
  have split : phi x v.table γ' e.seeds = phi x v.table γ' 0 + phi 0 v.table 0 e.seeds := by
    rw [← phi_add, add_zero, add_zero, zero_add]
  have big := (of_group (.sk i)).2
  have := abs_sub (e' (.sk i) a k) (e (.sk i) a k)
  have := own _ seed a k
  have := short _ seed a k
  simp only [Errors.seeds, seedMove, hi, Option.elim_some, Pi.add_apply]
  rw [same, split, add_assoc, ← sub_sub, ← readHom_apply, map_sub, Pi.sub_apply, Pi.sub_apply, ← cast_errors, readHom_apply,
    (ZMod.intCast_eq_intCast_iff ..).2 (read_rows _ _ e a k), ← Int.cast_sub, centred_eq (z := e' _ a k - _) (by omega), add_sub_cancel]
/-- Keys whose table has short errors e pass the test. -/
theorem short_of (κ : Made) (T : Table) (Γ : Gamma) (e : Errors)
    (rows : (T.bodiesSk, T.bodiesOk) - phi κ.value T Γ 0 = phi 0 T 0 e.seeds + e.rows)
    (h : ∀ g : Group, ∑ a, ∑ k, e g a k ^ 2 ≤ if g.Seed then 2665511 ^ 2 else 42193 ^ 2) :
    Tamper.Short ⟨T, κ.s, Γ, κ.g, (κ.sk, e.seeds), κ.ok⟩ := by
  have all : (T.bodiesSk, T.bodiesOk) - phi κ.value T Γ e.seeds = e.rows := by
    rw [← sub_eq_iff_eq_add', sub_sub, ← phi_add, add_zero, add_zero, zero_add] at rows
    exact rows
  rw [Made.phi_made] at all
  have sk := (sub_sub_eq_add_sub ..).symm.trans (congrArg Prod.fst all)
  have ok := (sub_sub_eq_add_sub ..).symm.trans (congrArg Prod.snd all)
  have plain (g : Group) (n : ¬ g.Seed) : Tamper.NormLe 42200 (e g) := ((h g).trans_eq (if_neg n)).trans (by norm_num)
  have off {g : Group} (n : ∀ i, g ≠ .sk i) : ¬ g.Seed := fun s => let ⟨i, _, e, _⟩ := (Groups.seed_iff g).1 s; n i e
  unfold Tamper.Short
  dsimp only
  rw [sk, ok]
  refine ⟨fun i => ?_, fun b => ?_, fun i => ⟨_, plain _ (off fun _ => Group.noConfusion), fun ⟨_, k⟩ => ?_, rfl⟩,
    ⟨_, (part_le ..).trans (plain _ (off fun _ => Group.noConfusion)), rfl⟩, fun _ => ⟨_, (part_le ..).trans (plain _ (off fun _ => Group.noConfusion)), rfl⟩,
    fun _ => ⟨_, (part_le ..).trans (plain _ (off fun _ => Group.noConfusion)), rfl⟩⟩
  · by_cases s : (Group.sk i).Seed
    · exact ⟨0, by simp [Tamper.NormLe], fun _ => rfl, (if_pos s).trans (by rw [Proof.Rows.elt_zero, map_zero])⟩
    · exact ⟨_, plain _ s, fun k => (s ((Groups.seed_sk i).2 k)).elim, if_neg s⟩
  · obtain ⟨i, hi, kind, -⟩ := Groups.exists_seed b
    simp only [Errors.seeds, hi, Option.elim_some]
    exact ((h _).trans_eq (if_pos ((Groups.seed_sk i).2 ⟨b, kind⟩))).trans (by norm_num)
  · cases (Proof.Two.Rows.switch_kind i).symm.trans k
end TrueUpload
open TrueUpload

/-- Each group and the tie meet their bounds, scaled by T / 128. -/
def TrueUpload.Scaled (T : ℕ) (κ : Made) (t : Table) (Γ : Gamma) : Prop :=
  (∀ g : Group, 128 * normSq g.primes.prod (flat (g.read ((t.bodiesSk, t.bodiesOk) - phi κ.value t Γ 0))) <
    T * layout.boundSq (.ofNat _ g.number)) ∧ 128 * lenSq (tie Γ (autoOf κ.value)) < T * 2 ^ 75
theorem TrueUpload.both {T N : ℕ} {C} {P : Public} {κ : Made} {f R s} {v : View} (fit : Fit T N C) (bounded : Bounded κ.value)
    (free : Free κ.value (tuple P κ.value f))
    (table : v.table = { P.table with t := v.table.t, bodiesSk := v.table.bodiesSk, bodiesOk := v.table.bodiesOk })
    (h : ¬ (uploaded T N C (real κ f) P.coin R s v).False T) :
    Fine P κ (tuple P κ.value f) R v ∧ Scaled T κ v.table (keysAt P κ (tuple P κ.value f) R v).Γ := by
  have hT : T ≤ 128 := fit.1.trans fit.2.1
  simp only [Upload.False, not_or, not_exists, not_not] at h
  obtain ⟨-, hu, he, ht, -⟩ := h
  set U := uploaded T N C (real κ f) P.coin R s v
  set X := tuple P κ.value f
  let Γ : Gamma := U.centre + centred U.u
  have u (k) : |centred U.u k| ≤ 2 ^ 35 := abs_le_of (by norm_num) ((unscaled hT (by norm_num) hu).trans (by norm_num)) k
  have small (k) : |2 ^ 24 * Γ k - weight k * κ.value (.auto k)| ≤ 2 ^ 60 := by
    have a := abs_le.1 (abs_le_of (by norm_num) (auto_sq bounded) k)
    have u := abs_le.1 (u k)
    show |2 ^ 24 * (rounded k * κ.value (.auto k) + (if k = 0 then 116906 else 0) + centred U.u k) - weight k * κ.value (.auto k)| ≤ _
    unfold rounded weight
    rw [abs_le]
    split_ifs <;> omega
  have moved : X.gamma + drift X.toSeen R v = Γ := by
    funext k
    have a := abs_le.1 (small k)
    have b := abs_le.1 (free.1 k)
    have c : (R.bare (.gamma k) + v.shift (.bare (.gamma k)) - nearGamma (autoOf X.opened) k : Fp) = (Γ k - X.gamma k : ℤ) := by
      have : ((Γ k : ℤ) : Fp) = R.bare (.gamma k) + f.gamma k + v.shift (.bare (.gamma k)) := Tests.cast_gamma k
      rw [Int.cast_sub, this, show X.gamma k = f.gamma k + nearGamma (autoOf X.opened) k from rfl, Int.cast_add]
      ring
    rw [Pi.add_apply, drift, c, centred_eq (lt_of_le_of_lt (b := 2 ^ 38) (by rcases abs_cases (Γ k - X.gamma k) with ⟨e, -⟩ | ⟨e, -⟩ <;> omega)
      (by norm_num)), add_sub_cancel]
  have tied : ∑ k, (2 ^ 24 * Γ k - weight k * κ.value (.auto k)) ^ 2 ≤ 2 ^ 75 := by
    have none := Groups.group_fin_eq_none.2 (rfl : (54 : Fin 55) = 54)
    have := unscaled hT (Nat.cast_nonneg _) (he 54)
    rw [error_tie (U := U) (T := v.table) (x := κ.value) (Γ := Γ) rfl rfl rfl none, modulus_none none, normSq, tie,
      sum_padded _ (fun z => (z : ZMod (232798721 * 234572801 * 232207361)).valMinAbs ^ 2) (by simp)] at this
    exact (sum_congr rfl fun k _ => congrArg (· ^ 2) (centred_eq ((mul_le_mul_of_nonneg_left (small k) zero_le_two).trans_lt (by norm_num))).symm).trans_le this
  let e := errorsOf ((v.table.bodiesSk, v.table.bodiesOk) - phi κ.value v.table Γ 0)
  have short (g : Group) : ∑ a, ∑ k, e g a k ^ 2 ≤ if g.Seed then 2665511 ^ 2 else 42193 ^ 2 := by
    have lt := Groups.number_lt g
    have some : group (⟨g.number, by omega⟩ : Fin 55) = some g := Groups.group_number g
    have := unscaled hT (Nat.cast_nonneg _) (he ⟨g.number, by omega⟩)
    rw [modulus_some some, normSq] at this
    simp only [error_group (U := U) (T := v.table) (x := κ.value) (Γ := Γ) rfl rfl rfl some] at this
    rw [sum_flat _ fun z => (z : ZMod g.primes.prod).valMinAbs ^ 2] at this
    refine this.trans_eq ?_
    unfold Group.Seed
    split_ifs <;> first | rfl | omega
  have halves : phi κ.value P.table = phi κ.value v.table := by rw [table]; rfl
  refine ⟨⟨?_, ?_, ?_⟩, fun g => ?_, ?_⟩
  · have : v.table.t = image P.A κ.s := by
      rw [show P.A = v.table.A by rw [table]; rfl]
      exact funext fun r => (congrFun ht r).trans (image_units _ κ.value r)
    rw [← this]
    exact table
  · rw [keysAt, moved, rowsOf, halves, seeds_moved κ.value v X.gamma Γ X.e free.2 fun g seed a =>
      abs_le_of (by norm_num) ((part_le ..).trans ((short g).trans_eq (if_pos seed)))]
    exact short_of κ v.table Γ e (rows_errors ..) short
  · rw [keysAt, moved]
    exact near_bar bounded tied
  · have lt := Groups.number_lt g
    have some : group (⟨g.number, by omega⟩ : Fin 55) = some g := Groups.group_number g
    have := not_le.1 (he ⟨g.number, by omega⟩)
    rw [modulus_some some, normSq] at this
    simp only [error_group (U := U) (T := v.table) (x := κ.value) (Γ := Γ) rfl rfl rfl some] at this
    rw [keysAt, moved, show Fin.ofNat 55 g.number = ⟨g.number, by omega⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))]
    exact this
  · have none := Groups.group_fin_eq_none.2 (rfl : (54 : Fin 55) = 54)
    have := not_le.1 (he 54)
    rw [error_tie (U := U) (T := v.table) (x := κ.value) (Γ := Γ) rfl rfl rfl none, modulus_none none, normSq, tie,
      sum_padded _ (fun z => (z : ZMod (232798721 * 234572801 * 232207361)).valMinAbs ^ 2) (by simp)] at this
    rw [keysAt, moved, lenSq, tie, sum_padded _ (· ^ 2) (by simp)]
    exact (congrArg (128 * ·) (sum_congr rfl fun k _ => congrArg (· ^ 2) (centred_eq ((mul_le_mul_of_nonneg_left (small k)
      zero_le_two).trans_lt (by norm_num))).symm)).trans_lt this
theorem facts : Facts := fun _ _ _ _ _ _ _ _ _ fit bounded free table h => (both fit bounded free table h).1
end Graupel.Keygen.Whole
