import Graupel.Witness.Delivery.EveryRare
open Common Graupel.Proof
/-! # Graupel after a tampered key generation: a table fixes its secrets among keys with errors up to the test's bounds -/
noncomputable section
namespace Graupel.Tamper.Search
open Classical Finset Common
open Graupel.Proof.Rows hiding size
open Graupel.Proof.Noise.Tail (Quiet flat flat_inj)
open Graupel.Proof.Two.Rows (eq_iff phases_held)
open Graupel.Luck.Every (zero_of_dvd decode abs_sub_le_add coef_le limbs_eq switch_row gamma_row seed_row elt_scaled tiny)
open Graupel.Proof.Bind (Multiple)
open Graupel.Reshare.Range (chance_mono chance_exists_le)
open scoped ENNReal
set_option maxRecDepth 100000

/-- The secrets and the errors of the rows are short. -/
structure Brief (κ : Keys) : Prop where
  key : (∀ i, |κ.s.1 i| ≤ 4) ∧ ∀ i, |κ.s.2 i| ≤ 4
  gamma : ∀ k, |κ.Γ k| ≤ 2 ^ 35
  sk : ∀ a k, |κ.sk.1 a k| ≤ 1
  seeds : ∀ b a k, |κ.sk.2 b a k| ≤ 2 ^ 22
  ok : ∀ k, |κ.ok k| ≤ 1
  image : κ.table.t = _root_.Common.image κ.table.A κ.s
  main : ∃ e, Quiet rowsUnderSk e ∧ κ.table.bodiesSk = -(κ.table.halvesSk * rowsSk.into κ.sk) + e + payloadSk κ.sk κ.s κ.Γ
  sub : ∃ e : rowsOk.R, Quiet rowsUnderOk e.1 ∧ (∃ v, (∀ k, |v k| ≤ 42200) ∧ e.2.1 = ringElement v) ∧
    (∃ v, (∀ k, |v k| ≤ 42200) ∧ e.2.2.1 0 = ringElement v) ∧
    κ.table.bodiesOk = -(κ.table.halvesOk * rowsOk.into κ.ok) + e + payloadOk κ.sk κ.s.1 κ.g κ.ok
/-- No short shift of the opening key keeps the first row of zeros short. -/
def Binding (a : RQ) : Prop := ∀ δ : Coefficients, (∀ k, |δ k| ≤ 2) → Bind.Small (2 ^ 17) (a * ringElement δ) → δ = 0

theorem unbound : Reshare.Range.chance (unif rowsOk.R) (fun a => ¬ Binding (a.2.2.1 0)) ≤ tiny := by
  let shift (d : Fin 15360 → Fin 5) : Coefficients := fun k => d k - 2
  refine le_trans (chance_mono _ (E' := fun a => ∃ d, shift d ≠ 0 ∧ Multiple (2 ^ 17) (a.2.2.1 0 * ringElement (shift d))) fun a _ h => ?_)
    ((chance_exists_le _ _ (64 * 2 ^ (-66.08 * 15360 : ℝ)) fun d => ?_).trans ?_)
  · simp only [Binding, not_forall] at h
    obtain ⟨δ, short, small, ne⟩ := h
    have e : shift (fun k => ⟨(δ k + 2).toNat, by have := abs_le.1 (short k); omega⟩) = δ := funext fun k => by
      have := abs_le.1 (short k); simp only [shift]; omega
    exact ⟨_, e.symm ▸ ne, 1, le_rfl, by norm_num, by rw [e, Nat.cast_one, one_mul]; exact small⟩
  · by_cases z : shift d = 0
    · exact Bind.chance_never _ (fun _ h => h.1 z) _
    have short (k) : |shift d k| ≤ 2 := by have := (d k).2; simp only [shift, abs_le]; omega
    let f : rowsOk.R →+ RQ := ⟨⟨fun a => a.2.2.1 0 * ringElement (shift d), zero_mul _⟩, fun _ _ => add_mul ..⟩
    refine (chance_mono _ fun _ _ h => h.2).trans (Bind.multiple_chance (B := 2 ^ 17) ?_ f (Ideal.span {ringElement (shift d)})
      (fun _ => Ideal.mem_span_singleton'.trans ⟨fun ⟨a, h⟩ => ⟨(0, 0, fun _ => a, 0), h⟩, fun ⟨a, h⟩ => ⟨_, h⟩⟩) fun all => z ?_)
    · exact le_trans (by norm_num) (Real.rpow_le_rpow_of_exponent_le one_le_two (show ((17 : ℕ) : ℝ) ≤ 92.01 by norm_num))
    · have := all _ (Ideal.mem_span_singleton_self _) (Bind.small_iff.2 ⟨_, fun k => (short k).trans_lt (by norm_num), rfl⟩)
      rw [← Bind.red_zero, ringElement_eq_iff] at this
      exact funext fun k => zero_of_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 ((this k).trans Int.cast_zero))
        ((short k).trans_lt (by decide +kernel))
  · rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, tiny, ← ENNReal.ofReal_rpow_of_pos two_pos, ENNReal.ofReal_ofNat]
    have six : (64 : ℝ≥0∞) ≤ 2 ^ ((6 : ℕ) : ℝ) := by rw [ENNReal.rpow_natCast]; norm_num
    exact (Bind.mul_le_rpow (Bind.nat_pow_le (a := 5) (e := (3 : ℕ)) (by rw [Real.rpow_natCast]; norm_num) 15360)
      (Bind.mul_le_rpow six le_rfl)).trans (ENNReal.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num))
variable {κ κ' : Keys} (h : Brief κ) (h' : Brief κ') (same : κ.table = κ'.table) (binds : Binding (κ.table.halvesOk.2.2.1 0))
include h h' same binds
theorem ok_eq : κ.ok = κ'.ok := by
  obtain ⟨e, -, -, ⟨v, hv, ev⟩, b⟩ := h.sub
  obtain ⟨e', -, -, ⟨v', hv', ev'⟩, b'⟩ := h'.sub
  rw [← same, b] at b'
  have row : -(κ.table.halvesOk.2.2.1 0 * ringElement κ.ok) + e.2.2.1 0 + (0 + 0 + 0 * ringElement κ.ok) =
      -(κ.table.halvesOk.2.2.1 0 * ringElement κ'.ok) + e'.2.2.1 0 + (0 + 0 + 0 * ringElement κ'.ok) := congrArg (fun z : rowsOk.R => z.2.2.1 0) b'
  refine sub_eq_zero.1 (binds _ (fun k => abs_sub_le_add (h.ok k) (h'.ok k)) (Bind.small_iff.2 ⟨v - v', fun k =>
    (abs_sub_le_add (hv k) (hv' k)).trans_lt (by norm_num), ?_⟩))
  rw [Bind.red_sub, Bind.red_sub, ← ev, ← ev']
  linear_combination row
theorem s1_eq : κ.s.1 = κ'.s.1 := by
  have ok := ok_eq h h' same binds
  obtain ⟨e, -, ⟨v, hv, ev⟩, -, b⟩ := h.sub
  obtain ⟨e', -, ⟨v', hv', ev'⟩, -, b'⟩ := h'.sub
  rw [← same, b, ← ok] at b'
  have row : -(κ.table.halvesOk.2.1 * ringElement κ.ok) + e.2.1 + (ringElement (padded κ.s.1) * roundedQuotient q + 0 + 0 * ringElement κ.ok) =
      -(κ.table.halvesOk.2.1 * ringElement κ.ok) + e'.2.1 + (ringElement (padded κ'.s.1) * roundedQuotient q + 0 + 0 * ringElement κ.ok) :=
    congrArg (fun z : rowsOk.R => z.2.1) b'
  have zero : ringElement (v - v' + (roundedQuotient q : ℤ) • (padded κ.s.1 - padded κ'.s.1)) = ringElement 0 := by
    rw [Bind.red_add, Bind.red_smul, Bind.red_sub, Bind.red_sub, ← ev, ← ev', Bind.red_zero, Int.cast_natCast]
    linear_combination row
  funext i
  have at_ := (ringElement_eq_iff ..).1 zero ⟨i, by omega⟩
  rw [Pi.zero_apply, Int.cast_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at at_
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, padded, i.2, dif_pos] at at_
  exact sub_eq_zero.1 (decode at_ (abs_sub_le_add (hv _) (hv' _)) (abs_sub_le_add (h.key.1 i) (h'.key.1 i))
    (by decide +kernel) (by decide +kernel))
theorem s_eq : κ.s = κ'.s := by
  have first := s1_eq h h' same binds
  refine Prod.ext first (funext fun i => sub_eq_zero.1 (zero_of_dvd (m := q) ?_
    ((abs_sub_le_add (h.key.2 i) (h'.key.2 i)).trans_lt (by norm_num))))
  have := h'.image
  rw [← same, h.image, _root_.Common.image, _root_.Common.image, first] at this
  exact (ZMod.intCast_eq_intCast_iff_dvd_sub ..).1 (congrFun (add_left_cancel this) i).symm
theorem sk_eq : κ.sk.1 = κ'.sk.1 := by
  have ok := ok_eq h h' same binds
  obtain ⟨e, quiet, -, -, b⟩ := h.sub
  obtain ⟨e', quiet', -, -, b'⟩ := h'.sub
  rw [← same, b, ← ok] at b'
  let i : Fin rowsUnderOk.length := ⟨0, by decide +kernel⟩
  obtain ⟨v, hv, -, ev⟩ := quiet i
  obtain ⟨v', hv', -, ev'⟩ := quiet' i
  have row : -(κ.table.halvesOk.1 i * (rowsOk.into κ.ok).1 i) + e.1 i +
        (rowsUnderOk[i].payload κ.sk (κ.s.1, 0) 0 + 0 + 0 * (rowsOk.into κ.ok).1 i) =
      -(κ.table.halvesOk.1 i * (rowsOk.into κ.ok).1 i) + e'.1 i +
        (rowsUnderOk[i].payload κ'.sk (κ'.s.1, 0) 0 + 0 + 0 * (rowsOk.into κ.ok).1 i) := congrArg (fun z : rowsOk.R => z.1 i) b'
  have limbs := limbs_eq (r := rowsUnderOk[i]) (List.mem_of_mem_filter (List.getElem_mem _)) (v := v) (v' := v') (x := κ.sk) (x' := κ'.sk)
    (s := (κ.s.1, 0)) (s' := (κ'.s.1, 0)) (γ := 0) (γ' := 0) (by rw [← ev, ← ev']; linear_combination row)
  rw [switch_row] at limbs
  have one := limbs 234572801 (by decide +kernel)
  have two := limbs 232798721 (by decide +kernel)
  simp only [Row.limb] at one two
  rw [show Row.gadget _ 234572801 = 0 by decide +kernel, Nat.cast_zero, mul_zero, mul_zero, add_zero, add_zero, cut_elt_iff] at one
  obtain rfl : v = v' := funext fun a => funext fun k => (sub_eq_zero.1 (zero_of_dvd (one a k).dvd
    ((abs_sub_le_add (coef_le (B := 42200) hv' a k) (coef_le (B := 42200) hv a k)).trans_lt (by norm_num)))).symm
  rw [map_add, map_add, add_left_cancel_iff, elt_scaled, elt_scaled, cut_elt_iff] at two
  funext a k
  have := (two a k).dvd
  simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub] at this
  exact (sub_eq_zero.1 (zero_of_dvd (IsCoprime.dvd_of_dvd_mul_left (Nat.isCoprime_iff_coprime.2 (by decide +kernel)) this)
    ((abs_sub_le_add (h'.sk a k) (h.sk a k)).trans_lt (by norm_num)))).symm
/-- Under one secret, the errors and payloads of each row under sk add up to the same element. -/
theorem main_row (i : Fin rowsUnderSk.length) : ∃ v v', Rows.size v ≤ 42200 ∧ Rows.size v' ≤ 42200 ∧
    ((∃ b, rowsUnderSk[i].kind = .seed b) → v = 0 ∧ v' = 0) ∧
    RingSk.reduce _ (RingSk.element v) + rowsUnderSk[i].payload κ.sk κ.s κ.Γ = RingSk.reduce _ (RingSk.element v') + rowsUnderSk[i].payload κ'.sk κ'.s κ'.Γ := by
  have sk := sk_eq h h' same binds
  obtain ⟨e, quiet, b⟩ := h.main
  obtain ⟨e', quiet', b'⟩ := h'.main
  rw [← same, b] at b'
  obtain ⟨v, hv, z, ev⟩ := quiet i
  obtain ⟨v', hv', z', ev'⟩ := quiet' i
  have row : -(κ.table.halvesSk i * RingSk.reduce _ (RingSk.element κ.sk.1)) + e i + rowsUnderSk[i].payload κ.sk κ.s κ.Γ =
      -(κ.table.halvesSk i * RingSk.reduce _ (RingSk.element κ'.sk.1)) + e' i + rowsUnderSk[i].payload κ'.sk κ'.s κ'.Γ := congrFun b' i
  rw [← sk] at row
  exact ⟨v, v', hv, hv', fun k => ⟨z k, z' k⟩, by rw [← ev, ← ev']; linear_combination row⟩
theorem sk_whole : κ.sk = κ'.sk := by
  refine Prod.ext (sk_eq h h' same binds) (funext fun b => ?_)
  obtain ⟨i, hi⟩ := seed_row b
  replace hi := flat_inj hi
  have kind : rowsUnderSk[i].kind = .seed b := by rw [hi]
  have big : 2 ^ 24 ≤ rowsUnderSk[i].Q := by rw [hi]; exact (by decide +kernel : 2 ^ 24 ≤ (chainPrimes.take 29 ++ (chainPrimes.drop 29).take 0).prod)
  obtain ⟨v, v', -, -, z, row⟩ := main_row h h' same binds i
  obtain ⟨rfl, rfl⟩ := z ⟨b, kind⟩
  have ph := (phases_held _ (List.mem_of_mem_filter (List.getElem_mem i.2))).2
  have := (((ph κ.sk κ.s κ.Γ).1 b kind).1.symm.trans (congrArg _ (add_left_cancel row))).trans ((ph κ'.sk κ'.s κ'.Γ).1 b kind).1
  funext a k
  refine (sub_eq_zero.1 (zero_of_dvd ((cut_elt_iff ..).1 this a k).dvd
    ((abs_sub_le_add (h'.seeds b a k) (h.seeds b a k)).trans_lt (lt_of_lt_of_le (by norm_num) (Int.ofNat_le.2 big))))).symm
theorem gamma_eq : κ.Γ = κ'.Γ := by
  obtain ⟨v, v', hv, hv', -, row⟩ := main_row h h' same binds ⟨41, by decide +kernel⟩
  have limbs := limbs_eq (r := rowsUnderSk[(⟨41, by decide +kernel⟩ : Fin rowsUnderSk.length)])
    (List.mem_of_mem_filter (List.getElem_mem _)) row
  rw [gamma_row] at limbs
  simp only [Row.limb] at limbs
  have whole := (eq_iff (r := ⟨.gamma, 6, 0, []⟩) (gamma_row ▸ List.mem_of_mem_filter (List.getElem_mem _)) _ _).2 limbs
  rw [elt_scaled, elt_scaled, ← elt_add, ← elt_add, cut_elt_iff] at whole
  funext k
  have := (whole 0 ⟨k, by omega⟩).dvd
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, padded, k.2, dif_pos, add_sub_add_comm, ← mul_sub] at this
  exact (sub_eq_zero.1 (decode this (abs_sub_le_add (coef_le (B := 42200) hv' _ _) (coef_le (B := 42200) hv _ _))
    (abs_sub_le_add (h'.gamma k) (h.gamma k)) (by decide +kernel) (by decide +kernel))).symm
end Graupel.Tamper.Search
