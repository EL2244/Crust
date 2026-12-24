import Graupel.Proof.HeadPoly
import Graupel.Proof.NoiseTailFar
import Graupel.Proof.NoiseTailRows
import Graupel.Proof.Top.KeyWorld
import Graupel.Proof.TwoSignCoreFlag
import Graupel.Proof.TwoSignLabelAll
import Graupel.Proof.TwoSignLockNine
import Graupel.Proof.TwoSignLockTen
import Graupel.Proof.TwoSignSetCount
import Graupel.Proof.TwoSignTableAll
import Graupel.Proof.TwoSignTopShape
import Graupel.Proof.TwoUpFit
import Graupel.Proof.TwoWholeWidePlan
import Graupel.Statement.Setup
open Common Graupel.Proof
/-! # Graupel: a table fixes the seed, the signing key and Γ among keys with short errors -/
noncomputable section
namespace Graupel.Luck.Every
open Classical Finset Common
open Graupel.Proof.Rows hiding size
open Graupel.Proof.Noise.Tail (Quiet flat flat_inj size_square)
open Graupel.Proof.Two.Rows (payload_iff eq_iff phases_held)
open Graupel (RQ)
open Graupel.Proof.Bind (Small)
set_option maxRecDepth 100000

/-- The secrets and the errors of the rows are short. -/
structure Short (κ : Keys) : Prop where
  key : (∀ i, |κ.s.1 i| ≤ 4) ∧ ∀ i, |κ.s.2 i| ≤ 4
  gamma : ∀ k, |κ.Γ k| ≤ 2 ^ 30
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

theorem zero_of_dvd {m x : ℤ} (h : m ∣ x) (lt : |x| < m) : x = 0 := Int.eq_zero_of_abs_lt_dvd h lt
/-- A short multiple of a large number, with a short error, is read back. -/
theorem decode {m r B M e d : ℤ} (h : m ∣ e + r * d) (he : |e| ≤ B) (hd : |d| ≤ M) (less : B < r) (room : B + r * M < m) :
    d = 0 := by
  have pos : 0 < r := ((abs_nonneg e).trans he).trans_lt less
  have all := zero_of_dvd h (((abs_add_le ..).trans (add_le_add he (by
    rw [abs_mul, abs_of_pos pos]; exact mul_le_mul_of_nonneg_left hd pos.le))).trans_lt room)
  have : r * d = 0 := zero_of_dvd (dvd_mul_right r d) (by rw [eq_neg_of_add_eq_zero_right all, abs_neg]; exact he.trans_lt less)
  exact (mul_eq_zero.1 this).resolve_left pos.ne'
theorem abs_sub_le_add {x y B : ℤ} (h : |x| ≤ B) (h' : |y| ≤ B) : |x - y| ≤ 2 * B := (abs_sub ..).trans (by omega)
theorem coef_le {v : Parts} {B : ℕ} (h : Rows.size v ≤ B) (a k) : |v a k| ≤ B := by
  have : (v a k : ℝ) ^ 2 ≤ Rows.size v ^ 2 := by
    rw [size_square]
    exact (single_le_sum (f := fun k => (v a k : ℝ) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ k)).trans
      (single_le_sum (f := fun a => ∑ k, (v a k : ℝ) ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ a))
  exact_mod_cast (abs_le_of_sq_le_sq' this (Real.sqrt_nonneg _) |> abs_le.2).trans h
/-- Two rows with one phase agree at each prime. -/
theorem limbs_eq {r : Row} (hr : r ∈ allRows) {v v' x x' s s' γ γ'}
    (h : RingSk.reduce r.Q (RingSk.element v) + r.payload x s γ = RingSk.reduce r.Q (RingSk.element v') + r.payload x' s' γ') :
    ∀ p ∈ r.primes, RingSk.reduce p (RingSk.element v + r.limb x s γ p) = RingSk.reduce p (RingSk.element v' + r.limb x' s' γ' p) := fun p hp => by
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (r.payload x s γ)
  obtain ⟨y', hy'⟩ := Ideal.Quotient.mk_surjective (r.payload x' s' γ')
  have a := (payload_iff hr x s γ y).1 hy p hp
  have b := (payload_iff hr x' s' γ' y').1 hy' p hp
  have c := (eq_iff hr (RingSk.element v + y) (RingSk.element v' + y')).1 (by rw [map_add, map_add]; exact (congrArg _ hy).trans (h.trans (congrArg _ hy'.symm))) p hp
  rwa [map_add, map_add, a, b, ← map_add, ← map_add] at c
theorem switch_row : rowsUnderOk[(⟨0, by decide +kernel⟩ : Fin rowsUnderOk.length)] = ⟨.switch, 6, 2, [232798721]⟩ := flat_inj (by decide +kernel)
theorem gamma_row : rowsUnderSk[(⟨41, by decide +kernel⟩ : Fin rowsUnderSk.length)] = ⟨.gamma, 6, 0, []⟩ := flat_inj (by decide +kernel)
theorem seed_row : ∀ b : Fin 3, ∃ i : Fin rowsUnderSk.length, flat rowsUnderSk[i] = flat ⟨.seed b, 29, 0, []⟩ := by decide +kernel
theorem elt_scaled (v : Parts) (n : ℕ) : RingSk.element v * n = RingSk.element ((n : ℤ) • v) := by rw [elt_smul, Int.cast_natCast, mul_comm]

variable {κ κ' : Keys} (h : Short κ) (h' : Short κ') (same : κ.table = κ'.table) (binds : Binding (κ.table.halvesOk.2.2.1 0))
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
end Graupel.Luck.Every
