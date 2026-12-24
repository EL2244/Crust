import Graupel.LockHides.Proof.Lead
import Graupel.Proof.RowsRing
import Graupel.Proof.WeightsSpec
noncomputable section
namespace Graupel.Proof.Rows
open Finset Function
open Graupel.RingOk (X zeta7 zeta11)
open Graupel (Site)

def fast {M : Type} [Monoid M] (x : M) : ℕ → ℕ → M
  | 0, _ => 1
  | n + 1, e => fast x n (e / 2) * fast x n (e / 2) * if e % 2 = 0 then 1 else x
theorem fast_eq {M : Type} [Monoid M] (x : M) : ∀ n e, e < 2 ^ n → x ^ e = fast x n e
  | 0, e, h => by obtain rfl : e = 0 := by omega
                  exact pow_zero x
  | n + 1, e, h => by
    rw [fast, ← fast_eq x n (e / 2) (by omega), ← pow_add]
    split_ifs with c
    · rw [mul_one]; congr 1; omega
    · rw [← pow_succ]; congr 1; omega
instance : Fact (∀ r : ZP, r ^ 2 ≠ 7 + 0 * r) := ⟨by decide +kernel⟩
instance : NeZero ((39424 : ℕ) : FieldP2) := ⟨by decide +kernel⟩
instance : NeZero ((197120 : ℕ) : FieldP2) := ⟨by decide +kernel⟩
theorem w_pow (e : ℕ) (h : e < 2 ^ 18 := by norm_num) : fieldW ^ e = fast ⟨490, 154⟩ 18 e :=
  (show fieldW = ⟨490, 154⟩ by decide +kernel) ▸ fast_eq fieldW 18 e h
theorem psi_eq : fieldPsi = ⟨0, 463⟩ := (w_pow 385).trans (by decide +kernel)
theorem omega5 : fieldOmega 5 = ⟨169, 641⟩ := (w_pow _).trans (by decide +kernel)
theorem omega7 : fieldOmega 7 = ⟨316, 606⟩ := (w_pow _).trans (by decide +kernel)
theorem w_prim : IsPrimitiveRoot fieldW 197120 := by
  have : orderOf fieldW = 197120 := orderOf_eq_of_pow_and_pow_div_prime (by norm_num) ((w_pow _).trans (by decide +kernel))
    fun l hl hd => by
      rw [w_pow _ ((Nat.div_le_self ..).trans_lt (by norm_num))]
      exact (by decide +kernel : ∀ l ∈ ({2, 5, 7, 11} : Finset ℕ), fast (⟨490, 154⟩ : FieldP2) 18 (197120 / l) ≠ 1) l
        ((by decide +kernel : Nat.primeFactors 197120 = {2, 5, 7, 11}) ▸ Nat.mem_primeFactors.2 ⟨hl, hd, by norm_num⟩)
  exact this ▸ IsPrimitiveRoot.orderOf fieldW
theorem psi_prim : IsPrimitiveRoot fieldPsi 512 := w_prim.pow (by norm_num) (by norm_num)
theorem omega_prim (r : ℕ) (h : 197120 = 197120 / r * r := by norm_num) : IsPrimitiveRoot (fieldOmega r) r := w_prim.pow (by norm_num) h
theorem prim_inj {x : FieldP2} {n a b : ℕ} (h : IsPrimitiveRoot x n) (pos : 0 < n) (e : x ^ a = x ^ b) : a % n = b % n :=
  h.pow_inj (Nat.mod_lt _ pos) (Nat.mod_lt _ pos) (by rw [← pow_mod_of_pow_eq_one h.pow_eq_one, ← pow_mod_of_pow_eq_one h.pow_eq_one, e])

abbrev Spot := Site × Fin 8
def At (s : Spot) (φ : RingSk →+* FieldP2) : Prop := φ RingSk.zeta5 = fieldOmega 5 ^ 2 ^ (1 + 2 * (s.1.1.val % 20 / 10)) ∧
  φ (RingSk.ofOk X) = fieldPsi ^ slotExponent (slotPlace s.1.2 s.2) ∧ φ (RingSk.ofOk zeta7) = fieldOmega 7 ^ 3 ^ (2 * (s.1.1.val / 20)) ∧
  φ (RingSk.ofOk zeta11) = fieldOmega 11 ^ 2 ^ (s.1.1.val % 20 % 10)
theorem exists_at (s : Spot) : ∃ φ, At s φ :=
  exists_hom ((omega_prim 5).pow_of_coprime _ (Nat.Coprime.pow_left _ (by norm_num)))
    (psi_prim.pow_of_coprime _ ((by decide +kernel : ∀ o t, (slotExponent (slotPlace o t)).gcd 512 = 1) s.1.2 s.2))
    ((omega_prim 7).pow_of_coprime _ (Nat.Coprime.pow_left _ (by norm_num)))
    ((omega_prim 11).pow_of_coprime _ (Nat.Coprime.pow_left _ (by norm_num)))
def hom (s : Spot) : RingSk →+* FieldP2 := (exists_at s).choose
theorem hom_at (s : Spot) : At s (hom s) := (exists_at s).choose_spec
theorem slot_eq (j : Site) (t : Fin 8) (v : Parts) : slotValue j t v = hom (j, t) (RingSk.element v) := by
  obtain ⟨a, b, c, d⟩ := hom_at (j, t)
  rw [RingSk.element, map_value, a, b, c, d, slotValue]
theorem hom_tp (s : Spot) : hom s tp = 0 := by
  have := (by decide +kernel : ∀ i : Fin 60, -9 * ((⟨169, 641⟩ : FieldP2) ^ 2 ^ (1 + 2 * (i.val % 20 / 10))) +
    16 * ((⟨169, 641⟩ : FieldP2) ^ 2 ^ (1 + 2 * (i.val % 20 / 10))) ^ 2 - 9 * ((⟨169, 641⟩ : FieldP2) ^ 2 ^ (1 + 2 * (i.val % 20 / 10))) ^ 4 +
    16 * ((⟨169, 641⟩ : FieldP2) ^ 2 ^ (1 + 2 * (i.val % 20 / 10))) ^ 3 = 0) s.1.1
  rw [← omega5, ← (hom_at s).1] at this
  simp only [tp, five_eq, Graupel.tp, Matrix.cons_val, map_add, map_mul, map_pow, map_intCast]
  push_cast; linear_combination this
def seven (z : ℕ) : FieldP2 := (⟨316, 606⟩ : FieldP2) ^ 3 ^ (2 * z)
theorem hom_seven (s : Spot) : hom s (RingSk.ofOk zeta7) = seven (s.1.1.val / 20) := by rw [(hom_at s).2.2.1, omega7, seven]
theorem cast_val (a : ZP) : ((a.val : ℕ) : FieldP2) = ⟨a, 0⟩ := by
  ext <;> simp [-ZMod.natCast_val]
  exact ZMod.natCast_zmod_val a
theorem spanned (i : Fin 60) (c : FieldP2) : ∃ a b : ℕ, c = a + b * seven (i.val / 20) := by
  have := (by decide +kernel : ∀ i : Fin 60, (seven (i.val / 20)).im ≠ 0) i
  generalize seven (i.val / 20) = u at this
  refine ⟨(c.re - c.im / u.im * u.re).val, (c.im / u.im).val, ?_⟩
  rw [cast_val, cast_val]; ext <;> simp [this]
theorem hom_onto (s : Spot) : Surjective (hom s) := fun c => by
  obtain ⟨a, b, rfl⟩ := spanned s.1.1 c
  exact ⟨a + b * RingSk.ofOk zeta7, by simp [hom_seven]⟩
theorem eq_of_ker {s s' : Spot} (h : RingHom.ker (hom s) = RingHom.ker (hom s')) : s = s' := by
  have ker (y : RingSk) (e : hom s y = 0) : hom s' y = 0 := RingHom.mem_ker.1 (h ▸ RingHom.mem_ker.2 e)
  have z : s.1.1.val / 20 = s'.1.1.val / 20 := by
    have := (by decide +kernel : ∀ z < 3, ∀ z' < 3,
      seven z' ^ 2 + ((-2 * (seven z).re).val : ℕ) * seven z' + 1 = 0 ↔ z = z') (s.1.1.val / 20) (by omega)
    generalize (-2 * (seven (s.1.1.val / 20)).re).val = a at this
    have ev (s : Spot) : hom s (RingSk.ofOk zeta7 ^ 2 + a * RingSk.ofOk zeta7 + 1) = seven (s.1.1.val / 20) ^ 2 + a * seven (s.1.1.val / 20) + 1 := by
      simp [hom_seven]
    exact (this _ (by omega)).1 ((ev s').symm.trans (ker _ ((ev s).trans ((this _ (by omega)).2 rfl))))
  have all (y : RingSk) : hom s y = hom s' y := by
    obtain ⟨a, b, e⟩ := spanned s.1.1 (hom s y)
    have := ker (y - (a + b * RingSk.ofOk zeta7)) (by simp [hom_seven, e])
    rw [e, z]; exact Eq.symm (by simpa [hom_seven, sub_eq_zero] using this)
  obtain ⟨a, b, -, d⟩ := hom_at s
  obtain ⟨a', b', -, d'⟩ := hom_at s'
  have i := (by decide +kernel : ∀ i i' : Fin 60, i.val / 20 = i'.val / 20 → 2 ^ (1 + 2 * (i.val % 20 / 10)) % 5 =
    2 ^ (1 + 2 * (i'.val % 20 / 10)) % 5 → 2 ^ (i.val % 20 % 10) % 11 = 2 ^ (i'.val % 20 % 10) % 11 → i = i') _ _ z
    (prim_inj (omega_prim 5) (by norm_num) (a.symm.trans ((all _).trans a')))
    (prim_inj (omega_prim 11) (by norm_num) (d.symm.trans ((all _).trans d')))
  have o := (by decide +kernel : ∀ y y' : Fin 32 × Fin 8, slotExponent (slotPlace y.1 y.2) % 512 = slotExponent (slotPlace y'.1 y'.2) % 512 → y = y')
    (s.1.2, s.2) (s'.1.2, s'.2) (prim_inj psi_prim (by norm_num) (b.symm.trans ((all _).trans b')))
  exact Prod.ext (Prod.ext i (Prod.mk.inj o).1) (Prod.mk.inj o).2
theorem homs_onto (g : Spot → FieldP2) : ∃ v, ∀ s, hom s (RingSk.element v) = g s := by
  choose y hy using fun s => hom_onto s (g s)
  have top (s : Spot) := RingHom.ker_isMaximal_of_surjective _ (hom_onto s)
  obtain ⟨r, h⟩ := Ideal.exists_forall_sub_mem_ideal (I := fun s => RingHom.ker (hom s)) (fun s s' ne =>
    Ideal.isCoprime_iff_sup_eq.2 ((top s).coprime_of_ne (top s') fun e => ne (eq_of_ker e))) y
  obtain ⟨v, rfl⟩ := elt_surjective r
  exact ⟨v, fun s => by simpa [RingHom.mem_ker, sub_eq_zero, hy] using h s⟩
end Graupel.Proof.Rows
