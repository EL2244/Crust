import Frm.InvCurve
import Frm.InvPrime
import Standards.Field.Lemmas
/-! The premises on the curve: a small curve with its own group law, and the sizes of P-256 and secp256k1. -/
namespace Frm.Inv
open Comp Lean.Grind Arith

abbrev F103 := Standards.GF 103

/-- The curve y² = x³ + 3 x + 19 modulo 103 with the base point (0, 15), under the law of note 000014. -/
def c103 : Standards.Weierstrass F103 := ⟨3, 19⟩
def g103 : Option (F103 × F103) := some (0, 15)
/-- Its points, with the point at infinity. -/
def Pt103 : Type := {P // c103.OnCurve P}

/-- The multiples of the base point, for the proofs of the group laws. -/
def multiples : Nat → Option (F103 × F103) → List (Option (F103 × F103))
  | 0, _ => []
  | j + 1, R => R :: multiples j (c103.add R g103)
def mult (k : Fin 101) : Option (F103 × F103) := (multiples 101 none).getD k.val none
theorem mult_add : ∀ j k : Fin 101, c103.add (mult j) (mult k) = mult (j + k) := by decide +kernel
instance : ∀ P, Decidable (c103.OnCurve P) | none => isTrue trivial | some _ => inferInstanceAs (Decidable (_ = _))
theorem mult_on : ∀ k, c103.OnCurve (mult k) := by decide +kernel
theorem mult_all (P : Pt103) : ∃ k, P = ⟨mult k, mult_on k⟩ := by
  have a : ∀ x y : Fin 103, c103.OnCurve (some (x, y)) → ∃ k, (some (x, y) : Option (F103 × F103)) = mult k := by decide +kernel
  match P with
  | ⟨none, _⟩ => exact ⟨0, rfl⟩
  | ⟨some p, h⟩ => exact (a _ _ h).imp fun _ e => Subtype.ext e
theorem mult_mul (r k : Fin 101) : c103.mul r.val (mult k) = mult (r * k) :=
  (Standards.iterate_induction (fun n P => P = mult (Fin.ofNat 101 n * k)) (by revert k; decide +kernel) (by revert k; decide +kernel)
    (fun m n a b ha hb => by
      rw [ha, hb, mult_add, show Fin.ofNat 101 (m + n) = Fin.ofNat 101 m + Fin.ofNat 101 n from Fin.ext (Nat.add_mod ..)]; congr 1; grind)
    r.val).trans (by rw [Fin.ofNat_val_eq_self])
def padd (P Q : Pt103) : Pt103 := ⟨c103.add P.1 Q.1, by
  obtain ⟨j, rfl⟩ := mult_all P; obtain ⟨k, rfl⟩ := mult_all Q; exact mult_add j k ▸ mult_on _⟩
def pmul (r : Fin 101) (P : Pt103) : Pt103 := ⟨c103.mul r.val P.1, by obtain ⟨k, rfl⟩ := mult_all P; exact mult_mul _ k ▸ mult_on _⟩
def pt (k : Fin 101) : Pt103 := ⟨mult k, mult_on k⟩
theorem all_pt (P : Pt103) : ∃ k, P = pt k := mult_all P
theorem padd_pt (j k) : padd (pt j) (pt k) = pt (j + k) := Subtype.ext (mult_add j k)
theorem pmul_pt (r k) : pmul r (pt k) = pt (r * k) := Subtype.ext (mult_mul r k)
/-- **The points form a module over the field with 101 elements**, under chord and tangent. -/
instance mod103 : Mod (Zp 101) Pt103 where
  add := padd
  zero := ⟨none, trivial⟩
  smul := pmul
  add_comm a b := by
    obtain ⟨a, rfl⟩ := all_pt a; obtain ⟨b, rfl⟩ := all_pt b
    show padd _ _ = padd _ _; simp only [padd_pt]; congr 1; grind
  add_assoc a b c := by
    obtain ⟨a, rfl⟩ := all_pt a; obtain ⟨b, rfl⟩ := all_pt b; obtain ⟨c, rfl⟩ := all_pt c
    show padd (padd _ _) _ = padd _ (padd _ _); simp only [padd_pt]; congr 1; grind
  zero_add a := rfl
  smul_add (r : Fin 101) a b := by
    obtain ⟨a, rfl⟩ := all_pt a; obtain ⟨b, rfl⟩ := all_pt b
    show pmul _ (padd _ _) = padd _ _; simp only [padd_pt, pmul_pt]; congr 1; grind
  add_smul (r s : Fin 101) a := by
    obtain ⟨a, rfl⟩ := all_pt a
    show pmul (r + s) _ = padd _ _; simp only [padd_pt, pmul_pt]; congr 1; grind
  mul_smul (r s : Fin 101) a := by
    obtain ⟨a, rfl⟩ := all_pt a
    show pmul (r * s) _ = _; simp only [pmul_pt]; congr 1; grind
  one_smul a := by
    obtain ⟨a, rfl⟩ := all_pt a
    show pmul (1 : Fin 101) _ = _; simp only [pmul_pt]; congr 1; grind
  zero_smul a := by
    obtain ⟨a, rfl⟩ := all_pt a
    show pmul (0 : Fin 101) _ = pt 0; simp only [pmul_pt]; congr 1; grind
def coords (P : Option (F103 × F103)) : Fin 103 × Fin 103 := P.getD (0, 0)
def points103 : Curve (Zp 103) Pt103 103 where
  a := 3
  b := 19
  x P := (coords P.1).1
  y P := (coords P.1).2
  on P h := by
    obtain ⟨k, rfl⟩ := all_pt P
    exact (by decide +kernel : ∀ k : Fin 101, k ≠ 0 → (coords (mult k)).2 * (coords (mult k)).2 =
      (coords (mult k)).1 * (coords (mult k)).1 * (coords (mult k)).1 + 3 * (coords (mult k)).1 + 19) k fun e => h (e ▸ rfl)
  inj P Q hP hQ h h' := by
    match P, Q with
    | ⟨none, _⟩, _ => exact absurd rfl hP
    | _, ⟨none, _⟩ => exact absurd rfl hQ
    | ⟨some p, _⟩, ⟨some q, _⟩ => exact Subtype.ext (congrArg some (Prod.ext h h'))
  num := Fin.val
  num_lt c := c.isLt
  num_inj _ _ := Fin.ext
def base103 : Pt103 := ⟨g103, by decide +kernel⟩

variable {Pt In HX HY : Type} (P : Pol Pt) (n : Nat) (uY : List HY) (pt : In → HX)
/-- **ECDSA in the group of this curve**, where the public key is the point x (0, 15): the error for each slot is 4 / 100 for the
signer with no second draw and 8 / 100 for the signer of the standards. -/
theorem small_curve (hs : HY → Zp 101) :
    let D := ecdsaLate (univ (Zp 101)) base103 (points103.conv _) pt hs
    let L := ecdsa (univ (Zp 101)) base103 (points103.conv _) pt hs
    let L' := ecdsaStd (univ (Zp 101)) base103 (points103.conv _) pt hs
    Realizes (n * (4 / 100)) (ideal D.prg P z4 uY (D.src n)) ((simA P n).comp (L.simB n)) ((L.alg (Pt := Pt)).res P true uY) ∧
    Realizes (n * (2 * (4 / 100))) (ideal D.prg P z4 uY (D.src n)) ((simA P n).comp (L'.simB n)) ((L'.alg (Pt := Pt)).res P true uY) :=
  (show ((101 - 1 : Nat) : Rat)⁻¹ * (2 * ceilDiv 103 101 : Nat) = 4 / 100 by decide +kernel) ▸
    ecdsa_curve P n uY pt hs points103 ⟨nodup_univ, mem_univ⟩ (List.length_finRange) fun e => nomatch congrArg Subtype.val e

/-- The cubic y² = x³ over Zp p, with the point (k², k³) for k ≠ 0. -/
def cusp (p q : Nat) [FermatPrime p] (h : p ≤ q) : Curve (Zp p) (Zp p) q where
  a := 0
  b := 0
  x k := k * k
  y k := k * k * k
  on k _ := by grind
  inj k k' hk _ e e' := by
    rw [← e] at e'
    have : k * k * (k - k') = 0 := by grind
    grind
  num := Fin.val
  num_lt c := Nat.lt_of_lt_of_le c.isLt h
  num_inj _ _ := Fin.ext
/-- The orders are prime and at most q, so the premises of ecdsa_256 on K, F, G and the curve can hold together. That the points
of P-256 and secp256k1 meet them is not proved here. -/
theorem sizes_met : ∀ c ∈ [p256, secp256k1], ∃ _ : FermatPrime c.1, IsCharP (Zp c.1) c.1 ∧ Nonempty (Curve (Zp c.1) (Zp c.1) c.2) ∧
    All (univ (Zp c.1)) ∧ (univ (Zp c.1)).length = c.1 ∧ (1 : Zp c.1) ≠ 0 := by
  have a : ∀ c : Nat × Nat, ∀ i : FermatPrime c.1, c.1 ≤ c.2 → IsCharP (Zp c.1) c.1 ∧ Nonempty (Curve (Zp c.1) (Zp c.1) c.2) ∧
      All (univ (Zp c.1)) ∧ (univ (Zp c.1)).length = c.1 ∧ (1 : Zp c.1) ≠ 0 := fun c i h =>
    ⟨inferInstance, ⟨cusp _ _ h⟩, ⟨nodup_univ, mem_univ⟩, List.length_finRange, (Field.zero_ne_one (α := Zp c.1)).symm⟩
  intro c hc
  rcases List.mem_cons.1 hc with rfl | hc
  · exact have i : FermatPrime p256.1 := prime_nP256.fermatPrime (by decide); ⟨i, a p256 i (by decide)⟩
  · cases List.mem_singleton.1 hc; exact have i : FermatPrime secp256k1.1 := prime_nK256.fermatPrime (by decide); ⟨i, a secp256k1 i (by decide)⟩

end Frm.Inv
