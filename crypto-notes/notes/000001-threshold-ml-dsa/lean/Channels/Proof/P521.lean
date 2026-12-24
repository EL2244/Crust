import Channels.Statement.P521
import Channels.Proof.Joins
import Channels.Proof.ScalarLaw
import Theorems.Sp800186.Primes
/-! The exchange on P-521, from the group law, the primes and the checks on orders of note 000014. -/
noncomputable section
namespace Channels.Curve
open Common Consensus Common.Standard
open Standards (natOfBytesBE GF Weierstrass)
open Standards.Sp800186 (P521)
open Standards.Sp80056a (ECC.partialValidation ECC.CDH fieldElementToByteString)
set_option exponentiation.threshold 600

abbrev F := GF Standards.Sp800186.P521.p
abbrev W : Weierstrass F := P521.weierstrass
instance smooth : W.Smooth := ⟨GF.two_ne_zero', show 4 * P521.a ^ 3 + 27 * P521.b ^ 2 ≠ 0 by decide +kernel⟩
theorem on_curve : W.OnCurve (some (P521.G.1, P521.G.2)) :=
  show P521.G.2 ^ 2 = P521.G.1 ^ 3 + P521.a * P521.G.1 + P521.b by decide +kernel
def gen : W.Point := ⟨_, on_curve⟩
theorem order : addOrderOf gen = n :=
  Weierstrass.addOrderOf_eq on_curve Standards.Sp800186.P521.prime_n (by decide +kernel)
/-- The point of the twist is that of `Standards.Sp800186.P521.valid`. -/
theorem card : Nat.card W.Point = n :=
  Weierstrass.card_eq order (by decide +kernel) 3 7
    0xdf210359555178c031a7ad5770b01707c19e379e4506cc3157c913bb67aa0b65ed0431e10d23e81dc6479cedd2be84eb1d060f64c14cf084754a1ebd42b0456aae
    (by decide +kernel) (show _ = _ by decide +kernel) (by decide +kernel)
theorem mul_eq (k : ℕ) (P : W.Point) : P521.mul k P.1 = (k • P).1 := (Weierstrass.Point.val_nsmul k P).symm

/-- A multiple from 1 to n − 1 of a finite point is finite. -/
theorem finite {k : ℕ} (h : 1 ≤ k ∧ k ≤ n - 1) {P : W.Point} (ne : P.1 ≠ none) : ∃ x y, (k • P).1 = some (x, y) := by
  have o : addOrderOf P = n := ((Nat.dvd_prime Standards.Sp800186.P521.prime_n).1 ((addOrderOf_dvd_natCard P).trans card.dvd)).resolve_left
    fun e => ne (congrArg Subtype.val (AddMonoid.addOrderOf_eq_one_iff.1 e))
  rcases e : (k • P).1 with _ | ⟨x, y⟩
  · have : n ∣ k := o ▸ addOrderOf_dvd_of_nsmul_eq_zero (Subtype.ext e)
    have := Nat.le_of_dvd h.1 this
    omega
  · exact ⟨x, y, rfl⟩

theorem range (u : Scalar) : 1 ≤ value u ∧ value u ≤ n - 1 := (reduces _).2
theorem fit_val {l : ℕ} (x : List.Vector (Fin 256) l) : fit l x.1 = x := dif_pos x.2
theorem fit_of {l : ℕ} {x : Bytes} (h : x.length = l) : (fit l x).1 = x := congrArg Subtype.val (fit_val ⟨x, h⟩)
theorem mlen : Standards.Sec1.mlen (.prime Standards.Sp800186.P521.p) = 66 := by decide +kernel
theorem of_to (x : Standards.Bytes) : ofBytes (toBytes x) = x := by simp [ofBytes, toBytes, Function.comp_def]

def element (a : F) : Standards.Bytes := (Standards.Sec1.elementToOctets (K := .prime _) a).toList
theorem element_len (a : F) : (element a).length = 66 := by rw [element, Vector.length_toList, mlen]
theorem octets_val {p : ℕ} [NeZero p] (a : GF p) :
    natOfBytesBE (Standards.Sec1.elementToOctets (K := .prime p) a).toList = a.val := Standards.natOfBytesBE_bytesBE _
theorem element_val (a : F) : natOfBytesBE (element a) = a.val := by rw [element, octets_val]
def encoded (P : Option (F × F)) : Bytes := toBytes (Standards.Sec1.pointToOctets (K := .prime _) false P)
theorem encoded_eq (x y : F) : encoded (some (x, y)) = 4 :: (toBytes (element x) ++ toBytes (element y)) := by
  simp only [encoded, Standards.Sec1.pointToOctets, toBytes, element, Bool.false_eq_true, if_false, Vector.toList_append,
    List.map_cons, List.map_append]
  rfl
theorem len (a : F) : (toBytes (element a)).length = 66 := by rw [toBytes, List.length_map, element_len]
theorem encoded_len (x y : F) : (encoded (some (x, y))).length = 133 := by
  rw [encoded_eq, List.length_cons, List.length_append, len, len]
theorem coordinates_encoded (x y : F) : coordinates (encoded (some (x, y))) = some (x.val, y.val) := by
  rw [coordinates, if_pos ⟨encoded_len x y, by rw [encoded_eq]; rfl⟩, encoded_eq, List.drop_succ_cons, List.drop_zero,
    List.drop_succ_cons, List.take_left' (len x), List.drop_left' (len x), of_to, of_to, element_val, element_val]
theorem validated_encoded {x y : F} (h : W.OnCurve (some (x, y))) : validated (encoded (some (x, y))) = some (x, y) := by
  have e (a : F) : (Standards.Fq.prime Standards.Sp800186.P521.p).ofNat? a.val = some a := GF.ofNat?_eq_some.2 rfl
  have h : P521.OnCurve (some (x, y)) := h
  simp [validated, coordinates_encoded, ECC.partialValidation, e, h]
theorem validated_on {P : Bytes} {Q : F × F} (h : validated P = some Q) : W.OnCurve (some Q) := by
  simp only [validated, ECC.partialValidation, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some',
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, _, -, _, -, _, h, rfl⟩ := h
  exact h
theorem element_of {b : Bytes} {a : F} (l : b.length = 66) (h : natOfBytesBE (ofBytes b) = a.val) : b = toBytes (element a) := by
  have e := List.reverse_injective (Standards.natOfBytesLE_injective (a := (ofBytes b).reverse) (b := (element a).reverse)
    (by rw [List.length_reverse, List.length_reverse, element_len, ofBytes, List.length_map, l]) (h.trans (element_val a).symm))
  rw [← e]; simp [ofBytes, toBytes, Function.comp_def]
theorem validated_form {P : Bytes} {Q : F × F} (h : validated P = some Q) : P = encoded (some Q) := by
  simp only [validated, ECC.partialValidation, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.guard_eq_some',
    Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, c, x, hx, y, hy, _, -, rfl⟩ := h
  rw [coordinates, Option.ite_none_right_eq_some, Option.some.injEq] at c
  obtain ⟨⟨l, t⟩, rfl⟩ := c
  obtain _ | ⟨_, P⟩ := P
  · cases t
  cases t
  rw [List.length_cons] at l
  rw [encoded_eq, ← element_of (b := P.take 66) (by rw [List.length_take]; omega) (GF.ofNat?_eq_some.1 hx),
    ← element_of (b := P.drop 66) (by rw [List.length_drop]; omega) (GF.ofNat?_eq_some.1 hy), List.take_append_drop]

theorem multiple_eq (u : Scalar) : multiple u = encoded (value u • gen).1 := congrArg encoded (mul_eq _ gen)
theorem drawn {k : ℕ} (h : 1 ≤ k ∧ k ≤ n - 1) : ∃ x y, (k • gen).1 = some (x, y) ∧ (encoded (k • gen).1).length = 133 ∧
    validated (encoded (k • gen).1) = some (x, y) := by
  obtain ⟨x, y, e⟩ := finite h (P := gen) (Option.some_ne_none _)
  have on := (k • gen).2
  rw [e] at on ⊢
  exact ⟨x, y, rfl, encoded_len x y, validated_encoded on⟩
theorem base_eq (X : Parts) (u : Bytes) : ((p521 X).base u).1 = encoded (value (fit 98 u) • gen).1 := by
  obtain ⟨x, y, -, l, -⟩ := drawn (range (fit 98 u))
  exact (congrArg (fun z => (fit 133 z).1) (multiple_eq _)).trans (fit_of l)
def abscissa (Q : F × F) : Bytes := toBytes (fieldElementToByteString (K := .prime _) Q.1).toList
theorem cdh {K : Standards.Fq} (D : Standards.Domain K) (one : D.h = 1) (d : Standards.Sec1.Interval D.n) (Q : K × K) :
    ECC.CDH D d Q = (D.mul d.1 (some Q)).map fun R => fieldElementToByteString R.1 := by
  rw [ECC.CDH, one, one_mul]
  cases D.mul d.1 (some Q) <;> rfl
theorem shared_eq (u : Scalar) {P : Bytes} {R : F × F} {Q : W.Point} (h : validated P = some R) (e : Q.1 = some R) :
    shared u P = (value u • Q).1.map abscissa := by
  rw [shared, dif_pos (range u), h, ← mul_eq, Option.bind_some, cdh P521 rfl, e, Option.map_map]
  generalize P521.mul (value u) (some R) = S
  cases S <;> simp only [Option.map_none, Option.map_some, Function.comp_apply, abscissa]
theorem dh_eq (X : Parts) (u P : Bytes) : (p521 X).dh u P = fit 66 ((shared (fit 98 u) P).getD []) := by simp only [p521]

theorem defined : Defined := fun X u => by
  refine ⟨by rw [base_eq, fit_val, multiple_eq], fun P h => ?_,
    fun P Q => ⟨fun h => ⟨validated_on h, validated_form h⟩, fun h => h.2 ▸ validated_encoded h.1⟩⟩
  obtain ⟨Q, e⟩ := Option.isSome_iff_exists.1 h
  have s := shared_eq u (Q := ⟨_, validated_on e⟩) e rfl
  obtain ⟨x, y, f⟩ := finite (range u) (P := ⟨_, validated_on e⟩) (Option.some_ne_none _)
  rw [dh_eq, fit_val, s, f, Option.map_some, Option.getD_some, fit_of]
  rw [abscissa, toBytes, List.length_map, Vector.length_toList]
  decide +kernel
theorem passes (X : Parts) (u : Bytes) : (p521 X).point ((p521 X).base u).1 := by
  obtain ⟨x, y, -, -, v⟩ := drawn (range (fit 98 u))
  show (validated _).isSome = true
  rw [base_eq, v]; rfl
theorem agree (X : Parts) (u w : Bytes) : (p521 X).dh u ((p521 X).base w).1 = (p521 X).dh w ((p521 X).base u).1 := by
  have one (u w : Bytes) : shared (fit 98 u) ((p521 X).base w).1 =
      ((value (fit 98 u) * value (fit 98 w)) • gen).1.map abscissa := by
    obtain ⟨x, y, e, -, v⟩ := drawn (range (fit 98 w))
    rw [base_eq, shared_eq _ v e, mul_smul]
  rw [dh_eq, dh_eq, one, one, mul_comm]
theorem distinct : Set.InjOn (fun k : ℕ => fit 133 (encoded (k • gen).1)) (Set.Icc 1 (n - 1)) := fun a ha b hb e => by
  obtain ⟨x, y, ea, la, va⟩ := drawn ha
  obtain ⟨x', y', eb, lb, vb⟩ := drawn hb
  have e : encoded (a • gen).1 = encoded (b • gen).1 := (fit_of la).symm.trans ((congrArg Subtype.val e).trans (fit_of lb))
  have e : a • gen = b • gen := Subtype.ext (by rw [ea, eb, ← va, ← vb, e])
  have lt {k : ℕ} (h : k ∈ Set.Icc 1 (n - 1)) : k ∈ Set.Iio (addOrderOf gen) := by
    have := h.1; have := h.2; rw [order, Set.mem_Iio]; omega
  exact nsmul_injOn_Iio_addOrderOf (lt ha) (lt hb) e

theorem over_p521 : OverP521 := fun G X e => by
  have fresh := fresh_points (p521 X) _ distinct fun u =>
    show fit 133 (multiple (fit 98 u.1)) = _ by rw [fit_val, multiple_eq]
  obtain ⟨a, b, c, d⟩ := over_composite G (p521 X) _ e fresh (agree X)
  obtain ⟨f, g⟩ := composite_passes (p521 X) (passes X)
  rw [← e] at f g
  exact ⟨a, b, c, f, g, d⟩

end Channels.Curve
