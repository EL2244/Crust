import NistP.Protocol.Schnorr
import NistP.Protocol.HalfSize
import NistP.Protocol.Batch

/-!
# Half-size scalars and batches, applied to the Schnorr signature
-/
namespace NistP.Curve.Schnorr
open Exec.Schnorr Finset Vartime
variable {C : Curve} {S : Suite}

/-- STATUS: Once key and signature are decoded, a signature is valid exactly if
`t G - u A - v R = O`, for any integers with `v c = u`, `v s = t` and `v ≠ 0` modulo `n`. -/
theorem verify_iff_halfSize {pk ctx m sig : Bytes} {A R : C.Point} {s : C.S}
    (hp : Parsed C pk sig A R s) {t u v : ℤ} (hu : (v : C.S) * chal C S R A ctx m = u)
    (ht : (v : C.S) * s = t) (hv : (v : C.S) ≠ 0) :
    verify C.toParams S pk ctx m sig = true ↔ t • C.G - u • A - v • R = 0 := by
  have e : t • C.G - u • A - v • R = (v : C.S) • (s • C.G - (R + chal C S R A ctx m • A)) := by
    rw [← intCast_smul, ← intCast_smul, ← intCast_smul, ← hu, ← ht]; module
  rw [e, smul_eq_zero_iff, or_iff_right hv, sub_eq_zero, verify_iff]
  constructor
  · rintro ⟨A', R', s', hp', he⟩
    obtain ⟨rfl, rfl, rfl⟩ := hp.unique hp'
    exact he
  · exact fun he => ⟨A, R, s, hp, he⟩

theorem pieces_flatten {size : ℕ} (l : List Bytes) (h : ∀ b ∈ l, b.length = size) :
    Hash.pieces size l.length l.flatten = l := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    obtain ⟨hb, h⟩ := List.forall_mem_cons.1 h
    rw [List.length_cons, List.flatten_cons, Hash.pieces, List.take_left' hb, List.drop_left' hb,
      ih h]

/-- The weights, if the hash value consists of the 16-byte numbers `z`. -/
theorem weights_eq {rnd : Bytes} {items : List Item} {ts : List Statement}
    {z : Fin items.length → Fin (2 ^ 128)}
    (h : Exec.Schnorr.hash S 3 [] (rnd ++ beBytes 8 items.length ++ (items.zip ts).flatMap fun x =>
      x.1.pk ++ x.1.sig ++ beBytes C.bytes x.2.c) (16 * items.length) =
      (List.ofFn fun i => beBytes 16 (z i)).flatten) :
    weights C.toParams S rnd items ts = List.ofFn fun i => weight S i (z i) := by
  have := pieces_flatten (size := 16) (List.ofFn fun i => beBytes 16 (z i)) (by simp)
  rw [List.length_ofFn] at this
  simp only [weights]
  rw [h, this]
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.getElem_mapIdx, List.getElem_ofFn, beNat_beBytes (len := 16) (z _).2]

/-- STATUS: Two 128-bit numbers give the same weight modulo `n` only if they agree but for the lowest
bit. -/
theorem weight_inj (i : ℕ) {a b : ℕ} (ha : a < 2 ^ 128) (hb : b < 2 ^ 128)
    (h : ((weight S i a : ℕ) : C.S) = (weight S i b : ℕ)) : a / 2 = b / 2 := by
  have hn : 2 ^ 128 ≤ C.n :=
    (Nat.pow_le_pow_right (by decide) (by have := C.bits_large; omega)).trans C.n_lower.le
  have hlt : ∀ x < 2 ^ 128, x ||| 1 < C.n := fun x hx =>
    (Nat.or_lt_two_pow hx (by decide)).trans_le hn
  simp only [weight, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at h
  have := mul_right_cancel₀ (pow_ne_zero _ C.two_ne_zero_S) h
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (hlt a ha), Nat.mod_eq_of_lt (hlt b hb)] at this
  have e := congrArg (· / 2) this
  simp only [Nat.or_div_two] at e
  simpa using e

/-- STATUS: Soundness of batches: if one of the signatures is not valid, the batch equation holds for
at most a share `2^-127` of the strings from which the weights are taken, whatever the shifts are. -/
theorem batchEquation_sound {ctx : Bytes} {items : List Item} {ts : List Statement}
    (h : parseAll C.toParams S ctx items = some ts)
    (hbad : ∃ i ∈ items, ¬ Valid C S i.pk ctx i.m i.sig) :
    share (fun z : Fin ts.length → Fin (2 ^ 128) =>
      batchEquation C.toParams (List.ofFn fun i => weight S i (z i)) ts = true) ≤
      1 / 2 ^ 127 := by
  classical
  obtain ⟨j, hD⟩ : ∃ j : Fin ts.length, defect (C := C) ts[j] ≠ 0 := by
    obtain ⟨i, hi, hbad⟩ := hbad
    have hf := parseAll_iff.1 h
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hi
    have hj' : j < ts.length := hf.length_eq ▸ hj
    exact ⟨⟨j, hj'⟩, fun h0 => hbad (valid_iff_defect.2 ⟨_, hf.get hj hj', h0⟩)⟩
  have hsum : ∀ z : Fin ts.length → Fin (2 ^ 128),
      batchEquation C.toParams (List.ofFn fun i => weight S i (z i)) ts = true →
      ∑ i : Fin ts.length, ((weight S i (z i) : ℕ) : ℤ) • defect (C := C) ts[i] = 0 := by
    intro z hz
    rw [← (batchEquation_iff h _).1 hz, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [natCast_smul]
  refine (share_le_of_slices j (m := 2) fun z => ?_).trans (le_of_eq (by norm_num))
  refine (card_le_card_of_injOn (t := range 2) (fun a => a.val % 2)
    (fun a _ => by simpa using Nat.mod_lt _ two_pos) fun a ha b hb e => ?_).trans (by simp)
  have := batch_one_residue C.primeExponent (D := fun i => defect (C := C) ts[i]) hD
    (w := fun i => (weight S i (Function.update z j a i) : ℕ))
    (w' := fun i => (weight S i (Function.update z j b i) : ℕ))
    (fun i hi => by simp [hi]) (hsum _ (by simpa using ha)) (hsum _ (by simpa using hb))
  simp only [Function.update_self] at this
  have := weight_inj (C := C) (S := S) j a.2 b.2
    (by exact_mod_cast (ZMod.intCast_eq_intCast_iff _ _ _).2 this)
  simp only at e
  exact Fin.ext (by omega)

end NistP.Curve.Schnorr
