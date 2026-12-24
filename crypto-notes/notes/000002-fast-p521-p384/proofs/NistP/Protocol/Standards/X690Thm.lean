import NistP.Protocol.Standards.BitsThm
import NistP.Protocol.Der
import Standards.X690.Lemmas

/-!
# The encoding of signatures is the DER encoding of ECDSA-Sig-Value (SEC 1, C.5; X.690)
-/
namespace NistP.Tie
open Standards Standards.X690
set_option exponentiation.threshold 1008

private theorem size_div {n : ℕ} (h : 128 ≤ n) : n.size = (n / 256).size + 8 := by
  have := Nat.lt_size.2 (show 2 ^ 7 ≤ n from h)
  have e (k) : (n / 256).size ≤ k ↔ n.size ≤ k + 8 := by
    rw [Nat.size_le, Nat.size_le, Nat.div_lt_iff_lt_mul (by decide), pow_add]; rfl
  have := (e _).1 le_rfl
  have := (e (n.size - 8)).2 (by omega)
  omega

private theorem byte_eq (n : ℕ) : (UInt8.ofNat (n % 256)).toBitVec = .ofNat 8 n := BitVec.eq_of_toNat_eq (by simp)

private theorem unsigned_eq {n : ℕ} (h : 0 < n) : toLib (beBytes ((n.size + 7) / 8) n) = unsigned n := by
  fun_induction unsigned n with
  | case1 n c =>
    have := Nat.size_le.2 (show n < 2 ^ 8 from c)
    have := Nat.size_pos.2 h
    rw [show (n.size + 7) / 8 = 1 by omega]; exact congrArg (fun b => [b]) (byte_eq n)
  | case2 n c ih =>
    rw [size_div (by omega), show ((n / 256).size + 8 + 7) / 8 = ((n / 256).size + 7) / 8 + 1 by omega, beBytes, toLib_append, ih (by omega)]
    exact congrArg (fun b => _ ++ [b]) (byte_eq n)

private theorem twosComplement_eq (n : ℕ) : toLib (beBytes (n.size / 8 + 1) n) = twosComplement n := by
  induction n using Nat.strong_induction_on with | _ n ih =>
  rw [twosComplement, beBytes, toLib_append]
  split
  · have := Nat.size_le.2 (show n < 2 ^ 7 by omega)
    rw [show n.size / 8 = 0 by omega]; exact congrArg (fun b => [b]) (byte_eq n)
  · rw [size_div (by omega), show ((n / 256).size + 8) / 8 = (n / 256).size / 8 + 1 by omega, ih _ (by omega)]
    exact congrArg (fun b => _ ++ [b]) (byte_eq n)

/-- STATUS: `Der.element` is the encoding of X.690, 8.1.1 and 10.1, for all contents that have one, those of fewer than `256 ^ 126` octets. -/
theorem element_eq (tag : UInt8) {C : Bytes} (h : C.length < 256 ^ 126) : encoding tag.toBitVec (toLib C) = some (toLib (Der.element tag C)) := by
  have : lengthOctets C.length = some (toLib (Der.length C.length)) := by
    generalize C.length = n at h
    unfold lengthOctets Der.length
    split
    · rw [if_pos (by omega)]; rfl
    · have := Nat.size_le.2 (show n < 2 ^ (8 * 126) by rwa [pow_mul])
      rw [if_neg (show ¬ n < 128 by omega), ← unsigned_eq (by omega), length_toLib, length_beBytes, if_pos (by omega)]
      exact congrArg (fun b => some (b :: _)) (BitVec.eq_of_toNat_eq (by simp))
  rw [encoding, length_toLib, this, Der.element, toLib_append]; rfl

/-- STATUS: For numbers of at most 800 bits, `Der.signature` is the DER encoding of the ECDSA-Sig-Value of SEC 1, C.5, with `r` and `s` alone. -/
theorem der_signature_eq {r s : ℕ} (hr : r < 256 ^ 100) (hs : s < 256 ^ 100) :
    encode (⟨r, s, none, none⟩ : Sec1.ASN1.ECDSA_Sig_Value) = some (toLib (Der.signature r s)) := by
  have int {n : ℕ} (h : n < 256 ^ 100) : encoding 2 (twosComplement n) = some (toLib (Der.integer n)) ∧ (Der.integer n).length ≤ 103 := by
    have := Nat.size_le.2 (show n < 2 ^ (8 * 100) by rwa [pow_mul])
    refine ⟨twosComplement_eq n ▸ element_eq 2 (by rw [length_beBytes]; omega), ?_⟩
    simp [Der.integer, Der.element, Der.length, show n.size / 8 + 1 < 128 by omega]; omega
  have := (int hr).2
  have := (int hs).2
  refine Eq.trans ?_ (element_eq 0x30 (by rw [List.length_append]; omega))
  change (encoding 2 (twosComplement r) >>= fun a => (encoding 2 (twosComplement s) >>= fun b => some [] >>= fun c =>
    some (b ++ c)) >>= fun d => some (a ++ d)) >>= _ = _
  rw [(int hr).1, (int hs).1, toLib_append]; simp; rfl

/-- STATUS: For `size ≤ 100`, `Der.raw` gives `r ‖ s` by SEC 1, 2.3.7, of a string that is the DER encoding of an ECDSA-Sig-Value with `r` and `s` alone,
both natural numbers that fit into `size` octets, and nothing of any other string. -/
theorem der_raw_eq {size : ℕ} (h : size ≤ 100) (der : Bytes) :
    let Encodes (r s : ℕ) := (r < 256 ^ size ∧ s < 256 ^ size) ∧ encode (⟨r, s, none, none⟩ : Sec1.ASN1.ECDSA_Sig_Value) = some (toLib der)
    (∀ r s, Encodes r s → Der.raw size der = octets size r ++ octets size s) ∧ ((¬ ∃ r s, Encodes r s) → Der.raw size der = []) := by
  have big {x} (l : x < 256 ^ size) : x < 256 ^ 100 := l.trans_le (Nat.pow_le_pow_right (by decide) h)
  have enc {r s} (l : r < 256 ^ size ∧ s < 256 ^ size) := der_signature_eq (big l.1) (big l.2)
  refine ⟨fun r s ⟨l, e⟩ => ?_, fun no => dif_neg fun ⟨x, l, e⟩ => no ⟨x.1, x.2, l, e ▸ enc l⟩⟩
  have ex : ∃ x : ℕ × ℕ, (x.1 < 256 ^ size ∧ x.2 < 256 ^ size) ∧ der = Der.signature x.1 x.2 :=
    ⟨(r, s), l, toLib_injective (Option.some.inj (e.symm.trans (enc l)))⟩
  have same := Value.encode_inj e (ex.choose_spec.2.symm ▸ enc ex.choose_spec.1 :)
  obtain ⟨a, b⟩ : r = ex.choose.1 ∧ s = ex.choose.2 := by simpa [value] using same
  rw [Der.raw, dif_pos ex, ← a, ← b, (octets_eq (by rw [pow_mul]; exact l.1)).1, (octets_eq (by rw [pow_mul]; exact l.2)).1]

end NistP.Tie
