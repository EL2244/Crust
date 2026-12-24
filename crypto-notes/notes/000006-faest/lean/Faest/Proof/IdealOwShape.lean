import Faest.Spec.IdealCipher
import Faest.Proof.OwPrpInst
/-! The statement `OwfShape`. -/
namespace Faest
namespace Ideal.Shape
open OwPrp

theorem ofBytes_add {m : Nat} {a : List B8} (ha : a.length = m) (k : BitVec (8 * m)) :
    ofBytes (8 * m) (addBytes a (bytesOf k)) = ofBytes (8 * m) a ^^^ k := by
  apply bv_ext; intro i hi
  have h1 : i / 8 < a.length := by omega
  have h2 : i / 8 < (bytesOf k).length := by rw [bytesOf_length]; omega
  have h3 : i % 8 < 8 := by omega
  have h4 : 8 * (i / 8) + i % 8 = i := by omega
  simp only [ofBytes, getLsbD_bvOfFn, BitVec.getLsbD_xor, hi, decide_true, Bool.true_and, addBytes,
    Array.getD_eq_getD_getElem?, List.getElem?_toArray, List.getElem?_zipWith, List.getElem?_eq_getElem h1,
    List.getElem?_eq_getElem h2, Option.getD_some]
  show ((a[i / 8]).val ^^^ _).getLsbD _ = _
  simp [bytesOf, tab, h3, h4]

theorem em {lam : Nat} (h : lam = 128 ∨ lam = 192 ∨ lam = 256) (x k : BitVec lam) :
    ofBytes lam (addBytes (OWF.cipher ⟨lam, true⟩ (bytesOf x) (bytesOf k)) (bytesOf k)) =
      (ofBytes lam (OWF.cipher ⟨lam, true⟩ (bytesOf (x.setWidth lam)) (bytesOf (k.setWidth lam))) ^^^ k.setWidth lam).setWidth lam := by
  have hx : (bytesOf x).length = 4 * OWF.Nk ⟨lam, true⟩ := by rw [bytesOf_length]; simp only [OWF.Nk]; omega
  have hk : (bytesOf k).length = 4 * OWF.Nst ⟨lam, true⟩ := by rw [bytesOf_length]; simp only [OWF.Nst, ite_true]; omega
  have := encrypt_length (bytesOf k) (OWF.expand_length ⟨lam, true⟩ h _ hx)
  simp only [BitVec.setWidth_eq, OWF.cipher_eq (p := ⟨lam, true⟩) h hx hk]
  rcases h with rfl | rfl | rfl
  · exact ofBytes_add (m := 16) this k
  · exact ofBytes_add (m := 24) this k
  · exact ofBytes_add (m := 32) this k

theorem cipher_aes {lam : Nat} (h : lam % 8 = 0) (k : BitVec lam) (x : BitVec 128) :
    ofBytes 128 (OWF.cipher ⟨lam, false⟩ (bytesOf k) (bytesOf x)) = aes lam k x := by
  rw [OWF.cipher, ite_eq_left (show OWF.Nst ⟨lam, false⟩ = 4 from rfl), ofBytes_bytesOf (by decide), ofBytes_bytesOf h,
    ofBytes_bytesOf (by decide)]

theorem one (x k : BitVec 128) : ofBytes 128 (OWF.eval ⟨128, false⟩ (bytesOf x) (bytesOf k)) =
    ofBits 128 (bitsL [ofBytes 128 (OWF.cipher ⟨128, false⟩ (bytesOf k) (bytesOf (x ^^^ BitVec.ofNat 128 0)))]) := by
  rw [cipher_aes (by decide)]; simpa using eval1 x k

theorem two {lam : Nat} (h : lam = 192 ∨ lam = 256) (x : BitVec 128) (k : BitVec lam) :
    ofBytes 256 (OWF.eval ⟨lam, false⟩ (bytesOf x) (bytesOf k)) =
      ofBits 256 (bitsL [ofBytes 128 (OWF.cipher ⟨lam, false⟩ (bytesOf k) (bytesOf (x ^^^ BitVec.ofNat 128 0))),
        ofBytes 128 (OWF.cipher ⟨lam, false⟩ (bytesOf k) (bytesOf (x ^^^ BitVec.ofNat 128 1)))]) := by
  rw [cipher_aes (by omega), cipher_aes (by omega)]
  simpa using eval2 h x k

end Ideal.Shape

attribute [local irreducible] ofBytes ofBits OWF.cipher bytesOf bitsL addBytes in
theorem owfShape : OwfShape := fun s T b => by
  funext x k
  cases s
  case f128s | f128f => exact Ideal.Shape.one x k
  case f192s | f192f => exact Ideal.Shape.two (.inl rfl) x k
  case f256s | f256f => exact Ideal.Shape.two (.inr rfl) x k
  case em128s | em128f => exact Ideal.Shape.em (lam := 128) (by decide) x k
  case em192s | em192f => exact Ideal.Shape.em (lam := 192) (by decide) x k
  case em256s | em256f => exact Ideal.Shape.em (lam := 256) (by decide) x k

end Faest
