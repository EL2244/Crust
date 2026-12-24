import Proof.Twin.DsaValues
/-! # The values that the ML-DSA contracts name besides results are those of the algorithms of FIPS 204 -/
namespace PQ.Witness.Pins
open PQ.MlDsa Standards Standards.Fips204
variable [Perm] (P : ParameterSet)
/-- The hash of the commitment that an attempt shows is the one in its signature. -/
theorem commit (sk : PrivateKey) (μ : 𝔹 64) (rnd : 𝔹 32) (A n a) (h : attempt P sk.toList μ.toList rnd.toList A n = some (some a)) :
    a.ctilde = commitHash P sk.toList μ.toList rnd.toList A n := by
  have f : Spec.fit 64 μ.toList = μ := by ext i hi; simp [Spec.fit]
  simp only [attempt, ML_DSA.Sign_internal.attempt, f] at h
  simp only [bind, Option.bind_eq_some_iff] at h
  obtain ⟨c, -, h⟩ := h
  split at h
  · cases h
  · split at h
    · cases h
    · cases h; rfl

/-- With domain 1, μ is that of HashML-DSA. -/
theorem prehash (sk : PrivateKey) (M : Bits) (ctx : Standards.Bytes) (PH : PreHash) (rnd : 𝔹 32) (h : PH.Accepts M) (c : ctx.length < 256) :
    HashML_DSA.Sign sk M ctx PH (some rnd) h =
      (ML_DSA.Sign_μ sk (Spec.fit 64 (mu 1 (skDecode sk).2.2.1.toList ctx ((PH.switch M h).1 ++ (PH.switch M h).2))) rnd).map some := by
  simp only [HashML_DSA.Sign, ML_DSA.Sign_internal, mu, Twin.Dsa.fit_toList, show ¬ ctx.length > 255 by omega, ite_false]
  simp only [Agree.MlDsa.toList_BytesToBits]
  rw [← Agree.MlDsa.toList_BytesToBits (skDecode sk).2.2.1.toList, Agree.MlDsa.bits_eq]
  simp [bind, pure, List.append_assoc]
  cases ML_DSA.Sign_μ .. <;> rfl

/-- An attempt with a first refused polynomial is rejected. -/
theorem refused (sk μ rnd : PQ.Bytes) (A n j) (l : μ.length = 64) (h : firstRefused P sk μ rnd A n = some j) (hj : j < ℓ + k) : Rejected P sk μ rnd A n := by
  have f := Twin.Dsa.toList_fit l
  simp only [firstRefused, bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at h
  obtain ⟨c, hc, h⟩ := h
  simp only [Rejected, attempt, ML_DSA.Sign_internal.attempt, f]
  erw [show SampleInBall _ = some c from hc]
  refine dite_eq_left ?_
  subst h
  have := List.findIdx_lt_length.1 (Nat.lt_of_lt_of_eq hj (by simp))
  obtain ⟨b, m, (rfl : b = true)⟩ := this
  rcases List.mem_append.1 m with m | m <;> obtain ⟨w, hw, e⟩ := List.mem_map.1 m <;> obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  · exact .inl (Nat.le_trans (of_decide_eq_true e) (by rw [Vector.getElem_toList]; exact le_norm _ ⟨i, by simpa using hi⟩))
  · exact .inr (Nat.le_trans (of_decide_eq_true e) (by rw [Vector.getElem_toList]; exact le_norm _ ⟨i, by simpa using hi⟩))

end PQ.Witness.Pins
