import Refine.RangeKeys.Proof.Honest.Kernel
import Fips204.Proof.Derived.Values
import Fips204.Main
import Refine.Nilas.Proof.Assemble
/-! # A published key pair in the terms of the model -/
noncomputable section
namespace Refine.RangeKeys.Honest
open Common Rust Fips204 Fips204.Witness Fips204.Twin

/-- The commitment hash on the empty message under pk, where w₁ is 0. -/
def plainHash (pk : Bytes) : Bytes := real.h (real.h (real.h pk 64 ++ [0, 0]) 64 ++ .replicate 768 0) 48
structure Published where
  (a : Rho × Mat) (s : Common.Pair)
  (expands : ∃ A ∈ expandA ml65 real Refine.Mldsa.used (List.ofFn a.1), a.2 = toMat A)
  (short : size s.1 ≤ 4 ∧ size s.2 ≤ 4)
  (key : ∃ sk, keyGen ml65 real .least key65.seed = some ((PK.of a (image a.2 s)).encode, sk))
  (ball : Refine.Nilas.FullBall (plainHash (PK.of a (image a.2 s)).encode))
  far : ∃ i, let x := scale (Common.sampleInBall (real.out (plainHash (PK.of a (image a.2 s)).encode))) (scaleUp (high (image a.2 s))) i
    1700000 < x.val ∧ x.val < 6600000

theorem published : Nonempty Published := by
  have h := far_check
  rw [now_eq] at h
  obtain ⟨_, pk, sk, e, -, h⟩ := key_spec Derived.stock65 h
  obtain ⟨-, l, A, hA, n1, n2, -, hpk, -⟩ := (Fips204.Main.correct _ Derived.stock65 real bnd pk sk).1 _ e
  have lr : (skDecode ml65 sk).rho.length = 32 := by
    have : sk.length = 4032 := l
    simp [skDecode, Fips204.part, this]
  let k : Derived.Key := ⟨fix 32 (skDecode ml65 sk).rho, A, (skDecode ml65 sk).s1, (skDecode ml65 sk).s2⟩
  have rho : List.ofFn k.rho = (skDecode ml65 sk).rho := ofFn_fix 32 _ lr
  have kp : k.pk = pk := by rw [hpk, Derived.Key.pk, rho]; rfl
  have enc : (PK.of k.a (image k.a.2 k.s)).encode = pk := by rw [k.image_eq, k.encode_eq, kp]
  rw [far, Twin.hash_eq, Twin.hash_eq, Twin.hash_eq] at h
  obtain ⟨c, C, hc, eC, h⟩ := ball_spec h
  rw [now_eq, now_eq, num_eq, piece_eq, Bool.not_eq_true', ← Bool.not_eq_true, allN_iff] at h
  simp only [not_forall, Bool.not_eq_true', Bool.not_eq_false, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨j, hj, h⟩ := h
  refine ⟨k.a, k.s, ⟨A, ?_, rfl⟩, ⟨?_, ?_⟩, ⟨sk, ?_⟩, ?_, finProdFinEquiv ((0 : Fin 6), (⟨j, hj⟩ : Fin 256)), ?_⟩
  · exact expandA_keeps _ bnd _ (by unfold Bound.Le; decide) _ (rho ▸ hA)
  · exact (norm_eq_size _).symm.trans_le n1
  · exact (norm_eq_size _).symm.trans_le n2
  · rw [enc]; exact keyGenInternal_keeps _ _ _ le_least _ e
  · rw [enc]
    exact Option.isSome_iff_exists.2 ⟨c, sampleInBall_keeps _ bnd ⟨256, 408, 280, 8⟩ (by unfold Bound.Le; decide) _ hc ▸
      Refine.Nilas.ball_congr _ _ rfl _⟩
  · have t1 : scaleUp (high (image k.a.2 k.s)) = fun i => (((toPK pk A).t1 i).val * 2 ^ 13 : Fq) := by
      rw [← kp, k.toPK_eq, k.image_eq]; rfl
    have v := scale_toPK (pk := pk) A c
    rw [← scalar_intt, ← t1_eq (p := ml65), eC, ← V_ntt, ← V_mul, ← V_intt] at v
    rw [enc, plainHash, ball_out (by decide) hc, t1, v]
    have d := finProdFinEquiv.symm_apply_apply ((0 : Fin 6), (⟨j, hj⟩ : Fin 256))
    simp only [finProdFinEquiv_symm_apply, Prod.mk.injEq] at d
    simp only [toVec, d.1, d.2, Fin.getElem_fin, V_get, val_eq]
    exact h

end Refine.RangeKeys.Honest
