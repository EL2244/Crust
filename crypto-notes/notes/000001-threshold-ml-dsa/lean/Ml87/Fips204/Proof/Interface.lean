import Fips204.Statement.Interface
import Ml87.Fips204.Proof.Transform
import Ml87.Fips204.Proof.Canonical
import Ml87.Fips204.Proof.Rounding
import Ml87.Fips204.Proof.Correct
-- A copy of `Fips204.Proof.Interface` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # What the verifier checks, and centring of small vectors -/
namespace Fips204
open Finset
variable {p : Params} {X : Xof} {b : Bound}

theorem approximation_eq (A : Vector (Vector Rq p.l) p.k) (z : Vector R p.l) (c : R) (t1 : Vector R p.k) :
    (sub (matrixVectorNTT A ((modq z).map ntt)) (scalarVectorNTT (ntt (toRq c))
      ((modq (t1.map (·.map (· * 2 ^ d)))).map ntt))).map intt = approximation p A z c t1 := by
  rw [intt_sub, matrixVectorNTT_intt, scalar_intt]; rfl

theorem verifyMu_eq (pk mu sig : Bytes) : verifyMu p X b pk mu sig =
    if pk.length ≠ p.pkLen ∨ sig.length ≠ p.sigLen then some false else (sigDecode p sig).2.2.elim (some false) fun h =>
      (expandA p X b (pkDecode p pk).1).bind fun A => (sampleInBall p X b (sigDecode p sig).1).bind fun c =>
        some (decide (norm (sigDecode p sig).2.1 < p.gamma1 - p.beta ∧ (sigDecode p sig).1 = X.h (mu ++
          w1Encode p (Vector.zipWith (Vector.zipWith (useHint p)) h (approximation p A (sigDecode p sig).2.1 c (pkDecode p pk).2)))
            (p.lambda / 4))) := by
  unfold verifyMu
  split
  · rfl
  · generalize sigDecode p sig = s
    obtain ⟨ct, z, _ | h⟩ := s
    · rfl
    · simp only [Option.elim_some, approximation_eq]; rfl

/-! ## The range of `z`, and centring -/

theorem sigDecode_z_within (hp : Stock p) (sig : Bytes) : Within (-p.gamma1) p.gamma1 (sigDecode p sig).2.1 := by
  intro i j
  have e := (zWidth hp).2.1
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (sigDecode p sig).2.1[i][j] = (p.gamma1 : ℤ) - (N % 2 ^ bitlen (p.gamma1 - 1 + p.gamma1) : ℕ) :=
    ⟨_, by simp only [sigDecode, Fin.getElem_fin, Vector.getElem_ofFn]; exact bitUnpack_get _ _ _ j⟩
  rw [hN]
  have := Nat.mod_lt N (show 0 < 2 ^ bitlen (p.gamma1 - 1 + p.gamma1) by positivity)
  omega

theorem modpm_cast (x : ℤ) (h : -(4190208 : ℤ) ≤ x ∧ x ≤ 4190208) : modpm ((x : Fq).val : ℤ) q = x := by
  rw [ZMod.val_intCast]
  unfold modpm
  have : (q : ℤ) = 8380417 := rfl
  rw [this]
  split_ifs <;> omega

theorem centre_modq {n : ℕ} (z : Vector R n) (h : ∀ (i : Fin n) (j : Fin 256), -(4190208 : ℤ) ≤ z[i][j] ∧ z[i][j] ≤ 4190208) :
    centre (modq z) = z := by
  refine Vector.ext fun i hi => Vector.ext fun j hj => ?_
  simp only [centre, modq, toRq, Vector.getElem_map]
  exact modpm_cast _ (h ⟨i, hi⟩ ⟨j, hj⟩)

end Fips204
