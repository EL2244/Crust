import Fips204.Proof.Derived.Values
import Fips204.Proof.Derived.Reads
/-! # One pass of the signer and the verifier's test, on bytes and in algebraic form -/
noncomputable section
namespace Fips204.Derived
open Common Classical
set_option maxRecDepth 10000
variable {n : ℕ} {G : Bytes → ℕ → Fin 256} {b : Bound}

def toS (v : Bytes × Vector Rq 5 × Vector R2 6) : Sig := ⟨v.1, toVec v.2.1, toVec v.2.2⟩
theorem encode_toS (v : Bytes × Vector Rq 5 × Vector R2 6) : encodeSig (toS v) = sigEncode ml65 v.1 (centre v.2.1) v.2.2 := by
  simp only [encodeSig, toS, ofVec_toVec]
  rw [toVec_eq, ← flat_centre, ← toVec_eq, ofVec_toVec]
/-- The ideal signer's pass after its draw and its two calls. -/
def answer (A : Mat) (s : Common.Pair) (y : Vec 5 Fq) (ct : Bytes) (c : Fin 256 → ℤ) : Option Sig :=
  let z := y + scale c (Common.modq s.1)
  let r := A.app y - scale c (Common.modq s.2)
  let ct0 := scale c (Common.modq (low (image A s)))
  let h := Common.makeHint (-ct0) (r + ct0)
  if size (centred z) < 524288 - 196 ∧ size (Common.lowBits r) < 261888 - 196 ∧ size (centred ct0) < 261888 ∧
    Common.weight h ≤ 55 then some ⟨ct, z, h⟩ else none
theorem attempt_answer {Q : Type} {A' : Q → Type} (hash : Bytes → Prog Q A' Out) (A : Mat) (s : Common.Pair) (mu : Bytes) :
    Stock.attempt hash 55 A s mu = sample (boxInt 5 (-524287) 1048575) >>= fun y =>
      hash (mu ++ Common.w1Encode (Common.highBits (A.app (Common.modq y)))) >>= fun o => hash (take 48 o) >>= fun o' =>
        pure (answer A s (Common.modq y) (take 48 o) (Common.sampleInBall o')) := by
  simp only [Stock.attempt, challengeOf, bind_assoc, pure_bind]; rfl
theorem valid_mk {ct z h} (a : ct.length = 48) (c : size (centred z) < 524288 - 196) (e : Common.weight h ≤ 55) :
    Valid ⟨ct, z, h⟩ := ⟨a, c, e⟩
theorem answer_valid {A s y ct c σ} (e : answer A s y ct c = some σ) (h : ct.length = 48) : Valid σ := by
  unfold answer at e
  dsimp only at e
  obtain ⟨t, e⟩ := Option.ite_none_right_eq_some.1 e
  rw [← Option.some.inj e]
  exact valid_mk h t.1 t.2.2.2

theorem high_val (r : Fq) : highBits ml65 r = (Common.useHint false r).val := by rw [← useHint_false, useHint_eq rfl]
theorem commit_eq (k : Key) (mu : Bytes) (y : Vector R 5) : commit ml65 k.A mu y =
    mu ++ Common.w1Encode (Common.highBits (k.a.2.app (Common.modq (toVec y)))) := by
  rw [← k.app, commit]
  generalize (matrixVectorNTT k.A ((modq y).map ntt)).map intt = W
  have e : W.map (·.map (highBits ml65)) = Vector.zipWith (Vector.zipWith (useHint ml65))
      (Vector.replicate 6 (Vector.replicate 256 false)) W :=
    Vector.ext fun i hi => Vector.ext fun j hj => by simp [useHint_false]
  rw [e, w1Encode_toVec]
  congr 2; funext i; simp [toVec, Common.highBits_form]
theorem times (c : R) (v : Vector R n) : toVec ((scalarVectorNTT (ntt (toRq c)) ((modq v).map ntt)).map intt) =
    scale c.get (Common.modq (toVec v)) := by rw [toVec_eq, scaled, flat_modq]; rfl
theorem norm_centre (v : Vector Rq n) : norm (centre v) = size (centred (toVec v)) := by rw [norm_eq_size, flat_centre]; rfl
theorem norm_low (v : Vector Rq 6) : norm (v.map (·.map (lowBits ml65))) = size (Common.lowBits (toVec v)) := by
  rw [norm_eq_size, ← toVec_eq, toVec_map]
  refine congrArg size (funext fun i => ?_)
  simp only [lowBits, Common.lowBits_form, decompose_eq (p := ml65) rfl]
theorem hint_eq (u v : Vector Rq 6) :
    toVec (Vector.zipWith (Vector.zipWith (makeHint ml65)) u v) = Common.makeHint (toVec u) (toVec v) := by
  funext i
  simp only [toVec, Fin.getElem_fin, Vector.getElem_zipWith, makeHint, Common.makeHint_form, Common.highBits_form, high_val, Pi.add_apply,
    ne_eq, Nat.cast_inj, (ZMod.val_injective 16).eq_iff]
theorem respond_eq (k : Key) (y : Vector R 5) (ct : Bytes) (c : R) : ∃ v,
    respond ml65 k.A ((modq k.s1).map ntt) ((modq k.s2).map ntt) ((modq k.t0).map ntt) y ct c = some v ∧
    answer k.a.2 k.s (Common.modq (toVec y)) ct c.get = v.map toS := by
  have e1 := times c k.s1
  have e2 := times c k.s2
  have e0 := times c k.t0
  have ew := k.app y
  have ey : toVec (modq y) = Common.modq (toVec y) := flat_modq y
  unfold respond answer
  rw [k.image_eq, k.low_eq]
  dsimp only [Key.s]
  rw [← e1, ← e2, ← e0, ← ew, ← ey]
  generalize (scalarVectorNTT (ntt (toRq c)) ((modq k.s1).map ntt)).map intt = cs1
  generalize (scalarVectorNTT (ntt (toRq c)) ((modq k.s2).map ntt)).map intt = cs2
  generalize (scalarVectorNTT (ntt (toRq c)) ((modq k.t0).map ntt)).map intt = ct0
  generalize (matrixVectorNTT k.A ((modq y).map ntt)).map intt = w
  generalize modq y = y'
  have a1 : toVec y' + toVec cs1 = toVec (add y' cs1) := (flat_add _ _).symm
  have a2 : toVec w - toVec cs2 = toVec (sub w cs2) := (flat_sub _ _).symm
  have a3 : toVec (sub w cs2) + toVec ct0 = toVec (add (sub w cs2) ct0) := (flat_add _ _).symm
  have a4 : -toVec ct0 = toVec (neg ct0) := (flat_neg _).symm
  rw [a1, a2, a3, a4, ← hint_eq, weight_toVec, ← norm_centre, ← norm_centre, ← norm_low]
  generalize Vector.zipWith (Vector.zipWith (makeHint ml65)) (neg ct0) (add (sub w cs2) ct0) = h
  have g1 : ml65.gamma1 - ml65.beta = 524288 - 196 := rfl
  have g2 : ml65.gamma2 - ml65.beta = 261888 - 196 := rfl
  have g3 : (q - 1) / 32 = 261888 := rfl
  have wt : (h.toList.map (·.count true)).sum = weight h := rfl
  rw [g1, g2, wt]
  split_ifs with c1 c2 c3 c4 c5
  · exact absurd c2 (by omega)
  · exact ⟨none, rfl, rfl⟩
  · exact absurd c4 (by rw [g3] at c3; omega)
  · exact ⟨none, rfl, rfl⟩
  · exact ⟨_, rfl, rfl⟩
  · exact absurd (by rw [g3] at c3; omega) c5

/-! ## The verifier -/
/-- The input of the verifier's last call, in the games. -/
def lastPoint (k : PK) (mu : Bytes) (s : Sig) (c : Fin 256 → ℤ) : Bytes := mu ++ Common.w1Encode fun i =>
  Common.useHint (s.h i) ((k.A.app s.z - scale c fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)
theorem accepts_calls {Q : Type} {A' : Q → Type} (hash : Bytes → Prog Q A' Out) (k : PK) (m : Bytes) (s : Sig) :
    Common.accepts hash 55 k m s = hash k.encode >>= fun tr => hash (take 64 tr ++ m) >>= fun om => hash s.ct >>= fun oc =>
      hash (lastPoint k (take 64 om) s (Common.sampleInBall oc)) >>= fun o =>
        pure ((size (centred s.z) < 524288 - 196 ∧ s.ct = take 48 o) ∧ Common.weight s.h ≤ 55) := by
  simp only [Common.accepts, Common.verify, recompute, digest, bind_assoc, pure_bind]; rfl
theorem last_eq (pk mu ct : Bytes) (A : Vector (Vector Rq 5) 6) (z : Vector R 5) (h : Vector R2 6) (c : R) :
    mu ++ w1Encode ml65 (Vector.zipWith (Vector.zipWith (useHint ml65)) h (approximation ml65 A z c (pkDecode ml65 pk).2)) =
      lastPoint (toPK pk A) mu (toSig ct z h) c.get := by
  rw [w1Encode_toVec, approximation, toVec_sub, ← app_toMat, ← scale_toPK A]; rfl
end Fips204.Derived
