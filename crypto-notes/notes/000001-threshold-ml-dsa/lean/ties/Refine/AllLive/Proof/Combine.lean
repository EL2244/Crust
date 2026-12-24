import Refine.AllLive.Statement
import Fips204.Proof.Model
import Common.Tools.Encoding
/-! # What Combine gives, the verifier of the game accepts -/
noncomputable section
namespace AllLive.Tie
open Classical Common
open AllLive (Row Record fips format)
open Fips204 (ml65 toMat toVec toPK toSig)

theorem toMat_hat (A : Mat) : toMat (hat A) = A := by
  funext l s k
  simp only [toMat, hat, Fin.getElem_fin, Vector.getElem_ofFn, Fips204.intt_ntt]
theorem pkBytes_length {r : Row} (rec : Record r) : (pkBytes rec).length = 1952 :=
  PK.length_encode ⟨rec.rho, 0, rec.t1⟩
theorem toPK_pkBytes (O : Oracles) {r : Row} (rec : Record r) : toPK (pkBytes rec) (hat (O.mat rec.rho)) = pkOf O rec := by
  have e : (toPK (pkBytes rec) (hat (O.mat rec.rho))).encode = (pkOf O rec).encode := Fips204.encode_toPK (pkBytes_length rec) _
  obtain ⟨e1, e2⟩ := PK.encode_inj e
  have e3 : (toPK (pkBytes rec) (hat (O.mat rec.rho))).A = (pkOf O rec).A := toMat_hat _
  generalize toPK _ _ = k at e1 e2 e3
  cases k; cases e1; cases e2; cases e3; rfl
theorem toVec_polys {n : ℕ} {α : Type} (v : Vec n α) : toVec (polys v) = v := by
  funext i
  simp only [toVec, polys, Fin.getElem_fin, Vector.getElem_ofFn]
  exact congrArg v (finProdFinEquiv.apply_symm_apply i)
theorem run_accepts (φ : Fns) (O : Oracles) (r : Row) (k : PK) (M : Bytes) (s : Sig) :
    run (κ := φ) (r := r) O (accepts fips 55 k M s) = ((size (centred s.z) < 524288 - 196 ∧
      s.ct = take 48 (O.fips (take 64 (O.fips (take 64 (O.fips k.encode) ++ M)) ++ w1Encode
        fun i => useHint (s.h i) ((k.A.app s.z - scale (sampleInBall (O.fips s.ct))
          fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i)))) ∧ weight s.h ≤ 55) := rfl

theorem assembleOn_some {P : Fips204.Params} {A c pk ct z w1 σ} (e : Refine.Mldsa.assembleOn P A c pk ct z w1 = some σ) :
    ∃ h, Vector.zipWith (Vector.zipWith (Fips204.useHint P)) h
        (Fips204.approximation P A (Fips204.centre z) c (Fips204.pkDecode P pk).2) = w1 ∧
      Fips204.norm (Fips204.centre z) < P.gamma1 - P.beta ∧ Fips204.weight h ≤ P.omega ∧
      σ = Fips204.sigEncode P ct (Fips204.centre z) h := by
  unfold Refine.Mldsa.assembleOn at e
  dsimp only at e
  split at e
  · rename_i c; exact ⟨_, c.1, c.2.1, c.2.2, (Option.some.inj e).symm⟩
  · cases e

theorem combines : Combines := by
  intro φ O r rec ctx msg w p z σ hp hσ
  obtain ⟨j, -, ep⟩ := Option.map_eq_some_iff.1 hp
  obtain ⟨h, c1, c2, c3, rfl⟩ := assembleOn_some hσ
  have hct : take 48 (O.fips (muOf φ O rec ctx msg ++ w1Encode (p.C.w1 p.j))) = p.ct := by rw [← ep]; simp only [pickedAt]
  have hc : p.c = sampleInBall (O.fips p.ct) := by rw [← ep]; simp only [pickedAt]
  rw [hc] at c1
  clear ep hp hσ hc
  obtain ⟨j, C, ct, c⟩ := p
  dsimp only at *
  generalize polys (z + Rime.shiftOf C.shift) = z' at *
  generalize hv : Fips204.approximation ml65 _ _ _ _ = v at c1
  have st : Fips204.Stock ml65 := .inr (.inl rfl)
  have lct : ct.length = ml65.lambda / 4 := by rw [← hct, take, List.length_take, List.length_ofFn]; rfl
  have hz := Fips204.centre_within st c2
  obtain ⟨hl, hd⟩ := Fips204.sigDecode_sigEncode st ct (Fips204.centre z') h lct hz c3
  have ed : Fips204.decodeSig (Fips204.sigEncode ml65 ct (Fips204.centre z') h) = toSig ct (Fips204.centre z') h := by
    unfold Fips204.decodeSig; rw [hd]; exact if_pos hl
  have cells : (fun i => useHint (toVec h i) (toVec v i)) = C.w1 j := by
    funext i
    have e := congrFun (congrArg toVec c1) i
    rw [toVec_polys] at e
    simp only [toVec, Fin.getElem_fin, Vector.getElem_zipWith, Fips204.useHint_eq (p := ml65) rfl, Nat.cast_inj] at e
    exact ZMod.val_injective _ e
  rw [ed, ← toPK_pkBytes, run_accepts]
  refine ⟨⟨(Fips204.size_toVec hz).trans_lt c2, ?_⟩, (Fips204.weight_toVec h).trans_le c3⟩
  have ec : sampleInBall (O.fips ct) = (Vector.ofFn (sampleInBall (O.fips ct))).get := by
    funext k; simp [Vector.get_eq_getElem]
  have ez : (toSig ct (Fips204.centre z') h).z = modq (toVec (Fips204.centre z')) := rfl
  have ect : (toSig ct (Fips204.centre z') h).ct = ct := rfl
  have eh : (toSig ct (Fips204.centre z') h).h = toVec h := rfl
  have eA : (toPK (pkBytes rec) (hat (O.mat rec.rho))).A = toMat (hat (O.mat rec.rho)) := rfl
  have ev : Fips204.sub (Fips204.matrixVector (Fips204.untransform (hat (O.mat rec.rho))) (Fips204.modq (Fips204.centre z')))
      ((Fips204.modq ((Fips204.pkDecode ml65 (pkBytes rec)).2.map (·.map (· * 2 ^ Fips204.d)))).map
        (Fips204.ringProduct (Fips204.toRq (Vector.ofFn (sampleInBall (O.fips ct)))))) = v := hv
  have mu : take 64 (O.fips (take 64 (O.fips (pkOf O rec).encode) ++ format ctx msg)) = muOf φ O rec ctx msg := rfl
  rw [ez, ect, eh, eA, Fips204.app_toMat, ec, Fips204.scale_toPK, ← Fips204.toVec_sub, ev, cells, toPK_pkBytes, mu]
  exact hct.symm
end AllLive.Tie
