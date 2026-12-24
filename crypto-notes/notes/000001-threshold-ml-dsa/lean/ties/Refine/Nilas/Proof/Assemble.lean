import Refine.Nilas.Statement.Coordinator
import Fips204.Proof.Model
import Common.Tools.Encoding
/-! # FIPS 204's Assemble is the test and the signature of the model's combine -/
noncomputable section
namespace Refine.Nilas
open Common Rust Classical

theorem unflat {n : ℕ} {α : Type} (v : Vector (Vector α 256) n) :
    (Vector.ofFn fun i : Fin n => Vector.ofFn fun k => Fips204.flat v (finProdFinEquiv (i, k))) = v :=
  Fips204.flat_ext (funext fun c => by
    simp only [Fips204.flat, Fin.getElem_fin, Vector.getElem_ofFn]
    rw [show finProdFinEquiv (c.divNat, c.modNat) = c from finProdFinEquiv.apply_symm_apply c])

theorem signature_eq (ct : Bytes) (Z : Vector Fips204.Rq 5) (H : Vector Fips204.R2 6) :
    Fips204.sigEncode Fips204.ml65 ct (Fips204.centre Z) H = signatureBytes ⟨ct, Fips204.flat Z, Fips204.flat H⟩ := by
  have a := unflat (Fips204.centre Z)
  have b := unflat H
  simp only [Fips204.flat_centre, centred] at a
  simp only [signatureBytes, a, b]

theorem ball_congr (p : Fips204.Params) (X : Fips204.Xof) {b b' : Fips204.Bound} (h : b.ball = b'.ball) (ct : Bytes) :
    Fips204.sampleInBall p X b ct = Fips204.sampleInBall p X b' ct := by
  unfold Fips204.sampleInBall
  rw [h]

theorem val_eq_iff (x y : ZMod 16) : ((x.val : ℤ) = y.val) ↔ x = y :=
  ⟨fun h => ZMod.val_injective 16 (by exact_mod_cast h), fun h => by rw [h]⟩

theorem highBits_eq (r : Fq) : Fips204.highBits Fips204.ml65 r = (useHint false r).val := by
  rw [← Fips204.useHint_eq (p := Fips204.ml65) rfl, Fips204.useHint, Fips204.highBits]
  generalize Fips204.decompose Fips204.ml65 r = d
  obtain ⟨r1, r0⟩ := d
  simp only [Bool.false_eq_true, false_and, if_false]

theorem hint_flat (W : Vector Fips204.R 6) (v : Vector Fips204.Rq 6) (w1 : Vec 6 (ZMod 16))
    (hW : ∀ i, Fips204.flat W i = (w1 i).val) :
    Fips204.flat (Fips204.hintFor Fips204.ml65 W v) = Nilas.hintsFor (Fips204.flat v) w1 := by
  funext i
  have e : Fips204.flat (Fips204.hintFor Fips204.ml65 W v) i =
      decide (Fips204.highBits Fips204.ml65 (Fips204.flat v i) ≠ Fips204.flat W i) := by
    simp only [Fips204.flat, Fips204.hintFor, Fin.getElem_fin, Vector.getElem_zipWith]
    exact decide_eq_decide.2 Iff.rfl
  rw [e, hW, highBits_eq]
  exact decide_eq_decide.2 (not_congr (val_eq_iff _ _))

theorem assemble_model {O : Oracles} (hH : RealH O) (hA : RealA O) {ct : Bytes} (hb : FullBall ct) (t : Vec 6 Fq)
    (he : (Fips204.expandA Fips204.ml65 Fips204.real Refine.Mldsa.used
      (Fips204.pkDecode Fips204.ml65 (PK.of (aOf O) t).encode).1).isSome)
    (Z : Vector Fips204.Rq 5) (W : Vector Fips204.R 6) (w1 : Vec 6 (ZMod 16)) (hW : ∀ i, Fips204.flat W i = (w1 i).val) :
    let w := (aOf O).2.app (Fips204.flat Z) - scale (sampleInBall (O.h ct)) (scaleUp (high t))
    let h := Nilas.hintsFor w w1
    Fips204.assemble Fips204.ml65 Fips204.real Refine.Mldsa.used (PK.of (aOf O) t).encode ct Z W =
      if (∀ i, useHint (h i) (w i) = w1 i) ∧ size (centred (Fips204.flat Z)) < 524288 - 196 ∧ weight h ≤ 55
      then some (signatureBytes ⟨ct, Fips204.flat Z, h⟩) else none := by
  intro w h
  obtain ⟨A, eA⟩ := Option.isSome_iff_exists.1 he
  obtain ⟨c, ec⟩ : ∃ c, Fips204.sampleInBall Fips204.ml65 Fips204.real Refine.Mldsa.used ct = some c :=
    Option.isSome_iff_exists.1 (by rw [ball_congr _ _ (b := Refine.Mldsa.used) (b' := ⟨256, 0, 0, 0⟩) rfl]; exact hb)
  set pk := (PK.of (aOf O) t).encode with epk
  have len : pk.length = 1952 := by rw [epk, PK.encode_form, List.length_append, bitPack, List.length_ofFn, List.length_ofFn]
  obtain ⟨erho, et1⟩ := PK.encode_inj ((Fips204.encode_toPK len A).trans epk)
  have ball : sampleInBall (O.h ct) = c.get := by
    rw [← Fips204.ball_out (b := Refine.Mldsa.used) (by decide) ec]
    exact congrArg _ (funext (hH ct))
  have mat : (aOf O).2 = Fips204.toMat A := by
    have := hA (aOf O).1 A (by rw [← eA, ← Fips204.rho_toPK len A, erho, PK.of])
    funext r s k; exact this r s k
  set v := (Fips204.sub (Fips204.matrixVectorNTT A (Z.map Fips204.ntt)) (Fips204.scalarVectorNTT (Fips204.ntt (Fips204.toRq c))
    ((Fips204.modq ((Fips204.pkDecode Fips204.ml65 pk).2.map (·.map (· * 2 ^ Fips204.d)))).map Fips204.ntt))).map
    Fips204.intt with ev
  have hv : Fips204.flat v = w := by
    rw [ev, Fips204.intt_sub, Fips204.flat_sub, Fips204.matrixVectorNTT_intt, Fips204.scalar_intt, ← Fips204.toVec_eq (Vector.map _ _),
      ← Fips204.scale_toPK A c, et1, ← ball, Fips204.flat_matrixVector]
    refine congrArg₂ (· - ·) (funext fun x => ?_) rfl
    rw [mat]
    refine Finset.sum_congr rfl fun j _ => congrArg (fun a => ringMul a _ j x.modNat) (funext fun k => ?_)
    simp only [Fips204.toMat, Fips204.untransform, Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]
  have hh : Fips204.flat (Fips204.hintFor Fips204.ml65 W v) = h := by rw [hint_flat W v w1 hW, hv]
  have use : Vector.zipWith (Vector.zipWith (Fips204.useHint Fips204.ml65)) (Fips204.hintFor Fips204.ml65 W v) v = W ↔
      ∀ i, useHint (h i) (w i) = w1 i := by
    have e : ∀ i, Fips204.flat (Vector.zipWith (Vector.zipWith (Fips204.useHint Fips204.ml65))
        (Fips204.hintFor Fips204.ml65 W v) v) i = (useHint (h i) (w i)).val := fun i => by
      rw [← hh, ← hv, ← Fips204.useHint_eq (p := Fips204.ml65) rfl]
      simp only [Fips204.flat, Fin.getElem_fin, Vector.getElem_zipWith]
    exact ⟨fun k i => (val_eq_iff _ _).1 (by rw [← e, k, hW]), fun k => Fips204.flat_ext (funext fun i => by rw [e, hW, k])⟩
  have nz : Fips204.norm (Fips204.centre Z) = size (centred (Fips204.flat Z)) := by
    rw [Fips204.norm_eq_size, Fips204.flat_centre]
  have wt : Fips204.weight (Fips204.hintFor Fips204.ml65 W v) = weight h := by
    rw [← Fips204.weight_toVec, Fips204.toVec_eq, hh]
  have sg : Fips204.sigEncode Fips204.ml65 ct (Fips204.centre Z) (Fips204.hintFor Fips204.ml65 W v) =
      signatureBytes ⟨ct, Fips204.flat Z, h⟩ :=
    (signature_eq ct Z _).trans (congrArg (fun x => signatureBytes ⟨ct, Fips204.flat Z, x⟩) hh)
  have g : Fips204.ml65.gamma1 - Fips204.ml65.beta = 524288 - 196 := rfl
  unfold Fips204.assemble
  simp only [eA, ec, Option.bind_eq_bind, Option.bind_some, ← ev, nz, wt, sg, g, ne_eq, use]
  by_cases c1 : size (centred (Fips204.flat Z)) < 524288 - 196 <;> by_cases c2 : ∀ i, useHint (h i) (w i) = w1 i <;>
    by_cases c3 : weight h ≤ 55 <;> simp [c1, c2, c3, not_le.2, not_lt.1, Nat.not_le.1]

end Refine.Nilas
