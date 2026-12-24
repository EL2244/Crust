import Refine.Gyre.Proof.Signed
import Gyre.Circuit.Main
import Gyre.Band.Circuit.Main
import Fips204.Main
/-! # An accepted attempt on true values assembles and verifies -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Common gyre Rust Classical
open _root_.Gyre.Circuit (nth nth_val)
open _root_.Gyre.Online (Short passOut)
variable {A : Mat} {s : Pair} {d t : Vec 6 Fq} {mu : Bytes} {σ : Sig} {w1 : Vec 6 (ZMod 16)}

/-- The vector that the verifier rounds. -/
def rounds (A : Mat) (t : Vec 6 Fq) (σ : Sig) : Vec 6 Fq := A.app σ.z - scale (sampleInBall (H σ.ct)) (scaleUp (high t))
/-- What Assemble needs of a signature made from the high bits `w₁`. -/
structure Good (A : Mat) (t : Vec 6 Fq) (mu : Bytes) (w1 : Vec 6 (ZMod 16)) (σ : Sig) : Prop where
  ct : σ.ct = ctOf mu w1
  hint : σ.h = fun k => decide (highBits (rounds A t σ) k ≠ w1 k)
  short : size (centred σ.z) < 524288 - 196
  back : (fun k => useHint (σ.h k) (rounds A t σ k)) = w1
  few : weight σ.h ≤ 55
attribute [local irreducible] highBits Mat.app scale sampleInBall take w1Encode
theorem pass_facts {y : Vec 5 Fq} (h : passOut H A s mu y = some σ) : size (centred σ.z) < 524288 - 196 ∧
    (fun k => useHint (σ.h k) (rounds A (image A s) σ k)) = highBits (A.app σ.z - scale (sampleInBall (H σ.ct)) (image A s)) ∧
    weight σ.h ≤ 55 := by
  unfold passOut at h
  dsimp only at h
  split_ifs at h with hc
  obtain rfl := Option.some.inj h
  refine ⟨hc.1, ?_, hc.2.2.2⟩
  have c3 := hc.2.2.1
  change (fun i => useHint _ ((A.app _ - scale (Gyre.Online.cOf H mu (highBits (A.app y))) (scaleUp (high (image A s)))) i)) =
    highBits (A.app _ - scale (Gyre.Online.cOf H mu (highBits (A.app y))) (image A s))
  dsimp only
  generalize Gyre.Online.cOf H mu (highBits (A.app y)) = c at *
  rw [Gyre.Online.rounded_key, Gyre.Online.rest_eq, useHint_makeHint_vec ((size_neg _).trans_lt c3), add_neg_cancel_right]
theorem good_short (hs : Short s) (δ : Gyre.Circuit.Draw) (h : (Gyre.Circuit.outcome H A s d mu δ).2 = some σ) :
    Good A (image A s) mu (Gyre.Online.rounded d (Gyre.Online.scaled A δ.1 (Gyre.Online.maskSample A δ.masks) δ.2.2.2) δ.2.2.2) σ := by
  have hm : Gyre.Online.InRange δ.masks := ⟨fun i => by have := (δ.2.1 i).2; constructor <;> dsimp only [Gyre.Circuit.Draw.masks] <;> omega,
    fun k => by have := (δ.2.2.1 k).2; constructor <;> dsimp only [Gyre.Circuit.Draw.masks] <;> omega⟩
  have e : Gyre.Online.tryOut H A s d mu δ.masks δ.1 δ.2.2.2 = ((Gyre.Circuit.outcome H A s d mu δ).1, some σ) := h ▸ rfl
  obtain ⟨h1, h2⟩ := Gyre.Online.forward hs hm e
  obtain ⟨p1, p2, p3⟩ := pass_facts h1
  unfold Gyre.Online.fitOut at h2
  dsimp only at h2
  split_ifs at h2
  have e1 := congrArg (·.1.1) (Option.some.inj h2)
  unfold Gyre.Circuit.outcome at h e1
  dsimp only at h e1
  split_ifs at h e1
  obtain rfl := Option.some.inj h
  exact ⟨rfl, sig_hint .., p1, p2.trans e1, p3⟩
attribute [local irreducible] Gyre.Band.shown Gyre.Band.cover Gyre.Online.rounded Gyre.Online.scaled Gyre.Online.signature in
theorem good_wide (hs : Short s) (δ : Gyre.Band.Circuit.Draw) (h : (Gyre.Band.Circuit.outcome H A s d mu δ).2 = some σ) :
    Good A (image A s) mu (Gyre.Online.rounded d (Gyre.Online.scaled A δ.1 0 δ.2.2) δ.2.2) σ := by
  have e : Gyre.Band.tryOut H A s d mu δ.2.1 δ.1 δ.2.2 = ((Gyre.Band.Circuit.outcome H A s d mu δ).1, some σ) := by
    rw [← h]; unfold Gyre.Band.tryOut Gyre.Band.Circuit.outcome; rfl
  obtain ⟨h1, h2⟩ := Gyre.Band.forward hs e
  obtain ⟨p1, p2, p3⟩ := pass_facts h1
  unfold Gyre.Band.fitOut at h2
  dsimp only at h2
  split_ifs at h2
  have e1 := congrArg (·.1.1) (Option.some.inj h2)
  unfold Gyre.Band.Circuit.outcome at e1
  simp only [Gyre.Band.shown, Gyre.Band.cover] at e1
  obtain ⟨m, -, rfl⟩ := Option.map_eq_some_iff.1 h
  refine ⟨by unfold Gyre.Online.signature; rfl, ?_, p1, p2.trans e1, p3⟩
  refine (sig_hint ..).trans ?_
  unfold rounds Gyre.Band.shown Gyre.Band.cover
  rw [show ∀ a b c d e f, (Gyre.Online.signature a b c d e f).ct = c from fun _ _ _ _ _ _ => by unfold Gyre.Online.signature; rfl]
variable {key : finish.Key} {rho : Rho} {ch : finish.Challenge}
theorem Good.verifies (g : Good (E rho) t mu w1 σ) (hk : KeyIs key rho t) (hc : ChallengeIs ch mu w1)
    (hb : (Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used σ.ct).isSome) {out : Option (alloc.vec.Vec U8)}
    (ho : Signed key ch σ out) : ∃ b ∈ out, bytes b.val = encode σ ∧
      Fips204.verifyMu Fips204.ml65 Fips204.real Mldsa.used (bytes key.encoded.val) mu (bytes b.val) = some true := by
  obtain ⟨A, hA, eA, et⟩ := hk.parts
  have hl : (bytes key.encoded.val).length = Fips204.ml65.pkLen := by have := hk.stock.1; rwa [hk.set] at this
  obtain ⟨h1, h2⟩ := ho
  generalize bytes key.encoded.val = pk at *
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 hb
  have ec : sampleInBall (H σ.ct) = c.get := Fips204.ball_out (b := Mldsa.used) (by decide) hc'
  set Z : Vector Fips204.Rq 5 := .ofFn fun i => .ofFn fun j => σ.z (finProdFinEquiv (i, j)) with hZ
  set V := Fips204.approximation Fips204.ml65 A (Fips204.centre Z) c (Fips204.pkDecode Fips204.ml65 pk).2 with hV
  have ev : Fips204.toVec V = rounds (E rho) t σ := by
    rw [hV, rounds, Fips204.approximation, Fips204.toVec_sub, ← Fips204.app_toMat, ← Fips204.scale_toPK A, et, eA, ec,
      Fips204.toVec_eq, Fips204.flat_centre, hZ, flat_ofFn, modq_centred]
    rfl
  have ew (k : Fin (6 * 256)) : Fips204.flat (Mldsa.vi ch.w1.val 6) k = (w1 k).val := by
    have hw := hc.high k.divNat k.divNat.2 k.modNat k.modNat.2
    rw [show 256 * k.divNat.val + k.modNat.val = k.val from Nat.div_add_mod _ _, nth_val] at hw
    simp only [Fips204.flat, Fin.getElem_fin, Mldsa.vi, Vector.getElem_ofFn, Mldsa.ri_getElem, hw]
  have eh : Fips204.toVec (Fips204.hintFor Fips204.ml65 (Mldsa.vi ch.w1.val 6) V) = σ.h := by
    rw [g.hint, ← ev]
    funext k
    have := ew k
    simp only [Fips204.flat, Fin.getElem_fin] at this
    simp only [Fips204.hintFor, Fips204.toVec, Fin.getElem_fin, Vector.getElem_zipWith, this]
    refine decide_eq_decide.2 (not_congr ?_)
    rw [show ∀ r, Fips204.highBits Fips204.ml65 r = Fips204.useHint Fips204.ml65 false r from fun r => by
      simp [Fips204.highBits, Fips204.useHint], Fips204.useHint_eq rfl, Nat.cast_inj, (ZMod.val_injective 16).eq_iff]
    (rewrite [highBits_fun]; beta_reduce); rfl
  have eu : Vector.zipWith (Vector.zipWith (Fips204.useHint Fips204.ml65))
      (Fips204.hintFor Fips204.ml65 (Mldsa.vi ch.w1.val 6) V) V = Mldsa.vi ch.w1.val 6 := by
    refine Fips204.flat_ext (funext fun k => ?_)
    rw [ew k, ← congrFun g.back k, ← eh, ← ev]
    simp only [Fips204.flat, Fips204.toVec, Fin.getElem_fin, Vector.getElem_zipWith]
    exact Fips204.useHint_eq rfl _ _
  have e : Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used pk σ.ct Z (Mldsa.vi ch.w1.val 6) =
      some (Fips204.sigEncode Fips204.ml65 σ.ct (Fips204.centre Z) (Fips204.hintFor Fips204.ml65 (Mldsa.vi ch.w1.val 6) V)) := by
    have hz : Fips204.norm (Fips204.centre Z) < Fips204.ml65.gamma1 - Fips204.ml65.beta := by
      rw [Fips204.norm_eq_size, Fips204.flat_centre, hZ, flat_ofFn]; exact g.short
    rw [Fips204.assemble_eq, if_neg (not_le.2 hz), hA, hc', Option.bind_some, Option.bind_some]
    dsimp only
    rw [← hV, if_neg (not_not.2 eu), if_neg (not_lt.2 ?_)]
    rw [← Fips204.weight_toVec, eh]; exact g.few
  rw [e] at h2
  obtain ⟨b, rfl, hb'⟩ := Option.map_eq_some_iff.1 h2
  refine ⟨b, rfl, h1 b rfl, Fips204.Main.assembleSound _ (.inr (.inl rfl)) _ _ _ _ _ _ _ _ hl ?_ (hb' ▸ e)⟩
  rw [g.ct, ← eu, Fips204.w1Encode_toVec, eh, ev, g.back]
  exact Fips204.take_out _ (by decide)
end Refine.Gyre
