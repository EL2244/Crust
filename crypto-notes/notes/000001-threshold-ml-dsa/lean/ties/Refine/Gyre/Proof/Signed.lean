import Refine.Gyre.Proof.Finish
import Common.Tools.Encoding
/-! # From the response to the bytes of the signature -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common gyre Rust
open _root_.Gyre.Circuit (nth matAct nth_lt nth_val pack unpack)
open Mldsa (Poly AllRed Red vq rq fv)
variable {key : finish.Key} {rho : Rho} {t : Vec 6 Fq} {ch : finish.Challenge} {mu : Bytes} {w1 : Vec 6 (ZMod 16)}
  {f : ℕ → Fq} {n : ℕ}

theorem vq_cells {z : List Poly} {zv : Vec 5 Fq} (hl : 5 ≤ z.length) (hz : ∀ c < 1280, Is (cellOf z c) (nth zv c)) :
    AllRed z 5 ∧ vq z 5 = .ofFn fun i => .ofFn fun j => zv (finProdFinEquiv (i, j)) := by
  obtain ⟨h1, h2⟩ := red_of_cells (n := 5) hl hz
  refine ⟨h1, Fips204.flat_ext (h2.trans (funext fun c => ?_))⟩
  simp only [Fips204.flat, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Fips204.Ntt.pair_div_mod, nth_val]
theorem flat_ofFn {α : Type} {k : ℕ} (v : Vec k α) :
    Fips204.flat (Vector.ofFn fun i => Vector.ofFn fun j => v (finProdFinEquiv (i, j))) = v := by
  funext c
  simp only [Fips204.flat, Fin.getElem_fin, Vector.getElem_ofFn, Fin.eta, Fips204.Ntt.pair_div_mod]
theorem KeyIs.parts (hk : KeyIs key rho t) : ∃ A : Vector (Vector Fips204.Rq 5) 6,
    Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (Fips204.pkDecode Fips204.ml65 (bytes key.encoded.val)).1 = some A ∧
    Fips204.toMat A = E rho ∧ (Fips204.toPK (bytes key.encoded.val) A).t1 = high t := by
  obtain ⟨_, _, pk, ⟨set, a, t1, tr⟩, _⟩ := key
  obtain rfl : set = .MlDsa65 := hk.set
  obtain ⟨hl, ⟨A, hA, hm⟩, -⟩ := hk.stock
  have hl' : (bytes pk.val).length = 1952 := (show _ = Fips204.ml65.pkLen from hl).trans (by decide)
  exact ⟨A, hA, (matrixOf_eq hm).symm.trans hk.matrix, (PK.encode_inj ((Fips204.encode_toPK hl' A).trans hk.encoded)).2⟩
attribute [local irreducible] highBits Mat.app scale in
theorem sig_hint (A : Mat) (t : Vec 6 Fq) (ct : Bytes) (c : Fin 256 → ℤ) (v : Gyre.Online.View) (m : Vec 5 ℤ) :
    (Gyre.Online.signature A t ct c v m).h =
      fun k => decide (highBits (A.app (Gyre.Online.signature A t ct c v m).z - scale c (scaleUp (high t))) k ≠ v.1 k) :=
  funext fun _ => decide_eq_decide.2 Iff.rfl
/-- What Assemble gives on the model's values is the encoding of the model's signature. -/
theorem assemble_encode (hk : KeyIs key rho t) (hc : ChallengeIs ch mu w1) (v : Gyre.Online.View) (hv : v.1 = w1) (m : Vec 5 ℤ)
    {b : Bytes} (e : Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used (bytes key.encoded.val) (ctOf mu w1)
      (.ofFn fun i => .ofFn fun j => (Gyre.Online.signature (E rho) t (ctOf mu w1) (cOf mu w1) v m).z (finProdFinEquiv (i, j)))
      (Mldsa.vi ch.w1.val 6) = some b) : b = encode (Gyre.Online.signature (E rho) t (ctOf mu w1) (cOf mu w1) v m) := by
  obtain ⟨A, hA', eA, et⟩ := hk.parts
  generalize bytes key.encoded.val = pk at *
  generalize hσ : Gyre.Online.signature (E rho) t (ctOf mu w1) (cOf mu w1) v m = σ at e ⊢
  have h1 : σ.ct = ctOf mu w1 := by rw [← hσ]; rfl
  have h2 : σ.h = fun k => decide (highBits ((E rho).app σ.z - scale (cOf mu w1) (scaleUp (high t))) k ≠ w1 k) := by
    rw [← hσ, ← hv]; exact sig_hint ..
  set Z : Vector Fips204.Rq 5 := .ofFn fun i => .ofFn fun j => σ.z (finProdFinEquiv (i, j)) with hZ
  rw [Fips204.assemble_eq] at e
  dsimp only at e
  rw [hA', Option.bind_some] at e
  split_ifs at e
  obtain ⟨c, hc', e⟩ := Option.bind_eq_some_iff.1 e
  have ec : cOf mu w1 = c.get := Fips204.ball_out (b := Mldsa.used) (by decide) hc'
  split_ifs at e
  obtain rfl := Option.some.inj e
  have ev : Fips204.toVec (Fips204.approximation Fips204.ml65 A (Fips204.centre Z) c
      (Fips204.pkDecode Fips204.ml65 pk).2) = (E rho).app σ.z - scale (cOf mu w1) (scaleUp (high t)) := by
    rw [Fips204.approximation, Fips204.toVec_sub, ← Fips204.app_toMat, ← Fips204.scale_toPK A, et, eA, ec, Fips204.toVec_eq,
      Fips204.flat_centre, hZ, flat_ofFn, modq_centred]
    rfl
  rw [encode, h1]
  congr 1
  · refine Fips204.flat_ext ?_
    rw [Fips204.flat_centre, hZ, flat_ofFn, flat_ofFn (centred σ.z)]
  · refine Fips204.flat_ext ?_
    rw [flat_ofFn σ.h, h2, ← ev]
    funext k
    have hw := hc.high k.divNat k.divNat.2 k.modNat k.modNat.2
    rw [show 256 * k.divNat.val + k.modNat.val = k.val from Nat.div_add_mod _ _, nth_val] at hw
    simp only [Fips204.flat, Fips204.hintFor, Fin.getElem_fin, Vector.getElem_zipWith, Mldsa.vi, Vector.getElem_ofFn,
      Mldsa.ri_getElem, hw, highBits_form, Fips204.toVec]
    refine decide_eq_decide.2 (not_congr ?_)
    rw [show ∀ r, Fips204.highBits Fips204.ml65 r = Fips204.useHint Fips204.ml65 false r from fun r => by
      simp [Fips204.highBits, Fips204.useHint], Fips204.useHint_eq rfl, Nat.cast_inj, (ZMod.val_injective 16).eq_iff]
theorem signed_tail (hk : KeyIs key rho t) (hc : ChallengeIs ch mu w1) (z : Array Poly 5#usize) {zv : Vec 5 Fq}
    (hz : ∀ c < 1280, Is (cellOf z.val c) (nth zv c)) (v : Gyre.Online.View) (hv : v.1 = w1) (m : Vec 5 ℤ)
    (hm : (Gyre.Online.signature (E rho) t (ctOf mu w1) (cOf mu w1) v m).z = zv) :
    (do let sig ← alloc.vec.from_elem core.clone.CloneU8 0#u8 finish.SIG_BYTES
        let s ← lift (Array.to_slice ch.hash)
        let s1 ← lift (Array.to_slice z)
        let s2 ← lift (Array.to_slice ch.w1)
        let (s3, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut sig)
        let (b, s4) ← mldsa.verify.PublicKey.assemble key.stock s s1 s2 s3
        if b then let sig1 := deref_mut_back s4
                  ok (some sig1)
        else ok none) ⦃ Signed key ch (Gyre.Online.signature (E rho) t (ctOf mu w1) (cOf mu w1) v m) ⦄ := by
  have h3 : finish.SIG_BYTES.val = 3309 := by unfold finish.SIG_BYTES; rfl
  obtain ⟨z0, z1⟩ := vq_cells z.property.ge hz
  have key' := fun b => assemble_encode (b := b) hk hc v hv m
  have h1 : (Gyre.Online.signature (E rho) t (ctOf mu w1) (cOf mu w1) v m).ct = ctOf mu w1 := rfl
  generalize Gyre.Online.signature (E rho) t (ctOf mu w1) (cOf mu w1) v m = σ at *
  subst hm
  obtain ⟨_, _, pk, ⟨set, a, t1, tr⟩, _⟩ := key
  obtain rfl : set = .MlDsa65 := hk.set
  step as ⟨sig, es, el⟩
  step as ⟨s, e0⟩
  step as ⟨s1, e1⟩
  step as ⟨s2, e2⟩
  have v0 : s.val = ch.hash.val := by rw [e0]; simp
  have v1 : s1.val = z.val := by rw [e1]; simp
  have v2 : s2.val = ch.w1.val := by rw [e2]; simp
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  refine spec_bind (Mldsa.assemble_spec _ s s1 s2 _ hk.stock (by rw [v1]; exact z0) (by rw [v2]; exact ch.w1.property.ge)) ?_
  rintro ⟨b, r⟩ ⟨a1, -, a3⟩
  have eh : (bytes s.val).take ((Mldsa.par .MlDsa65).lambda / 4) = ctOf mu w1 := by rw [v0]; exact hc.hash
  have ez : vq s1.val 5 = _ := v1 ▸ z1
  simp only [eh, v2] at a1 a3
  unfold Signed
  rw [h1]
  generalize hs : Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used _ _ _ _ = out at key' ⊢
  have e4 : Fips204.assemble (Mldsa.par .MlDsa65) Fips204.real Mldsa.used (bytes pk.val) (ctOf mu w1)
      (vq s1.val (Mldsa.par .MlDsa65).l) (Mldsa.vi ch.w1.val (Mldsa.par .MlDsa65).k) = out := by rw [← hs, ← ez]; rfl
  rw [e4] at a1 a3
  cases b with
  | true =>
    refine (spec_ok _).2 ⟨fun x hx => ?_, (a3 rfl).symm⟩
    obtain rfl := Option.some.inj hx
    exact key' _ (a3 rfl)
  | false =>
    refine (spec_ok _).2 ⟨fun x hx => (by cases hx), ?_⟩
    cases out with
    | none => rfl
    | some y => exact absurd (a1.2 ⟨by rw [v0, ch.hash.property]; decide, el.trans h3, rfl⟩) (by simp)
end Refine.Gyre
