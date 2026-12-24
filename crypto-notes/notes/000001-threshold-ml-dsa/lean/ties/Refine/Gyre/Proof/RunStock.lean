import Refine.Gyre.Proof.Good
import Refine.Gyre.Statement.Coordinator
import Gyre.Party.Proof.HonestClear
/-! # The signature of an accepted attempt assembles, and passes Verify of FIPS 204 -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Common gyre Rust Classical
open _root_.Gyre
open _root_.Gyre.Circuit (keyPrepare keyFinish)
variable {t : Vec 6 Fq} {mu : Bytes} {σ : Sig} {w1 : Vec 6 (ZMod 16)} {key : finish.Key} {rho : Rho}

attribute [local irreducible] highBits Mat.app scale sampleInBall take w1Encode in
theorem Good.assembles (g : Good (E rho) t mu w1 σ) (hk : KeyIs key rho t)
    (hb : (Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used σ.ct).isSome) : ∃ b ∈ assemble (PK.of (rho, E rho) t).encode σ.ct σ.z w1,
      Fips204.verifyMu Fips204.ml65 Fips204.real Mldsa.used (PK.of (rho, E rho) t).encode mu b = some true := by
  obtain ⟨A, hA, eA, et⟩ := hk.parts
  have hl : (bytes key.encoded.val).length = Fips204.ml65.pkLen := by have := hk.stock.1; rwa [hk.set] at this
  rw [← hk.encoded]
  unfold assemble
  generalize bytes key.encoded.val = pk at *
  obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.1 hb
  have ec : sampleInBall (H σ.ct) = c.get := Fips204.ball_out (b := Mldsa.used) (by decide) hc'
  set Z : Vector Fips204.Rq 5 := .ofFn fun i => .ofFn fun j => σ.z (finProdFinEquiv (i, j)) with hZ
  set W : Vector Fips204.R 6 := .ofFn fun i => .ofFn fun j => ((w1 (finProdFinEquiv (i, j))).val : ℤ) with hW
  set V := Fips204.approximation Fips204.ml65 A (Fips204.centre Z) c (Fips204.pkDecode Fips204.ml65 pk).2 with hV
  have ev : Fips204.toVec V = rounds (E rho) t σ := by
    rw [hV, rounds, Fips204.approximation, Fips204.toVec_sub, ← Fips204.app_toMat, ← Fips204.scale_toPK A, et, eA, ec,
      Fips204.toVec_eq, Fips204.flat_centre, hZ, flat_ofFn, modq_centred]
    rfl
  have ew (k : Fin (6 * 256)) : Fips204.flat W k = (w1 k).val := by rw [hW, flat_ofFn (fun k => ((w1 k).val : ℤ))]
  have eh : Fips204.toVec (Fips204.hintFor Fips204.ml65 W V) = σ.h := by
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
      (Fips204.hintFor Fips204.ml65 W V) V = W := by
    refine Fips204.flat_ext (funext fun k => ?_)
    rw [ew k, ← congrFun g.back k, ← eh, ← ev]
    simp only [Fips204.flat, Fips204.toVec, Fin.getElem_fin, Vector.getElem_zipWith]
    exact Fips204.useHint_eq rfl _ _
  have e : Fips204.assemble Fips204.ml65 Fips204.real Mldsa.used pk σ.ct Z W =
      some (Fips204.sigEncode Fips204.ml65 σ.ct (Fips204.centre Z) (Fips204.hintFor Fips204.ml65 W V)) := by
    have hz : Fips204.norm (Fips204.centre Z) < Fips204.ml65.gamma1 - Fips204.ml65.beta := by
      rw [Fips204.norm_eq_size, Fips204.flat_centre, hZ, flat_ofFn]; exact g.short
    rw [Fips204.assemble_eq, if_neg (not_le.2 hz), hA, hc', Option.bind_some, Option.bind_some]
    dsimp only
    rw [← hV, if_neg (not_not.2 eu), if_neg (not_lt.2 ?_)]
    rw [← Fips204.weight_toVec, eh]; exact g.few
  refine ⟨_, e, Fips204.Main.assembleSound _ (.inr (.inl rfl)) _ _ _ _ _ _ _ _ hl ?_ e⟩
  rw [g.ct, ← eu, Fips204.w1Encode_toVec, eh, ev, g.back]
  exact Fips204.take_out _ (by decide)
/-- The first opening gives the high bits. -/
theorem first_high {d e : Vec 6 Fq} (he : e = fun k => (((w1 k + (d k).val - 1).val + 1 : ℕ) : Fq)) :
    (fun j : Fin (6 * 256) => (Circuit.unpack 5 16 (((List.range 308).map (Circuit.pack 5 16 (e - 1))).getD · 0) j : ℕ) + 1 -
      (((List.ofFn d).getD j 0).val : ZMod 16)) = w1 := by
  have he' : e - 1 = fun k => (((w1 k + (d k).val - 1).val : ℕ) : Fq) := by
    funext k; simp only [he, Pi.sub_apply, Pi.one_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  funext k
  have := Circuit.unpack_pack (len := 308) (m := 5) (base := 16) (by norm_num) (by norm_num) (by norm_num [q])
    (fun k => (w1 k + (d k).val - 1).val) (fun k => ZMod.val_lt _) k (by omega) 0
  rw [he', show (fun x => ((List.range 308).map (Circuit.pack 5 16 fun k => (((w1 k + (d k).val - 1).val : ℕ) : Fq))).getD x 0) =
    Circuit.seen 0 0 308 (Circuit.pack 5 16 fun k => (((w1 k + (d k).val - 1).val : ℕ) : Fq)) from rfl, this, ZMod.natCast_zmod_val,
    congrFun (Engine.getD_ofFn d) k]
  ring
theorem head_opens {α : Type} (n : ℕ) (v : ℕ → Fq) (k : (ℕ → Fq) → Circuit.Circ Fq α) :
    (Circuit.opens 0 0 n v >>= k).run.1.headD [] = (List.range n).map v := rfl
theorem head_both {α β : Type} (n : ℕ) (v : ℕ → Fq) (k : (ℕ → Fq) → Circuit.Circ Fq α) (k' : (ℕ → Fq) → Circuit.Circ Fq β) (l) :
    ((Circuit.opens 0 0 n v >>= k).run.1 ++ l).headD [] = (Circuit.opens 0 0 n v >>= k').run.1.headD [] := rfl
theorem head_gyre (A t s1) (r : Circuit.Ready Fq) (mu) :
    (Circuit.finish H A t s1 r mu).run.1.headD [] = (List.range 308).map (Circuit.pack 5 16 (r.e - 1)) := by
  unfold Circuit.finish; exact head_opens ..
theorem head_band (A t s1) (r : Band.Circuit.Ready Fq) (mu) :
    (Band.Engine.atLeast 3 (Band.Circuit.finish H A t s1 r mu)).run.1.headD [] = (List.range 308).map (Circuit.pack 5 16 (r.e - 1)) := by
  rw [Band.Engine.atLeast_run, ← head_opens (α := Unit) 308 _ fun _ => .ret ()]
  unfold Band.Circuit.finish; exact head_both ..
attribute [local irreducible] Circuit.prepare Band.Circuit.prepare keyPrepare keyFinish Circuit.finish Band.Circuit.finish
  Circuit.Circ.run List.ofFn Circuit.outcome Band.Circuit.outcome Band.Engine.atLeast
theorem signed_verifies (x : Party.Task) {g : Party.Sharing} (hk : KeyIs key g.rho g.t) {κ k} (h1 : (keyPrepare κ).run.2 = some k)
    (h2 : (keyFinish E k).run.2 = (g.rho, g.t)) {τ r} (hr : (x.suite.prepare (E g.rho) τ).run.2 = some r) {M}
    (h : Party.signed H E x.suite g k.s1 M r = some (σ, w1))
    (hb : (Fips204.sampleInBall Fips204.ml65 Fips204.real Mldsa.used σ.ct).isSome) :
    ∃ b ∈ assemble (PK.of (g.rho, E g.rho) g.t).encode σ.ct σ.z w1,
      Fips204.verifyInternal Fips204.ml65 Fips204.real Mldsa.used (PK.of (g.rho, E g.rho) g.t).encode M b = some true := by
  obtain ⟨k₀, rfl⟩ := Circuit.material_of Circuit.Main.generates h1
  rw [Circuit.Main.generates.2 E k₀] at h2
  obtain ⟨rho, t, nm⟩ := g
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h2
  have short : Online.Short k₀.key := Circuit.size_key k₀
  unfold Fips204.verifyInternal
  rw [← Fips204.take_out _ (by decide), ← Fips204.take_out _ (by decide)]
  refine Good.assembles ?_ hk hb
  obtain ⟨σ', e1, e2⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e2
  refine Party.suite_ind (P := fun Γ => ∀ τ r, (Γ.prepare (E k₀.2.2) τ).run.2 = some r → ∀ mu,
    (Γ.finish H (E k₀.2.2) (image (E k₀.2.2) k₀.key) k₀.material.s1 r mu).run.2 = some σ' → Good (E k₀.2.2) (image (E k₀.2.2) k₀.key) mu
      (fun j => (Circuit.unpack 5 16 (((Γ.finish H (E k₀.2.2) (image (E k₀.2.2) k₀.key) k₀.material.s1 r mu).run.1.headD []).getD · 0) j : ℕ) +
        1 - ((Γ.pub r).getD j 0).val) σ') x (fun _ τ r hr mu e => ?_) (fun _ τ r hr mu e => ?_) τ r hr _ e1
  all_goals clear h e1 e2
  · obtain ⟨δ, d, rfl⟩ := Band.Circuit.ready_of Band.Circuit.Main.prepares hr
    have e := Party.gives_atLeast e
    have := good_wide short δ ((Prod.ext_iff.1 (Band.Circuit.finish_run H _ k₀.key d _ δ)).2.symm.trans e)
    erw [head_band, first_high rfl]; exact this
  · obtain ⟨δ, d, rfl⟩ := Circuit.ready_of Circuit.Main.prepares hr
    have := good_short short δ ((Prod.ext_iff.1 (Circuit.finish_run H _ k₀.key d _ δ)).2.symm.trans e)
    erw [head_gyre, first_high rfl]; exact this
end Refine.Gyre
