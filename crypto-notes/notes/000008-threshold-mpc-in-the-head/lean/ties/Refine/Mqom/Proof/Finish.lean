import Refine.Mqom.Proof.Presign
import Refine.Mqom.Proof.Challenge
/-! The second step of signing -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

theorem length_phi (ch : (scheme P).Ch) (x) : ((scheme P).phi (some ch) x).length = P.tau * P.ell := by
  simp [Scheme.phi, scheme, rows]

/-- The opened nodes give the commitments of the open leaves again. -/
theorem coms_preFrom (f : Fns P) (pk w salt roots n) (i : Indices P) (e : Fin P.tau) :
    let q := ev f (preFrom pk w salt roots)
    q.1.coms[e] = (ev f (leavesWith q.1.salt e i[e].toNat
      (ev f (openedNodes q.1.salt i ((scheme P).phi (some (n, i)) q.2.2)))[e] ⟨0, q.1.coms[e].get i[e].toNat, 0, 0⟩)).map (·.com) := by
  intro q
  obtain ⟨z, c, θw, θv, hq⟩ : ∃ z c θw θv, q = ev f (preWith pk w salt i z c θw θv) :=
    ⟨_, _, _, _, preFrom_eq _ pk w salt i roots⟩
  rw [hq, ev_preWith]
  have := release_forestWith f w salt i z n
  rw [Forest.release] at this
  simp only [this, assemble, openedNodes_released, linesWith, lineWith, ev_line, Fin.getElem_fin, Vector.getElem_map,
    Vector.getElem_ofFn, Tree.get_map, get_leavesWith, map_leavesWith, get_opened, Option.elim_none]

variable {pk : PK P} {w : Vector K 2} {salt : K} {roots : Vector K P.tau}

theorem encode_preFrom {q : (scheme P).Presig} (hq : ev (fns P D) (preFrom pk w salt roots) = q) {s hidden id c ch}
    {y : Slice K} (hs : PublicOf s q.1) (ha : hidden.val = q.2.1.toList)
    (hch : ev (fns P D) (sampleChallenge (dig id)) = some ch) (hc : ChallengeOf id (some c) (some ch : Option (scheme P).Ch))
    (hy : y.val = (scheme P).phi (some ch) q.2.2) : s.encode hidden c y ⦃ b =>
      ∃ σ, ev (fns P D) (encode q.1 q.2.1 (dig id) y.val) = some σ ∧ bits b.val = σ.bits ⦄ := by
  obtain ⟨n, i⟩ := ch
  subst hq
  refine spec_mono (encode_spec (D := D) hs ha hc (by rw [hy, length_phi]) fun e => ?_) fun b hb => ⟨_, ?_, hb⟩
  · rw [hy]; exact coms_preFrom ..
  · simp only [encode, ev_bind, hch, ev_pure]

theorem encode_none {f : Fns P} {id} (h : ev f (sampleChallenge id) = none) (pub a y) : ev f (encode pub a id y) = none := by
  simp only [encode, ev_bind, h, ev_pure]

theorem finish_inner_spec {q : (scheme P).Presig} (hq : ev (fns P D) (preFrom pk w salt roots) = q) {s}
    (hs : PresigOf s q) (μ : Digest) : s.finish_inner μ ⦃ b =>
      b.map (bits ·.val) = (ev (standard P D) ((scheme P).fin q (bits μ.val))).map Signature.bits ⦄ := by
  unfold presignature.Presignature.finish_inner
  step with signature_id_spec (D := D) hs.public.prefix hs.hidden as ⟨id, hid⟩
  step with find_spec (D := D) hs.public.params as ⟨o, ho⟩
  rw [ev_fin, ← hid]
  generalize hch : ev (fns P D) (sampleChallenge (dig id)) = ch at ho ⊢
  match o, ch, ho with
  | none, none, _ => rw [encode_none hch]; simp
  | some c, some ch, hc =>
    step with select_spec hs.public.params (ch := ch) (x := q.2.2) (by rw [deref_val, hc.2.2]) (by rw [deref_val]; exact hs.table)
      as ⟨y, hy⟩
    step with encode_preFrom hq hs.public hs.hidden hch hc (y := y.deref) (by rw [deref_val, hy]) as ⟨b, σ, h1, h2⟩
    rw [deref_val, hy] at h1
    simp [h1, h2]

end Refine.Mqom
