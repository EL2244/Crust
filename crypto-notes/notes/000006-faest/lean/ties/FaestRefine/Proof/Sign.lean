import FaestRefine.Proof.SignGives
import FaestRefine.Proof.SignKey
import FaestRefine.Proof.SignVole
import FaestRefine.Proof.SignProve
import FaestRefine.Proof.SignGrind
import FaestRefine.Proof.SignEncode
/-! scheme.rs -/
namespace FaestRefine
open Aeneas Aeneas.Std Aeneas.Std.WP Result Faest Faest.Ctx TfCore faest tf_core tf_core.bits
variable (E : Env) {top} (hcs : E.C.CSComplete top) {sk : keys.SecretKey} {pk : PK E.P} (h : KeyOf E sk.public pk) {k : E.C.Key}
  (hk : Enc sk.k.val k) (valid : E.C.validKey pk k = true)

theorem search_admissible {f left ctr x} (e : search E f left ctr = some x) : E.C.admissible x.1 = true := by
  induction left generalizing ctr with
  | zero => cases e
  | succ n ih =>
    rw [search] at e; split at e
    · cases e; assumption
    · exact ih e

theorem assemble_ok (p mu v ctr) {ch3 : E.C.Key} (a : E.C.admissible ch3 = true) :
    E.C.grindOk ch3 = true ∧ E.C.openingOk (ch3.setWidth _) (assemble E p mu v ch3 ctr).nodes.toList = true :=
  have ⟨hg, hl⟩ := (admissible_iff E.ok ch3).1 a
  ⟨hg, openingOk_pad _ (List.length_map _) hl⟩

theorem unmask_unmask (v mu) (a : Vector K 6) : unmask E v mu (unmask E v mu a) = a := by
  cases v
  · rfl
  · refine Vector.ext fun i hi => ?_
    obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by omega
    all_goals simp [unmask, addMu, GF.add_assoc, GF.add_self, GF.add_zero]

theorem tail_eq {a : Std.Array K 7#usize} {y : Vector K 7} (h : a.val = y.toList) :
    [a.val[1], a.val[2], a.val[3], a.val[4], a.val[5], a.val[6]] = (Vector.ofFn fun j : Fin 6 => y.getD (j + 1) 0).toList := by
  simp only [h]
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by simp at hi; omega
  all_goals simp [Vector.getD]

theorem shaped_leavesOf (iv r) : E.C.Shaped ((leavesOf E iv r).map (·.map (·.2))) := by
  rw [leavesOf, leaves_coms_eq]; exact shaped_range _

include hcs h hk valid

theorem sign_coins_spec (m : Bytes 32#usize) (mu : E.C.Mu) (hm : Enc m.val mu) (c : scheme.Coins) (ivpre : BitVec 128)
    (hc : Enc c.iv_pre.val ivpre) :
    Returns (scheme.SecretKey.sign_with_coins_inner sk m c) (signedWith E k pk mu sk.public.scheme.variant c.root.val ivpre) := by
  have deref {α} (v : alloc.vec.Vec α) : v.deref.val = v.val := by simp [alloc.vec.Vec.deref]
  unfold scheme.SecretKey.sign_with_coins_inner signedWith
  simp only [keys.SecretKey.public_key, keys.SecretKey.secret, bind_tc_ok, h.params]
  obtain ⟨lbl, e, hlbl⟩ := spec_imp_exists (label_for_spec E h m mu hm); simp only [e, bind_tc_ok]; clear e
  generalize labelFor .. = l at hlbl ⊢
  generalize hp : presig E k pk l c.root.val ivpre = p
  unfold presig at hp
  dsimp only at hp
  obtain ⟨iv, e, hiv⟩ := spec_imp_exists (iv_spec E _ _ _ _ hc hlbl); simp only [e, bind_tc_ok]; clear e
  generalize xof .H4 _ _ = v at hiv hp
  obtain ⟨hi, e, hhi⟩ := spec_imp_exists (derive_u_hi_spec E c.root _ _ hiv); simp only [e, bind_tc_ok]; clear e
  obtain ⟨cm, e, ht, h1, h2, h3⟩ := spec_imp_exists (commit_spec E c.root _ _ hiv _ hhi); simp only [e, bind_tc_ok]; clear e
  generalize preOf .. = pre at h1 h2 h3 hp
  obtain ⟨com, e, hcom⟩ := spec_imp_exists (commitment_spec E cm.tree.leaf_commitments.deref _ (shaped_leavesOf E ..) (deref _ ▸ ht.coms))
  simp only [e, bind_tc_ok]; clear e
  obtain ⟨c1, e, hc1⟩ := spec_imp_exists (chall1_spec E _ _ _ _ _ _ _ _ _ _ hlbl hcom h1 h2 hc); simp only [e, bind_tc_ok]; clear e
  generalize xof .H21 _ _ = ch1 at hc1 hp
  obtain ⟨ck, e, hu, hv⟩ := spec_imp_exists (correlation_hash_spec E h3 _ _ hc1); simp only [e, bind_tc_ok]; clear e
  obtain ⟨w, e, hw⟩ := spec_imp_exists (extend_witness_spec E _ _ _ _ hk h.x); simp only [e, bind_tc_ok]; clear e
  obtain ⟨co, e, hco⟩ := spec_imp_exists (coefficients_spec E hcs h valid hw _ _ ((deref _).trans h3.v))
  simp only [e, bind_tc_ok]; clear e
  obtain ⟨d, e, hd⟩ := spec_imp_exists (matrix_xor_spec hw h3.u); simp only [e, bind_tc_ok]; clear e
  replace hd : Rows d #v[E.C.ext pk.x k ^^^ pre.u] := hd.congr fun r hr l _ => by
    obtain rfl : r = 0 := by omega
    exact (BitVec.getLsbD_xor ..).symm
  obtain ⟨c2, e, hc2⟩ := spec_imp_exists (chall2_spec E _ ck _ _ _ _ _ hc1 hu hv hd); simp only [e, bind_tc_ok]; clear e
  generalize xof .H22 _ _ = ch2 at hc2 hp
  obtain ⟨a, e, ha⟩ := spec_imp_exists (respond_spec E _ _ hc2 co.deref pk _ h3 (deref _ ▸ hco)); simp only [e, bind_tc_ok]; clear e
  obtain ⟨lh, e, hlh⟩ := spec_imp_exists (grind_spec E sk.public.scheme.variant _ a _ _ _ hc2 hm); simp only [e, bind_tc_ok]; clear e
  obtain ⟨o, e, ho⟩ := spec_imp_exists hlh; simp only [e, bind_tc_ok]; clear e
  have pa : a.val = p.a.toList := by rw [← hp]; exact ha
  have p2 : p.pub.ch2 = ch2 := by rw [← hp]
  rw [pa, ← p2] at ho
  generalize search .. = found at ho ⊢
  obtain _ | ⟨ctr, c3⟩ := o <;> obtain _ | ⟨ch3, n⟩ := found <;> simp only [] at ho
  · simp only [Option.map, Returns, core.option.Option.expect, Result.ofOption, bind_tc_fail]
  obtain ⟨hn, adm, hch⟩ := ho
  obtain ⟨hg, hok⟩ := assemble_ok E p mu sk.public.scheme.variant n adm
  refine spec_imp_exists ?_
  simp only [core.option.Option.expect, Result.ofOption, bind_tc_ok]
  step as ⟨g, e⟩; step as ⟨g1, e1⟩; step as ⟨g2, e2⟩; step as ⟨g3, e3⟩; step as ⟨g4, e4⟩; step as ⟨g5, e5⟩
  step with tree_open_spec E ht hch as ⟨op, ho1, ho2⟩
  refine signature_to_bytes_spec E h m mu hm (σ := assemble E p mu _ ch3 n) ?_ hg hok
  subst hp
  refine ⟨h1, h2, hu, hd, ?_, ⟨?_, ?_, ?_⟩, hch, hc, hn⟩
  · rw [assemble, unmask_unmask]
    simp only [Array.make, Array.from_val, e, e1, e2, e3, e4, e5]
    exact tail_eq pa
  · rw [ho1]; exact congrArg _ (List.ext_getElem (by simp [tab]) fun i _ _ => by simp [tab, assemble])
  · simpa [assemble] using ((admissible_iff E.ok ch3).1 adm).2
  · rw [ho2, ← List.length_map (fun α => (E.C.fullKeys v c.root.val).getD α 0)]
    exact (pad_take _ (by simpa using ((admissible_iff E.ok ch3).1 adm).2)).symm

theorem sign_spec (msg : Slice U8) (b : Bytes 16#usize) (rho : E.C.Key) (hb : Enc b.val rho) :
    Returns (scheme.SecretKey.sign_with sk msg b) (signed E k pk (bits msg.val) rho sk.public.scheme.variant) := by
  show Returns (scheme.SecretKey.sign_with_inner sk msg b) _
  unfold scheme.SecretKey.sign_with_inner signed
  simp only [keys.SecretKey.public_key, core.hint.black_box, bind_tc_ok]
  obtain ⟨m, e, hm⟩ := spec_imp_exists (mu_spec E h msg); simp only [e, bind_tc_ok]; clear e
  generalize xof .H20 _ _ = mu at hm ⊢
  obtain ⟨ρ, e, hρ⟩ := spec_imp_exists (derive_spec E h hk m mu hm b hb); simp only [e, bind_tc_ok]; clear e
  generalize coins .. = x at hρ ⊢
  obtain ⟨c, e, h1, h2⟩ := spec_imp_exists hρ.1; simp only [e, bind_tc_ok]; clear e
  have := sign_coins_spec E hcs h hk valid m mu hm c _ h2
  rw [h1] at this
  cases hs : signedWith E k pk mu sk.public.scheme.variant x.1 x.2 with
  | none => rw [hs] at this; rw [show scheme.SecretKey.sign_with_coins_inner sk m c = _ from this]; simp only [Returns, bind_tc_fail]
  | some σ =>
    rw [hs] at this
    obtain ⟨v, e, hv⟩ := this
    obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 hs
    obtain ⟨hg, hok⟩ := assemble_ok E _ mu sk.public.scheme.variant y.2 (search_admissible E hy)
    obtain ⟨o, e', rfl⟩ := spec_imp_exists (release_spec E h m mu hm hρ v hv hg hok rfl)
    exact ⟨v, by simp only [e, e', bind_tc_ok]; rfl, hv⟩

end FaestRefine
