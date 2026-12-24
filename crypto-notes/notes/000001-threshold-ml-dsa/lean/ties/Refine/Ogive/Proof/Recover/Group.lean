import Refine.Ogive.Proof.Recover.Base
import Refine.Ogive.Proof.Bytes.Lists
import Refine.Ogive.Proof.Sets.Parts
import Refine.Ogive.Proof.Nonce
import Refine.Ogive.Proof.Score
import Refine.AllLive.Proof.Dealer
import Refine.AllLive.Proof.Steer
import Refine.Rime.Proof.CombineModel
/-! # ExpandA and Group::new -/
noncomputable section
namespace Refine.Ogive
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar ogive
open Common hiding fixed part
open Fips204 (part ml65 real)
open Rime (ascii)
open Refine.Mldsa (Poly SignedPoly IsMatrix AllRed Red rq vq si used)
open AllLive.Tie (word fqs)
open Rime.Tie (vz fill_list slice_index vec_index)
variable [X : ogive.Ext] {φ : Fns}

theorem matrix_full (rho) : group.matrix rho ⦃ r => match Fips204.expandA ml65 real used (bytes rho.val) with
    | some B => ∃ a, r = .Ok a ∧ IsMatrix a B | none => r = .Err .Nobody ⦄ := by
  unfold group.matrix
  refine spec_bind (Mldsa.try_expand_a_spec .MlDsa65 rho) ?_
  rintro ⟨a, good⟩ ⟨-, h1, h2⟩
  change good = true ↔ (Fips204.expandA ml65 real used (bytes rho.val)).isSome at h1
  change ∀ A ∈ Fips204.expandA ml65 real used (bytes rho.val), IsMatrix a A at h2
  show (if good = true then _ else _) ⦃ _ ⦄
  generalize Fips204.expandA ml65 real used (bytes rho.val) = o at h1 h2
  cases o with
  | none => rw [if_neg (by simpa using h1)]; exact (spec_ok _).2 rfl
  | some B => rw [if_pos (by simpa using h1)]; exact (spec_ok _).2 ⟨a, rfl, h2 B rfl⟩
theorem matrix_spec (rho) : group.matrix rho ⦃ r => Gave IsMat r (matrix (bytes rho.val)) ⦄ := by
  refine spec_mono (matrix_full rho) fun r h => ?_
  unfold matrix
  generalize Fips204.expandA ml65 real used (bytes rho.val) = o at h
  cases o with
  | none => rw [h]; rfl
  | some B => obtain ⟨a, rfl, h⟩ := h; exact ⟨B, h, rfl⟩

namespace Sums
theorem fqs_at (v : List Poly) (i : Fin (6 * 256)) : fqs 6 v i = (rq v[i.val / 256]!)[i.val % 256] := by
  simp only [rq, Vector.getElem_ofFn]; rfl
theorem add_image (images : Slice (alloc.vec.Vec Poly)) (t : alloc.vec.Vec Poly) (a : Usize) (ha : a.val < images.val.length) {x y}
    (ht : IsImage t.val x) (hy : IsImage (images.val[a.val]!).val y) :
    group.public_key_loop0_loop0 ⟨0#usize, params.K2⟩ images t a ⦃ r => IsImage r.val (x + y) ⦄ := by
  have K : params.K2.val = 6 := consts.1
  obtain ⟨l1, r1, rfl⟩ := ht
  obtain ⟨l2, r2, rfl⟩ := hy
  unfold group.public_key_loop0_loop0
  refine spec_mono (fill_list (·.val) _ (fun l (u : Poly) => Red u ∧
    rq u = Vector.zipWith (· + ·) (rq t.val[l]!) (rq (images.val[a.val]!).val[l]!)) _ _ t (by simp) (by simp [K, l1]) ?_ ?_) ?_
  · intro l it it' s _ hl e hs _ rest
    have hl : l.val < 6 := by omega
    unfold group.public_key_loop0_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨u, back, hu, hback⟩
    have eu : u = t.val[l.val]! := by rw [← rest _ (.inr le_rfl), hu, getElem!_pos]
    refine spec_bind (slice_index images a ha) fun v hv => ?_
    subst hv
    refine spec_bind (vec_index _ l (by omega)) fun w hw => ?_
    refine spec_bind (Mldsa.add_assign_spec u w (eu ▸ r1.2 _ hl) (hw ▸ r2.2 _ hl)) fun z hz => (spec_ok _).2 ?_
    exact ⟨back z, z, hz.1, by rw [← eu, ← hw]; exact hz.2, by rw [hback]; simp, rfl⟩
  · intro it it' s e
    simp [group.public_key_loop0_loop0.body, e]
  · rintro r ⟨hl, h, -⟩
    refine ⟨hl.trans l1, ⟨by omega, fun i hi => (h i (by simp) (by omega)).1⟩, funext fun i => ?_⟩
    have := i.isLt
    rw [Pi.add_apply, fqs_at, fqs_at, fqs_at, (h _ (by simp) (by omega)).2, Vector.getElem_zipWith]
theorem add_images (images : Slice (alloc.vec.Vec Poly)) (t : alloc.vec.Vec Poly) {l : List (Vec 6 Fq)}
    (ht : IsImage t.val 0) (h : List.Forall₂ (fun v w => IsImage v.val w) images.val l) :
    group.public_key_loop0 ⟨0#usize, images.len⟩ images t ⦃ r => IsImage r.val l.sum ⦄ := by
  have len := h.length_eq
  unfold group.public_key_loop0
  refine index_loop _ (fun k (u : alloc.vec.Vec Poly) => IsImage u.val (l.take k).sum) _ _ _ _ (by simp) (by simpa using ht) ?_ ?_
  · intro i it it' u hi e hu
    have hi : i.val < images.val.length := by simpa using hi
    unfold group.public_key_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (add_image images u i hi hu (Tools.rel_get h (by omega))) fun r hr => (spec_ok _).2 ⟨r, rfl, ?_⟩
    rwa [List.sum_take_succ _ _ (by omega), ← getElem!_pos l i.val (by omega)]
  · intro it it' u e hu
    unfold group.public_key_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨u, rfl, by rwa [List.take_of_length_le (by simp; omega)] at hu⟩
theorem low_parts (t : alloc.vec.Vec Poly) {x} (ht : IsImage t.val x) :
    group.public_key_loop1 ⟨0#usize, params.K2⟩ t (alloc.vec.Vec.new SignedPoly) ⦃ r => r.val.length = 6 ∧ vz 6 r.val = low x ⦄ := by
  have K : params.K2.val = 6 := consts.1
  have := usize_big
  obtain ⟨l1, r1, rfl⟩ := ht
  unfold group.public_key_loop1
  refine index_loop _ (fun k (u : alloc.vec.Vec SignedPoly) => u.val.length = k ∧
    ∀ l < k, si u.val[l]! = (rq t.val[l]!).map fun r => (Fips204.power2Round r).2) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' u hi e ⟨h1, h2⟩
    unfold group.public_key_loop1.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec_bind (vec_index t i (by omega)) fun a ha => spec_bind (Mldsa.power2rounds_spec a (ha ▸ r1.2 _ (by omega))) ?_
    rintro ⟨b, c⟩ ⟨-, -, -, hc⟩
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (alloc.vec.Vec.push_spec u c (by scalar_tac)) fun v hv => (spec_ok _).2 ⟨v, rfl, by simp [hv, h1], fun l hl => ?_⟩
    rw [hv, List.getElem!_eq_getElem?_getD, List.getElem?_append]
    split
    · rw [← List.getElem!_eq_getElem?_getD]; exact h2 l (by omega)
    · rw [show l = i.val by omega, h1, Nat.sub_self, ← ha]; exact hc
  · rintro it it' u e ⟨h1, h2⟩
    unfold group.public_key_loop1.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨u, rfl, by omega, funext fun i => ?_⟩
    have := i.isLt
    have k := congrArg (·[i.val % 256]'(Nat.mod_lt _ (by decide))) (h2 (i.val / 256) (by omega))
    simp only [si, Vector.getElem_ofFn, Vector.getElem_map] at k
    have e2 (x : Fq) : (Fips204.power2Round x).2 = modpm x.val 8192 := by
      simp only [Fips204.power2Round, Fips204.d]; norm_num
    rw [e2, ← fqs_at] at k
    simp only [vz, Rime.Tie.coef, Rime.Tie.co1, low_form]
    exact k
theorem public_key_spec (rho : Array U8 32#usize) (images : Slice (alloc.vec.Vec Poly)) {l : List (Vec 6 Fq)} (A : Mat)
    (h : List.Forall₂ (fun v w => IsImage v.val w) images.val l) : group.public_key rho images ⦃ pk t0 =>
      Same pk (PK.of (fix 32 (bytes rho.val), A) l.sum).encode ∧ t0.val.length = 6 ∧ vz 6 t0.val = low l.sum ⦄ := by
  have K : params.K2.val = 6 := consts.1
  unfold group.public_key
  refine spec_bind (AllLive.Tie.copies_spec _ (fun _ => rfl) _ _) fun z hz => ?_
  have zero : IsImage z.val 0 := by
    have g (i : ℕ) (hi : i < 6) : z.val[i]! = Array.repeat 256#usize 0#u32 := by rw [hz, AllLive.Tie.replicate_get _ _ _ (by omega)]
    have g' (j : ℕ) (hj : j < 256) : (Array.repeat 256#usize 0#u32).val[j]! = 0#u32 := by
      rw [Array.repeat_val, AllLive.Tie.replicate_get _ _ _ (by simpa using hj)]
    refine ⟨by simp [hz, K], ⟨by simp [hz, K], fun i hi j hj => by rw [g i hi, g' j hj]; decide⟩, funext fun i => ?_⟩
    have := i.isLt
    simp only [fqs, word, g _ (show i.val / 256 < 6 by omega), g' _ (Nat.mod_lt _ (by decide))]; rfl
  refine spec_bind (Mldsa.pk_len_spec _) fun n hn => spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun pk ⟨_, lp⟩ => ?_
  replace lp : pk.val.length = 1952 := (show pk.val.length = n.val from lp).trans (hn.trans (by decide))
  refine spec_bind (add_images images z zero h) fun t ht => spec_bind (low_parts t ht) fun t0 h0 => ?_
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (Mldsa.split_public_spec .MlDsa65 rho t.slice pk.slice ht.2.1 (by rw [slice_val, lp]; decide)) ?_
  rintro ⟨u, w⟩ ⟨-, -, -, k, -⟩
  refine (spec_ok _).2 ⟨?_, h0⟩
  have e := AllLive.Tie.pkEncode_high (fix 32 (bytes rho.val)) A (vq t.val 6)
  rw [ofFn_fix 32 _ (by simp), AllLive.Tie.toVec_vq, ht.2.2] at e
  change bytes w.val = List.take 0 _ ++ Fips204.pkEncode ml65 (bytes rho.val) ((vq t.val 6).map _) ++
    List.drop (0 + (Fips204.pkEncode ml65 (bytes rho.val) ((vq t.val 6).map _)).length) _ at k
  rw [e, PK.length_encode, List.drop_of_length_le (by simp [lp])] at k
  rw [List.take_zero, List.nil_append, List.append_nil] at k
  generalize (PK.of _ _).encode = y at k ⊢
  exact k
end Sums

theorem tr_eq (g : Group) : Fips204.real.h g.pk 64 = g.tr := by
  rw [Group.tr]
  generalize g.pk = y
  revert y
  as_aux_lemma => exact fun _ => rfl
theorem group_new_spec (hX : Computes φ) {x τ} (h : IsTerms x τ) (did gid : Array U8 64#usize) (rho : Array U8 32#usize)
    (sid : Array U8 64#usize) (ids images) {ids' : List Bytes} {images' : List (Vec 6 Fq)}
    (hi : Sames ids ids' ∧ ids'.map List.length = τ.parties.map τ.idsLen)
    (hm : List.Forall₂ (fun v w => IsImage v.val w) images.val images' ∧ images'.length = τ.blocks.length) :
    group.Group.new x did gid rho sid ids images ⦃ r => Gave IsGroup r ((matrix (bytes rho.val)).map fun A =>
      ⟨τ, bytes did.val, bytes gid.val, bytes rho.val, bytes sid.val, ids', images', A⟩) ⦄ := by
  unfold group.Group.new matrix
  refine spec_bind (matrix_full rho) fun r hr => ?_
  cases eA : Fips204.expandA ml65 real used (bytes rho.val) with
  | none =>
    rw [eA] at hr; subst hr
    simp only [branch_err, bind_tc_ok, residual_err]
    exact (spec_ok _).2 rfl
  | some B =>
  rw [eA] at hr
  obtain ⟨a, rfl, ha⟩ := hr
  simp only [branch_ok, bind_tc_ok]
  set g : Group := ⟨τ, bytes did.val, bytes gid.val, bytes rho.val, bytes sid.val, ids', images', Fips204.toMat B⟩
  refine spec_bind (Sums.public_key_spec rho _ (Fips204.toMat B) (by rw [deref_val]; exact hm.1)) ?_
  rintro ⟨pk, t0⟩ ⟨hpk, l0, h0⟩
  change Same pk g.pk at hpk
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (Mldsa.tr_spec _) fun tr htr => spec_bind (Mldsa.with_matrix_spec _ _ _ _) fun o ⟨o1, o2⟩ => ?_
  rw [deref_val, hpk] at htr o2
  have lp : g.pk.length = 1952 := PK.length_encode _
  obtain ⟨key, rfl⟩ := Option.isSome_iff_exists.1 (o1.2 ⟨by rw [deref_val, ← bytes_length, hpk, lp]; decide, ha.1, ha.2.1⟩)
  obtain ⟨k1, k2, k3⟩ := o2 key rfl
  have pub : Mldsa.IsPublic key g.pk := by
    have k4 := k3 B ha
    have rho' : (Fips204.pkDecode ml65 g.pk).1 = bytes rho.val := by
      rewrite [Fips204.pkDecode_form, show g.pk = _ from PK.encode_form _]
      show part (List.ofFn (fix 32 (bytes rho.val)) ++ _) 0 32 = _
      rw [ofFn_fix 32 _ (by simp), part, List.drop_zero, List.take_left' (by simp)]
    obtain ⟨set, ka, kt, ktr⟩ := key
    dsimp only at k1 k2
    subst k1 k2
    exact ⟨k4.1, ⟨B, by show Fips204.expandA ml65 real used (Fips204.pkDecode ml65 g.pk).1 = some B; rw [rho', eA], ha⟩, k4.2.2.1,
      k4.2.2.2.1, k4.2.2.2.2.trans htr⟩
  simp only [form_eq, form_three, bind_tc_ok, h.form]
  refine spec_bind (Pₘ := fun s => IsSteering s g) ?_ fun steering hs => ?_
  · by_cases c : τ.form = .three
    · simp only [c, decide_true, if_true]
      obtain ⟨t, e, -⟩ := spec_imp_exists (AllLive.Tie.Steer.table_spec a t0.deref (key := images'.sum) ha (by rw [deref_val, l0])
        fun p => by rw [deref_val]; exact congrFun h0 p)
      rw [e, bind_tc_ok]
      exact (spec_ok _).2 ⟨a, t0.deref, ⟨B, ha, rfl⟩, by rw [Slice.length, deref_val, l0], by rw [deref_val]; exact h0, c, e⟩
    · simp only [c, decide_false, Bool.false_eq_true, if_false]
      refine spec_bind (expand_a_spec hX rho) fun m hm => ?_
      have eM : Fips204.toMat B = (shakes φ).matrix (Rime.Tie.key rho) :=
        Rime.Tie.Combine.matrix_out (shakes φ) _ (by rw [Rime.B.bytes, Rime.Tie.key, ofFn_fixed 32 _ (by simp)]; exact eA)
      obtain ⟨t, e, -⟩ := spec_imp_exists (Rime.Tie.table_spec m t0.deref (key := images'.sum) hm.columns (by rw [deref_val, l0])
        (by rw [deref_val]; exact h0))
      simp only [ogive.rime.parts.steering, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨m, t0.deref, ⟨_, hm, ?_⟩, by rw [Slice.length, deref_val, l0], by rw [deref_val]; exact h0, c, e⟩
      show _ = Fips204.toMat B
      rw [eM]
      funext r s k
      simp only [Fips204.toMat, Fin.getElem_fin, Vector.getElem_ofFn, Fips204.intt_ntt]
  obtain ⟨sampler, e1⟩ := sampler_returns h.row
  obtain ⟨scale, e2, -⟩ := spec_imp_exists (scale_new_spec h.row)
  have hv : x.row.v.val = τ.row.V := by have := h.row.2.2.2; rw [this]
  have small : τ.row.V < 2 ^ 32 := (by decide : ∀ ρ ∈ rows, ρ.V < 2 ^ 32) _ h.row.1
  simp only [e1, e2, bind_tc_ok]
  step as ⟨z, hz⟩
  obtain ⟨trials, e3, -⟩ := spec_imp_exists (trials_spec h.row.1 z (by rw [hz, hv]))
  simp only [e3, terms_clone, bind_tc_ok]
  refine (spec_ok _).2 ⟨h, ⟨rfl, rfl, rfl, hpk, htr.trans (tr_eq g)⟩, hi, hm, ⟨by simp [g], B, eA, ha, rfl⟩, ⟨k1, pub⟩, hs, e1, e2, z, by rw [hz, hv], e3⟩
end Refine.Ogive
