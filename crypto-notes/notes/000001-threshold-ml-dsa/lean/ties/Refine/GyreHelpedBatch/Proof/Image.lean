import Refine.GyreHelpedBatch.Statement.Image
import Refine.GyreHelpedBatch.Proof.Circuit.LinSums
import Refine.GyreHelpedBatch.Slots
import Refine.GyreHelped.Proof.GameLinks
import Refine.GyreHelped.Proof.HandSender
/-! # The image of a key -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Common Refine.GyreHelped _root_.GyreHelped
open gyre_helped hiding Ext
open List (ofFn)
open WP (spec_mono spec_ok)

theorem coords_flat_length (l : List F11) : (l.flatMap fun y => ofFn (coords y)).length = 11 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, List.length_ofFn, List.length_cons]; omega
theorem coords_flat_inj : ∀ {l l' : List F11}, l.length = l'.length →
    (l.flatMap fun y => ofFn (coords y)) = (l'.flatMap fun y => ofFn (coords y)) → l = l'
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | a :: l, b :: l', h, e => by
    obtain ⟨e1, e2⟩ := List.append_inj e (List.length_ofFn.trans List.length_ofFn.symm)
    rw [coords_flat_inj (by simpa using h) e2, ← elem_coords a, ← elem_coords b, List.ofFn_injective e1]
theorem coords_flat_getD : ∀ {l : List F11} {i : ℕ} (hi : i < l.length) (b : Fin 11),
    (l.flatMap fun y => ofFn (coords y)).getD (i * 11 + b) 0 = coords l[i] b
  | a :: l, 0, _, b => by
    rw [List.flatMap_cons, List.getD_append _ _ _ _ (by simp), Nat.zero_mul, Nat.zero_add, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; rfl
  | a :: l, i + 1, hi, b => by
    rw [List.flatMap_cons, List.getD_append_right _ _ _ _ (by rw [List.length_ofFn]; omega), List.length_ofFn,
      show (i + 1) * 11 + b - 11 = i * 11 + b by omega, coords_flat_getD (by simpa using hi)]; rfl
theorem imageOn_length [Wide] (A t) : (imageOn A t).length = 17886 := by
  rw [imageOn, three_length, coords_flat_length]
  simp only [List.length_append, List.length_ofFn, List.length_singleton]
theorem keyImage_length [Wide] (ρ t) : (keyImage ρ t).length = 17886 := imageOn_length ..
theorem IsPublic.expands {p P} (hp : IsPublic p P) : (expand P.a.1).getD 0 = P.a.2 := by
  obtain ⟨M, hM, -, e⟩ := hp.matrix
  rw [expand, Option.mem_def.1 hM]; exact e
variable [Wide]
theorem front_part {t : Vec 6 Fq} (v : alloc.vec.Vec U32) (hv : Holds v.val (ofFn t)) (n : Usize) (m : ℕ) (hn : n.val = m) (hm : m ≤ 6 * 256) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeToUsizeSlice U32) v ⟨n⟩ ⦃ s => Holds s.val (ofFn fun i : Fin m => t (i.castLE hm)) ⦄ := by
  have l := hv.len
  step as ⟨s, u1, u2⟩
  have := hv.slice 0 m
  rw [List.drop_zero, List.drop_zero, ← Fin.ofFn_take_eq_take_ofFn hm] at this
  rw [u1, List.slice, List.drop_zero, Nat.sub_zero, hn]
  exact this
theorem slots_of_spec {v : ℕ → Fq} (s : Slice U32) (hs : Holds s.val ((List.range 3124).map v)) :
    keycircuit.slots_of s ⦃ r => HoldsF r.val (ofFn fun p : Fin 256 => elem fun b => v ((slotOf p).val * 11 + b.val)) ⦄ := by
  have := Wide.max
  have : key.V_E.val = 28 := by simp [key.V_E]
  unfold keycircuit.slots_of keycircuit.slots_of_loop
  refine spec_mono (push_loop _ (fun e a => IsF a (elem fun b => v ((28 + e) * 11 + b.val))) _ _ rfl ?_ ?_)
    fun r h => holdsF_ofFn h.1 fun e => h.2 e e.2
  · intro e it it' x he en hx
    have he : e.val < 256 := he
    simp only [keycircuit.slots_of_loop.body, en, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨i, hi⟩
    step with at_spec s i hs (by rw [List.length_map, List.length_range]; omega) as ⟨a, ha⟩
    step as ⟨x', hx'⟩
    refine ⟨a, x', ?_, hx', rfl⟩
    convert ha using 3 with b
    have := b.2
    rw [List.getD_eq_getElem _ _ (by rw [List.length_map, List.length_range]; omega), List.getElem_map, List.getElem_range]
    congr 1; omega
  · intro it it' x en
    simp [keycircuit.slots_of_loop.body, en]
theorem flat_spec {V : List F11} (v : Slice (extension.Ext 11#usize)) (hv : HoldsF v.val V) (hl : V.length < 2 ^ 20) :
    gyre_helped.image.flat v ⦃ o => Holds o.val (V.flatMap fun y => ofFn (coords y)) ⦄ := by
  have := Wide.max
  obtain ⟨lV, hv⟩ := holdsF_iff.1 hv
  have len : v.len.val = v.val.length := by simp
  unfold gyre_helped.image.flat
  step as ⟨i, _⟩
  unfold gyre_helped.image.flat_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U32) => Holds o.val ((V.take k).flatMap fun y => ofFn (coords y))) _ _ _ _ (by simp) rfl ?_ ?_
  · intro j it it' o hj e ho
    have lo := ho.length
    rw [coords_flat_length, List.length_take] at lo
    simp only [gyre_helped.image.flat_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step with push_to_spec a o (by omega) as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho', List.take_succ_eq_append_getElem (by omega), List.flatMap_append, List.flatMap_singleton]
    have := hv j.val (by omega)
    rw [getElem!_pos _ _ (by omega)] at this
    exact ho.append (ha ▸ this)
  · intro it it' o e ho
    simp only [gyre_helped.image.flat_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by omega)] at ho⟩
theorem image_spec {p P} (hp : IsPublic p P) : gyre_helped.image.image p ⦃ r => bytes r.val = keyImage P.a.1 P.t ⦄ := by
  have := Wide.max
  obtain ⟨M, -, hM, eA⟩ := hp.matrix
  unfold gyre_helped.image.image
  refine WP.spec_bind (front_part p.t hp.t key.N1 (5 * 256) (by simp [key.N1]) (by decide)) fun u hu => ?_
  refine WP.spec_bind (front_part p.t hp.t key.E_VALUES 308 (by simp [key.E_VALUES]) (by decide)) fun s1 h1 => ?_
  refine WP.spec_bind (Attempt.apply_spec (A := P.a.2) ⟨M, hM, eA⟩ u (firstFive P.t) hu) fun au hau => ?_
  refine WP.spec_bind (vector_spec (x := firstFive P.t) (y := P.a.2.app (firstFive P.t)) s1 u au.deref h1 hu (by rw [deref_val]; exact hau))
    fun v hv => ?_
  rw [keyImage, IsPublic.expands hp, imageOn]
  generalize pack (fun i : Fin 308 => P.t (i.castLE _), _, _) = V at hv ⊢
  have lv := hv.len
  refine WP.spec_bind (flat_spec v.deref (by rwa [deref_val]) (by rw [List.length_ofFn]; decide)) fun f hf => ?_
  have hf' := Hand.holds_self hf
  rw [coords_flat_length, List.length_ofFn] at hf'
  refine WP.spec_bind (slots_of_spec f.deref (by rw [deref_val]; exact hf')) fun k hk => ?_
  replace hk : HoldsF k.val (ofFn fun a : Fin 256 => V ⟨28 + a, by omega⟩) := by
    convert hk using 3 with a
    rw [← elem_coords (V _)]
    refine congrArg elem (funext fun b => ?_)
    rw [coords_flat_getD (by rw [List.length_ofFn]; exact (slotOf a).2), List.getElem_ofFn]; rfl
  refine WP.spec_bind (sigma_spec (s := firstFive P.t) u hp hu) fun base hb => ?_
  generalize pack (0, 8 • firstFive P.t, 16 • P.a.2.app (firstFive P.t)) = W at hb ⊢
  have lk := hk.len
  have lb := hb.len
  have run (z : alloc.vec.Vec (extension.Ext 11#usize)) (hz : z.val = []) : gyre_helped.image.image_loop ⟨0#usize, 256#usize⟩ k base z ⦃ o =>
      HoldsF o.val (ofFn fun a : Fin 256 => V ⟨28 + a, by omega⟩ * W ⟨28 + a, by omega⟩) ⦄ := by
    unfold gyre_helped.image.image_loop
    refine spec_mono (push_loop _ (fun e a => ∀ he : e < 256, IsF a (V ⟨28 + e, by omega⟩ * W ⟨28 + e, by omega⟩)) _ z hz ?_ ?_)
      fun r h => holdsF_ofFn h.1 fun e => h.2 e e.2 e.2
    · intro e it it' x he en hx
      have he : e.val < 256 := he
      simp only [gyre_helped.image.image_loop.body, en, bind_tc_ok, alloc.vec.Vec.index_slice_index]
      step with vec_get k e (by omega) as ⟨a, ha⟩
      step with vec_get base e (by omega) as ⟨b, hb'⟩
      step with times_spec (ha ▸ hk.ofFn_get ⟨e.val, he⟩) (hb' ▸ hb.ofFn_get ⟨e.val, he⟩) as ⟨c, hc⟩
      step as ⟨x', hx'⟩
      exact ⟨c, x', fun _ => hc, hx', rfl⟩
    · intro it it' x en
      simp [gyre_helped.image.image_loop.body, en]
  refine WP.spec_bind (run _ rfl) fun σ hσ => ?_
  have lσ := hσ.len
  refine WP.spec_bind (inner_spec v.deref v.deref (by rwa [deref_val]) (by rwa [deref_val])) fun tag ht => ?_
  refine WP.spec_bind (extend_spec' _ (fun _ => rfl) v σ.deref (by rw [deref_val]; omega)) fun a1 e1 => ?_
  rw [deref_val] at e1
  have l1 : a1.val.length = 540 := by rw [e1, List.length_append, lv, lσ]
  refine WP.spec_bind (alloc.vec.Vec.push_spec a1 tag (by omega)) fun a2 e2 => ?_
  refine WP.spec_bind (read_row p.t_hat 0#usize (n := 6) (by simp) (by simp) hp.tHat.row) fun th hth => ?_
  refine WP.spec_bind (against_spec σ.deref th (by rwa [deref_val]) hth) fun term hterm => ?_
  refine WP.spec_bind (alloc.vec.Vec.push_spec a2 term (by rw [e2, List.length_append, l1]; simp; omega)) fun a3 e3 => ?_
  refine WP.spec_bind (flat_spec a3.deref (by
    rw [deref_val, e3, e2, e1]
    exact List.rel_append (List.rel_append (List.rel_append hv hσ) (.cons ht .nil)) (.cons hterm .nil))
    (by simp only [List.length_append, List.length_ofFn, List.length_singleton]; decide)) fun o ho => ?_
  exact bytes_of_spec o.deref (by rwa [deref_val]) (by
    rw [GyreHelped.Small, coords_flat_length]; simp only [List.length_append, List.length_ofFn, List.length_singleton]; decide)
omit [Wide] in
theorem images' : Images := fun _ => ⟨fun _ _ hp => image_spec hp, fun _ _ _ e => by
  have := coords_flat_inj (by simp only [List.length_append, List.length_ofFn, List.length_singleton]) (three_inj e)
  rw [List.append_assoc, List.append_assoc, List.append_assoc, List.append_assoc] at this
  exact congrArg (·.2.2) (pack_injective (List.ofFn_injective (List.append_inj this (List.length_ofFn.trans List.length_ofFn.symm)).1))⟩
end Refine.GyreHelpedBatch
