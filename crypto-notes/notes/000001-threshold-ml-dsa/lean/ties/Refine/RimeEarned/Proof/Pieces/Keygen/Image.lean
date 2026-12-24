import Refine.RimeEarned.Proof.Pieces.Keygen.Masks
import Refine.Mldsa.Proof.Ntt
import Refine.Mldsa.Proof.Ring
import Refine.Mldsa.Proof.EncodeBase
import Fips204.Proof.Pack
/-! # The image of a vector, and its bytes -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

omit [rime_earned.Ext] in section
theorem clone_poly {T : Type} {N : Usize} (inst : core.clone.Clone T) (hc : ∀ y, inst.clone y = ok y) (a : Array T N) :
    (core.clone.CloneArray N inst).clone a = ok a := by
  obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec inst a fun _ _ => hc _)
  exact e
theorem holds_si {n} {v : List SignedPoly} {X} (hv : Holds n v X) {l} (hl : l < n) : si v[l]! = (polys n X)[l] := by
  refine Mldsa.si_ext fun j hj => ?_
  rw [hv.at hl hj]; simp only [polys, Vector.getElem_ofFn]
theorem pack_length (w : R) : (simpleBitPack w (2 ^ 23 - 1)).length = 736 := by
  rw [simpleBitPack_length, Mldsa.bitlen_mask]
end
theorem lift_all (s : Slice SignedPoly) {n X} (hs : Holds n s.val X) (hX : Within (256 * n) (2 ^ 20) X) (o : alloc.vec.Vec Poly)
    (lo : o.val.length = n) : keygen.image_loop0 ⟨0#usize, s.len⟩ s o
      ⦃ r => r.val.length = n ∧ ∀ l (hl : l < n), Red r.val[l]! ∧ rq r.val[l]! = toRq (polys n X)[l] ⦄ := by
  unfold keygen.image_loop0
  have ls : s.val.length = n := hs.1
  have ln : s.len.val = n := by simp [ls]
  refine index_loop _ (fun k (r : alloc.vec.Vec Poly) => r.val.length = n ∧
    ∀ l (hl : l < n), l < k → Red r.val[l]! ∧ rq r.val[l]! = toRq (polys n X)[l]) _ _ _ _ (by simp) ⟨lo, by simp⟩ ?_ ?_
  · rintro l it it' r hl en ⟨a1, a2⟩
    have hl : l.val < n := ln ▸ hl
    simp only [keygen.image_loop0.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    have ea : si a = (polys n X)[l.val] := by rw [← holds_si hs hl, ha, getElem!_pos]
    refine spec_bind (Mldsa.lifted_spec a ?_) fun w hw => ?_
    · rw [ea, Mldsa.norm1_lt _ (by decide)]
      intro j
      have := hX (256 * l.val + j) (by omega)
      simp only [polys, Fin.getElem_fin, Vector.getElem_ofFn]
      have hq := q_eq
      rw [Int.abs_eq_natAbs] at this
      omega
    step as ⟨b, back, hb, hback⟩
    have eb : (back w).val = r.val.set l.val w := by rw [hback, alloc.vec.Vec.set_val_eq]
    refine ⟨_, rfl, by simpa [eb] using a1, fun m hm hk => ?_⟩
    rw [eb, get_set _ _ _ _ (by omega)]
    split_ifs with c
    · subst c; exact ⟨hw.1, ea ▸ hw.2⟩
    · exact a2 m hm (by omega)
  · rintro it it' r en ⟨a1, a2⟩
    simp only [keygen.image_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1, fun l hl => a2 l hl (ln ▸ hl)⟩
theorem image_spec {P : Params} {m} {A : Matrix P} (hm : IsMatrix m A) (v : Slice SignedPoly) {X} (hv : Holds (P.l + P.k) v.val X)
    (hX : Within (256 * (P.l + P.k)) (2 ^ 20) X) :
    keygen.image m v ⦃ r => Mods P.k r.val fun p => entries (A.times X) p + X (256 * P.l + p) ⦄ := by
  have := usize_big
  obtain ⟨mk, ml, k8, l7, -⟩ := id hm
  have lv := hv.1
  unfold keygen.image
  simp only [wipe.Wiped.new, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  step as ⟨o, _, lo⟩
  · exact clone_poly _ (fun _ => rfl) _
  step as ⟨t0, _, l0⟩
  · exact clone_poly _ (fun _ => rfl) _
  replace l0 : t0.val.length = P.k := l0.trans mk
  refine spec_bind (lift_all v hv hX o (lo.trans (by simp [lv]))) fun s ⟨ls, hs⟩ => ?_
  step as ⟨s2, h2, l2⟩
  replace l2 : s2.val.length = P.l := l2.trans ml
  have g2 (l) (hl : l < P.l) : s2.val[l]! = s.val[l]! := by
    rw [h2, List.slice_zero_j, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (ml ▸ hl)]
  refine spec_bind (Mldsa.times_spec m A s2 t0.slice hm ⟨l2.ge, fun l hl => g2 l hl ▸ (hs l (by omega)).1⟩ l0.ge) fun t ⟨rt, ht, st⟩ => ?_
  have et : vq t.val P.k = A.times X := by
    have : vq s2.val P.l = modq (polys P.l X) := Mldsa.vq_ext fun l hl => by
      rw [g2 l hl, (hs l (by omega)).2]; simp only [modq, polys, Vector.getElem_map, Vector.getElem_ofFn]
    rw [ht, Matrix.times, this]
  have lt : t.val.length = P.k := st.1.trans l0
  refine spec_bind (Pₘ := fun r => Mods P.k r.val fun p => entries (A.times X) p + X (256 * P.l + p)) ?_ fun r h => (spec_ok _).2 h
  unfold keygen.image_loop1
  refine index_loop _ (fun k (z : alloc.vec.Vec Poly) => z.val.length = P.k ∧ (∀ l, k ≤ l → z.val[l]! = t.val[l]!) ∧
    ∀ l < k, ∀ j < 256, (((z.val[l]!).val[j]!).val : ℤ) = (entries (A.times X) (256 * l + j) + X (256 * P.l + (256 * l + j))) % q) _ _ _ _
    (by simp) ⟨lt, fun _ _ => rfl, by simp⟩ ?_ ?_
  · rintro l it it' u hl en ⟨a1, a2, a3⟩
    have hl : l.val < P.k := mk ▸ hl
    simp only [keygen.image_loop1.body, en, bind_tc_ok]
    step as ⟨a, back, ha, hback⟩
    step as ⟨j, hj⟩
    step as ⟨a', ha'⟩
    have e1 : a = t.val[l.val]! := by rw [← a2 _ le_rfl, ha, getElem!_pos]
    have e2 : a' = s.val[P.l + l.val]! := by rw [ha', getElem!_pos s.val _ (by omega)]; simp only [hj, ml]
    refine spec_bind (Mldsa.add_assign_spec a a' (e1 ▸ rt.2 _ hl) (e2 ▸ (hs _ (by omega)).1)) fun c ⟨rc, hc⟩ => ?_
    have eb : (back c).val = u.val.set l.val c := by rw [hback, alloc.vec.Vec.set_val_eq]
    refine (spec_ok _).2 ⟨_, rfl, by rw [eb, List.length_set]; exact a1, fun m hm => ?_, fun m hm i hi => ?_⟩
    · rw [eb, get_set _ _ _ _ (by omega), if_neg (by omega), a2 m (by omega)]
    · rw [eb, get_set _ _ _ _ (by omega)]
      split_ifs with d
      · subst d
        refine mod_of_cast (rc i hi) ?_
        have := congrArg (·[i]) hc
        simp only [e1, e2, (hs _ (by omega : P.l + l.val < P.l + P.k)).2, ← Mldsa.vq_getElem _ P.k _ hl, et, Vector.getElem_zipWith] at this
        rw [rq, Vector.getElem_ofFn] at this
        rw [this, entries, show (256 * l.val + i) / 256 = l.val by omega, show (256 * l.val + i) % 256 = i by omega,
          getElem!_pos (A.times X) l.val hl, getElem!_pos (A.times X)[l.val] i hi]
        rw [Int.cast_add, Int.cast_natCast, ZMod.natCast_zmod_val, show 256 * P.l + (256 * l.val + i) = 256 * (P.l + l.val) + i by omega]
        simp only [toRq, polys, Vector.getElem_map, Vector.getElem_ofFn]
      · exact a3 m (by omega) i hi
  · rintro it it' u en ⟨a1, -, a3⟩
    simp only [keygen.image_loop1.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, a1, fun p hp => ?_⟩
    rw [a3 (p / 256) (by omega) (p % 256) (by omega), Nat.div_add_mod]
theorem put_image_spec (t : Slice Poly) {c Z} (hc : c ≤ 8) (ht : Mods c t.val Z) (out : Slice U8) (ho : 736 * c ≤ out.val.length) :
    keygen.put_image t out ⦃ r => Mldsa.Written r.val out.val 0 (packed 23 c fun p => Z p % q) ⦄ := by
  have := usize_big
  unfold keygen.put_image keygen.put_image_loop
  have ln : t.len.val = c := by simp [ht.1]
  let F : R → Bytes := (simpleBitPack · (2 ^ 23 - 1))
  refine index_loop _ (fun k (z : Slice U8) => Mldsa.Written z.val out.val 0 (((polys c fun p => Z p % q).toList.take k).flatMap F))
    _ _ _ _ (by simp) (Mldsa.Written.nil _ (Nat.zero_le _)) ?_ ?_
  · intro l it it' z hl en h
    have hl : l.val < c := ln ▸ hl
    have lt := ht.1
    have lz := h.length
    simp only [keygen.put_image_loop.body, en, bind_tc_ok]
    refine spec_bind (slice_index t l (by omega)) fun a ha => ?_
    step as ⟨i, hi⟩
    have ra : Red a := ha ▸ ht.red hl
    refine spec_bind (Mldsa.pack_spec a 23#u32 z i (by decide) (by decide) (fun j hj => (ra j hj).trans (by decide))
      (by show _ + 32 * 23 ≤ _; omega)) fun s w => (spec_ok _).2 ⟨_, rfl, ?_⟩
    have er : ri a = (polys c fun p => Z p % q)[l.val] := Mldsa.ri_ext fun j hj => by
      have := ht.2 (256 * l.val + j) (by omega)
      rw [show (256 * l.val + j) / 256 = l.val by omega, show (256 * l.val + j) % 256 = j by omega, ← ha] at this
      rw [this]; simp only [polys, Vector.getElem_ofFn]
    rw [Mldsa.take_succ_flatMap _ _ _ hl]
    exact h.append (er ▸ w) (by rw [Mldsa.length_take_flatMap _ F (fun _ => pack_length _) _ hl.le]; omega)
  · intro it it' z en h
    simp only [keygen.put_image_loop.body, en, bind_tc_ok]
    rw [ln, List.take_of_length_le (by simp)] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Refine.RimeEarned.Pieces.Keygen
