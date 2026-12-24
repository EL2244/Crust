import Refine.RimeEarned.Proof.FixedSet.Piece
import Refine.Mldsa.Proof.Verify
import Refine.Mldsa.Proof.Keys
/-! # The parts of a group: columns, identifiers, images and the key -/
noncomputable section
namespace Refine.RimeEarned.FixedSet
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.fixed_set RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}

theorem ids_len_spec (t j : U16) (h : j.val ≤ t.val ∧ t.val ≤ 17) : transcript.ids_len t j ⦃ r => r.val = 64 * (t.val - j.val + 1) ⦄ := by
  have := @usize_big
  unfold transcript.ids_len
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  have : (core.convert.num.FromUsizeU16.from i1).val = i1.val := by simp
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr⟩
  omega
theorem read_ids_spec (pub : Slice U8) (t : U16) (ht : t.val ≤ 17) (hp : 96 + 32 * t.val * (t.val + 1) ≤ pub.length) :
    record.read_ids pub t ⦃ v => owned v.val = (List.range t.val).map fun l =>
      part (bytes pub.val) (96 + 64 * ∑ m ∈ range l, (t.val - m)) (64 * (t.val - l)) ⦄ := by
  have := @usize_big
  have total : ∀ t ≤ 17, ∀ l ≤ t, 64 * ∑ m ∈ range l, (t - m) ≤ 32 * t * (t + 1) := by decide +kernel
  have small : 32 * t.val * (t.val + 1) ≤ 32 * 17 * 18 := Nat.mul_le_mul (by omega) (by omega)
  unfold record.read_ids record.read_ids_loop
  step as ⟨e, he⟩
  refine span_loop steps16 _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec U8) × Usize) =>
      y.2.val = 96 + 64 * ∑ m ∈ range (k - 1), (t.val - m) ∧ owned y.1.val = (List.range (k - 1)).map fun l =>
        part (bytes pub.val) (96 + 64 * ∑ m ∈ range l, (t.val - m)) (64 * (t.val - l))) _ _ _ _ ⟨by simp, by simp [owned]⟩ ?_ ?_
  · rintro j it it' ⟨ids, i⟩ h0 hj e ⟨h1, h2⟩
    dsimp only at h1 h2
    have h0 : 1 ≤ j.val := h0
    have ll : ids.val.length = j.val - 1 := by simpa [owned] using congrArg List.length h2
    have up := total t.val ht j.val (by omega)
    have sj : ∑ m ∈ range j.val, (t.val - m) = ∑ m ∈ range (j.val - 1), (t.val - m) + (t.val - (j.val - 1)) := by
      conv_lhs => rw [show j.val = j.val - 1 + 1 by omega, sum_range_succ]
    unfold record.read_ids_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (ids_len_spec t j ⟨by omega, ht⟩) fun n hn => ?_
    step as ⟨z, hz⟩
    step as ⟨s, hs⟩
    step as ⟨v, hv⟩
    step as ⟨ids', hi⟩
    refine .inl ⟨_, rfl, by dsimp only; rw [Nat.add_sub_cancel, sj]; omega, ?_⟩
    dsimp only
    rw [hi, Nat.add_sub_cancel, show j.val = j.val - 1 + 1 by omega, List.range_succ, List.map_append, ← h2]
    simp only [owned, List.map_append, List.map_cons, List.map_nil, hv, hs, List.slice, bytes_take, bytes_drop, part, ← h1]
    rw [show z.val - i.val = 64 * (t.val - (j.val - 1)) by omega]
  · rintro it it' ⟨ids, i⟩ e ⟨-, h2⟩
    unfold record.read_ids_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rwa [show max (1#u16).val _ - 1 = t.val by simp; omega] at h2
omit [rime_earned.Ext] in
theorem unpacked_take (b : Bytes) (n m p : ℕ) (h : m * (p + 1) ≤ 8 * n) : unpacked m (b.take n) p = unpacked m b p := by
  have len (c : Bytes) : (bytesToBits c).length = 8 * c.length := by
    induction c with
    | nil => rw [bytesToBits]; rfl
    | cons a c ih => simp [bytesToBits, integerToBits] at ih ⊢; omega
  by_cases c : b.length ≤ n
  · rw [List.take_of_length_le c]
  · have e : bytesToBits b = bytesToBits (b.take n) ++ bytesToBits (b.drop n) := by
      conv_lhs => rw [← List.take_append_drop n b]
      rewrite [bytesToBits_fun]; exact List.flatMap_append
    have l : (bytesToBits (b.take n)).length = 8 * n := by rw [len, List.length_take]; omega
    rw [Nat.mul_succ] at h
    unfold unpacked part
    rw [e, List.drop_append_of_le_length (by omega), List.take_append_of_le_length (by simp [l]; omega)]
/-- The n polynomials v hold the values X, and they are reduced just if these lie below q. -/
theorem red_iff {n : ℕ} {v : List Poly} {X : ℕ → ℤ} (hl : v.length = n) (h : ∀ p < 256 * n, (((v[p / 256]!).val[p % 256]!).val : ℤ) = X p) :
    (AllRed v n ↔ ∀ p < 256 * n, X p < q) ∧ vq v n = modq (polys n X) := by
  have at' (l i : ℕ) (hl : l < n) (hi : i < 256) : (((v[l]!).val[i]!).val : ℤ) = X (256 * l + i) := by
    have := h (256 * l + i) (by omega)
    rwa [show (256 * l + i) / 256 = l by omega, show (256 * l + i) % 256 = i by omega] at this
  refine ⟨⟨fun r p hp => ?_, fun r => ⟨hl.ge, fun l hl i hi => ?_⟩⟩, Mldsa.vq_ext fun l hl => Vector.ext fun i hi => ?_⟩
  · rw [← h p hp]; exact_mod_cast r.2 _ (by omega) _ (Nat.mod_lt _ (by norm_num))
  · have := r (256 * l + i) (by omega)
    rw [← at' l i hl hi] at this; exact_mod_cast this
  · simp only [rq, modq, polys, toRq, Vector.getElem_map, Vector.getElem_ofFn, ← at' l i hl hi, Int.cast_natCast]
theorem read_images_spec (h : IsRow x ρ) (pub : Slice U8) (hp : imageLen ρ * ρ.T ≤ pub.length) :
    record.read_images pub x ⦃ v fine => let listed (l : ℕ) := unpacked 23 (part (bytes pub.val) (pub.length - imageLen ρ * (l + 1)) (imageLen ρ))
      v.length = ρ.T ∧ (fine = true ↔ ∀ l < ρ.T, ∀ p < ρ.nP, listed l p < q) ∧ ∀ l < ρ.T, (v.val[l]!).length = ρ.k ∧
        (AllRed (v.val[l]!).val ρ.k ↔ ∀ p < ρ.nP, listed l p < q) ∧ vq (v.val[l]!).val ρ.k = modq (polys ρ.k (listed l)) ⦄ := by
  have := @usize_big
  have hT := h.sizes.T
  have hk := h.sizes.k
  have hi := imageLen_range h.sizes
  have ht := h.t
  let listed (l : ℕ) := unpacked 23 (part (bytes pub.val) (pub.length - imageLen ρ * (l + 1)) (imageLen ρ))
  unfold record.read_images record.read_images_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec (alloc.vec.Vec Poly) × Bool) => y.1.length = k ∧
    (y.2 = true ↔ ∀ l < k, ∀ p < ρ.nP, listed l p < q) ∧ ∀ l < k, (y.1.val[l]!).length = ρ.k ∧
      (AllRed (y.1.val[l]!).val ρ.k ↔ ∀ p < ρ.nP, listed l p < q) ∧ vq (y.1.val[l]!).val ρ.k = modq (polys ρ.k (listed l))) _ _ _ _
    (by simp) ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro a it it' ⟨v, fine⟩ ha e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have : imageLen ρ * (a.val + 1) ≤ imageLen ρ * ρ.T := Nat.mul_le_mul_left _ (ht ▸ ha)
    have : imageLen ρ ≤ imageLen ρ * (a.val + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have := pub.property
    unfold record.read_images_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (image_len_spec h) fun i2 e2 => ?_
    step as ⟨i1, e1⟩
    have e3' : i2.val * i1.val = imageLen ρ * (a.val + 1) := by rw [e2, e1]
    step as ⟨i3, e3⟩
    rw [e3'] at e3
    step as ⟨i4, e4⟩
    step as ⟨s, hs, hs'⟩
    refine spec_bind (k2_spec h) fun k ek => ?_
    refine spec_bind (unpacked_spec s k (by omega) (by scalar_tac)) fun w ⟨w1, w2⟩ => ?_
    rw [ek] at w1 w2
    have w3 : ∀ p < 256 * ρ.k, (((w.val[p / 256]!).val[p % 256]!).val : ℤ) = listed a.val p := fun p hp => by
      rw [w2 p hp, hs, bytes_drop, e4, e3]
      exact (unpacked_take _ (imageLen ρ) 23 p (by omega)).symm
    obtain ⟨r1, r2⟩ := red_iff w1 w3
    refine spec_bind (k2_spec h) fun k' ek' => ?_
    refine spec_bind (Mldsa.reduced_spec _ _ (by simp [ek']; exact w1.ge)) fun b hb => ?_
    rw [ek', deref_val, r1] at hb
    step as ⟨v', hv⟩
    have lv : v.val.length = a.val := h1
    refine ⟨_, rfl, by simp [hv, lv], ?_, fun l hl => ?_⟩
    · rw [Bool.and_eq_true, h2, hb]
      refine ⟨fun ⟨c1, c2⟩ l hl => ?_, fun c => ⟨fun l hl => c l (by omega), c _ (by omega)⟩⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with c | rfl
      exacts [c1 l c, c2]
    · rw [hv]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with c | rfl
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]; exact h3 l c
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_append_right (by omega), lv, Nat.sub_self]
        exact ⟨w1, r1, r2⟩
  · rintro it it' ⟨v, fine⟩ e h
    unfold record.read_images_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ht ▸ h⟩
theorem add_image_spec {n : ℕ} (images : Slice (alloc.vec.Vec Poly)) (t : alloc.vec.Vec Poly) (a : Usize) (ha : a.val < images.length)
    (ht : t.length = n ∧ AllRed t.val n) (hi : AllRed (images.val[a.val]!).val n) :
    record.public_key_loop0_loop0 ⟨0#usize, t.len⟩ images t a ⦃ r => (r.length = n ∧ AllRed r.val n) ∧
      vq r.val n = add (vq t.val n) (vq (images.val[a.val]!).val n) ⦄ := by
  have k2 : t.len.val = n := by simpa using ht.1
  unfold record.public_key_loop0_loop0
  refine index_loop _ (fun k (y : alloc.vec.Vec Poly) => y.length = n ∧ ∀ l < n, Red y.val[l]! ∧ rq y.val[l]! = if l < k then
    Vector.zipWith (· + ·) (rq t.val[l]!) (rq (images.val[a.val]!).val[l]!) else rq t.val[l]!) _ _ _ _ (by simp)
    ⟨ht.1, fun l hl => ⟨ht.2.2 l hl, by simp⟩⟩ ?_ ?_
  · rintro l it it' y hl e ⟨h1, h2⟩
    rw [k2] at hl
    have ly : y.val.length = n := h1
    unfold record.public_key_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨a1, back, e1, e2⟩
    step as ⟨v, ev⟩
    have ev' : v = images.val[a.val]! := by rw [ev, getElem!_pos]
    have := ev' ▸ hi.1
    step as ⟨a2, e3⟩
    have e1' : a1 = y.val[l.val]! := by rw [e1, getElem!_pos]
    have e3' : a2 = (images.val[a.val]!).val[l.val]! := by rw [e3, ← ev', getElem!_pos]
    refine spec_bind (Mldsa.add_assign_spec a1 a2 (e1' ▸ (h2 _ hl).1) (e3' ▸ hi.2 _ hl)) fun a3 ⟨r1, r2⟩ => (spec_ok _).2 ?_
    refine ⟨_, rfl, by simp [e2, ly], fun m hm => ?_⟩
    simp only [e2, alloc.vec.Vec.set_val_eq]
    by_cases c : m = l.val
    · subst c
      rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_self, if_pos (by omega), r2, e1', e3', (h2 _ hl).2, if_neg (by omega)]
      exact ⟨r1, rfl⟩
    · rw [show (y.val.set l.val a3)[m]! = y.val[m]! by simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)],
        (h2 m hm).2]
      exact ⟨(h2 m hm).1, if_congr (by omega) rfl rfl⟩
  · rintro it it' y e ⟨h1, h2⟩
    unfold record.public_key_loop0_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ⟨h1, h1.ge, fun l hl => (h2 l hl).1⟩, Mldsa.vq_ext fun l hl => ?_⟩
    rw [(h2 l hl).2, if_pos (by omega), add, Vector.getElem_zipWith, Mldsa.vq_getElem, Mldsa.vq_getElem]
omit [rime_earned.Ext] in
theorem low_range (r : Fq) : |(power2Round r).2| ≤ 4096 ∧ modpm ((((power2Round r).2 : ℤ) : Fq).val : ℤ) q = (power2Round r).2 := by
  have hq : q = 8380417 := rfl
  have a : -4096 < (power2Round r).2 ∧ (power2Round r).2 ≤ 4096 := by
    simp only [power2Round, modpm, Fips204.d]
    split_ifs <;> omega
  refine ⟨abs_le.2 ⟨by omega, a.2⟩, ?_⟩
  generalize (power2Round r).2 = z at a
  rw [ZMod.val_intCast]
  simp only [modpm, hq]
  split <;> omega
theorem lows_spec {n : ℕ} (hn : n ≤ 8) (t : alloc.vec.Vec Poly) (ht : t.val.length = n ∧ AllRed t.val n) (T : Vector Rq n)
    (h : vq t.val n = modq (T.map (·.map fun x => (power2Round x).2))) (low : alloc.vec.Vec SignedPoly) (hl : low.val = []) :
    record.public_key_loop1 ⟨0#usize, t.len⟩ t low ⦃ r => Holds n r.val fun p => (power2Round (T[p / 256]!)[p % 256]!).2 ⦄ := by
  have := @usize_big
  have k2 : t.len.val = n := by simpa using ht.1
  unfold record.public_key_loop1
  refine index_loop _ (fun k (y : alloc.vec.Vec SignedPoly) => y.val.length = k ∧
    ∀ l < k, ∀ i < 256, ((y.val[l]!).val[i]!).val = (power2Round (T[l]!)[i]!).2) _ _ _ _ (by simp) ⟨by simp [hl], by simp⟩ ?_ ?_
  · rintro l it it' y hl e ⟨h1, h2⟩
    rw [k2] at hl
    unfold record.public_key_loop1.body
    simp only [e, bind_tc_ok]
    refine spec_bind (Basics.vec_index t l (by omega)) fun a ha => ?_
    refine spec_bind (Mldsa.centred_spec a (ha ▸ ht.2.2 _ hl)) fun c hc => ?_
    step as ⟨y', hy⟩
    refine ⟨_, rfl, by simp [hy, h1], fun m hm i hi => ?_⟩
    rw [hy]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with c | rfl
    · rw [List.getElem!_eq_getElem?_getD (l := y.val ++ _), List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]; exact h2 m c i hi
    · rw [List.getElem!_eq_getElem?_getD (l := y.val ++ _), List.getElem?_append_right (by omega), h1, Nat.sub_self]
      show (c.val[i]!).val = _
      rw [← Mldsa.si_getElem c i hi, hc, ha, ← Mldsa.vq_getElem _ n _ hl, h, getElem!_pos T _ hl, getElem!_pos _ i hi]
      simp only [Mldsa.centre1, modq, toRq, Vector.getElem_map]
      exact (low_range _).2
  · rintro it it' y e ⟨h1, h2⟩
    unfold record.public_key_loop1.body
    simp only [e, bind_tc_ok]
    rw [k2] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, fun p hp => h2 _ (by omega) _ (by omega)⟩
theorem public_key_spec {P : Params} (hP : Mldsa.par x.set = P) (rho) (images : Slice (alloc.vec.Vec Poly)) {L : List (Vector Rq P.k)}
    (h : List.Forall₂ (fun v t => v.length = P.k ∧ AllRed v.val P.k ∧ vq v.val P.k = t) images.val L) :
    record.public_key x rho images ⦃ r low => let t := L.foldl add (.replicate _ (.replicate _ 0))
      r.length = P.pkLen ∧ bytes r.val = pkEncode P (bytes rho.val) (t.map (·.map fun e => (power2Round e).1)) ∧
      Holds P.k low.val fun p => (power2Round (t[p / 256]!)[p % 256]!).2 ⦄ := by
  subst hP
  have k8 : (Mldsa.par x.set).k ≤ 8 := by cases x.set <;> decide
  have lk (T : Vector R (Mldsa.par x.set).k) : (pkEncode (Mldsa.par x.set) (bytes rho.val) T).length = (Mldsa.par x.set).pkLen := by
    have len (w : R) : (simpleBitPack w (2 ^ (bitlen (q - 1) - Fips204.d) - 1)).length = 320 := by
      rw [simpleBitPack_length]; decide
    rw [pkEncode, List.length_append, length_flatMap_const _ _ _ len, Vector.length_toList]
    cases x.set <;> simp <;> decide +kernel
  obtain ⟨hl, hh⟩ := List.forall₂_iff_get.1 h
  unfold record.public_key params.Row.k2
  step as ⟨pr, hpr⟩
  have k2 := hpr.k
  step as ⟨t, t1, t2⟩
  · exact clone_poly _ (fun _ => rfl) _
  step as ⟨n, hn⟩
  step as ⟨pk, p1, p2⟩
  have z (l : ℕ) (hl : l < (Mldsa.par x.set).k) : t.val[l]! = Array.repeat 256#usize 0#u32 := by
    rw [t1, k2, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hl]; rfl
  have z0 (j : ℕ) (hj : j < 256) : ((Array.repeat 256#usize 0#u32).val[j]!).val = 0 := by
    rw [Array.repeat_val, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (show j < (256#usize).val from hj)]; rfl
  refine spec_bind (Pₘ := fun r => (r.length = (Mldsa.par x.set).k ∧ AllRed r.val (Mldsa.par x.set).k) ∧
    vq r.val (Mldsa.par x.set).k = L.foldl add (.replicate _ (.replicate _ 0))) ?_ ?_
  · unfold record.public_key_loop0
    refine index_loop _ (fun k (y : alloc.vec.Vec Poly) => (y.length = (Mldsa.par x.set).k ∧ AllRed y.val (Mldsa.par x.set).k) ∧
      vq y.val (Mldsa.par x.set).k = (L.take k).foldl add (.replicate _ (.replicate _ 0))) _ _ _ _ (by simp)
      ⟨⟨t2.trans k2, (t2.trans k2).ge, fun l hl j hj => by rw [z l hl, z0 j hj]; decide⟩, Mldsa.vq_ext fun l hl => ?_⟩ ?_ ?_
    · rw [z l hl]; exact Vector.ext fun j hj => by rw [rq, Vector.getElem_ofFn, z0 j hj]; simp
    · rintro a it it' y ha e ⟨h1, h2⟩
      have ha : a.val < images.val.length := by simpa using ha
      have g := hh a.val ha (hl ▸ ha)
      simp only [List.get_eq_getElem, ← getElem!_pos images.val a.val ha] at g
      unfold record.public_key_loop0.body
      simp only [e, bind_tc_ok]
      refine spec_bind (add_image_spec images y a ha h1 g.2.1) fun r ⟨r1, r2⟩ => (spec_ok _).2 ⟨_, rfl, r1, ?_⟩
      rw [r2, List.take_succ_eq_append_getElem (hl ▸ ha), List.foldl_concat, ← h2, g.2.2]
    · rintro it it' y e ⟨h1, h2⟩
      unfold record.public_key_loop0.body
      simp only [e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
      rwa [List.take_of_length_le (by simp [hl])] at h2
  · rintro t' ⟨h1, h2⟩
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    have lp : pk.val.length = (Mldsa.par x.set).pkLen := p2.trans hn
    refine spec_bind (Mldsa.split_public_spec x.set rho _ _ h1.2 lp.ge) fun ⟨t0, r⟩ ⟨a1, a2, a3, w, w'⟩ => ?_
    simp only [uncurry_apply_pair]
    refine spec_bind (lows_spec k8 ⟨t0⟩ ⟨a2.1.trans h1.1, a1⟩ _ a3 _ rfl) fun low hlow => (spec_ok _).2 ?_
    exact ⟨(Mldsa.Written.length ⟨w, w'⟩).trans lp, h2 ▸ Mldsa.Written.whole ⟨w, w'⟩ ((lk _).trans lp.symm), h2 ▸ hlow⟩
end Refine.RimeEarned.FixedSet
