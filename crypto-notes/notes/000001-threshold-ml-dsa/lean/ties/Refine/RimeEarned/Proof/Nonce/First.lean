import Refine.RimeEarned.Proof.Frame
import Refine.RimeEarned.Proof.Params
import Refine.RimeEarned.Proof.Signed
import Refine.Gauss.Main
import Refine.Mldsa.Proof.Ntt
import Refine.Mldsa.Proof.Scalar
/-! # The first part of a nonce, and its image -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
open Signed
namespace Draw
end Draw
open Draw
open Rime.Lemmas.Sampler (blk bound)

theorem Draw.words_spec (b : Slice U8) (out : Slice U64) (h : 8 * out.length ≤ b.length) :
    nonce.words b out ⦃ r => r.length = out.length ∧ ∀ i < out.length, (r.val[i]!).val = num (bytes b.val) (8 * i) 8 ⦄ := by
  unfold nonce.words nonce.words_loop
  have lb : b.length ≤ Usize.max := b.property
  refine index_loop _ (fun k (o : Slice U64) => o.length = out.length ∧ ∀ i < k, (o.val[i]!).val = num (bytes b.val) (8 * i) 8)
    _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' o hi e ⟨a1, a2⟩
    have hi : i.val < out.length := by simpa using hi
    simp only [nonce.words_loop.body, e, bind_tc_ok]
    step as ⟨s, back, b1, b2⟩
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨s1, g1, g2⟩
    have l8 : s1.val.length = 8 := by have : s1.length = i2.val - i0.val := g2; simp only [Slice.length] at this; omega
    step as ⟨s2, g3⟩
    simp only [lift, bind_tc_ok]
    step as ⟨s3, g4⟩
    refine ⟨_, rfl, by simp [g4, ← a1], fun k hk => ?_⟩
    rw [g4, Slice.set_val_eq, list_set _ _ _ _ (by have : o.val.length = out.length := a1; omega)]
    split_ifs with c
    · rw [u64_from_le, b2, Array.from_slice_val _ _ (by rw [g3, l8]; rfl), g3, g1, c, num, part, ← bytes_drop, ← bytes_take, e0, e2, e1]
      simp [List.slice]
    · exact a2 k (by omega)
  · rintro it it' o e ⟨a1, a2⟩
    simp only [nonce.words_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1, by simpa using a2⟩
theorem Draw.planes_fit : ∀ ρ ∈ rows, Gauss.FitsPlanes (2 ^ 40, ρ.b1) ρ.l ∧ bound (2 ^ 40) ρ.b1 ≤ 2 ^ 20 := by decide +kernel
theorem Draw.planes_spec (h : IsRow x ρ) :
    (params.Row.l1 x >>= gauss.Planes.new (1099511627776#u64, x.b1)) ⦃ (Gauss.IsPlanes · (2 ^ 40, ρ.b1) ρ.l) ⦄ := by
  refine spec_bind (l1_spec h) fun l hl => ?_
  have := Gauss.planes_new_spec (1099511627776#u64, x.b1) l (by
    show Gauss.FitsPlanes (2 ^ 40, x.b1.val) l.val
    rw [h.b1, hl]; exact (planes_fit _ h.1).1)
  rw [← h.b1, ← hl]; exact this
theorem planes_returns (h : IsRow x ρ) : ∃ y, (params.Row.l1 x >>= gauss.Planes.new (1099511627776#u64, x.b1)) = ok y :=
  (spec_imp_exists (planes_spec h)).imp fun _ e => e.1
theorem IsGroup.planes (h : IsGroup gx g) : Gauss.IsPlanes gx.first (2 ^ 40, g.ρ.b1) g.ρ.l := by
  have := planes_spec h.row
  rwa [h.tables.2.2.2.2.2.1, spec_ok] at this
theorem Draw.first_spec (C : Laws φ) (h : IsGroup gx g) (tk) (j r : U16) (y : Slice SignedPoly) (hy : y.length = g.ρ.l) :
    nonce.first gx tk j r y ⦃ good y' => ∃ Y, Holds g.ρ.l y'.val Y ∧ Within (256 * g.ρ.l) (2 ^ 20) Y ∧
      g.ρ.First (φ.stream (bytes tk.val) 1 j.val r.val 0 (8 * g.ρ.words)) = if good then some Y else none ⦄ := by
  have hp := h.planes
  have hw : g.ρ.words ≤ 7616 := (planes_fit _ h.row.1).1.2.2.2
  have := usize_big
  unfold nonce.first
  refine spec_bind (Gauss.planes_words_spec hp) fun i ei => ?_
  step as ⟨v, _, lv⟩
  step as ⟨v', ev⟩
  refine spec_bind (Gauss.planes_words_spec hp) fun i1 e1 => ?_
  change _ = g.ρ.words at ei e1
  step as ⟨i2, e2⟩
  refine spec_bind (bytes_spec C tk _ j r _ i2) fun w ⟨ew, lw⟩ => ?_
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  have lv' : v'.slice.length = g.ρ.words := by rw [ev, ← ei]; exact lv
  refine spec_bind (words_spec _ _ (by rw [lv']; simp only [Slice.length, deref_val]; have : w.val.length = i2.val := lw; omega))
    fun s ⟨l2, e3⟩ => ?_
  rw [lv'] at l2 e3
  refine spec_bind (Gauss.planes_sample_spec hp _ y (by rw [deref_val]; exact l2.ge) hy) ?_
  rintro ⟨b, y1⟩ ⟨a1, a2, a3⟩
  dsimp only at a1 a2 a3
  rw [deref_val, vec_mk_val] at a2 a3
  rw [deref_val, ew, show frame.FIRST.val = 1 by unfold frame.FIRST; rfl, e2, e1] at e3
  have e : Gauss.column (Gauss.words (2 ^ 40, g.ρ.b1) g.ρ.l) s.val = fun i p => decide (p < g.ρ.words) &&
      (num (φ.stream (bytes tk.val) 1 j.val r.val 0 (8 * g.ρ.words)) (8 * p) 8).testBit i := by
    funext i p
    unfold Gauss.column
    change (decide (p < g.ρ.words) && _) = _
    by_cases c : p < g.ρ.words
    · rw [e3 p c]; rfl
    · simp [c]
  rw [e] at a2 a3
  simp only [Std.uncurry_apply_pair, ct.open, bind_tc_ok, spec_ok]
  refine ⟨_, ⟨a1, fun p hp => (a3 _ (by omega) _ (by omega)).1⟩, fun p hp => ?_, ?_⟩
  · obtain ⟨c1, c2⟩ := a3 (p / 256) (by omega) (p % 256) (by omega)
    rw [c1] at c2
    exact c2.trans (by exact_mod_cast (planes_fit _ h.row.1).2)
  · rw [a2, Row.First]
    generalize Gauss.fails _ _ _ _ _ = f
    cases f <;> rfl

theorem entries_vq {v : List Poly} {n p : ℕ} (hv : AllRed v n) (hp : p < 256 * n) :
    entries (vq v n) p = ((v[p / 256]!).val[p % 256]!).val := by
  have h1 : p / 256 < n := by omega
  have h2 : p % 256 < 256 := by omega
  rw [entries, getElem!_pos (vq v n) _ h1, Mldsa.vq_getElem _ _ _ h1, getElem!_pos (rq _) _ h2, rq, Vector.getElem_ofFn]
  exact ZMod.val_cast_of_lt (hv.2 _ h1 _ h2)
theorem nonce_image_spec (h : IsGroup gx g) (y : Slice SignedPoly) {Y} (hy : Holds g.ρ.l y.val Y) (hY : Within (256 * g.ρ.l) (2 ^ 20) Y) :
    nonce.image gx y ⦃ u => u.val.length = g.ρ.k ∧ AllRed u.val g.ρ.k ∧ vq u.val g.ρ.k = g.A.times Y ⦄ := by
  have ly : y.len.val = g.ρ.l := hy.1
  unfold nonce.image
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun v lv => ?_
  step as ⟨v', ev⟩
  refine spec_bind (k2_spec h.row) fun k ek => ?_
  refine spec_bind (rows_spec _ (fun _ => rfl) _ _) fun u lu => ?_
  step as ⟨u', eu⟩
  subst ev eu
  refine spec_bind (Pₘ := fun o : alloc.vec.Vec Poly => o.val.length = g.ρ.l ∧
    ∀ l < g.ρ.l, ∀ i < 256, (((o.val[l]!).val[i]!).val : ℤ) = Y (256 * l + i) % q) ?_ fun o ⟨lo, ho⟩ => ?_
  · unfold nonce.image_loop0
    refine index_loop _ (fun k (o : alloc.vec.Vec Poly) => o.val.length = g.ρ.l ∧
      ∀ l < k, ∀ i < 256, (((o.val[l]!).val[i]!).val : ℤ) = Y (256 * l + i) % q) _ _ _ _ (by simp) ⟨by omega, by simp⟩ ?_ ?_
    · rintro l it it' o hl e ⟨a1, a2⟩
      simp only [nonce.image_loop0.body, e, bind_tc_ok, nonce.image_loop0_loop0]
      refine spec_bind (Pₘ := fun o : alloc.vec.Vec Poly => o.val.length = g.ρ.l ∧
        ∀ l' < l.val + 1, ∀ i < 256, (((o.val[l']!).val[i]!).val : ℤ) = Y (256 * l' + i) % q) ?_ fun o h => (spec_ok _).2 ⟨_, rfl, h⟩
      refine index_loop _ (fun k (o : alloc.vec.Vec Poly) => o.val.length = g.ρ.l ∧ ∀ l' ≤ l.val, ∀ i < 256, l' < l.val ∨ i < k →
        (((o.val[l']!).val[i]!).val : ℤ) = Y (256 * l' + i) % q) _ _ _ _ (by simp)
        ⟨a1, fun l' _ i hi c => a2 l' (by simpa using c) i hi⟩ ?_ ?_
      · rintro i it it' o hi e ⟨b1, b2⟩
        have hi : i.val < 256 := hi
        simp only [nonce.image_loop0_loop0.body, e, bind_tc_ok]
        refine spec_bind (slice_read y l (by rw [hy.1]; omega)) fun a ea => ?_
        refine spec_bind (Mldsa.read_spec a i hi) fun c ec => ?_
        have ec : c.val = Y (256 * l.val + i.val) := by rw [ec, ea, hy.at (by omega) hi]
        have := abs_le.1 (hY (256 * l.val + i.val) (by omega))
        refine spec_bind (Mldsa.from_signed_spec c (by show _ < 8380417; omega)) fun d ed => ?_
        refine spec_bind (vec_write o l (by omega)) ?_
        rintro ⟨a1, back⟩ ⟨e1, hb⟩
        simp only [Std.uncurry_apply_pair]
        step as ⟨a2, e2⟩
        refine ⟨_, rfl, by simp [hb, b1], fun l' hl' k hk c' => ?_⟩
        rw [hb, list_set _ _ _ _ (by omega)]
        split_ifs with c1
        · rw [e2, Mldsa.set_get _ _ _ _ hi]
          split_ifs with c2
          · rw [ed, ec, c1, c2]
          · rw [e1, ← c1]; exact b2 l' hl' k hk (by omega)
        · exact b2 l' hl' k hk (by omega)
      · rintro it it' o e ⟨b1, b2⟩
        simp only [nonce.image_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, b1, fun l' hl' i hi => b2 l' (by omega) i hi (.inr hi)⟩
    · rintro it it' o e ⟨a1, a2⟩
      simp only [nonce.image_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, a1, fun l hl => a2 l (by omega)⟩
  · simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    have q0 : (q : ℤ) = 8380417 := rfl
    have red : AllRed o.val g.ρ.l := ⟨lo.ge, fun l hl i hi => by have := ho l hl i hi; rw [q0] at this; show _ < 8380417; omega⟩
    have e : vq o.val g.ρ.l = modq (polys g.ρ.l Y) := Mldsa.vq_ext fun l hl => Vector.ext fun i hi => by
      simp only [rq, modq, toRq, polys, Vector.getElem_map, Vector.getElem_ofFn]
      rw [← Int.cast_natCast, ho l hl i hi]; exact ZMod.intCast_mod _ _
    refine spec_bind (Mldsa.times_spec gx.a g.A _ _ h.matrix.1 (by rw [deref_val]; exact red) (by show g.ρ.k ≤ u'.val.length; omega))
      fun s ⟨s1, s2, s3⟩ => (spec_ok _).2 ⟨s3.1.trans (by show u'.val.length = g.ρ.k; omega), s1, ?_⟩
    rw [vec_mk_val, s2, deref_val, e, Matrix.times]
end Refine.RimeEarned
