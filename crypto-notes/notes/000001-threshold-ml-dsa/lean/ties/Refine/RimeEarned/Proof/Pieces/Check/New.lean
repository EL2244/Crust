import Refine.RimeEarned.Proof.Pieces.Check.Put
import Refine.RimeEarned.Proof.Pieces.Shares
/-! # The tables of the key check -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Check
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Refine.RimeCapped.Gram
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row}
omit [rime_earned.Ext] in
theorem cell_zero {ty : IScalarTy} (n j k : ℕ) (z : IScalar ty) (hz : z.val = 0) (hj : j < n) (hk : k < 8) :
    cell (List.replicate n (Array.repeat 8#usize z)) j k = 0 := by
  rw [cell, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hj, Option.getD_some, lane, Array.repeat_val,
    List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (by simpa using hk), Option.getD_some, hz]
theorem empty_spec (h : Checked x ρ) (k l) (n : Usize) {xs : List (ℕ → ℤ)} (hn : n.val = xs.length ∧ xs.length ≤ 126) :
    check.Sampled.empty x k l n ⦃ s => Laid s ρ xs 0 ∧ s.key = k ∧ s.label = l ⦄ := by
  have f := (reads h)
  have := f.snb; have := f.sm; have := f.snc; have := f.nb2; have := f.m; have := f.nc
  have mm : params.MOST_M.val = 41 := by unfold params.MOST_M; rfl
  have := @usize_big
  unfold check.Sampled.empty
  rw [roots, lanes, scored_eq h]
  step
  step
  refine spec_bind (div_ceil_spec n 8#usize (by simp)) fun b hb => ?_
  replace hb : b.val = (xs.length + 7) / 8 := by rw [hb, hn.1]; rfl
  step as ⟨r, hr⟩
  step as ⟨s, hs⟩
  step as ⟨c, hc⟩
  step as ⟨w1, hw1⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  replace h2 : i2.val = 384 * b.val := by rw [h2, h1]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneI64 (Array.repeat 8#usize 0#i64) fun _ _ => rfl)
    exact e)) fun g ⟨hg, lg⟩ => ?_
  step as ⟨g', hg'⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  replace h4 : i4.val = 2560 * b.val := by rw [h4, h3]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun t ⟨_, lt⟩ => ?_
  step as ⟨t', ht'⟩
  refine ⟨⟨hr ▸ h, hn, by simp [hw1], ⟨by rw [hg', ← hb, ← h2]; exact lg, fun a ha j hj => ?_⟩,
    by rw [ht', ← hb, ← h4]; exact lt, fun a ha => absurd ha (Nat.not_lt_zero _)⟩, ?_⟩
  · dsimp only
    rw [hg', hg, cell_zero _ _ _ _ rfl (by omega) (by omega), cell_zero _ _ _ _ rfl (by omega) (by omega),
      cell_zero _ _ _ _ rfl (by omega) (by omega)]
    exact ⟨rfl, rfl, rfl⟩
  · refine (Array.eq_iff _ _).2 ?_
    rw [hc, hs]; simp [part]
theorem new_spec (C : Computes φ) (h : Checked x ρ) (gid) (i : U16) {sx sh} (hs : IsShares sx x gid ρ i.val sh) :
    check.Sampled.new x gid i sx ⦃ s => let xs := ((ρ.sets ρ.T).filter (i.val ∈ ·)).map (sh.rest ρ i.val)
      Laid s ρ xs xs.length ∧ bytes s.key.val = sh.own ∧ bytes s.label.val = checkLabel φ (bytes gid.val) i.val ⦄ := by
  have := @usize_big
  generalize hL : (ρ.sets ρ.T).filter (i.val ∈ ·) = L
  have lL : L.length ≤ 126 := hL ▸ (List.length_filter_le _ _).trans ((h.base.counted.small h.nc).2.2.2.2.2.1.trans (by norm_num))
  unfold check.Sampled.new
  refine spec_bind (quorums_spec h.base i hs.party.2) fun v hv => ?_
  rw [hL] at hv
  have lv : v.val.length = L.length := hv.length_eq
  simp only [lift, bind_tc_ok, shares.Shares.impl.own]
  refine spec_bind (h_spec _ "check" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (word_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, _⟩ => ?_
  refine spec_bind (public_spec C h2 _) fun lb hlb => ?_
  refine spec_bind (empty_spec h sx.own lb _ (xs := L.map (sh.rest ρ i.val)) (by simp [lv, lL])) fun s0 ⟨e0, e1, e2⟩ => ?_
  unfold check.Sampled.new_loop
  refine index_loop _ (fun k (s : check.Sampled) => Laid s ρ (L.map (sh.rest ρ i.val)) k ∧ s.key = sx.own ∧ s.label = lb) _ _ _ _
    (by simp) ⟨e0, e1, e2⟩ ?_ ?_
  · rintro a it it' s ha e ⟨k0, k1, k2⟩
    have ha : a.val < L.length := by rw [← lv]; simpa using ha
    unfold check.Sampled.new_loop.body
    simp only [e, bind_tc_ok]
    refine spec_bind (vget v a (by omega)) fun u hu => ?_
    have su : IsSet u L[a.val] := by rw [hu, getElem!_pos v.val _ (by omega)]; exact hv.get (by omega) ha
    have mem := List.mem_filter.1 (show L[a.val] ∈ (ρ.sets ρ.T).filter (i.val ∈ ·) by rw [hL]; exact List.getElem_mem ha)
    refine spec_bind (sums_spec h.base hs su mem.1 (by simpa using mem.2)) fun ⟨w, _⟩ ⟨_, w1, _, _, _, w3⟩ => ?_
    replace w3 := w3 h.nc
    rw [(reads h).l, (reads h).k] at w1 w3
    have w2 : Within 2816 (2 ^ 29 * ρ.den) (sh.rest ρ i.val L[a.val]) := fun p hp => (w3 p hp).trans (by omega)
    have ex : (L.map (sh.rest ρ i.val))[a.val]! = sh.rest ρ i.val L[a.val] := by
      rw [getElem!_pos _ _ (by simpa using ha), List.getElem_map]
    refine spec_bind (put_spec a k0 (by simpa using ha) _ (by rw [ex, deref_val]; exact w1) (ex ▸ w2)) fun r ⟨r0, r1, r2⟩ =>
      (spec_ok _).2 ⟨_, rfl, r0, r1.trans k1, r2.trans k2⟩
  · rintro it it' s e ⟨k0, k1, k2⟩
    unfold check.Sampled.new_loop.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, by simpa [lv] using k0, k1 ▸ hs.keys.1, ?_⟩
    rw [k2, hlb, checkLabel]; simp [Head.hash]
end Refine.RimeEarned.Pieces.Check
