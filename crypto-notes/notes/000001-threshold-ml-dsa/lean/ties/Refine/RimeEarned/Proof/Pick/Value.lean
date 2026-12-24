import Refine.RimeEarned.Proof.Pick.Base
import Refine.RimeEarned.Proof.Math.Nibbles
/-! # Values, labels, rows and residues -/
noncomputable section
namespace Refine.RimeEarned
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime_earned rime_earned.capped RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
namespace Choice
open Basics ControlFlow Picks
theorem label_spec (C : Laws φ) (vw) (seeds : Slice U8) (j : Usize) (hs : seeds.length ≤ 2 ^ 20) (hj : j.val < 2 ^ 16) :
    pick.label vw seeds j ⦃ r => bytes r.val = φ.H "pick" [bytes vw.val, bytes seeds.val, le 2 j.val] ⦄ := by
  unfold pick.label
  simp only [lift, bind_tc_ok]
  have := @usize_big
  have hs : seeds.val.length ≤ 2 ^ 20 := hs
  have ej : (UScalar.cast .U16 j).val = j.val := by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt hj
  refine spec_bind (h_spec _ "pick" (by rw [Array.val_to_slice]; decide) (by simp)) fun f0 ⟨h0, l0⟩ => ?_
  refine spec_bind (part_spec h0 _ (by simp [l0]; omega)) fun f1 ⟨h1, l1⟩ => ?_
  refine spec_bind (part_spec h1 _ (by simp [l1, l0]; omega)) fun f2 ⟨h2, l2⟩ => ?_
  refine spec_bind (word_spec h2 _ (by simp [l2, l1, l0]; omega)) fun f3 ⟨h3, _⟩ => ?_
  refine spec_mono (public_spec C h3 _) fun r e => ?_
  rw [e, ej]
  simp [Head.hash]
theorem pairs_loop (w : Slice U8) (input : alloc.vec.Vec U8) (n : Usize) {f : ℕ → ℕ} {m : ℕ} (hn : n.val = m) (hm : m ≤ 1024)
    (hw : w.val.length = 2 * m) (hf : ∀ p < 2 * m, (w.val[p]!).val = f p) (h16 : ∀ p, f p < 16) (hi : input.val.length = 64) :
    pick.value_loop ⟨0#usize, n⟩ w input ⦃ r =>
      bytes r.val = bytes input.val ++ (List.range m).map fun p => Fin.ofNat 256 (f (2 * p) + 16 * f (2 * p + 1)) ⦄ := by
  have big := @usize_big
  unfold pick.value_loop
  refine index_loop _ (fun i (r : alloc.vec.Vec U8) => r.val.length = 64 + i ∧
      bytes r.val = bytes input.val ++ (List.range i).map fun p => Fin.ofNat 256 (f (2 * p) + 16 * f (2 * p + 1)))
    _ _ _ _ (by simp) ⟨hi, by simp⟩ ?_ ?_
  · rintro p it it' r hp e ⟨r1, r2⟩
    have hp : p.val < m := by omega
    unfold nextOf at e
    unfold pick.value_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i, e0⟩
    refine spec_bind (slice_index w i (by omega)) fun y ey => ?_
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (slice_index w i3 (by omega)) fun y' ey' => ?_
    have f0 : y.val = f (2 * p.val) := by rw [← hf _ (by omega), ey, e0]
    have f1 : y'.val = f (2 * p.val + 1) := by rw [← hf _ (by omega), ey', e3, e2]
    have g0 := h16 (2 * p.val)
    have g1 := h16 (2 * p.val + 1)
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, by rw [er]; simp; omega, ?_⟩
    rw [er, bytes_append, r2, List.range_succ, List.map_append, List.append_assoc]
    congr 2
    simp only [bytes, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    refine Fin.ext ?_
    rw [byte_val, e6, e5, f0, f1, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega)]
  · rintro it it' r e h
    unfold nextOf at e
    unfold pick.value_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ h.2⟩
theorem value_spec (C : Laws φ) (hρ : ρ.Sizes) (mu) (w : Slice U8) {W : ℕ → ℤ} (hw : IsHigh ρ w.val W) (len : Usize) :
    pick.value mu w len ⦃ r => bytes r.val = first (φ.shake (bytes mu.val ++ w1Encode ρ.P (polys ρ.k fun p => W p % 16))) len.val ⦄ := by
  have big := @usize_big
  have zP := hρ.nP
  have zk := hρ.k
  have lw : w.len.val = 256 * ρ.k := by rw [← zP.2.2, ← hw.1]; simp
  have W0 p : 0 ≤ W p % 16 ∧ W p % 16 < 16 := ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  unfold pick.value
  simp only [bind_tc_ok, lift]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  refine spec_bind (alloc.vec.from_elem_spec _ 0#u8 len rfl) fun z ⟨_, lz⟩ => ?_
  step as ⟨input, ei⟩
  · simp; omega
  step as ⟨n, en⟩
  refine spec_bind (pairs_loop (f := fun p => (W p % 16).toNat) (m := 128 * ρ.k) w input n (by omega) (by omega) (by rw [hw.1]; omega)
    (fun p hp => by have := hw.2 p (by omega); omega) (fun p => by have := W0 p; omega) (by rw [ei]; simp)) fun s es => ?_
  rw [← w1_bytes hρ.format (fun p => W p % 16) fun p => (W0 p).2, ei, with_capacity_val, List.nil_append, Array.val_to_slice] at es
  simp only [alloc.vec.Vec.deref_mut]
  refine spec_bind (C.shake256 _ _) fun t et => (spec_ok _).2 ?_
  rw [deref_val, es] at et
  exact et.trans (by congr 1)
theorem rows_spec (hρ : ρ.Sizes) (w : Slice U8) (hw : w.val.length = ρ.nP) :
    pick.rows w ⦃ r => r.length = ρ.k ∧ ∀ p < ρ.nP, ((r.val[p / 256]!).val[p % 256]!).val = (w.val[p]!).val ⦄ := by
  have zP := hρ.nP
  have lw : w.len.val = ρ.nP := by rw [← hw]; simp
  unfold pick.rows
  step as ⟨n, en⟩
  refine spec_bind (Signed.rows_spec core.clone.CloneU32 (fun _ => rfl) _ _) fun out ho => ?_
  rw [show n.val = ρ.k by omega] at ho
  unfold pick.rows_loop
  refine index_loop _ (fun i (v : alloc.vec.Vec Poly) => v.val.length = ρ.k ∧
      ∀ p < i, ((v.val[p / 256]!).val[p % 256]!).val = (w.val[p]!).val) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro p it it' v hp e ⟨v1, v2⟩
    have hp : p.val < ρ.nP := lw ▸ hp
    unfold nextOf at e
    unfold pick.rows_loop.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index w p (by omega)) fun y ey => ?_
    step as ⟨i7, e7⟩
    step as ⟨row, back, er, eb⟩
    step as ⟨i8, e8⟩
    step as ⟨row', er'⟩
    refine ⟨_, rfl, by rw [eb]; simpa using v1, fun j hj => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · next c =>
      rw [er', Array.set_val_eq, get_set _ _ _ _ (by rw [row.property]; simp; omega)]
      split
      · next c' => rw [show j = p.val by omega, ← ey]; simp
      · rw [er, ← getElem!_pos v.val i7.val (by omega), ← c]; exact v2 j (by omega)
    · exact v2 j (by omega)
  · rintro it it' v e h
    unfold nextOf at e
    unfold pick.rows_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lw ▸ h⟩
theorem residue_spec (b) (k : Usize) (hk : 1 ≤ k.val ∧ k.val ≤ 16) : pick.residue b k ⦃ r => r.val = number (bytes b.val) % k.val ⦄ := by
  have big := @usize_big
  have lb : (bytes b.val).length = 64 := by simp
  unfold pick.residue pick.residue_loop
  refine index_loop _ (fun i (r : Usize) => r.val = number ((bytes b.val).drop (64 - i)) % k.val) _ _ _ _ (by simp)
    (by rw [List.drop_of_length_le (by simp)]; simp [number]) ?_ ?_
  · rintro i it it' r hi e hr
    have hi : i.val < 64 := hi
    have r16 : r.val < 16 := by rw [hr]; exact (Nat.mod_lt _ (by omega)).trans_le hk.2
    unfold nextOf at e
    unfold pick.residue_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    refine spec_bind (array_index b i1 (by simp; omega)) fun y ey => ?_
    have y8 : y.val < 2 ^ 8 := y.hBounds
    step as ⟨i4, e4⟩
    simp only [core.convert.num.FromUsizeU8.from_val_eq] at e4
    step as ⟨o, eo⟩
    refine ⟨_, rfl, ?_⟩
    rw [show 64 - (i.val + 1) = i1.val by omega, residue_step _ (show i1.val < (bytes b.val).length by omega),
      show i1.val + 1 = 64 - i.val by omega, ← hr, eo, e4, e0, ← getElem!_pos (bytes b.val) i1.val (by omega), bytes_get, ← ey, byte_val]
  · rintro it it' r e h
    unfold nextOf at e
    unfold pick.residue_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem high_cast (y : ℕ) : (((y + 523776 / 2 - 1) / 523776 % 16 % 2 ^ 8 : ℕ) : ℤ) = ((y : ℤ) + G / 2 - 1) / G % 16 := by
  rw [Nat.mod_eq_of_lt (a := _ % 16) (by omega), Nat.add_sub_assoc (by norm_num), add_sub_assoc, show G = 523776 from rfl]
  push_cast; rfl
/-- The first loop of pick. -/
theorem split_spec (hρ : ρ.Sizes) (a : Slice U32) {A : ℕ → ℤ} (ha : a.length = ρ.nP ∧ ∀ p < ρ.nP, ((a.val[p]!).val : ℤ) = A p ∧ (a.val[p]!).val < q)
    (w : alloc.vec.Vec U8) (v : alloc.vec.Vec I32) (hw : w.val = []) (hv : v.val = []) : pick.pick_loop0 ⟨0#usize, a.len⟩ a w v
      ⦃ r s => IsHigh ρ r.val (fun p => (A p + G / 2 - 1) / G) ∧ IsCentred ρ s.val fun p => place (A p) ⦄ := by
  have big := @usize_big
  have ec := cell_val
  have zP := hρ.nP
  have la : a.val.length = ρ.nP := ha.1
  have ll : a.len.val = ρ.nP := by rw [← la]; simp
  unfold pick.pick_loop0
  refine index_loop _ (fun i (s : alloc.vec.Vec U8 × alloc.vec.Vec I32) =>
      (s.1.val.length = i ∧ ∀ p < i, ((s.1.val[p]!).val : ℤ) = (A p + G / 2 - 1) / G % 16) ∧
      s.2.val.length = i ∧ ∀ p < i, (s.2.val[p]!).val = place (A p) ∧ |place (A p)| ≤ 261888) _ _ _ _ (by simp) (by simp [hw, hv]) ?_ ?_
  · rintro p it it' ⟨r, s⟩ hp e ⟨⟨r1, r2⟩, s1, s2⟩
    have hp : p.val < ρ.nP := ll ▸ hp
    dsimp only at r1 r2 s1 s2
    obtain ⟨a1, a2⟩ := ha.2 _ hp
    have a2 : (a.val[p.val]!).val < 8380417 := a2
    unfold nextOf at e
    unfold pick.pick_loop0.body
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (slice_index a p (by omega)) fun y ey => ?_
    rw [← ey] at a1 a2
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨r', er⟩
    refine spec_bind (slice_index a p (by omega)) fun y' ey' => ?_
    rw [← ey] at ey'
    subst ey'
    refine spec_bind (centred_spec _ (by omega)) fun c hc => ?_
    step as ⟨s', es⟩
    refine ⟨_, rfl, by rw [er]; simp [r1], fun j hj => ?_, by rw [es]; simp [s1], fun j hj => ?_⟩ <;> dsimp only
    · rw [er, get_concat]
      split
      · next c' =>
        rw [c', r1, ← a1, UScalar.cast_val_eq]
        rw [e5, e4, e3, e2, e1, ec]
        exact high_cast _
      · exact r2 j (by omega)
    · rw [es, get_concat]
      split
      · next c' =>
        have := place_range (A j)
        exact ⟨by rw [hc, c', s1, a1], by rw [abs_le]; omega⟩
      · exact s2 j (by omega)
  · rintro it it' ⟨r, s⟩ e h
    unfold nextOf at e
    unfold pick.pick_loop0.body
    simp only [e, bind_tc_ok]
    rw [ll] at h
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Choice
end Refine.RimeEarned
