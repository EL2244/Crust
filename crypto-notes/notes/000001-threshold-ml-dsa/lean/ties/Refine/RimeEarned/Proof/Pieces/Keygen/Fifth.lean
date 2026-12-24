import Refine.RimeEarned.Proof.Pieces.Keygen.Base
import Refine.RimeEarned.Proof.Pieces.Keygen.Image
import Refine.RimeEarned.Proof.Pieces.Shares
import Refine.RimeEarned.Proof.Group
/-! # Round 5 -/
noncomputable section
namespace Refine.RimeEarned.Pieces.Keygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime_earned rime_earned.capped rime_earned.pieces RimeCapped Fips204 Finset
open Refine.Mldsa (Poly SignedPoly Red AllRed rq ri si vq IsMatrix)
open Rime (ascii xorBytes)
open RimeCappedAny (Parties subsets bitset holding whole Size)
open Basics
set_option linter.unusedSectionVars false
variable [rime_earned.Ext] {φ : Fns} {x : params.Row} {ρ : Row} {gx : group.Group} {g : Group}
variable {bx : transcript.Transcript} {t : Board} {y : keygen.KeyGen} {u : Run}

omit [rime_earned.Ext] in
theorem mapM_snoc {α β : Type} (f : α → Option β) (l : List α) (a : α) :
    (l ++ [a]).mapM f = (l.mapM f).bind fun xs => (f a).map fun x => xs ++ [x] := by
  rw [List.mapM_append]
  cases l.mapM f <;> cases h : f a <;> simp [h]
theorem matrix_row_spec (h : IsRow x ρ) (rho) : group.matrix x.set rho
    ⦃ (Gives (fun m (A : Matrix ρ.P) => IsMatrix m A) · (matrix ρ (bytes rho.val))) ⦄ := by
  have key (P) (e : Mldsa.par x.set = P) : group.matrix x.set rho
      ⦃ (Gives (fun m (A : Matrix P) => IsMatrix m A) · (must .nobody (expandA P real Mldsa.used (bytes rho.val)))) ⦄ := by
    subst e; exact matrix_spec _ _
  exact key _ h.set
theorem seed_at (w : alloc.vec.Vec U8) (i j : Usize) (a : ℕ) (hi : i.val = 32 * a) (hj : j.val = 32 * a + 32) (h : 32 * a + 32 ≤ w.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U8) w ⟨i, j⟩ ⦃ s => bytes s.val = part (bytes w.val) (32 * a) 32 ⦄ := by
  step as ⟨r, hr⟩
  rw [hr, part, ← bytes_drop, ← bytes_take]; simp [List.slice, hi, hj]
theorem add_dealt_spec (C : Computes φ) (h : Core φ y u) (hs : HasSeeds False y.seeds.val u) (hsalt : bytes y.run.salt.val = u.t.salt φ)
    (d : ℕ → Bool) (hd : ∀ m, d m = true ↔ u.Deals m) {n} (hn : n = u.t.d.ρ.l + u.t.d.ρ.k) (sum : Slice SignedPoly) (h0 : Holds n sum.val 0) :
    keygen.KeyGen.add_dealt y sum ⦃ b r => let x := (u.held.filter d).mapM fun m => piece φ u.t.d.ρ (u.seeds m) (u.t.salt φ) m
      (b = true ↔ x.isSome) ∧ ∃ Z, Holds n r.val Z ∧ Within (256 * n) (2 ^ 20) Z ∧ ∀ xs ∈ x, ∀ p < 256 * n, Z p = (xs.map (whole · p)).sum ⦄ := by
  have := usize_big
  have hl := h.held_le
  obtain ⟨c1, c2⟩ := units_held h.board.row u.i
  change u.held.length * _ ≤ _ at c2
  generalize hc : units u.t.d.ρ = c at c1 c2
  unfold keygen.KeyGen.add_dealt
  refine spec_bind (piece_shape_spec h.board.d.row) fun o ho => ?_
  simp only [wipe.Wiped.new, bind_tc_ok]
  step as ⟨v, ev, lv⟩
  · exact clone_poly _ (fun _ => rfl) _
  unfold keygen.KeyGen.add_dealt_loop
  let f (m : ℕ) := piece φ u.t.d.ρ (u.seeds m) (u.t.salt φ) m
  refine index_loop _ (fun k (s : alloc.vec.Vec U8 × Slice SignedPoly × Bool × alloc.vec.Vec SignedPoly) => s.1 = y.seeds ∧
    (s.2.2.1 = true ↔ (((u.held.take k).filter d).mapM f).isSome) ∧ (∃ Z, Holds n s.2.1.val Z ∧ Within (256 * n) (k * (c + 1)) Z ∧
      ∀ xs ∈ ((u.held.take k).filter d).mapM f, ∀ p < 256 * n, Z p = (xs.map (whole · p)).sum) ∧
    s.2.2.2.val.length = n) _ _ _ _ (by simp) ?_ ?_ ?_
  · exact ⟨rfl, by simp, ⟨0, h0, fun _ _ => by simp, by simp⟩, lv.trans (by simp [h0.1])⟩
  · rintro a it it' ⟨w, s, good, x⟩ ha en ⟨rfl, g, ⟨Z, z1, z2, z3⟩, x1⟩
    have ha : a.val < u.held.length := by simpa [h.held_len] using ha
    have m1 : a.val * (c + 1) + (c + 1) ≤ u.held.length * (c + 1) := Nat.succ_mul .. ▸ Nat.mul_le_mul_right _ ha
    dsimp only at g z1 x1
    simp only [keygen.KeyGen.add_dealt_loop.body, en, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
    refine spec_bind (deals_spec h a ha) fun b hb => ?_
    rw [take_succ_get _ _ ha, List.filter_append]
    split_ifs with c'
    · have dm := hb.1 c'
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      refine spec_bind (seed_at _ i3 i5 a.val e3 (by omega) (by rw [h.lens.2]; omega)) fun sd hsd => ?_
      rw [hs a.val ha (.inr dm)] at hsd
      refine spec_bind (vec_index _ a (h.held_len ▸ ha)) fun m hm => ?_
      have em : m.val = u.held[a.val]! := by rw [hm, h.held_at ha]
      refine spec_bind (piece_spec C h.board.d.row ho sd _ m x.slice (x1.trans hn)) fun ⟨b1, s1⟩ ⟨p1, Y, y1, y2, y3⟩ => ?_
      rw [hsd, hsalt, em] at p1 y3
      rw [← hn] at y1 y2 y3
      rw [hc] at y2
      refine spec_bind (add_whole_spec s _ (b := a.val * (c + 1)) z1 (by rw [deref_val]; exact y1) le_rfl z2 (by omega) y2 (by omega)) fun r ⟨r1, r2⟩ => ?_
      have fl : [u.held[a.val]!].filter d = [u.held[a.val]!] := List.filter_eq_self.2 fun m hm => by
        rw [List.mem_singleton.1 hm]; exact (hd _).2 dm
      rw [fl, mapM_snoc]
      refine (spec_ok _).2 ⟨_, rfl, rfl, ?_, ⟨_, r1, by rwa [Nat.succ_mul a.val], fun xs hxs p hp => ?_⟩, y1.1⟩
      · rw [Bool.and_eq_true, g, p1]
        cases ((u.held.take a.val).filter d).mapM f <;> simp [f]
      · obtain ⟨xs', e1, e2⟩ := Option.bind_eq_some_iff.1 (Option.mem_def.1 hxs)
        obtain ⟨z, e3, rfl⟩ := Option.map_eq_some_iff.1 e2
        rw [List.map_append, List.sum_append, ← z3 xs' e1 p hp]
        simp [whole, y3 z e3 p hp]
    · have fl : [u.held[a.val]!].filter d = [] := by simpa using fun e => c' (hb.2 ((hd _).1 e))
      rw [fl, List.append_nil]
      exact (spec_ok _).2 ⟨_, rfl, rfl, g, ⟨Z, z1, fun p hp => (z2 p hp).trans (by rw [Nat.succ_mul a.val]; omega), z3⟩, x1⟩
  · rintro it it' ⟨w, s, good, x⟩ en ⟨rfl, g, ⟨Z, z1, z2, z3⟩, -⟩
    simp only [keygen.KeyGen.add_dealt_loop.body, en, bind_tc_ok]
    have e : (alloc.vec.Vec.len y.held).val = u.held.length := by simpa using h.held_len
    rw [e, List.take_length] at g z3
    rw [e] at z2
    exact (spec_ok _).2 ⟨_, rfl, g, Z, z1, fun p hp => (z2 p hp).trans (by omega), z3⟩
omit [rime_earned.Ext] in
theorem sum_erase (f : ℕ → ℤ) (N i : ℕ) : (((List.range' 1 N).erase i).map f).sum = ((List.range' 1 N).map fun j => if j = i then 0 else f j).sum := by
  rw [List.Nodup.erase_eq_filter (List.nodup_range' ..)]
  generalize List.range' 1 N = l
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : a = i <;> simp [c, ih]
theorem add_masks_spec (C : Computes φ) (h : Core φ y u) (hp : HasPairs y.pairs.val u) (hsalt : bytes y.run.salt.val = u.t.salt φ)
    {c} (hc : c ≤ 8) (z : Slice Poly) {Z} (hz : Mods c z.val Z) : keygen.KeyGen.add_masks y z ⦃ r => Mods c r.val fun p => Z p + (u.others.map fun j =>
      (if u.i < j then 1 else -1) * (num (φ.HW "keygen-mask" [u.pair j, u.t.salt φ] (2560 * c)) (10 * p) 10 : ℤ)).sum ⦄ := by
  have N := h.board.N
  have := usize_big
  unfold keygen.KeyGen.add_masks
  refine spec_bind (parties_spec h.board.d) fun n hn => ?_
  step as ⟨n1, h1⟩
  unfold keygen.KeyGen.add_masks_loop
  let f (p j : ℕ) : ℤ := if j = u.i then 0 else
    (if u.i < j then 1 else -1) * (num (φ.HW "keygen-mask" [u.pair j, u.t.salt φ] (2560 * c)) (10 * p) 10 : ℤ)
  refine span_loop steps16 _ (fun k (r : Slice Poly) => Mods c r.val fun p => Z p + ((List.range' 1 (k - 1)).map (f p)).sum) _ _ _ _
    (by simpa using hz) ?_ ?_
  · intro j it it' r j1 j2 en hr
    have j1 : 1 ≤ j.val := j1
    simp only [keygen.KeyGen.add_masks_loop.body, en, bind_tc_ok]
    simp only [map_succ _ j1, List.sum_append, List.sum_singleton]
    show (if _ then _ else _) ⦃ _ ⦄
    have lr := hr.1
    split_ifs with d
    · have ne : j.val ≠ u.i := fun e => by simp [bne_iff_ne, UScalar.eq_equiv, h.party.1, e] at d
      refine spec_bind (own_pair_spec (N := u.t.d.ρ.N) h.lens.1 j ⟨j1, by omega⟩) fun k hk => ?_
      step as ⟨i2, h2⟩
      have e2 : i2.val = 2560 * c := by simpa [lr] using h2
      refine spec_bind (C.mask k _ i2 (by omega)) fun w hw => ?_
      have lw := length_of hw
      rw [HW_length] at lw
      refine spec_bind (add_mask_spec _ hc (by rw [deref_val]; omega) _ r hr) fun r' h' => (spec_ok _).2 (.inl ⟨_, rfl, ?_⟩)
      rw [deref_val, hw, hk, hp j.val j1 (by omega) ne, hsalt, e2] at h'
      refine h'.congr fun p _ => ?_
      simp only [f, if_neg ne, add_assoc, decide_eq_true_eq, UScalar.lt_equiv, h.party.1]
    · have e : j.val = u.i := by simpa [bne_iff_ne, UScalar.eq_equiv, h.party.1] using d
      exact (spec_ok _).2 (.inl ⟨_, rfl, hr.congr fun p _ => by simp [f, e]⟩)
  · intro it it' r en hr
    simp only [keygen.KeyGen.add_masks_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hr.congr fun p _ => ?_⟩
    rw [max_eq_right (by show 1 ≤ _; omega), h1, hn, Nat.add_sub_cancel, Run.others, Description.parties, sum_erase]
theorem fifth_spec (C : Computes φ) (h : IsRun φ 4 y u) (hr : u.t.round = 5) :
    keygen.KeyGen.fifth y ⦃ r y' => Gives (Makes φ 5 u y') r (u.fifth φ) ⦄ := by
  obtain ⟨f4, salt, rho⟩ := h.board.fourth (by omega)
  have := usize_big
  obtain ⟨k6, k8, -⟩ := h.board.d.row.sizes.k
  unfold keygen.KeyGen.fifth Run.fifth
  refine spec_bind (image_len_spec h.board.d.row) fun len hlen => ?_
  refine spec_bind (both_spec h.board.d.row.first) fun n hn => spec_bind (Sh.zeros_spec _ (fun _ => rfl) _ rfl n) fun v h0 => ?_
  simp only [wipe.Wiped.new, bind_tc_ok, lift, alloc.vec.Vec.deref_mut, full]
  rw [hn] at h0
  refine spec_bind (add_dealt_spec C h.toCore (fun a ha c => h.seeds a ha (.inl (by norm_num))) salt (fun m => decide (u.Deals m))
    (by simp) rfl v.slice h0) fun ⟨b, s1⟩ ⟨g, Z, z1, z2, z3⟩ => ?_
  show (if _ then _ else _) ⦃ _ ⦄
  cases e : (u.held.filter fun m => decide (u.Deals m)).mapM fun m => piece φ u.t.d.ρ (u.seeds m) (u.t.salt φ) m with
  | none =>
    rw [e] at g
    rw [if_neg (by simpa using g)]
    exact (spec_ok _).2 rfl
  | some xs =>
    rw [e] at g
    rw [if_pos (by simpa using g), must_some, ok_bind]
    refine spec_bind (matrix_row_spec h.board.d.row _) fun r hm => ?_
    rw [rho] at hm
    rcases cases_of hm with ⟨m, A, rfl, eA, hA⟩ | ⟨w, rfl, eA⟩
    swap
    · rw [eA]; exact then_err (then_leave ((spec_ok _).2 rfl))
    rw [eA, ok_bind]
    refine then_ok ?_
    have z4 : Holds (u.t.d.ρ.l + u.t.d.ρ.k) s1.val fun p => (xs.map (whole · p)).sum := z1.congr fun p hp => z3 xs e p hp
    refine spec_bind (image_spec hA _ (by rw [deref_val]; exact z4) fun p hp => z3 xs e p hp ▸ z2 p hp) fun t ht => ?_
    refine spec_bind (add_masks_spec C h.toCore h.pairs salt k8 t.slice ht) fun s4 h4 => ?_
    step as ⟨i2, h2⟩
    step as ⟨o, _, lo⟩
    have lo : o.val.length = 736 * u.t.d.ρ.k + 32 := lo.trans (by rw [h2, hlen])
    refine spec_bind (put_image_spec _ k8 (by rw [deref_val]; exact h4) o.slice (by show _ ≤ o.val.length; omega)) fun s7 w7 => ?_
    have l7 : s7.val.length = 736 * u.t.d.ρ.k + 32 := w7.length.trans lo
    step as ⟨s8, back, e8, l8, b8⟩
    · show len.val ≤ s7.val.length; omega
    refine spec_bind (draw_spec C h.root _ "commit-fresh" ?_ _) fun w hw => ?_
    · rw [Array.val_to_slice]; decide
    step as ⟨s11, e11⟩
    · rw [l8]; simp [l7, hlen]
    have pk := w7.take
    rw [packed_length _ _ _ (by norm_num)] at pk
    have eo : bytes (back s11).val = bytes (s7.val.take (32 * 23 * u.t.d.ρ.k)) ++ u.draw φ "commit-fresh" 0 := by
      have l7' : ({ slice := s7 } : alloc.vec.Vec U8).val = s7.val := rfl
      rw [b8, e11, l7', setSlice_fit _ _ _ (by simp [l7, hlen]), bytes_append, bytes_append, Array.val_to_slice, hw,
        List.drop_of_length_le (by simp [l7, hlen]), hlen]
      exact List.append_nil _
    rw [pk] at eo
    refine spec_bind (C.contribution _ _ _ _) fun a ha => ?_
    refine spec_bind (vec_bytes (arr_bytes ha)) fun v6 h6 => (spec_ok _).2 ?_
    rw [h.board.d.did, f4, h.party.1, deref_val, eo] at h6
    exact ⟨h6, by simp, ⟨⟨h.board, h.seed, h.party, h.root, h.held, h.lens⟩, h.pairs, fun a ha _ => h.seeds a ha (.inl (by norm_num)),
      ⟨eo, fun _ => by simp [packed_length, Run.draw]⟩, h.mine, h.pledge⟩, rfl⟩
end Refine.RimeEarned.Pieces.Keygen
