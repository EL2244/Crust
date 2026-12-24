import Refine.OutsideTables.Proof.Sums.Attempt
/-! # What one helper adds to all sums -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open outside_tables.order (Order)
open seed_engine (Abort)

theorem counts_at (o : Order) (i : Usize) (k : ℕ) (e : i.val = k) (hk : k < 3) : o.counts.index_usize i ⦃ r => r.val = count o k ⦄ := by
  subst e
  step as ⟨x, ex⟩
  rw [ex, count]; simp [nats, hk]
theorem index_mut_at {T : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i ⦃ x back => x = v.val[i.val] ∧ back = v.set i ⦄ := by
  rw [alloc.vec.Vec.index_mut_slice_index]; exact alloc.vec.Vec.index_mut_usize_spec v i h
theorem sum_flat (f : ℕ → List ℕ) (n : ℕ) : ((List.range n).flatMap f).sum = ∑ y ∈ Finset.range n, (f y).sum := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.sum_append, ih, Finset.sum_range_succ]; simp
theorem sum_map_range (f : ℕ → ℕ) (n : ℕ) : ((List.range n).map f).sum = ∑ y ∈ Finset.range n, f y := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
abbrev EachDigits (d : alloc.vec.Vec U32) (J : ℕ → ℕ) : Prop := Holds (m := q) 1536 d.val fun i => J i

variable (W : Words64) {p : Profile} (h : Row p) {o : Order} (f : Fits p o) (a : Usize)
include h f
omit h in
theorem counts_le : count o 0 ≤ 128 ∧ count o 1 ≤ 512 ∧ count o 2 ≤ 128 := ⟨f.1, f.2.1, f.2.2.1⟩
theorem turn_lt : o.turn.val < 2 ^ 32 := by have := f.2.2.2.2.2.1; have := sizes h; omega
omit h in
theorem kits_eq : count o 1 = slots p * bundles p o := (Nat.mul_div_cancel' f.2.2.2.2.1).symm
omit f in
theorem lens_le (y : ℕ) : (attemptLens p o a.val y).sum ≤ 2 ^ 16 ∧ (bundleLens p o a.val y).sum ≤ 2 ^ 16 := by
  have z := sizes h; have few := rows_le h
  simp only [attemptLens, bundleLens, List.sum_cons, List.sum_nil, valLen, wireLens, productLens, ifIn]
  split_ifs <;> omega
include W
theorem sent_bytes_spec : hand.sent_bytes p o a ⦃ r => r.val = (handLens p o a.val).sum ⦄ := by
  have z := sizes h; have M := umax W; have c := counts_le f; have ht := turn_lt h f
  unfold hand.sent_bytes hand.sent_bytes_loop0 hand.sent_bytes_loop1 hand.sent_bytes_loop2
  step as ⟨s0, e0⟩
  refine spec_bind (counts_at o _ 0 rfl (by omega)) fun n en => ?_
  let A (k : ℕ) := ∑ y ∈ Finset.range k, ((attemptLens p o a.val y).sum + ifIn a.val (keepersOf p o.turn.val y) 64)
  let B (k : ℕ) := ∑ y ∈ Finset.range k, (bundleLens p o a.val y).sum
  let C (k : ℕ) := ∑ y ∈ Finset.range k, ifIn a.val (keepersOf p o.turn.val y) 64
  refine spec_bind (index_loop _ (fun k (s : Usize) => s.val = 32 * p.t.val + A k ∧ s.val ≤ 2 ^ 12 + 2 ^ 17 * k)
    (fun s : Usize => s.val = 32 * p.t.val + A (count o 0) ∧ s.val ≤ 2 ^ 25) _ _ _ (by simp) ⟨e0, by omega⟩ ?_ ?_) fun s1 ⟨e1, l1⟩ => ?_
  · rintro y it it' s hy e ⟨h1, h2⟩
    simp only [hand.sent_bytes_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (sizes_spec W h o y a ht (by omega)) fun l hl => ?_
    have g (i : Usize) (j : ℕ) (hj : i.val = j) (hi : j < 5) : l.index_usize i ⦃ x => x.val = (attemptLens p o a.val y.val)[j]! ⦄ :=
      spec_mono (seven hl i (by omega)) fun _ h => h.trans (by rw [hj]; exact left_at hi)
    have le := (lens_le h (o := o) a y.val).1
    have es : (attemptLens p o a.val y.val).sum = (attemptLens p o a.val y.val)[0]! + (attemptLens p o a.val y.val)[1]! + (attemptLens p o a.val y.val)[2]! +
        (attemptLens p o a.val y.val)[3]! + (attemptLens p o a.val y.val)[4]! := by simp [attemptLens, Nat.add_assoc]
    have last : (attemptLens p o a.val y.val)[4]! / keepers p = ifIn a.val (keepersOf p o.turn.val y.val) 64 := by
      show ifIn _ _ _ / _ = _
      unfold ifIn; split
      exacts [Nat.mul_div_cancel _ (by omega), Nat.zero_div _]
    have := ifIn_le a.val (keepersOf p o.turn.val y.val) 64
    refine spec_bind (g _ 0 rfl (by omega)) fun i0 g0 => spec_bind (g _ 1 rfl (by omega)) fun i1 g1 => spec_bind (Usize.add_spec (by omega)) fun p1 f1 => ?_
    refine spec_bind (g _ 2 rfl (by omega)) fun i2 g2 => spec_bind (Usize.add_spec (by omega)) fun p2 f2 => ?_
    refine spec_bind (g _ 3 rfl (by omega)) fun i3 g3 => spec_bind (Usize.add_spec (by omega)) fun p3 f3 => ?_
    refine spec_bind (g _ 4 rfl (by omega)) fun i4 g4 => spec_bind (Usize.add_spec (by omega)) fun p4 f4 => ?_
    refine spec_bind (g _ 4 rfl (by omega)) fun i5 g5 => spec_bind (keepers_spec (p := p) W h) fun k ek => ?_
    have : 0 < k.val := by omega
    step as ⟨d, ed⟩
    rw [g5, ek, last] at ed
    step as ⟨t, et⟩
    step as ⟨s', es'⟩
    exact ⟨_, rfl, by simp only [A, Finset.sum_range_succ] at *; omega, by omega⟩
  · rintro it it' s e ⟨h1, h2⟩
    simp only [hand.sent_bytes_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, en ▸ h1, by omega⟩
  refine spec_bind (counts_at o _ 1 rfl (by omega)) fun n1 en1 => spec_bind (slots_spec W h) fun κ eκ => ?_
  step as ⟨nb, enb⟩
  rw [en1, eκ] at enb
  have : nb.val ≤ 512 := by rw [enb]; exact (Nat.div_le_self ..).trans c.2.1
  refine spec_bind (index_loop _ (fun k (s : Usize) => s.val = s1.val + B k ∧ s.val ≤ 2 ^ 25 + 2 ^ 16 * k)
    (fun s : Usize => s.val = s1.val + B (bundles p o) ∧ s.val ≤ 2 ^ 27) _ _ _ (by simp) ⟨rfl, by omega⟩ ?_ ?_) fun s2 ⟨e2, l2⟩ => ?_
  · rintro y it it' s hy e ⟨h1, h2⟩
    simp only [hand.sent_bytes_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (sizes_spec W h o y a ht (by omega)) fun l hl => spec_bind (seven hl _ (by simp)) fun i5 g5 => ?_
    refine spec_bind (products_spec W h) fun w hw => spec_bind (bytes_at W (l := productLens p) (by simp only [productLens]; omega) (by simp only [productLens]; omega) _ hw) fun d ed => ?_
    have le := (lens_le h (o := o) a y.val).2
    have es : (bundleLens p o a.val y.val).sum = i5.val + d.val := by rw [g5, ed]; rfl
    step as ⟨t, et⟩
    step as ⟨s', es'⟩
    exact ⟨_, rfl, by simp only [B, Finset.sum_range_succ] at *; omega, by omega⟩
  · rintro it it' s e ⟨h1, h2⟩
    simp only [hand.sent_bytes_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [enb] at h1; exact h1, by omega⟩
  refine spec_bind (counts_at o _ 2 rfl (by omega)) fun n2 en2 => ?_
  refine index_loop _ (fun k (s : Usize) => s.val = s2.val + C k ∧ s.val ≤ 2 ^ 27 + 64 * k) _ _ _ _ (by simp) ⟨rfl, by omega⟩ ?_ ?_
  · rintro y it it' s hy e ⟨h1, h2⟩
    simp only [hand.sent_bytes_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (keepers_of_spec W h _ y ht (by omega)) fun K hK => spec_bind (contains_spec _ a) fun c hc => ?_
    rw [deref_val, hK] at hc
    have g := flag_val hc; have l := g ▸ ifIn_le _ _ 1
    simp only [lift, bind_tc_ok]
    step as ⟨t, et⟩
    rw [g, mul_comm, ifIn_mul] at et
    have := et ▸ ifIn_le _ _ _
    step as ⟨s', es'⟩
    exact ⟨_, rfl, by simp only [C, Finset.sum_range_succ] at *; omega, by omega⟩
  · rintro it it' s e ⟨h1, h2⟩
    simp only [hand.sent_bytes_loop2.body, e, bind_tc_ok, uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    simp only [h1, e2, e1, en2, A, B, C, handLens, List.sum_append, sum_flat, sum_map_range, Finset.sum_add_distrib, List.sum_singleton, bundles]
    omega

variable (b : Slice U8) (ha : a.val < p.m.val) (hb : b.val.length = (handLens p o a.val).sum)
include ha hb
theorem attempts_loop (K : alloc.vec.Vec hand.Kept) (D : Slice (alloc.vec.Vec U32)) {v : ℕ → Acc} {s : ℕ → Bytes}
    (hK : Each (HoldsKept p) (count o 0) K.val fun y => (v y, s y)) (hD : Each EachDigits (count o 0) D.val fun y => (v y).1) :
    let g := stepA p o a.val (partOf (handLens p o a.val) (bytes b.val))
    hand.add_helper_loop0 ⟨0#usize, K.len⟩ a b K D p o (.Ok 0#usize) ⦃ K' D' o' r => o' = o ∧
      ((∃ n, r = .Ok n ∧ n.val = off (handLens p o a.val) (5 * count o 0) ∧ (∀ y < count o 0, (g y).isSome) ∧
        Each (HoldsKept p) (count o 0) K'.val (fun y => (v y + (g y).getD 0, s y)) ∧ Each EachDigits (count o 0) D'.val fun y => (v y + (g y).getD 0).1) ∨
      (r = .Err .Malformed ∧ ∃ y < count o 0, g y = none)) ⦄ := by
  intro g
  have c := counts_le f; have ht := turn_lt h f
  unfold hand.add_helper_loop0
  refine index_loop _ (fun k (x : alloc.vec.Vec hand.Kept × Slice (alloc.vec.Vec U32) × core.result.Result Usize Abort) =>
    (∃ n, x.2.2 = .Ok n ∧ n.val = off (handLens p o a.val) (5 * k) ∧ (∀ y < k, (g y).isSome) ∧
      Each (HoldsKept p) (count o 0) x.1.val (patch 0 k (fun y => (v y + (g y).getD 0, s y)) fun y => (v y, s y)) ∧
      Each EachDigits (count o 0) x.2.1.val (patch 0 k (fun y => (v y + (g y).getD 0).1) fun y => (v y).1)) ∨
    (x.2.2 = .Err .Malformed ∧ (∃ y < count o 0, g y = none) ∧ x.1.val.length = count o 0 ∧ x.2.1.val.length = count o 0)) _ _ _ _ (by simp)
    (.inl ⟨_, rfl, rfl, by simp, hK.congr fun _ _ => (if_neg (by simp)).symm, hD.congr fun _ _ => (if_neg (by simp)).symm⟩) ?_ ?_
  · rintro y it it' ⟨K, D, r⟩ hy e hI
    have hy : y.val < count o 0 := by simpa [hK.1] using hy
    have len : K.val.length = count o 0 ∧ D.val.length = count o 0 := by
      rcases hI with ⟨_, -, -, -, u, w⟩ | ⟨-, -, u⟩
      exacts [⟨u.1, w.1⟩, u]
    simp only [hand.add_helper_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (index_mut_at K y (by omega)) ?_
    rintro ⟨k, back⟩ ⟨ek, rfl⟩
    refine spec_bind (Slice.index_mut_usize_spec D y (by simpa [len.2] using hy)) ?_
    rintro ⟨d, back⟩ ⟨ed, rfl⟩
    refine spec_bind (lend _) ?_
    rintro ⟨t, back⟩ ⟨et, eb⟩
    rcases hI with ⟨n, rfl, en, ok, u, w⟩ | ⟨rfl, bad, -⟩
    · have u' := u.2 y.val (len.1 ▸ hy); have w' := w.2 y.val (len.2 ▸ hy)
      rw [patch, if_neg (by omega)] at u' w'
      refine spec_bind (add_attempt_spec W h ht a b ha hb y n k t hy (by omega) en (ek ▸ u') (by rw [HoldsDigits, et, ed]; exact w')) ?_
      rintro ⟨r, k', t'⟩ (⟨x, n', m, rfl, en', hk, hd⟩ | ⟨m, rfl⟩)
      · have m : g y.val = some x := m
        refine (spec_ok _).2 ⟨_, rfl, .inl ⟨n', rfl, en', fun j hj => ?_, ?_, ?_⟩⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
          exacts [ok j c, by rw [m]; rfl]
        · rw [alloc.vec.Vec.set_val_eq]
          exact u.set _ (by rw [patch, if_pos (by omega), m]; exact hk) fun j _ ne => if_congr (by omega) rfl rfl
        · rw [Slice.set_val_eq]
          exact w.set _ (by rw [patch, if_pos (by omega), m, EachDigits, eb]; exact hd) fun j _ ne => if_congr (by omega) rfl rfl
      · exact (spec_ok _).2 ⟨_, rfl, .inr ⟨rfl, ⟨_, hy, m⟩, by simp [len.1], by simp [len.2]⟩⟩
    · simp only [hand.add_attempt, branch_err, bind_tc_ok, Take.passed_on, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, .inr ⟨rfl, bad, by simp [len.1], by simp [len.2]⟩⟩
  · rintro it it' ⟨K', D', r⟩ e hI
    simp only [hand.add_helper_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [show K.len.val = count o 0 by simp [hK.1]] at hI
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rcases hI with ⟨n, e, en, ok, u, w⟩ | ⟨e, bad, -⟩
    exacts [.inl ⟨n, e, en, ok, patch_all u, patch_all w⟩, .inr ⟨e, bad⟩]
theorem bundles_loop (K : alloc.vec.Vec (Array Both 2#usize)) (n κ : Usize) (r : core.result.Result Usize Abort) {v : ℕ → Vals × Vals} {Bad : Prop}
    (hn : n.val = bundles p o) (hκ : κ.val = slots p) (hK : Each (HasKit p) (count o 1) K.val v)
    (hr : (∃ m, r = .Ok m ∧ m.val = off (handLens p o a.val) (5 * count o 0) ∧ ¬ Bad) ∨ (r = .Err .Malformed ∧ Bad)) :
    let g := stepK p o a.val (partOf (handLens p o a.val) (bytes b.val))
    hand.add_helper_loop1 ⟨0#usize, n⟩ a b K p o κ r ⦃ K' o' r => o' = o ∧
      ((∃ m, r = .Ok m ∧ m.val = off (handLens p o a.val) (shownAt p o) ∧ ¬ Bad ∧ (∀ y < count o 1, (g y).isSome) ∧
        Each (HasKit p) (count o 1) K'.val fun y => v y + (g y).getD 0) ∨ (r = .Err .Malformed ∧ (Bad ∨ ∃ y < count o 1, g y = none))) ⦄ := by
  intro g
  have c := counts_le f; have ht := turn_lt h f; have all := kits_eq f; have z := sizes h; have M := umax W
  unfold hand.add_helper_loop1
  refine index_loop _ (fun k (x : alloc.vec.Vec (Array Both 2#usize) × core.result.Result Usize Abort) =>
    (∃ m, x.2 = .Ok m ∧ m.val = off (handLens p o a.val) (5 * count o 0 + 2 * k) ∧ ¬ Bad ∧ (∀ y < slots p * k, (g y).isSome) ∧
      Each (HasKit p) (count o 1) x.1.val (patch 0 (slots p * k) (fun y => v y + (g y).getD 0) v)) ∨
    (x.2 = .Err .Malformed ∧ (Bad ∨ ∃ y < count o 1, g y = none) ∧ x.1.val.length = count o 1)) _ _ _ _ (by simp) ?_ ?_ ?_
  · rcases hr with ⟨m, e, em, ok⟩ | ⟨e, bad⟩
    exacts [.inl ⟨m, e, em, ok, by simp, hK.congr fun _ _ => (if_neg (by simp)).symm⟩, .inr ⟨e, .inl bad, hK.1⟩]
  · rintro i it it' ⟨K, r⟩ hi e hI
    rw [hn] at hi
    have len : K.val.length = count o 1 := by
      rcases hI with ⟨_, -, -, -, -, u⟩ | ⟨-, -, u⟩
      exacts [u.1, u]
    have room := Nat.mul_le_mul_left (slots p) (show i.val + 1 ≤ bundles p o from hi)
    have few := Nat.le_mul_of_pos_left (i.val + 1) (show 0 < slots p by omega)
    simp only [hand.add_helper_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (Usize.mul_spec (by rw [hκ]; rw [Nat.mul_succ] at room; omega)) fun i1 e1 => ?_
    step as ⟨i2, e2⟩
    refine spec_bind (Usize.mul_spec (by rw [hκ, e2]; omega)) fun i3 e3 => ?_
    rw [hκ] at e1; rw [hκ, e2, Nat.mul_succ] at e3; rw [Nat.mul_succ] at room
    step as ⟨s, back, es, ls, eb⟩
    rcases hI with ⟨m, rfl, em, ok, fine, u⟩ | ⟨rfl, bad, -⟩
    · have hs : Each (HasKit p) (slots p) s.val fun t => v (slots p * i.val + t) := by
        rw [es, List.slice, e3, e1, Nat.add_sub_cancel_left]
        exact (u.slice _ _ (by omega)).congr fun t _ => if_neg (by omega)
      refine spec_bind (add_bundle_spec W h ht a b ha hb i m s hi (by rw [Nat.mul_succ] at few; omega) em hs) ?_
      rintro ⟨r, s'⟩ (⟨m', rfl, em', ok', hs'⟩ | ⟨rfl, bad⟩)
      · refine (spec_ok _).2 ⟨_, rfl, .inl ⟨m', rfl, em', ok, fun y hy => ?_, ?_⟩⟩
        · by_cases c : y < slots p * i.val
          · exact fine y c
          · have := ok' (y - slots p * i.val) (by rw [Nat.mul_succ] at hy; omega)
            simp only [show slots p * i.val + (y - slots p * i.val) = y by omega] at this
            exact this
        · rw [show (back s', core.result.Result.Ok m').1.val = K.val.setSlice! (slots p * i.val) s'.val by
            simp [eb, e1, alloc.vec.Vec.setSlice!]; rfl]
          refine (u.splice (y := fun y => v y + (g y).getD 0) hs' (by omega)).congr fun y _ => ?_
          simp only [patch, Nat.mul_succ]
          split_ifs <;> first | rfl | omega
      · exact (spec_ok _).2 ⟨_, rfl, .inr ⟨rfl, .inr ⟨_, by omega, bad⟩, by simp [eb, len]⟩⟩
    · simp only [hand.add_bundle, branch_err, bind_tc_ok, Take.passed_on, uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, .inr ⟨rfl, bad, by simp [eb, len]⟩⟩
  · rintro it it' ⟨K', r⟩ e hI
    simp only [hand.add_helper_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [hn, ← all] at hI
    refine (spec_ok _).2 ⟨_, rfl, rfl, ?_⟩
    rcases hI with ⟨m, e, em, ok, fine, u⟩ | ⟨e, bad, -⟩
    exacts [.inl ⟨m, e, em, ok, fine, patch_all u⟩, .inr ⟨e, bad⟩]

end Refine.OutsideTables.Proof
