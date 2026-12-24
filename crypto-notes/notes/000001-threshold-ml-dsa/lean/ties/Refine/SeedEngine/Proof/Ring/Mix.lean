import Refine.SeedEngine.Proof.Ring.Pairs
/-! # The fold of whole entries at a coin -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

theorem mix_one {b : ℕ} (h1 : 1 ≤ b) {A B : ℕ → R} (one : ∑ m ∈ range b, A m = 1) :
    B 0 + ∑ m ∈ Ico 1 b, A m * (B m - B 0) = ∑ m ∈ range b, A m * B m := by
  rw [SeedEngine.Proof.Check.sum_range_split h1] at one ⊢
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  linear_combination (-B 0) * one
theorem wipe_slice {T : Type} {d : zeroize.DefaultIsZeroes T} (h : Wipes (zeroize.Zeroize.Blanket d)) (s : Slice T) :
    Slice.Insts.ZeroizeZeroize.zeroize d s ⦃ _ => True ⦄ := by
  obtain ⟨m, hm⟩ := h.each s.val
  simp only [Slice.Insts.ZeroizeZeroize.zeroize, show zeroize.each (zeroize.Zeroize.Blanket.zeroize d) s.val = ok m from hm, bind_tc_ok, spec_ok]
theorem flat_ok {T : Type} (w : Words64) (s : Slice (Array T 256#usize)) (h : s.val.length < 2 ^ 50) :
    core.slice.SliceArray.as_flattened_mut s ⦃ _ back => ∀ t, (back t).val.length = s.val.length ⦄ := by
  have e : (s.val.flatMap fun a => a.val).length = 256 * s.val.length := by
    rw [List.length_flatMap, List.map_congr_left (g := fun _ => 256) fun a _ => len_array a]
    simp [Nat.mul_comm]
  unfold core.slice.SliceArray.as_flattened_mut core.slice.SliceArray.as_flattened
  rw [dif_pos (by have := big w; omega)]
  rw [bind_tc_ok]
  exact (spec_ok _).2 fun t => by simp

variable (w64' : Words64) (L : Laws I φ) (root : modulusK x = 0)
include w64' L root

theorem spread_all_spec (a : Slice (Poly W)) (h : a.val.length ≤ 8) : check.ring.spread_all I a ⦃ r => r.val.length = a.val.length ∧
    ∀ l < 8, ∀ j, rd (ev (cell φ l) x) r.val j = rd (ev φ x) a.val j ⦄ := by
  unfold check.ring.spread_all check.ring.spread_all_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec (Eight W)) => r.val.length = k ∧ ∀ l < 8, ∀ j < k, rd (ev (cell φ l) x) r.val j = rd (ev φ x) a.val j)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' r hk e ⟨g1, g2⟩
    have hk : k.val < a.val.length := by simpa using hk
    simp only [check.ring.spread_all_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_at a k hk) fun c ec => spec_bind (spread_ev (x := x) L c) fun c1 e1 => spec_bind (push_ok w64' r c1 (by omega)) fun r' er => ?_
    refine (spec_ok _).2 ⟨_, rfl, by simp [er, g1], fun l hl j hj => ?_⟩
    rw [er, rd_push, g1]
    split
    · next s => rw [s, ec.rd, e1 l hl]
    · next s => exact g2 l hl j (by omega)
  · rintro it it' r e ⟨g1, g2⟩
    have g1 : r.val.length = a.val.length := by simpa using g1
    simp only [check.ring.spread_all_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, g1, fun l hl j => ?_⟩
    by_cases c : j < a.val.length
    · exact g2 l hl j (by simpa using c)
    · rw [rd_past (by omega), rd_past (by omega)]

theorem mix_blocks {b : ℕ} (h1 : 1 ≤ b) (hb : b ≤ 8) (room : lam.eight.Room W) (hr : Roomy room) (v : Slice (Poly W)) (size i : Usize)
    (hs : size.val < 2 ^ 56) (hi : i.val < 2 ^ 57) (weights : Slice (Eight W)) (lw : weights.val.length = b) {A : ℕ → R}
    (hw : ∀ l < 8, ∀ m, rd (ev (cell φ l) x) weights.val m = A m) (sum : Long W) (part : Slice (Eight W)) (lp : part.val.length = 2) {first : Eight W}
    (h0 : At part.val 0 first) (hf : ∀ l < 8, ev (cell φ l) x first = blk (rd (ev φ x) v.val) size.val 0 (i.val + l))
    (hsum : ∀ l < 8, ev (cell φ l) x sum = ev (cell φ l) x first) (stop : Usize) (es : stop.val = b) :
    check.ring.mix_places_loop I ⟨1#usize, stop⟩ room v size i weights sum part ⦃ room' r part' => Roomy room' ∧ part'.val.length = 2 ∧
      ∀ l < 8, let B (m : ℕ) := blk (rd (ev φ x) v.val) size.val m (i.val + l)
        ev (cell φ l) x r = B 0 + ∑ m ∈ Ico 1 b, A m * (B m - B 0) ⦄ := by
  unfold check.ring.mix_places_loop
  refine index_loop _ (fun k (s : lam.eight.Room W × Long W × Slice (Eight W)) => 1 ≤ k ∧ Roomy s.1 ∧ s.2.2.val.length = 2 ∧ At s.2.2.val 0 first ∧
    ∀ l < 8, ev (cell φ l) x s.2.1 = blk (rd (ev φ x) v.val) size.val 0 (i.val + l) + ∑ m ∈ Ico 1 k,
      A m * (blk (rd (ev φ x) v.val) size.val m (i.val + l) - blk (rd (ev φ x) v.val) size.val 0 (i.val + l))) _ _ _ _ (by simp; omega)
    ⟨by simp, hr, lp, h0, fun l hl => by simp [hsum l hl, hf l hl]⟩ ?_ ?_
  · rintro m it it' ⟨room, sum, part⟩ hm e ⟨g0, g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    simp only [check.ring.mix_places_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_lend part 1#usize (by simp; omega)) ?_
    rintro ⟨a, back⟩ ⟨-, eb⟩
    refine spec_bind (places_spec w64' L root v size m i a hs (by omega) hi) fun a1 e1 => ?_
    have l1 : (back a1).val.length = 2 := by simp [eb, g2]
    refine spec_bind (slice_at _ 1#usize (by simp; omega)) fun a2 e2 => spec_bind (slice_at _ 0#usize (by simp; omega)) fun a3 e3 => ?_
    have k0 : At (back a1).val 0 first := eb a1 ▸ g3.set_ne _ (by simp)
    obtain rfl := e3.eq k0
    rw [eb] at e2
    obtain rfl := e2.eq (at_set a1 (by simp; omega))
    refine spec_bind (minus8 (x := x) L a2 a3) fun a4 e4 => spec_bind (slice_put _ 1#usize a4 (by simp; omega)) fun p2 ep => ?_
    have l2 : p2.val.length = 2 := by rw [ep, List.length_set, l1]
    refine spec_bind (slice_at weights m (by omega)) fun a5 e5 => spec_bind (slice_at p2 1#usize (by simp; omega)) fun a6 e6 => ?_
    rw [ep] at e6
    obtain rfl := e6.eq (at_set a4 (by rw [l1]; simp))
    refine spec_bind (room_add L x room g1 sum a5 a6) ?_
    rintro ⟨room1, sum1⟩ ⟨r1, e7⟩
    refine (spec_ok _).2 ⟨_, rfl, by omega, r1, l2, ep ▸ k0.set_ne _ (by simp), fun l hl => ?_⟩
    dsimp only
    rw [e7 l hl, g4 l hl, sum_Ico_succ_top g0, e4 l hl, e1 l hl, hf l hl, ← e5.rd (ev (cell φ l) x), hw l hl, add_assoc]
  · rintro it it' ⟨room, sum, part⟩ e ⟨-, g1, g2, -, g4⟩
    simp only [check.ring.mix_places_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, g2, es ▸ g4⟩

theorem mix_places_spec {b : ℕ} (h1 : 1 ≤ b) (hb : b ≤ 8) (room : lam.eight.Room W) (hr : Roomy room) (v : Slice (Poly W)) (size i : Usize)
    (hs : size.val < 2 ^ 56) (hi : i.val < 2 ^ 57) (weights : Slice (Eight W)) (lw : weights.val.length = b) {A : ℕ → R}
    (hw : ∀ l < 8, ∀ m, rd (ev (cell φ l) x) weights.val m = A m) (one : ∑ m ∈ range b, A m = 1) (sum : Long W) (part : Slice (Eight W))
    (lp : part.val.length = 2) : check.ring.mix_places I room v (size, i) weights sum part ⦃ room' _ part' => Roomy room' ∧ part'.val.length = 2 ∧
      ∀ l < 8, rd (ev (cell φ l) x) part'.val 0 = ∑ m ∈ range b, A m * blk (rd (ev φ x) v.val) size.val m (i.val + l) ⦄ := by
  unfold check.ring.mix_places
  refine spec_bind (slice_lend part 0#usize (by simp; omega)) ?_
  rintro ⟨a, back⟩ ⟨-, eb⟩
  refine spec_bind (places_spec w64' L root v size 0#usize i a hs (by simp) hi) fun a1 e1 => spec_bind (array_to sum 256#usize (by simp)) ?_
  rintro ⟨s, back1⟩ ⟨es, eb1⟩
  have l1 : (back a1).val.length = 2 := by simp [eb, lp]
  have k0 : At (back a1).val 0 a1 := eb a1 ▸ at_set a1 (by simp; omega)
  refine spec_bind (slice_at _ 0#usize (by simp; omega)) fun a2 e2 => ?_
  obtain rfl := e2.eq k0
  have la : a2.val.length = 256 := len_array a2
  refine spec_bind (whole_array a2) fun s1 e3 => spec_bind (copy_spec _ s s1 (by rw [es, e3, la]; simp)) fun s2 e4 => ?_
  refine spec_bind (array_from _ 256#usize (by simp)) ?_
  rintro ⟨s3, back2⟩ ⟨e5, eb2⟩
  have l3 : s3.val.length = 256 := by rw [e5]; simp
  refine spec_bind (lanes_default L) fun z hz => spec_bind (fill_spec s3 z (lanes_clone L z)) fun s4 e6 => ?_
  have e7 : (back2 s4).val = a2.val ++ List.replicate 256 z := by
    rw [eb2 s4 (by rw [e6, List.length_replicate, l3]; rfl), eb1 s2 (by rw [e4, e3, la]; rfl), e4, e3, e6, l3,
      List.take_left' (la.trans (by simp))]
  refine spec_bind (mix_blocks w64' L root h1 hb room hr v size i hs hi weights lw hw (back2 s4) _ l1 k0 e1 (fun l _ => ?_) _ (by simpa using lw)) ?_
  · rw [ev, sm_cut (k := 256) (by simp) fun j hj _ => by rw [e7, rd_append, if_neg (by omega), rd_replicate _ (hz l)]]
    exact sm_congr fun j hj => by rw [e7, rd_append, if_pos (by omega)]
  rintro ⟨room1, sum3, part2⟩ ⟨r1, l2, e8⟩
  refine spec_bind (reduce8 L root sum3) fun a3 e9 => spec_bind (slice_put part2 0#usize a3 (by simp; omega)) fun p3 ep => ?_
  refine (spec_ok _).2 ⟨r1, by simp [ep, l2], fun l hl => ?_⟩
  rw [ep, rd_set, if_pos ⟨rfl, by simp; omega⟩, e9 l hl, e8 l hl]
  exact mix_one (B := fun m => blk (rd (ev φ x) v.val) size.val m (i.val + l)) h1 one

omit w64' root in
theorem take_places_spec (v : Slice (Poly W)) (a b : Usize) (hab : a.val ≤ b.val) (hb : b.val ≤ v.val.length) (part : Eight W) :
    check.ring.take_places I v a b part ⦃ r => r.val.length = v.val.length ∧ ∀ j, rd (ev φ x) r.val j =
      if a.val ≤ j ∧ j < b.val then ev (cell φ (j % 8)) x part else rd (ev φ x) v.val j ⦄ := by
  unfold check.ring.take_places check.ring.take_places_loop
  refine index_loop _ (fun k (r : Slice (Poly W)) => a.val ≤ k ∧ r.val.length = v.val.length ∧ ∀ j, rd (ev φ x) r.val j =
    if a.val ≤ j ∧ j < k then ev (cell φ (j % 8)) x part else rd (ev φ x) v.val j) _ _ _ _ hab ⟨le_rfl, rfl, fun j => (if_neg (by omega)).symm⟩ ?_ ?_
  · rintro k it it' r hk e ⟨g0, g1, g2⟩
    simp only [check.ring.take_places_loop.body, e, bind_tc_ok]
    refine spec_bind (take_ev (x := x) L part k) fun c ec => spec_bind (slice_put r k c (by omega)) fun r' er => ?_
    refine (spec_ok _).2 ⟨_, rfl, by omega, by simp [er, g1], fun j => ?_⟩
    rw [er, rd_set]
    split
    · next s => rw [s.1, if_pos (by omega), ec]
    · next s => rw [g2]; exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨-, g⟩
    simp only [check.ring.take_places_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

theorem mix_spec (v : alloc.vec.Vec (Poly W)) (a : Slice (Poly W)) {b : ℕ} (h1 : 1 ≤ b) (hb : b ≤ 8) (ha : a.val.length = b)
    (one : ∑ m ∈ range b, rd (ev φ x) a.val m = 1) (hv : v.val.length < 2 ^ 50) :
    check.ring.mix I v a ⦃ r => r.val.length = upto v.val.length b ∧ ∀ k < upto v.val.length b,
      rd (ev φ x) r.val k = ∑ m ∈ range b, rd (ev φ x) a.val m * rd (ev φ x) v.val (m * upto v.val.length b + k) ⦄ := by
  unfold check.ring.mix check.ring.mix_loop
  refine spec_bind (ceil_ok _ _ (by simp; omega)) fun size es => ?_
  have es : size.val = upto v.val.length b := by simpa [upto, ha] using es
  have hs : size.val ≤ v.val.length := es ▸ Batch.Check.Proof.upto_le _ h1
  rw [← es]
  refine spec_bind (spread_all_spec w64' L root a (by omega)) fun weights hw => spec_bind (lanes_default L) fun z hz => ?_
  refine longs_ok (x := x) L 1#usize (fun sum l1 _ => eights_ok L 2#usize fun part l2 => spec_bind (room_new L) fun room hr => ?_) z hz
  refine spec_bind (ceil_ok size 8#usize (by simp)) fun runs er => ?_
  have er : runs.val = (size.val + 8 - 1) / 8 := er
  let M (j : ℕ) : R := ∑ m ∈ range b, rd (ev φ x) a.val m * rd (ev φ x) v.val (m * size.val + j)
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (Poly W) × alloc.vec.Vec (Long W) × alloc.vec.Vec (Eight W) × lam.eight.Room W) =>
    s.1.val.length = v.val.length ∧ s.2.1.val.length = 1 ∧ s.2.2.1.val.length = 2 ∧ Roomy s.2.2.2 ∧
      ∀ j, rd (ev φ x) s.1.val j = if j < size.val ∧ j < 8 * k then M j else rd (ev φ x) v.val j)
    (fun s => s.1.val.length = v.val.length ∧ ∀ j < size.val, rd (ev φ x) s.1.val j = M j) _ _ _ (by simp) ⟨rfl, l1, l2, hr, by simp⟩ ?_ ?_) ?_
  · rintro t it it' ⟨u, sum, part, room⟩ ht e ⟨g1, g2, g3, g4, g5⟩
    dsimp only at g1 g2 g3 g4 g5
    simp only [check.ring.mix_loop.body, e, bind_tc_ok]
    refine spec_bind (mul_ok w64' 8#usize t (by simp; omega)) fun i ei => spec_bind (vec_lend sum 0#usize (by simp; omega)) ?_
    have ei : i.val = 8 * t.val := ei
    rintro ⟨c, back⟩ ⟨-, eb⟩
    refine spec_bind (lend_vec part) ?_
    rintro ⟨s2, back1⟩ ⟨e2, eb1⟩
    refine spec_bind (mix_places_spec w64' L root h1 hb room g4 u.deref size i (by omega) (by omega) weights.deref (by simp; omega)
      (by simpa using hw.2) one c s2 (e2 ▸ g3)) ?_
    rintro ⟨room1, c1, s3⟩ ⟨r1, l3, e3⟩
    refine spec_bind (lend_vec u) ?_
    rintro ⟨s4, back2⟩ ⟨e4, eb2⟩
    refine spec_bind (mul_ok w64' 8#usize t (by simp; omega)) fun i1 e5 => spec_bind (add_ok w64' t 1#usize (by simp; omega)) fun i2 e6 => ?_
    have e5 : i1.val = 8 * t.val := e5
    have e6 : i2.val = t.val + 1 := e6
    refine spec_bind (mul_ok w64' 8#usize i2 (by simp; omega)) fun i3 e7 => spec_bind (least_ok size i3) fun i4 e8 => ?_
    have e7 : i3.val = 8 * i2.val := e7
    refine spec_bind (vec_at _ 0#usize (by rw [eb1]; simp; omega)) fun c2 e9 => ?_
    refine spec_bind (take_places_spec (x := x) L s4 i1 i4 (by omega) (by rw [e4]; omega) c2) fun s5 h5 => ?_
    refine (spec_ok _).2 ⟨_, rfl, by rw [eb2, h5.1, e4, g1], by simp [eb, g2], by rw [eb1]; exact l3, r1, fun j => ?_⟩
    dsimp only
    rw [eb2, h5.2, e4]
    split
    · next s =>
      have hl : j % 8 < 8 := Nat.mod_lt _ (by norm_num)
      rw [eb1] at e9
      rw [if_pos (by omega), ← e9.rd (ev (cell φ (j % 8)) x), show (0#usize).val = 0 from rfl, e3 _ hl, show i.val + j % 8 = j by omega]
      refine sum_congr rfl fun m _ => ?_
      rw [blk, if_pos (by omega), deref_val, g5, if_neg]
      rcases m with _ | m
      · omega
      · rw [Nat.succ_mul]; omega
    · next s => rw [g5]; exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨u, sum, part, room⟩ e ⟨g1, -, -, -, g5⟩
    simp only [check.ring.mix_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun j hj => (g5 j).trans (if_pos ⟨hj, by omega⟩)⟩
  rintro ⟨u, sum, part⟩ ⟨g1, g2⟩
  dsimp only at g1 g2
  refine spec_bind (wipe_eights L _) fun _ _ => spec_bind (wipe_eights L _) fun _ _ => ?_
  step as ⟨s, back, e1, e2, e3⟩
  have ls : s.val.length = u.val.length - size.val := by simpa using e2
  refine spec_bind (flat_ok w64' s (by omega)) ?_
  rintro ⟨s1, back1⟩ e4
  refine spec_bind (wipe_slice L.wipes s1) fun s2 _ => spec_mono (alloc.vec.Vec.truncate_spec _ _ _) fun r er => ?_
  have e5 : r.val = u.val.take size.val := by
    rw [er, e3, setSlice_from _ _ (by omega) ((e4 s2).trans ls), List.take_left' (by simp; omega)]
  exact ⟨by rw [e5]; simp; omega, fun k hk => by rw [e5, rd_take, if_pos hk, g2 k hk]⟩

theorem at_coin_spec (z : Poly W) (kept : Slice lam.Lam) (far : Slice (Poly W)) {b : ℕ} (h1 : 1 ≤ b) (hk : kept.val.length = 2 * b - 2)
    (hf : far.val.length = 2 * b - 1) : check.ring.at_coin I z kept far ⦃ r => let K := rd (ev (w64 R) x) kept.val
      ev φ x r = rd (ev φ x) far.val 0 * (ev φ x z - ∑ m ∈ Ico 1 b, K (m - 1)) + ∑ m ∈ Ico 1 (2 * b - 1), rd (ev φ x) far.val m * K (m - 1) ⦄ := by
  unfold check.ring.at_coin check.ring.at_coin_loop0 check.ring.at_coin_loop1
  have lf : (Slice.len far).val = 2 * b - 1 := by simpa using hf
  refine spec_bind (copies_ok _ z (poly_clone L z) _) fun all ea => ?_
  rw [lf] at ea
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec (Poly W)) => 1 ≤ k ∧ r.val.length = 2 * b - 1 ∧ rd (ev φ x) r.val 0 = ev φ x z ∧
    ∀ m, 1 ≤ m → m < k → rd (ev φ x) r.val m = rd (ev (w64 R) x) kept.val (m - 1)) (fun r => r.val.length = 2 * b - 1 ∧
      rd (ev φ x) r.val 0 = ev φ x z ∧ ∀ m, 1 ≤ m → m < 2 * b - 1 → rd (ev φ x) r.val m = rd (ev (w64 R) x) kept.val (m - 1)) _ _ _
    (by rw [lf]; simp; omega) ⟨by simp, by simp [ea], by rw [ea, rd_replicate', if_pos (by omega)], fun m h h' => by simp at h'; omega⟩ ?_ ?_) ?_
  · rintro m it it' r hm e ⟨g0, g1, g2, g3⟩
    rw [lf] at hm
    simp only [check.ring.at_coin_loop0.body, e, bind_tc_ok]
    refine spec_bind (sub_ok m 1#usize g0) fun i ei => ?_
    have ei : i.val = m.val - 1 := ei
    refine spec_bind (slice_at kept i (by omega)) fun c ec => spec_bind (whole_array c) fun s es => spec_bind (read_spec L s) fun c1 e1 => ?_
    refine spec_bind (vec_lend r m (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, eb⟩
    refine (spec_ok _).2 ⟨_, rfl, by omega, by simp [eb, g1], by rw [eb, rd_set, if_neg (by omega), g2], fun j hj hj' => ?_⟩
    rw [eb, rd_set]
    split
    · next c => rw [c.1, ← ei, ec.rd]; exact sm_congr fun t ht => by rw [e1 t ht, es]
    · next c => exact g3 j hj (by omega)
  · rintro it it' r e ⟨-, g⟩
    simp only [check.ring.at_coin_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lf ▸ g⟩
  rintro all1 ⟨g1, g2, g3⟩
  refine spec_bind (div_ok _ 2#usize (by simp)) fun i3 e3 => ?_
  have e3 : i3.val = b - 1 := by simp at e3; omega
  have := kept.property
  refine spec_bind (Usize.add_spec (by have := big w64'; simp; omega)) fun i4 e4 => ?_
  have e4 : i4.val = b := by simp at e4; omega
  refine spec_bind (index_loop _ (fun k (r : alloc.vec.Vec (Poly W)) => 1 ≤ k ∧ r.val.length = 2 * b - 1 ∧
    rd (ev φ x) r.val 0 = ev φ x z - ∑ m ∈ Ico 1 k, rd (ev (w64 R) x) kept.val (m - 1) ∧
    ∀ m, 1 ≤ m → m < 2 * b - 1 → rd (ev φ x) r.val m = rd (ev (w64 R) x) kept.val (m - 1)) (fun r => r.val.length = 2 * b - 1 ∧
      rd (ev φ x) r.val 0 = ev φ x z - ∑ m ∈ Ico 1 b, rd (ev (w64 R) x) kept.val (m - 1) ∧
      ∀ m, 1 ≤ m → m < 2 * b - 1 → rd (ev φ x) r.val m = rd (ev (w64 R) x) kept.val (m - 1)) _ _ _
    (by simp; omega) ⟨by simp, g1, by simp [g2], g3⟩ ?_ ?_) ?_
  · rintro m it it' r hm e ⟨k0, k1, k2, k3⟩
    simp only [check.ring.at_coin_loop1.body, e, bind_tc_ok]
    refine spec_bind (vec_at r 0#usize (by simp; omega)) fun c ec => spec_bind (vec_at r m (by omega)) fun c1 e1 => ?_
    refine spec_bind (minus_ev (x := x) L c c1) fun c2 e2 => spec_bind (vec_lend r 0#usize (by simp; omega)) ?_
    rintro ⟨_, back⟩ ⟨-, eb⟩
    refine (spec_ok _).2 ⟨_, rfl, by omega, by simp [eb, k1], ?_, fun j hj hj' => ?_⟩
    · rw [eb, rd_set, if_pos ⟨rfl, by simp; omega⟩, e2, ← ec.rd (ev φ x), ← e1.rd (ev φ x), k3 _ k0 (by omega), sum_Ico_succ_top k0, ← sub_sub, ← k2]
      rfl
    · rw [eb, rd_set, if_neg (by simp; omega), k3 j hj hj']
  · rintro it it' r e ⟨-, g⟩
    simp only [check.ring.at_coin_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, e4 ▸ g⟩
  rintro all2 ⟨k1, k2, k3⟩
  refine spec_bind (dot_spec L root far all2.deref (by simp; omega)) fun out eo => spec_bind (wipe_polys L _) fun _ _ => (spec_ok _).2 ?_
  dsimp only
  rw [eo, hf, deref_val, SeedEngine.Proof.Check.sum_range_split (by omega), k2]
  exact congrArg _ (sum_congr rfl fun m hm => by rw [k3 m (mem_Ico.1 hm).1 (mem_Ico.1 hm).2])

end Refine.SeedEngine.Polys.Ring
