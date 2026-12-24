import Refine.SeedEngine.Proof.Ring.Nodes
/-! # Products of pairs of blocks -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

theorem cell_lt {b m n : ℕ} (hm : m < b) (hn : n < b) : m * b + n < b * b := by nlinarith
theorem cell_inj {b m n m' n' : ℕ} (hn : n < b) (hn' : n' < b) (h : m * b + n = m' * b + n') : m = m' ∧ n = n' := by
  have e1 : ∀ {m n}, n < b → (m * b + n) / b = m := fun {m n} h => by
    rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt h, Nat.add_zero]
  have : m = m' := by rw [← e1 (m := m) hn, h, e1 hn']
  subst this; exact ⟨rfl, by omega⟩
/-- The place m b + n. -/
theorem cell_ok {β : Type} (w : Words64) {m b n : Usize} (hb : b.val ≤ 8) (hm : m.val < b.val) (hn : n.val < b.val) {k : Usize → Result β} {post}
    (h : ∀ i : Usize, i.val = m.val * b.val + n.val → i.val < b.val * b.val → k i ⦃ post ⦄) : (do let i ← m * b; let j ← i + n; k j) ⦃ post ⦄ := by
  have : m.val * b.val ≤ 64 := by nlinarith
  exact spec_bind (mul_ok w _ _ (by omega)) fun i e => spec_bind (add_ok w _ _ (by omega)) fun j e' =>
    h j (by omega) (by rw [e', e]; exact cell_lt hm hn)
/-- A cell of a square of b b cells after a write to the cell m, n. -/
theorem rd_cell {T : Type} (f : T → R) {l : List T} {b m n i m' n' : ℕ} (a : T) (hl : l.length = b * b) (e : i = m * b + n) (hm : m < b) (hn : n < b)
    (hn' : n' < b) : rd f (l.set i a) (m' * b + n') = if m' = m ∧ n' = n then f a else rd f l (m' * b + n') := by
  rw [rd_set, e, hl]
  exact if_congr ⟨fun h => cell_inj hn' hn h.1, fun h => ⟨by rw [h.1, h.2], cell_lt hm hn⟩⟩ rfl rfl
/-- What one place adds to the cell m, n, for the entries u and v of the blocks. -/
def pairTerm (u v : ℕ → R) (m n : ℕ) : R := if m = n then u m * v m else if m < n then (u m + u n) * (v m + v n) else 0
theorem sum_runs {M : Type} [AddCommMonoid M] {size : ℕ} (F : ℕ → M) (h : ∀ k, size ≤ k → F k = 0) :
    ∑ l ∈ range 8, ∑ t ∈ range ((size + 8 - 1) / 8), F (8 * t + l) = ∑ k ∈ range size, F k := by
  rw [sum_comm, sum_subset (range_subset_range.2 (show size ≤ (size + 8 - 1) / 8 * 8 by omega)) fun k _ hk => h k (by simpa using hk),
    SeedEngine.Proof.Check.sum_blocks]
  exact sum_congr rfl fun t _ => sum_congr rfl fun l _ => by rw [Nat.mul_comm]
theorem longs_ok {β : Type} (L : Laws I φ) (n : Usize) {k : alloc.vec.Vec (Long W) → Result β} {post : β → Prop}
    (h : ∀ v : alloc.vec.Vec (Long W), v.val.length = n.val → (∀ l j, rd (ev (cell φ l) x) v.val j = 0) → k v ⦃ post ⦄) (a : lam.eight.Lanes W)
    (ha : ∀ l, cell φ l a = 0) : (alloc.vec.from_elem (core.clone.CloneArray 512#usize (lam.eight.Lanes.Insts.CoreCloneClone
      I.coremarkerCopyInst.cloneInst)) (Array.repeat 512#usize a) n >>= k) ⦃ post ⦄ :=
  spec_bind (copies_ok _ _ (eights_clone L _) n) fun v e => h v (by simp [e]) fun l j => by
    rw [e]; exact rd_replicate _ (ev_repeat (ha l)) j
theorem eights_ok {β : Type} (L : Laws I φ) (n : Usize) {k : alloc.vec.Vec (Eight W) → Result β} {post : β → Prop}
    (h : ∀ v : alloc.vec.Vec (Eight W), v.val.length = n.val → k v ⦃ post ⦄) : (do
      let a ← lam.zero (LanesI I)
      let v ← alloc.vec.from_elem (core.clone.CloneArray 256#usize (lam.eight.Lanes.Insts.CoreCloneClone I.coremarkerCopyInst.cloneInst)) a n
      k v) ⦃ post ⦄ :=
  spec_bind (zero8 L) fun a _ => spec_bind (copies_ok _ a (eights_clone L a) n) fun v e => h v (by simp [e])

variable (w64' : Words64) (L : Laws I φ) (root : modulusK x = 0)
include w64' L root

theorem places_spec (v : Slice (Poly W)) (size block i : Usize) (t : Eight W) (hs : size.val < 2 ^ 56) (hb : block.val ≤ 8) (hi : i.val < 2 ^ 57) :
    check.ring.places I v size block i t ⦃ r => ∀ l < 8, ev (cell φ l) x r = blk (rd (ev φ x) v.val) size.val block.val (i.val + l) ⦄ := by
  unfold check.ring.places check.ring.places_loop
  have hm : block.val * size.val ≤ 8 * size.val := Nat.mul_le_mul_right _ hb
  refine index_loop _ (fun k (r : Eight W) => ∀ l < k, ev (cell φ l) x r = blk (rd (ev φ x) v.val) size.val block.val (i.val + l)) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro k it it' r hk e hr
    have hk : k.val < 8 := hk
    simp only [check.ring.places_loop.body, e, bind_tc_ok]
    refine spec_bind (mul_ok w64' _ _ (by omega)) fun i1 e1 => spec_bind (add_ok w64' _ _ (by omega)) fun i2 e2 => ?_
    refine spec_bind (add_ok w64' _ _ (by omega)) fun j ej => spec_bind (add_ok w64' _ _ (by omega)) fun i3 e3 => ?_
    have fin : ∀ a : Poly W, ev φ x a = blk (rd (ev φ x) v.val) size.val block.val (i.val + k.val) →
        (do let to1 ← lam.eight.put I r k a; ok (cont (it', to1)) : Result (ControlFlow (Span × Eight W) (Eight W))) ⦃ y => ∃ s', y = cont (it', s') ∧
          ∀ l < k.val + 1, ev (cell φ l) x s' = blk (rd (ev φ x) v.val) size.val block.val (i.val + l) ⦄ := fun a ha =>
      spec_bind (put_ev (φ := φ) (x := x) r k a) fun r' h' => (spec_ok _).2 ⟨_, rfl, fun l hl => by
        rw [h' l (by omega), Nat.mod_eq_of_lt hk]
        split
        · next c => rw [ha, c]
        · next c => exact hr l (by omega)⟩
    have ej' : j.val = block.val * size.val + (i.val + k.val) := by omega
    split
    · next c =>
      have c : i.val + k.val < size.val := by scalar_tac
      split
      · next c' => exact spec_bind (slice_at v j (by scalar_tac)) fun a ea => fin a (by rw [blk, if_pos c, ← ej', ea.rd])
      · next c' => exact spec_bind (zero_ev (x := x) L) fun a ea => fin a (by rw [blk, if_pos c, ← ej', ea, rd_past (by scalar_tac)])
    · next c => exact spec_bind (zero_ev (x := x) L) fun a ea => fin a (by rw [blk, if_neg (by scalar_tac), ea])
  · intro it it' r e hr
    simp only [check.ring.places_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem all_places_spec (v : Slice (Poly W)) (size i : Usize) (t : Slice (Eight W)) (hs : size.val < 2 ^ 56) (ht : t.val.length ≤ 8)
    (hi : i.val < 2 ^ 57) : check.ring.all_places I v size i t ⦃ r => r.val.length = t.val.length ∧
      ∀ m < t.val.length, ∀ l < 8, rd (ev (cell φ l) x) r.val m = blk (rd (ev φ x) v.val) size.val m (i.val + l) ⦄ := by
  unfold check.ring.all_places check.ring.all_places_loop
  refine index_loop _ (fun k (r : Slice (Eight W)) => r.val.length = t.val.length ∧
    ∀ m < k, ∀ l < 8, rd (ev (cell φ l) x) r.val m = blk (rd (ev φ x) v.val) size.val m (i.val + l)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' r hk e ⟨h1, h2⟩
    have hk : k.val < t.val.length := by simpa using hk
    simp only [check.ring.all_places_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_lend r k (by omega)) ?_
    rintro ⟨a, back⟩ ⟨-, eb⟩
    refine spec_bind (places_spec w64' L root v size k i a hs (by omega) hi) fun a1 e1 => (spec_ok _).2 ⟨_, rfl, by simp [eb, h1], fun m hm l hl => ?_⟩
    rw [eb, rd_set]
    split
    · next c => rw [c.1, e1 l hl]
    · next c => exact h2 m (by omega) l hl
  · rintro it it' r e h
    simp only [check.ring.all_places_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

omit root in
theorem add_pairs_spec {b : ℕ} (hb : b ≤ 8) (room : lam.eight.Room W) (hr : Roomy room) (left right both : Slice (Eight W)) (sums : Slice (Long W))
    (m : Usize) (hm : m.val < b) (l1 : left.val.length = b) (l2 : right.val.length = b) (l3 : both.val.length = 2) (l4 : sums.val.length = b * b) :
    check.ring.add_pairs I room left right m both sums ⦃ room' both' r => Roomy room' ∧ both'.val.length = 2 ∧ r.val.length = b * b ∧
      ∀ l < 8, ∀ m' < b, ∀ n < b, rd (ev (cell φ l) x) r.val (m' * b + n) = rd (ev (cell φ l) x) sums.val (m' * b + n) +
        if m' = m.val then pairTerm (rd (ev (cell φ l) x) left.val) (rd (ev (cell φ l) x) right.val) m' n else 0 ⦄ := by
  unfold check.ring.add_pairs check.ring.add_pairs_loop
  obtain ⟨b, eb, rfl⟩ : ∃ c, c = Slice.len left ∧ c.val = b := ⟨_, rfl, by simpa using l1⟩
  rw [← eb]
  dsimp only
  refine cell_ok w64' hb hm hm fun i ei hi => spec_bind (slice_lend sums i (by omega)) ?_
  rintro ⟨a, back⟩ ⟨ea, eback⟩
  refine spec_bind (slice_at left m (by omega)) fun a1 e1 => spec_bind (slice_at right m (by omega)) fun a2 e2 => ?_
  refine spec_bind (room_add L x room hr a a1 a2) ?_
  rintro ⟨room1, a3⟩ ⟨r1, e3⟩
  refine spec_bind (add_ok w64' m 1#usize (by simp; omega)) fun i2 ei2 => ?_
  have ei2 : i2.val = m.val + 1 := by simpa using ei2
  refine index_loop _ (fun k (s : lam.eight.Room W × Slice (Eight W) × Slice (Long W)) => m.val < k ∧ Roomy s.1 ∧ s.2.1.val.length = 2 ∧
    s.2.2.val.length = b.val * b.val ∧ ∀ l < 8, ∀ m' < b.val, ∀ n < b.val, rd (ev (cell φ l) x) s.2.2.val (m' * b.val + n) =
      rd (ev (cell φ l) x) sums.val (m' * b.val + n) +
        if m' = m.val ∧ n < k then pairTerm (rd (ev (cell φ l) x) left.val) (rd (ev (cell φ l) x) right.val) m' n else 0) _ _ _ _ (by omega)
    ⟨by omega, r1, l3, by simp [eback, l4], fun l hl m' hm' n hn => ?_⟩ ?_ ?_
  · dsimp only
    rw [eback, rd_cell _ _ l4 ei hm hm hn]
    split
    · next c => rw [c.1, c.2, if_pos ⟨rfl, by omega⟩, e3 l hl, ← ei, ea.rd, pairTerm, if_pos rfl, e1.rd, e2.rd]
    · next c =>
      split
      · next c' => rw [pairTerm, if_neg (by omega), if_neg (by omega), add_zero]
      · rw [add_zero]
  · rintro n it it' ⟨room, both, s⟩ hn e ⟨g0, g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    simp only [check.ring.add_pairs_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_at left m (by omega)) fun c ec => spec_bind (slice_at left n (by omega)) fun c1 ec1 => ?_
    refine spec_bind (plus8 (x := x) L c c1) fun c2 ec2 => spec_bind (slice_put both 0#usize c2 (by simp; omega)) fun b1 eb1 => ?_
    refine spec_bind (slice_at right m (by omega)) fun c3 ec3 => spec_bind (slice_at right n (by omega)) fun c4 ec4 => ?_
    have lb1 : b1.val.length = 2 := by simp [eb1, g2]
    refine spec_bind (plus8 (x := x) L c3 c4) fun c5 ec5 => spec_bind (slice_put b1 1#usize c5 (by simp; omega)) fun b2 eb2 => ?_
    have lb2 : b2.val.length = 2 := by simp [eb2, lb1]
    refine cell_ok w64' hb hm hn fun j ej hj => spec_bind (slice_lend s j (by omega)) ?_
    rintro ⟨c6, back'⟩ ⟨ec6, eback'⟩
    refine spec_bind (slice_at b2 0#usize (by simp; omega)) fun c7 ec7 => spec_bind (slice_at b2 1#usize (by simp; omega)) fun c8 ec8 => ?_
    rw [eb2] at ec7 ec8
    obtain rfl := ec8.eq (at_set c5 (by simp; omega))
    obtain rfl := ec7.eq ((eb1 ▸ at_set c2 (by simp; omega) : At b1.val (0#usize).val c2).set_ne _ (by simp))
    refine spec_bind (room_add L x room g1 c6 c7 c8) ?_
    rintro ⟨room2, c9⟩ ⟨r2, ec9⟩
    refine (spec_ok _).2 ⟨_, rfl, by omega, r2, lb2, by simp [eback', g3], fun l hl m' hm' n' hn' => ?_⟩
    dsimp only
    rw [eback', rd_cell _ _ g3 ej hm hn hn']
    split
    · next c =>
      rw [c.1, c.2, if_pos ⟨rfl, by omega⟩, ec9 l hl, ← ec6.rd (ev (cell φ l) x), ej, g4 l hl _ hm _ hn, if_neg (by omega), add_zero, pairTerm,
        if_neg (by omega), if_pos g0, ec.rd, ec1.rd, ec3.rd, ec4.rd, ec2 l hl, ec5 l hl]
    · next c => rw [g4 l hl _ hm' _ hn']; exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' ⟨room, both, s⟩ e ⟨-, g1, g2, g3, g4⟩
    simp only [check.ring.add_pairs_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, g2, g3, fun l hl m' hm' n hn => (g4 l hl m' hm' n hn).trans (congrArg _ (if_congr (by omega) rfl rfl))⟩

theorem totals_row (sums : Slice (Long W)) (b m : Usize) (hb : b.val ≤ 8) (hm : m.val < b.val) (hs : sums.val.length = b.val * b.val)
    (out : alloc.vec.Vec (Poly W)) (lo : out.val.length = b.val * b.val) :
    check.ring.totals_loop0_loop0 I ⟨m, b⟩ sums b out m ⦃ r => r.val.length = b.val * b.val ∧ ∀ m' < b.val, ∀ n < b.val,
      rd (ev φ x) r.val (m' * b.val + n) = if m' = m.val ∧ m' ≤ n then ∑ l ∈ range 8, rd (ev (cell φ l) x) sums.val (m' * b.val + n)
        else rd (ev φ x) out.val (m' * b.val + n) ⦄ := by
  unfold check.ring.totals_loop0_loop0
  refine index_loop _ (fun k (r : alloc.vec.Vec (Poly W)) => m.val ≤ k ∧ r.val.length = b.val * b.val ∧ ∀ m' < b.val, ∀ n < b.val,
    rd (ev φ x) r.val (m' * b.val + n) = if m' = m.val ∧ m' ≤ n ∧ n < k then ∑ l ∈ range 8, rd (ev (cell φ l) x) sums.val (m' * b.val + n)
      else rd (ev φ x) out.val (m' * b.val + n)) _ _ _ _ hm.le ⟨le_rfl, lo, fun m' _ n _ => (if_neg (by omega)).symm⟩ ?_ ?_
  · rintro n it it' r hn e ⟨g0, g1, g2⟩
    simp only [check.ring.totals_loop0_loop0.body, e, bind_tc_ok]
    refine cell_ok w64' hb hm hn fun i ei hi => spec_bind (slice_at sums i (by omega)) fun a ea => spec_bind (total_spec L root a) fun a1 e1 => ?_
    refine cell_ok w64' hb hm hn fun j ej hj => spec_bind (vec_lend r j (by omega)) ?_
    rintro ⟨_, back⟩ ⟨-, eb⟩
    refine (spec_ok _).2 ⟨_, rfl, by omega, by simp [eb, g1], fun m' hm' n' hn' => ?_⟩
    rw [eb, rd_cell _ _ g1 ej hm hn hn']
    split
    · next c => rw [if_pos (by omega), c.1, c.2, ← ei, e1]; exact sum_congr rfl fun l _ => (ea.rd _).symm
    · next c => rw [g2 _ hm' _ hn']; exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨-, g1, g2⟩
    simp only [check.ring.totals_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun m' hm' n hn => (g2 m' hm' n hn).trans (if_congr (by omega) rfl rfl)⟩
theorem totals_spec (sums : Slice (Long W)) (b : Usize) (hb : b.val ≤ 8) (hs : sums.val.length = b.val * b.val) :
    check.ring.totals I sums b ⦃ r => r.val.length = b.val * b.val ∧ ∀ m < b.val, ∀ n < b.val,
      rd (ev φ x) r.val (m * b.val + n) = if m ≤ n then ∑ l ∈ range 8, rd (ev (cell φ l) x) sums.val (m * b.val + n) else 0 ⦄ := by
  unfold check.ring.totals check.ring.totals_loop0
  refine spec_bind (zero_spec L) fun z hz => spec_bind (mul_ok w64' b b (by nlinarith)) fun i ei => zeros_ok L i (fun out lo ho => ?_) z hz
  refine index_loop _ (fun k (r : alloc.vec.Vec (Poly W)) => r.val.length = b.val * b.val ∧ ∀ m < b.val, ∀ n < b.val,
    rd (ev φ x) r.val (m * b.val + n) = if m < k ∧ m ≤ n then ∑ l ∈ range 8, rd (ev (cell φ l) x) sums.val (m * b.val + n) else 0) _ _ _ _ (by simp)
    ⟨lo.trans ei, fun m _ n _ => by rw [rd_ev, sm_zero fun a _ => ho a _, if_neg (by simp)]⟩ ?_ ?_
  · rintro m it it' r hm e ⟨g1, g2⟩
    simp only [check.ring.totals_loop0.body, e, bind_tc_ok]
    refine spec_bind (totals_row w64' L root sums b m hb hm hs r g1) fun r' h => (spec_ok _).2 ⟨_, rfl, h.1, fun m' hm' n hn => ?_⟩
    rw [h.2 m' hm' n hn, g2 m' hm' n hn]
    split_ifs <;> first | rfl | omega
  · rintro it it' r e ⟨g1, g2⟩
    simp only [check.ring.totals_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun m hm n hn => (g2 m hm n hn).trans (if_congr (by omega) rfl rfl)⟩

omit root in
theorem pairs_run (b : Usize) (hb : b.val ≤ 8) (room : lam.eight.Room W) (hr : Roomy room) (left right both : alloc.vec.Vec (Eight W))
    (sums : alloc.vec.Vec (Long W)) (l1 : left.val.length = b.val) (l2 : right.val.length = b.val) (l3 : both.val.length = 2)
    (l4 : sums.val.length = b.val * b.val) : check.ring.pairs_loop0_loop0 I ⟨0#usize, b⟩ sums room left right both ⦃ r room' both' =>
      Roomy room' ∧ both'.val.length = 2 ∧ r.val.length = b.val * b.val ∧ ∀ l < 8, ∀ m < b.val, ∀ n < b.val,
        rd (ev (cell φ l) x) r.val (m * b.val + n) = rd (ev (cell φ l) x) sums.val (m * b.val + n) +
          pairTerm (rd (ev (cell φ l) x) left.val) (rd (ev (cell φ l) x) right.val) m n ⦄ := by
  unfold check.ring.pairs_loop0_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec (Long W) × lam.eight.Room W × alloc.vec.Vec (Eight W)) => Roomy s.2.1 ∧ s.2.2.val.length = 2 ∧
    s.1.val.length = b.val * b.val ∧ ∀ l < 8, ∀ m < b.val, ∀ n < b.val, rd (ev (cell φ l) x) s.1.val (m * b.val + n) =
      rd (ev (cell φ l) x) sums.val (m * b.val + n) +
        if m < k then pairTerm (rd (ev (cell φ l) x) left.val) (rd (ev (cell φ l) x) right.val) m n else 0) _ _ _ _ (by simp)
    ⟨hr, l3, l4, by simp⟩ ?_ ?_
  · rintro m it it' ⟨s, room, both⟩ hm e ⟨g1, g2, g3, g4⟩
    dsimp only at g1 g2 g3 g4
    simp only [check.ring.pairs_loop0_loop0.body, e, bind_tc_ok]
    refine spec_bind (lend_vec both) ?_
    rintro ⟨s2, back⟩ ⟨e2, eb⟩
    refine spec_bind (lend_vec s) ?_
    rintro ⟨s3, back'⟩ ⟨e3, eb'⟩
    refine spec_bind (add_pairs_spec (x := x) w64' L hb room g1 left.deref right.deref s2 s3 m hm (by simpa using l1) (by simpa using l2)
      (e2 ▸ g2) (e3 ▸ g3)) ?_
    rintro ⟨room1, s4, s5⟩ ⟨h1, h2, h3, h4⟩
    refine (spec_ok _).2 ⟨_, rfl, h1, by rw [eb]; exact h2, by rw [eb']; exact h3, fun l hl m' hm' n hn => ?_⟩
    dsimp only
    rw [eb', h4 l hl m' hm' n hn, e3, g4 l hl m' hm' n hn, deref_val, deref_val, add_assoc]
    congr 1
    split_ifs <;> first | omega | simp
  · rintro it it' ⟨s, room, both⟩ e ⟨g1, g2, g3, g4⟩
    simp only [check.ring.pairs_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, g2, g3, fun l hl m hm n hn => (g4 l hl m hm n hn).trans (by rw [if_pos hm])⟩

theorem pairs_spec (u v : Slice (Poly W)) (b : Usize) (h1 : 1 ≤ b.val) (hb : b.val ≤ 8) (hu : u.val.length < 2 ^ 56) :
    check.ring.pairs I u v b ⦃ r => r.val.length = b.val * b.val ∧ ∀ m < b.val, ∀ n < b.val, rd (ev φ x) r.val (m * b.val + n) =
      let c := crs (rd (ev φ x) u.val) (rd (ev φ x) v.val) (upto u.val.length b.val)
      if m = n then c m m else if m < n then c m m + c m n + c n m + c n n else 0 ⦄ := by
  unfold check.ring.pairs check.ring.pairs_loop0
  refine spec_bind (ceil_ok _ b h1) fun size es => ?_
  have es : size.val = upto u.val.length b.val := by simpa [upto] using es
  have hs : size.val < 2 ^ 56 := lt_of_le_of_lt (es ▸ Batch.Check.Proof.upto_le _ h1) hu
  rw [← es]
  refine spec_bind (lanes_default L) fun z hz => spec_bind (mul_ok w64' b b (by nlinarith)) fun i1 e1 => longs_ok (x := x) L i1 (fun sums l4 h0 => ?_) z hz
  refine spec_bind (room_new L) fun room hr => eights_ok L b fun left l1 => eights_ok L b fun right l2 => eights_ok L 2#usize fun both l3 => ?_
  refine spec_bind (ceil_ok size 8#usize (by simp)) fun runs er => ?_
  have er : runs.val = (size.val + 8 - 1) / 8 := er
  let F (m n k : ℕ) : R := pairTerm (fun j => blk (rd (ev φ x) u.val) size.val j k) (fun j => blk (rd (ev φ x) v.val) size.val j k) m n
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec (Long W) × lam.eight.Room W × alloc.vec.Vec (Eight W) × alloc.vec.Vec (Eight W) ×
    alloc.vec.Vec (Eight W)) => Roomy s.2.1 ∧ s.2.2.1.val.length = b.val ∧ s.2.2.2.1.val.length = b.val ∧ s.2.2.2.2.val.length = 2 ∧
      s.1.val.length = b.val * b.val ∧ ∀ l < 8, ∀ m < b.val, ∀ n < b.val,
        rd (ev (cell φ l) x) s.1.val (m * b.val + n) = ∑ t ∈ range k, F m n (8 * t + l))
    (fun s => s.1.val.length = b.val * b.val ∧ ∀ l < 8, ∀ m < b.val, ∀ n < b.val,
        rd (ev (cell φ l) x) s.1.val (m * b.val + n) = ∑ t ∈ range runs.val, F m n (8 * t + l)) _ _ _ (by simp)
    ⟨hr, l1, l2, l3, l4.trans e1, fun l _ m _ n _ => (h0 l _).trans (by simp)⟩ ?_ ?_) ?_
  · rintro t it it' ⟨s, room, left, right, both⟩ ht e ⟨g1, g2, g3, g4, g5, g6⟩
    dsimp only at g1 g2 g3 g4 g5 g6
    simp only [check.ring.pairs_loop0.body, e, bind_tc_ok]
    refine spec_bind (mul_ok w64' 8#usize t (by simp; omega)) fun i ei => spec_bind (lend_vec left) ?_
    have ei : i.val = 8 * t.val := ei
    rintro ⟨s0, back⟩ ⟨e0, eb⟩
    refine spec_bind (all_places_spec w64' L root u size i s0 hs (by rw [e0]; omega) (by omega)) fun s1 h1 => ?_
    refine spec_bind (mul_ok w64' 8#usize t (by simp; omega)) fun i' ei' => spec_bind (lend_vec right) ?_
    have ei' : i'.val = 8 * t.val := ei'
    rintro ⟨s2, back'⟩ ⟨e2, eb'⟩
    refine spec_bind (all_places_spec w64' L root v size i' s2 hs (by rw [e2]; omega) (by omega)) fun s3 h3 => ?_
    rw [e0, g2, ei] at h1
    rw [e2, g3, ei'] at h3
    refine spec_bind (pairs_run (x := x) w64' L b hb room g1 (back s1) (back' s3) both s (by rw [eb, h1.1]) (by rw [eb', h3.1]) g4 g5) ?_
    rintro ⟨s', room', both'⟩ ⟨k1, k2, k3, k4⟩
    refine (spec_ok _).2 ⟨_, rfl, k1, by rw [eb, h1.1], by rw [eb', h3.1], k2, k3, fun l hl m hm n hn => ?_⟩
    dsimp only
    rw [k4 l hl m hm n hn, g6 l hl m hm n hn, sum_range_succ, eb, eb']
    simp only [F, pairTerm, h1.2 m hm l hl, h1.2 n hn l hl, h3.2 m hm l hl, h3.2 n hn l hl]
  · rintro it it' ⟨s, room, left, right, both⟩ e ⟨-, -, -, -, g5, g6⟩
    simp only [check.ring.pairs_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g5, g6⟩
  rintro ⟨s, left, right, both⟩ ⟨g5, g6⟩
  refine spec_bind (totals_spec w64' L root s.deref b hb (by simpa using g5)) fun out ho => ?_
  refine spec_bind (wipe_eights L _) fun _ _ => spec_bind (wipe_eights L _) fun _ _ => spec_bind (wipe_eights L _) fun _ _ =>
    spec_bind (wipe_eights L _) fun _ _ => (spec_ok _).2 ⟨ho.1, fun m hm n hn => ?_⟩
  rw [ho.2 m hm n hn, deref_val, sum_congr rfl fun l hl => g6 l (mem_range.1 hl) m hm n hn, er,
    sum_runs (F m n) fun k hk => by simp [F, pairTerm, blk, not_lt.2 hk]]
  have e : ∑ k ∈ range size.val, F m n k = ∑ k ∈ range size.val,
      pairTerm (fun j => rd (ev φ x) u.val (j * size.val + k)) (fun j => rd (ev φ x) v.val (j * size.val + k)) m n :=
    sum_congr rfl fun k hk => by simp only [F, blk, if_pos (mem_range.1 hk)]
  rw [e]
  simp only [pairTerm, crs]
  rcases Nat.lt_trichotomy m n with c | c | c
  · simp only [if_pos c.le, if_neg c.ne, if_pos c, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  · simp only [if_pos c.le, if_pos c]
  · simp only [if_neg c.not_ge, if_neg c.ne', if_neg c.not_gt]

omit root in
theorem join_row (p sums : Slice (Poly W)) (b m a : Usize) (hb : b.val ≤ 8) (hm : m.val < b.val) (ha : a.val = m.val + 1)
    (hp : p.val.length = b.val * b.val) (hs : sums.val.length = b.val * b.val) :
    check.ring.join_loop0_loop0 I ⟨a, b⟩ p sums b m ⦃ r => r.val.length = b.val * b.val ∧ ∀ m' < b.val, ∀ n < b.val,
      rd (ev φ x) r.val (m' * b.val + n) = rd (ev φ x) p.val (m' * b.val + n) + if m' = m.val ∧ m' < n then
        rd (ev φ x) sums.val (m' * b.val + n) - rd (ev φ x) sums.val (m' * b.val + m') - rd (ev φ x) sums.val (n * b.val + n) else 0 ⦄ := by
  unfold check.ring.join_loop0_loop0
  refine index_loop _ (fun k (r : Slice (Poly W)) => m.val < k ∧ r.val.length = b.val * b.val ∧ ∀ m' < b.val, ∀ n < b.val,
    rd (ev φ x) r.val (m' * b.val + n) = rd (ev φ x) p.val (m' * b.val + n) + if m' = m.val ∧ m' < n ∧ n < k then
      rd (ev φ x) sums.val (m' * b.val + n) - rd (ev φ x) sums.val (m' * b.val + m') - rd (ev φ x) sums.val (n * b.val + n) else 0) _ _ _ _
    (by omega) ⟨by omega, hp, fun m' _ n _ => by rw [if_neg (by omega), add_zero]⟩ ?_ ?_
  · rintro n it it' r hn e ⟨g0, g1, g2⟩
    simp only [check.ring.join_loop0_loop0.body, e, bind_tc_ok]
    refine cell_ok w64' hb hm hn fun i1 e1 _ => spec_bind (slice_at sums i1 (by omega)) fun c ec => ?_
    refine cell_ok w64' hb hm hm fun i2 e2 _ => spec_bind (slice_at sums i2 (by omega)) fun c1 ec1 => spec_bind (minus_ev (x := x) L c c1) fun c2 ec2 => ?_
    refine cell_ok w64' hb hn hn fun i3 e3 _ => spec_bind (slice_at sums i3 (by omega)) fun c3 ec3 => spec_bind (minus_ev (x := x) L c2 c3) fun c4 ec4 => ?_
    refine cell_ok w64' hb hm hn fun i4 e4 _ => spec_bind (slice_at r i4 (by omega)) fun c5 ec5 => spec_bind (plus_ev (x := x) L c5 c4) fun c6 ec6 => ?_
    refine cell_ok w64' hb hm hn fun i5 e5 _ => spec_bind (slice_put r i5 c6 (by omega)) fun r' er => ?_
    refine (spec_ok _).2 ⟨_, rfl, by omega, by simp [er, g1], fun m' hm' n' hn' => ?_⟩
    rw [er, rd_cell _ _ g1 e5 hm hn hn']
    split
    · next s =>
      rw [s.1, s.2, if_pos (by omega), ec6, ← ec5.rd (ev φ x), e4, g2 _ hm _ hn, if_neg (by omega), add_zero, ← e1, ← e2, ← e3, ec.rd, ec1.rd, ec3.rd,
        ec4, ec2]
    · next s => rw [g2 _ hm' _ hn']; exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' r e ⟨-, g1, g2⟩
    simp only [check.ring.join_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun m' hm' n hn => (g2 m' hm' n hn).trans (congrArg _ (if_congr (by omega) rfl rfl))⟩
theorem join_spec (p sums : Slice (Poly W)) (b : Usize) (hb : b.val ≤ 8) (hp : p.val.length = b.val * b.val) (hs : sums.val.length = b.val * b.val) :
    check.ring.join I p sums b ⦃ r => r.val.length = b.val * b.val ∧ ∀ m < b.val, ∀ n < b.val, rd (ev φ x) r.val (m * b.val + n) =
      let S := rd (ev φ x) sums.val
      rd (ev φ x) p.val (m * b.val + n) + if m = n then S (m * b.val + m) else if m < n then S (m * b.val + n) - S (m * b.val + m) - S (n * b.val + n) else 0 ⦄ := by
  unfold check.ring.join check.ring.join_loop0
  refine index_loop _ (fun k (r : Slice (Poly W)) => r.val.length = b.val * b.val ∧ ∀ m < b.val, ∀ n < b.val,
    rd (ev φ x) r.val (m * b.val + n) = rd (ev φ x) p.val (m * b.val + n) + if m < k then if m = n then rd (ev φ x) sums.val (m * b.val + m) else
      if m < n then rd (ev φ x) sums.val (m * b.val + n) - rd (ev φ x) sums.val (m * b.val + m) - rd (ev φ x) sums.val (n * b.val + n) else 0 else 0)
    _ _ _ _ (by simp) ⟨hp, by simp⟩ ?_ ?_
  · rintro m it it' r hm e ⟨g1, g2⟩
    simp only [check.ring.join_loop0.body, e, bind_tc_ok]
    refine cell_ok w64' hb hm hm fun i1 e1 _ => spec_bind (slice_at r i1 (by omega)) fun c ec => ?_
    refine cell_ok w64' hb hm hm fun i2 e2 _ => spec_bind (slice_at sums i2 (by omega)) fun c1 ec1 => spec_bind (plus_ev (x := x) L c c1) fun c2 ec2 => ?_
    refine cell_ok w64' hb hm hm fun i3 e3 _ => spec_bind (slice_put r i3 c2 (by omega)) fun s es => ?_
    refine spec_bind (add_ok w64' m 1#usize (by simp; omega)) fun a ea => ?_
    refine spec_bind (join_row (x := x) w64' L s sums b m a hb hm (by simpa using ea) (by simp [es, g1]) hs) fun r' h =>
      (spec_ok _).2 ⟨_, rfl, h.1, fun m' hm' n hn => ?_⟩
    rw [h.2 m' hm' n hn, es, rd_cell _ _ g1 e3 hm hm hn]
    by_cases c : m' = m.val ∧ n = m.val
    · rw [if_pos c, c.1, c.2, if_neg (by omega), if_pos (by omega), if_pos rfl, add_zero, ec2, ← ec.rd (ev φ x), e1, g2 _ hm _ hm, if_neg (by omega),
        add_zero, ← e2, ec1.rd]
    · rw [if_neg c, g2 _ hm' _ hn, add_assoc]
      congr 1
      split_ifs <;> first | omega | simp
  · rintro it it' r e ⟨g1, g2⟩
    simp only [check.ring.join_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g1, fun m hm n hn => (g2 m hm n hn).trans (by rw [if_pos hm])⟩

theorem at_node_spec {b : ℕ} (hb : b ≤ 8) (under p inner : Slice (Poly W)) (h : Unders φ x b under.val) (hp : p.val.length = b * b)
    (hi : inner.val.length = b) (a : Usize) (ha : a.val < 16) : check.ring.at_node I under p a inner ⦃ r inner' => inner'.val.length = b ∧
      ev φ x r = ∑ m ∈ range b, lag (digits x) b m (digits x a.val) *
        ∑ n ∈ range b, lag (digits x) b n (digits x a.val) * rd (ev φ x) p.val (m * b + n) ⦄ := by
  unfold check.ring.at_node check.ring.at_node_loop
  obtain ⟨b, eb, rfl⟩ : ∃ c, c = Slice.len under ∧ c.val = b := ⟨_, rfl, by simpa using h.1⟩
  rw [← eb]
  refine spec_bind (node_spec (x := x) L a ha) fun c ec => spec_bind (basis_spec L root (by omega) under h c) fun w hw => ?_
  rw [ec.1] at hw
  have lw : w.deref.val.length = b.val := by simpa using hw.1
  refine spec_bind (index_loop _ (fun k (r : Slice (Poly W)) => r.val.length = b.val ∧ ∀ m < k,
    rd (ev φ x) r.val m = ∑ n ∈ range b.val, lag (digits x) b.val n (digits x a.val) * rd (ev φ x) p.val (m * b.val + n))
    (fun r => r.val.length = b.val ∧ ∀ m < b.val,
      rd (ev φ x) r.val m = ∑ n ∈ range b.val, lag (digits x) b.val n (digits x a.val) * rd (ev φ x) p.val (m * b.val + n)) _ _ _ (by simp)
    ⟨hi, by simp⟩ ?_ ?_) ?_
  · rintro m it it' r hm e ⟨g1, g2⟩
    simp only [check.ring.at_node_loop.body, e, bind_tc_ok]
    have b1 : (m.val + 1) * b.val ≤ b.val * b.val := Nat.mul_le_mul_right _ hm
    have b2 : b.val * b.val ≤ 64 := by nlinarith
    have b3 : (m.val + 1) * b.val = m.val * b.val + b.val := Nat.succ_mul ..
    refine spec_bind (mul_ok w64' _ _ (by omega)) fun i ei => spec_bind (add_ok w64' m 1#usize (by simp; omega)) fun i1 e1 => ?_
    have e1 : i1.val = m.val + 1 := by simpa using e1
    refine spec_bind (mul_ok w64' _ _ (by rw [e1]; omega)) fun i2 e2 => ?_
    rw [e1] at e2
    refine spec_bind (slice_part p i i2 (by omega) (by omega)) fun s es => spec_bind (dot_spec L root w.deref s (by omega)) fun d ed => ?_
    refine spec_bind (slice_put r m d (by omega)) fun r' er => (spec_ok _).2 ⟨_, rfl, by simp [er, g1], fun m' hm' => ?_⟩
    rw [er, rd_set]
    split
    · next c =>
      rw [ed, lw, c.1]
      exact sum_congr rfl fun n hn => by
        have hn := mem_range.1 hn
        rw [deref_val, hw.2 n hn, es.1, rd_slice, if_pos (by omega), ei]
    · next c => exact g2 m' (by omega)
  · rintro it it' r e g
    simp only [check.ring.at_node_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩
  rintro r ⟨g1, g2⟩
  refine spec_bind (dot_spec L root w.deref r (by omega)) fun d ed => (spec_ok _).2 ⟨g1, ?_⟩
  rw [ed, lw]
  exact sum_congr rfl fun m hm => by rw [deref_val, hw.2 m (mem_range.1 hm), g2 m (mem_range.1 hm)]

end Refine.SeedEngine.Polys.Ring
