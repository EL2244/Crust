import Refine.MoulinBlock.Proof.Program.Sets
import Refine.MoulinBlock.Proof.Program.Taken
/-! # src/placement.rs: the places of rows -/
noncomputable section
namespace Refine.MoulinBlock.Prog.Pl
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout _root_.Block.Joined.Placing
variable {k : Kind}

theorem test_places : placement.TEST_PLACES ⦃ n => n.val = 1067 ⦄ := by
  unfold placement.TEST_PLACES
  exact spec_bind test_row_masks fun a ha => spec_mono (div_is masks_val (by decide)) fun b hb => by rw [hb, ha]
theorem cells_val : moulin_core.dist.CELLS.val = 120 := by unfold moulin_core.dist.CELLS; rfl
theorem digit_rows : moulin_unaided.placement.DIGIT_ROWS.val = 256 := by unfold moulin_unaided.placement.DIGIT_ROWS; rfl
theorem cover_rows : moulin_unaided.placement.COVER_ROWS.val = 429 := by unfold moulin_unaided.placement.COVER_ROWS; rfl
theorem key_vector : moulin_unaided.placement.KEY_VECTOR.val = 2946 := by unfold moulin_unaided.placement.KEY_VECTOR; rfl
theorem cell_places : placement.CELL_PLACES ⦃ n => n.val = 40 ⦄ := by
  unfold placement.CELL_PLACES
  exact spec_mono (div_is masks_val (by decide)) fun b hb => by rw [hb, cells_val]
theorem attempt_places : placement.ATTEMPT_PLACES ⦃ n => n.val = 1363 ⦄ := by
  unfold placement.ATTEMPT_PLACES
  refine spec_bind test_places fun a ha => spec_bind cell_places fun b hb => ?_
  refine spec_bind (add_is (n := 1107) (by rw [hb, ha]) (by decide)) fun d hd => ?_
  exact add_is (by rw [hd, digit_rows]) (by decide)
theorem grid_spec {i : Usize} (hi : i.val < 238) : placement.grid i ⦃ g => g.val = gridAt i ⦄ := by
  unfold placement.grid gridAt
  refine spec_bind (add_is (n := i + 3) rfl (by omega)) fun a ha => spec_bind (div_is (d := 12) rfl (by decide)) fun b hb => ?_
  refine spec_bind (mul_is (n := 16384 * ((i + 3) / 12)) (by rw [slots_val, hb, ha]) (by omega)) fun c hc => ?_
  refine spec_bind (add_is (n := i + 3) rfl (by omega)) fun d hd => spec_bind (rem_is (d := 12) rfl (by decide)) fun e he => ?_
  refine spec_bind attempt_places fun f hf => ?_
  refine spec_bind (mul_is (n := 1363 * ((i + 3) % 12)) (by rw [hf, he, hd]) (by omega)) fun h hh => ?_
  exact add_is (by rw [hc, hh]) (by omega)

/-- A set before it is placed: its places, rows and masks. -/
abbrev Entry := alloc.vec.Vec U32 × Usize × Usize
def EntryIs (s : ℕ) (x : Entry) : Prop :=
  nats x.1.val = (List.range (cnt s)).map (placeAt s) ∧ x.2.1.val = (setAt s).1 ∧ x.2.2.val = (setAt s).2.1
def Entries (n : ℕ) (l : List Entry) : Prop := l.length = n ∧ ∀ s < n, EntryIs s l[s]!
theorem Entries.push {n : ℕ} {v : alloc.vec.Vec Entry} (h : Entries n v.val) (hn : n < 954) {x : Entry} (hx : EntryIs n x) :
    v.push x ⦃ w => Entries (n + 1) w.val ⦄ := by
  refine spec_mono (push_is v x (by rw [h.1]; omega)) fun w hw => ⟨by simp [hw, h.1], fun s hs => ?_⟩
  rw [hw, bang_push, h.1]
  split_ifs with c
  exacts [c ▸ hx, h.2 s (by omega)]
/-- The first free numbers from f on are those from b on. -/
theorem first_run {t p} (h : Tk t p) {f c : Usize} {b n : ℕ} (hc : c.val = n) (hf : f.val ≤ b) (low : ∀ v, p v → v < b)
    (full : ∀ v, f.val ≤ v → v < b → p v) (small : b + n < 2 ^ 30) :
    placement.Taken.first t f c ⦃ r => nats r.1.val = (List.range n).map (b + ·) ∧ Tk r.2 fun v => p v ∨ b ≤ v ∧ v < b + n ⦄ := by
  subst hc
  refine spec_mono (first_spec h (g := (b + ·)) (fun _ _ h => by simpa using h) (fun v => ⟨fun h => ⟨v - b, ?_⟩, ?_⟩)
    fun j hj => by omega) fun r hr => ⟨hr.1, hr.2.congr fun v => or_congr_right ⟨?_, fun h => ⟨v - b, by omega, by omega⟩⟩⟩
  · have := mt (full v h.1) h.2; omega
  · rintro ⟨j, rfl⟩; exact ⟨by omega, fun h => by have := low _ h; omega⟩
  · rintro ⟨j, hj, rfl⟩; omega
/-- The places of the key rows and of the attempts below a. -/
def Gridded (a v : ℕ) : Prop := v < 2946 ∨ ∃ b < a, gridAt b ≤ v ∧ v < gridAt b + 1363
theorem Gridded.lt {a v : ℕ} (h : Gridded a v) : v < gridAt a := by
  rcases h with h | ⟨b, hb, -, h⟩
  exacts [by have := grid_low a; omega, by have := grid_step hb; omega]
theorem attempt_rows {n : Usize} (hn : n.val = 238) {t l} (ht : Tk t (Gridded 0)) (hl : Entries 1 l.val) :
    placement.rows_loop0 ⟨0#usize, n⟩ t l ⦃ r => Tk r.1 (Gridded 238) ∧ Entries 715 r.2.val ⦄ := by
  unfold placement.rows_loop0
  refine index_loop _ (fun a (x : placement.Taken × alloc.vec.Vec Entry) => Tk x.1 (Gridded a) ∧ Entries (1 + 3 * a) x.2.val)
    _ _ _ _ (by simp) ⟨ht, hl⟩ ?_ ?_
  · rintro a it it' ⟨t, l⟩ ha e ⟨h1, h2⟩
    rw [hn] at ha
    have g : gridAt a < 2 ^ 20 := by unfold gridAt; omega
    simp only [placement.rows_loop0.body, e, bind_tc_ok]
    refine spec_bind (grid_spec ha) fun i hi => spec_bind test_places fun c hc => ?_
    refine spec_bind (first_run h1 hc hi.le (fun v h => h.lt) (by omega) (by omega)) ?_
    rintro ⟨v, t1⟩ ⟨a1, a2⟩
    refine spec_bind test_row_masks fun m hm => spec_bind (h2.push (by omega) ?_) fun l1 b1 => ?_
    · have p := place_try ha (j := 0) (by decide); have q := cnt_try ha (j := 0) (by decide); have r := at_try ha (j := 0) (by decide)
      exact ⟨by rw [show cnt _ = _ from q]; exact nats_congr a1 fun i _ => (p i).symm, by rw [show setAt _ = _ from r]; rfl,
        by rw [show setAt _ = _ from r]; exact hm⟩
    refine spec_bind (grid_spec ha) fun i' hi' => spec_bind cell_places fun c' hc' => ?_
    refine spec_bind (first_run a2 (b := gridAt a + 1067) hc' (by omega) (fun v h => by have := h.imp_left Gridded.lt; omega)
      (fun v h h' => .inr ⟨by omega, h'⟩) (by omega)) ?_
    rintro ⟨v1, t2⟩ ⟨a3, a4⟩
    refine spec_bind (b1.push (by omega) ?_) fun l2 b2 => ?_
    · have p := place_try ha (j := 1) (by decide); have q := cnt_try ha (j := 1) (by decide); have r := at_try ha (j := 1) (by decide)
      rw [show 1 + 3 * a.val + 1 = 1 + 1 + 3 * a.val by omega]
      exact ⟨by rw [q]; exact nats_congr a3 fun i _ => (p i).symm, by rw [r]; rfl, by rw [r]; exact cells_val⟩
    refine spec_bind (grid_spec ha) fun i'' hi'' => ?_
    refine spec_bind (first_run a4 (b := gridAt a + 1107) digit_rows (by omega)
      (fun v h => by have := h.imp_left (·.imp_left Gridded.lt); omega)
      (fun v h h' => if c : v < gridAt a + 1067 then .inl (.inr ⟨by omega, c⟩) else .inr ⟨by omega, h'⟩) (by omega)) ?_
    rintro ⟨v2, t3⟩ ⟨a5, a6⟩
    refine spec_bind (b2.push (by omega) ?_) fun l3 b3 => (spec_ok _).2 ⟨_, rfl, a6.congr fun v => ?_, b3⟩
    · have p := place_try ha (j := 2) (by decide); have q := cnt_try ha (j := 2) (by decide); have r := at_try ha (j := 2) (by decide)
      rw [show 1 + 3 * a.val + 1 + 1 = 1 + 2 + 3 * a.val by omega]
      exact ⟨by rw [q]; exact nats_congr a5 fun i _ => (p i).symm, by rw [r]; exact digit_rows, by rw [r]; rfl⟩
    · simp only [Gridded, lt_succ_or (n := a.val) (P := fun b => gridAt b ≤ v ∧ v < gridAt b + 1363), or_assoc]
      exact or_congr_right (or_congr_right (by omega))
  · rintro it it' ⟨t, l⟩ e h
    simp only [placement.rows_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn] at h⟩
/-- The places with the first n gaps. -/
def Gapped (n v : ℕ) : Prop := Main .block v ∨ ∃ w < n, Kind.block.gap w = v
theorem first_gaps {t} {m : ℕ} (h : Tk t (Gapped m)) {f c : Usize} {n : ℕ} (hc : c.val = n) (hf : f.val ≤ Kind.block.gap m)
    (small : m + n ≤ 103084) : placement.Taken.first t f c ⦃ r =>
      nats r.1.val = (List.range n).map (fun i => Kind.block.gap (m + i)) ∧ Tk r.2 (Gapped (m + n)) ⦄ := by
  subst hc
  have mono := gap_mono rfl; have z := sizes rfl
  refine spec_mono (first_spec h (g := fun j => Kind.block.gap (m + j)) (fun _ _ h => mono (by omega)) (fun a => ⟨fun h => ?_, ?_⟩)
    fun j hj => by have := (gap_lt rfl (m + j)).2 (by omega); omega) fun r hr => ⟨hr.1, hr.2.congr fun v => ?_⟩
  · obtain ⟨w, rfl⟩ := (not_main_iff a).1 fun m => h.2 (.inl m)
    have : ¬ w < m := fun c => h.2 (.inr ⟨w, c, rfl⟩)
    exact ⟨w - m, congrArg _ (by omega)⟩
  · rintro ⟨j, rfl⟩
    refine ⟨hf.trans (mono.monotone (by omega)), ?_⟩
    rintro (c | ⟨w, hw, c⟩)
    exacts [(gap_facts _).1 c, by have := mono.injective c; omega]
  · constructor
    · rintro ((c | ⟨w, hw, c⟩) | ⟨j, hj, c⟩)
      exacts [.inl c, .inr ⟨w, by omega, c⟩, .inr ⟨_, by omega, c⟩]
    · rintro (c | ⟨w, hw, c⟩)
      · exact .inl (.inl c)
      · by_cases d : w < m
        exacts [.inl (.inr ⟨w, d, c⟩), .inr ⟨w - m, by omega, c ▸ congrArg _ (by omega)⟩]
theorem cover_rows_spec {n : Usize} (hn : n.val = 238) {t l} (ht : Tk t (Gapped 982)) (hl : Entries 716 l.val) :
    placement.rows_loop1 ⟨0#usize, n⟩ t l 0#usize ⦃ r => Tk r.1 (Gapped 103084) ∧ Entries 954 r.2.val ⦄ := by
  unfold placement.rows_loop1
  refine index_loop _ (fun a (x : placement.Taken × alloc.vec.Vec Entry × Usize) => Tk x.1 (Gapped (982 + 429 * a)) ∧
    Entries (716 + a) x.2.1.val ∧ x.2.2.val ≤ Kind.block.gap (982 + 429 * a)) _ _ _ _ (by simp) ⟨ht, hl, Nat.zero_le _⟩ ?_ ?_
  · rintro a it it' ⟨t, l, sp⟩ ha e ⟨h1, h2, h3⟩
    rw [hn] at ha
    simp only [placement.rows_loop1.body, e, bind_tc_ok]
    refine spec_bind (first_gaps h1 cover_rows h3 (by omega)) ?_
    rintro ⟨v, t1⟩ ⟨a1, a2⟩
    refine spec_bind (sub_is (n := 428) cover_rows) fun i hi => spec_bind (nats_vec_at a1 (by omega)) fun w hw => ?_
    refine spec_bind (to_usize w) fun w' hw' => spec_bind (h2.push (by omega) ?_) fun l1 b1 => (spec_ok _).2
      ⟨_, rfl, show 982 + 429 * a.val + 429 = 982 + 429 * (a.val + 1) by omega ▸ a2, b1, ?_⟩
    · refine ⟨?_, by rw [at_cover]; exact cover_rows, by rw [at_cover]; rfl⟩
      rw [cnt_cover]
      exact nats_congr a1 fun i _ => by rw [placeAt, if_neg (by omega), if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left]
    · dsimp only; rw [hw', hw]; exact (gap_mono rfl).monotone (by omega)
  · rintro it it' ⟨t, l, sp⟩ e ⟨h1, h2, -⟩
    simp only [placement.rows_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [hn] at h1, by rwa [hn] at h2⟩

/-- The list holds each set at its places, with no tie yet. -/
def Sites (k : Kind) (n : ℕ) (l : List mac.Placed) : Prop := l.length = n ∧ ∀ s < n,
  Sited k l[s]! (setAt s).1 (setAt s).2.1 (setAt s).2.2 ∧ ∀ a ∈ l[s]!.carried.val, a.val = U32.max
theorem rows_spec (hk : k = .block) {n : Usize} (hn : n.val = 238) : placement.rows n ⦃ r =>
    Sites k 954 r.1.val ∧ StacksAre k r.2.1 ∧ r.2.2.1.val = 21 ∧ Tk r.2.2.2 (Rowed k) ⦄ := by
  have z := sizes hk
  subst hk
  unfold placement.rows
  refine spec_bind key_rows fun i hi => spec_bind (mul_is (n := 2946) (by rw [hi]; rfl) (by decide)) fun i1 h1 => ?_
  refine spec_bind (first_run Tk.none (b := 0) h1 le_rfl (by simp) (by simp) (by decide)) ?_
  rintro ⟨v, t⟩ ⟨a1, a2⟩
  refine spec_bind key_rows fun i2 h2 => ?_
  simp only [lift, bind_tc_ok]
  refine spec_bind (attempt_rows hn (a2.congr (by simp [Gridded])) ⟨rfl, fun s hs => ?_⟩) ?_
  · obtain rfl : s = 0 := by omega
    exact ⟨nats_congr a1 fun i _ => Nat.zero_add i, h2, rfl⟩
  rintro ⟨t1, l⟩ ⟨b1, b2⟩
  refine spec_bind (ceil_is slots_val (by decide)) fun full hf => ?_
  have hf : full.val = 21 := by
    have := b1.tight 329043 fun v h => by
      rcases h with h | ⟨b, hb, -, h⟩
      exacts [by omega, by unfold gridAt at h; omega]
    have := b1.lt (a := 329042) (.inr ⟨237, by decide, by decide, by decide⟩)
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hf
    dsimp only at *
    omega
  refine spec_bind key_rows fun i4 h4 => ?_
  refine spec_bind (first_gaps (m := 0) (b1.congr fun v => by simp [Gapped, Gridded, main_iff_grid]) h4 (Nat.zero_le _) (by decide)) ?_
  rintro ⟨v1, t2⟩ ⟨c1, c2⟩
  refine spec_bind (b2.push (by decide) ⟨nats_congr c1 fun i _ => congrArg _ (Nat.zero_add i), rfl, key_vector⟩) fun l1 b3 => ?_
  refine spec_bind (cover_rows_spec hn c2 b3) ?_
  rintro ⟨t3, l2⟩ ⟨d1, d2⟩
  have b1 : Tk t3 (Rowed .block) := d1
  refine spec_bind (ceil_is slots_val (by decide)) fun n hn => ?_
  have hn : n.val = Kind.block.stacks := by
    obtain ⟨up, v, hv, low⟩ := rowed_ends rfl
    have := b1.tight _ up; have := b1.lt hv
    simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hn
    dsimp only at *
    omega
  refine spec_bind (Pₘ := fun m => nats m.val = (List.range Kind.block.stacks).map Kind.block.width) ?_ fun m hm' => ?_
  · unfold placement.rows_loop2
    refine index_loop _ (fun i (m : alloc.vec.Vec Usize) => nats m.val = (List.range i).map Kind.block.width) _ _ _ _ (by simp) rfl ?_ ?_
    · intro i it it' m hi e h
      simp only [placement.rows_loop2.body, e, bind_tc_ok]
      refine ite_spec (fun c => ?_) (fun c => ?_) <;> refine spec_bind (push_is m _ (by rw [nats_len h]; omega)) fun m' e' =>
        (spec_ok _).2 ⟨_, rfl, e' ▸ nats_push h ?_⟩
      · rw [masks_val, Kind.width, if_pos (by scalar_tac)]; rfl
      · rw [Kind.width, if_neg (by scalar_tac)]; rfl
    · intro it it' m e h
      simp only [placement.rows_loop2.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
  refine spec_bind (stacks_new rfl (by simpa using hm')) fun S hS => ?_
  refine spec_bind (Pₘ := fun l => Sites .block 954 l.val) ?_ fun l h => (spec_ok _).2 ⟨h, hS, hf, b1⟩
  have hl : l2.len.val = 954 := by simpa using d2.1
  unfold placement.rows_loop3
  refine index_loop _ (fun i (l : alloc.vec.Vec mac.Placed) => Sites .block i l.val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · intro i it it' l hi e h
    rw [hl] at hi
    obtain ⟨r1, r2, -, r4, r5⟩ := set_rows rfl hi
    obtain ⟨p1, p2, p3⟩ := d2.2 i hi
    have at' := vec_at l2 (i := i) (d2.1 ▸ hi)
    generalize l2.val[i.val]! = x at at' p1 p2 p3
    obtain ⟨v, a, b⟩ := x
    simp only [placement.rows_loop3.body, e, bind_tc_ok]
    refine spec_bind at' ?_
    rintro _ rfl
    refine spec_bind (of_eq (clone_vec (fun _ => rfl) v)) ?_
    rintro _ rfl
    refine spec_bind at' ?_
    rintro _ rfl
    refine spec_bind at' ?_
    rintro _ rfl
    refine spec_bind (placed_new rfl hS r1 r2 r4 r5 (nats_congr p1 fun j hj => (rowAt_place hi hj).symm) p2 p3) fun P hP => ?_
    refine spec_bind (push_is l P (by rw [h.1]; omega)) fun l' hl' => (spec_ok _).2 ⟨_, rfl, by simp [hl', h.1], fun s lt => ?_⟩
    rw [hl', bang_push, h.1]
    split_ifs with c
    exacts [c ▸ hP, h.2 s (by omega)]
  · intro it it' l e h
    simp only [placement.rows_loop3.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, hl ▸ h⟩
end Refine.MoulinBlock.Prog.Pl
