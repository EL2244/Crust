import Refine.SeedEngine.Proof.Full.Runs.LeastCode
/-! # The rounds and slots of lines -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val vec_eq word_eq most_append most_cons most_nil most_le le_most)
open Counting

theorem Counting.mem_at {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) : l[i]! ∈ l := by
  rw [getElem!_pos l i h]; exact List.getElem_mem h
theorem Counting.most_take {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) (g : α → ℕ) :
    most ((l.take (i + 1)).map g) = max (most ((l.take i).map g)) (g l[i]!) := by
  rw [List.take_succ_eq_append_getElem h, List.map_append, most_append, getElem!_pos l i h]; simp [most]
/-- A loop that takes the greatest of some numbers under 2^32. -/
theorem Counting.most_loop {α : Type} [Inhabited α] (l : List α) (g : α → ℕ) (body : Span × Usize → Result (ControlFlow (Span × Usize) Usize))
    (b s : Usize) (hb : b.val = l.length) (hs : s.val < 2 ^ 32) (hg : ∀ x ∈ l, g x < 2 ^ 32)
    (h1 : ∀ (i : Usize) it it' o, i.val < l.length → nextOf it = ok (some i, it') →
      body (it, o) = ok (.cont (it', word (max o.val (word (g l[i.val]!)).val))))
    (h2 : ∀ it it' o, nextOf it = ok (none, it') → body (it, o) = ok (.done o)) :
    loop body (⟨0#usize, b⟩, s) = ok (word (max s.val (most (l.map g)))) := by
  refine range_eq _ (fun k => word (max s.val (most ((l.take k).map g)))) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' _ hi e
    rw [hb] at hi
    have a : most ((l.take i.val).map g) ≤ 2 ^ 32 - 1 := most_le fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      have := hg y (List.mem_of_mem_take hy); omega
    rw [h1 i it it' _ hi e, word_val (by omega), word_val (hg _ (mem_at hi)), most_take hi, max_assoc]
  · intro it it' e
    rw [h2 it it' _ e, hb, List.take_length]

/-- The last round after which a wire or the reply of a line stands. -/
def Counting.standing (P : Plan) (L : Line) : ℕ :=
  most ((lineWires L).map (fun w => (node P w).ready.val) ++ L.public.toList.map fun u => (shown P u.val).ready.val)
/-- The same with the wires of its star. -/
def Counting.standingAll (P : Plan) (L : Line) : ℕ :=
  most ((lineWires L ++ starWires L.form).map (fun w => (node P w).ready.val) ++ L.public.toList.map fun u => (shown P u.val).ready.val)
theorem Counting.standing_plain (h : Firm c n) {L : Line} (hL : L ∈ c.plan.lines.val) : standingAll c.plan L = standing c.plan L := by
  rw [standingAll, stars_none (h.starless hL), List.append_nil, standing]
theorem Counting.ready_le [Mode] (h : Firm c n) {w : ℕ} (hw : w < c.plan.nodes.val.length) : (node c.plan w).ready.val ≤ n := (h.wire hw).2.2.1
theorem Counting.shown_le [Mode] (h : Firm c n) {u : ℕ} (hu : u < c.plan.publics.val.length) : (shown c.plan u).ready.val ≤ n :=
  (h.publics _ (mem_at hu)).2
theorem Counting.standingAll_le [Mode] (h : Firm c n) {L : Line} (hL : L ∈ c.plan.lines.val) : standingAll c.plan L ≤ n := by
  obtain ⟨-, z, -, a, b, -⟩ := h.lines L hL
  refine most_le fun x hx => ?_
  rcases List.mem_append.1 hx with m | m <;> obtain ⟨y, hy, rfl⟩ := List.mem_map.1 m
  · exact ready_le h ((List.mem_append.1 hy).elim (a y) fun e => (z y e).2)
  · exact shown_le h (b y (by simpa using hy))
theorem Counting.standing_le (h : Firm c n) {L : Line} (hL : L ∈ c.plan.lines.val) : standing c.plan L ≤ n :=
  standing_plain h hL ▸ standingAll_le h hL
theorem Counting.readyIf_eq (c : Program) (w : Option Wire) (hw : ∀ x ∈ w, x.val < c.plan.nodes.val.length) :
    runs.Program.ready_if c w = ok (word (most (w.toList.map fun x => (node c.plan x.val).ready.val))) := by
  cases w with
  | none => exact congrArg ok Build.Code.zero_word.symm
  | some x => simp only [runs.Program.ready_if, ready_at c x (hw x rfl)]; simp [most, wire]
theorem Counting.shownIf_eq (c : Program) (p : Option Public) (hp : ∀ x ∈ p, x.val < c.plan.publics.val.length) :
    runs.Program.shown_if c p = ok (word (most (p.toList.map fun x => (shown c.plan x.val).ready.val))) := by
  cases p with
  | none => exact congrArg ok Build.Code.zero_word.symm
  | some x => simp only [runs.Program.shown_if, readyPublic_at c x (hp x rfl)]; simp [most]
theorem Counting.dotReady_eq (c : Program) (d : Option Dot)
    (hd : ∀ w ∈ d.toList.flatMap fun d => [d.left.wire.val, d.right.wire.val], w < c.plan.nodes.val.length) :
    runs.Program.dot_ready c d = ok (word (most ((d.toList.flatMap fun d => [d.left.wire.val, d.right.wire.val]).map
      fun x => (node c.plan x).ready.val))) := by
  cases d with
  | none => exact congrArg ok Build.Code.zero_word.symm
  | some x =>
    simp only [runs.Program.dot_ready, ready_at c _ (hd x.left.wire.val (by simp)), ready_at c _ (hd x.right.wire.val (by simp)), bind_tc_ok,
      larger_eq]
    simp [most, wire]
theorem Counting.most_pairs (g : ℕ → ℕ) (l : List (Wire × Wire)) :
    most ((l.flatMap fun p => [p.1.val, p.2.val]).map g) = most (l.map fun p => max (g p.1.val) (g p.2.val)) := by
  induction l with
  | nil => rfl
  | cons p l ih => simp only [List.flatMap_cons, List.map_append, most_append, ih, List.map_cons, most_cons, List.map_nil, most_nil]; omega
theorem Counting.lineStands_eq [Mode] (h : Firm c n) {L : Line} (hL : L ∈ c.plan.lines.val) :
    runs.Program.line_stands c L = ok (word (standingAll c.plan L)) := by
  have hs := h.small
  have top := standingAll_le h hL
  obtain ⟨-, st, -, a, b, -⟩ := h.lines L hL
  simp only [lineWires, formWires, List.mem_append] at a
  have split : standingAll c.plan L = max (max (max (max (max (most (L.form.linear.toList.map fun x => (node c.plan x.val).ready.val))
      (most (L.wire.toList.map fun x => (node c.plan x.val).ready.val))) (max (most (L.public.toList.map fun x => (shown c.plan x.val).ready.val))
      (most ((L.dot.toList.flatMap fun d => [d.left.wire.val, d.right.wire.val]).map fun x => (node c.plan x).ready.val))))
      (most ((starWires L.form).map fun x => (node c.plan x).ready.val))) (most (L.parts.val.map fun x => (node c.plan x.val).ready.val)))
      (most (L.form.products.val.map fun p => max (node c.plan p.1.val).ready.val (node c.plan p.2.val).ready.val)) := by
    simp only [standingAll, lineWires, formWires, List.map_append, most_append, most_pairs (fun w => (node c.plan w).ready.val), nats,
      List.map_map, Function.comp_def]
    exact (fun a b d e f s g : ℕ => (by omega : max (max (max (max (max (max a b) d) e) f) s) g =
      max (max (max (max (max b d) (max g f)) s) e) a)) _ _ _ _ _ _ _
  have pw (x : Wire) (hx : x ∈ L.parts.val) : x.val < c.plan.nodes.val.length := a _ (.inl (.inr (List.mem_map_of_mem hx)))
  have qw (p : Wire × Wire) (hp : p ∈ L.form.products.val) : p.1.val < c.plan.nodes.val.length ∧ p.2.val < c.plan.nodes.val.length :=
    ⟨a _ (.inl (.inl (.inl (.inl (List.mem_flatMap.2 ⟨p, hp, by simp⟩))))), a _ (.inl (.inl (.inl (.inl (List.mem_flatMap.2 ⟨p, hp, by simp⟩)))))⟩
  rw [split] at top ⊢
  unfold runs.Program.line_stands runs.Program.line_stands_loop0 runs.Program.line_stands_loop1
  rw [readyIf_eq c _ fun x hx => a _ (.inl (.inl (.inl (.inr (List.mem_map_of_mem (Option.mem_toList.2 hx)))))), bind_tc_ok,
    readyIf_eq c _ fun x hx => a _ (.inl (.inl (.inr (List.mem_map_of_mem (Option.mem_toList.2 hx))))), bind_tc_ok, larger_eq, bind_tc_ok,
    shownIf_eq c _ b, bind_tc_ok, dotReady_eq c _ fun x hx => a _ (.inr hx), bind_tc_ok, larger_eq, bind_tc_ok, larger_eq, bind_tc_ok]
  generalize most (L.form.linear.toList.map fun x => (node c.plan x.val).ready.val) = x1 at *
  generalize most (L.wire.toList.map fun x => (node c.plan x.val).ready.val) = x2 at *
  generalize most (L.public.toList.map fun x => (shown c.plan x.val).ready.val) = x3 at *
  generalize most ((L.dot.toList.flatMap fun d => [d.left.wire.val, d.right.wire.val]).map fun x => (node c.plan x).ready.val) = x4 at *
  rw [word_val (n := x1) (by omega), word_val (n := x2) (by omega), word_val (n := x3) (by omega), word_val (n := x4) (by omega),
    word_val (n := max x1 x2) (by omega), word_val (n := max x3 x4) (by omega)]
  refine Eq.trans (congrArg (· >>= _) (show _ = ok (word (max (max (max x1 x2) (max x3 x4))
    (most ((starWires L.form).map fun x => (node c.plan x).ready.val)))) from ?_)) ?_
  · cases e : L.form.star with
    | none => simp [starWires, e]
    | some p =>
      have y1 := (st p.1.val (by simp [starWires, e])).2
      have y2 := (st p.2.val (by simp [starWires, e])).2
      have := ready_le h y1; have := ready_le h y2
      simp only [unc, ready_at c _ y1, ready_at c _ y2, bind_tc_ok, larger_eq, wire]
      rw [word_val (by omega), word_val (by omega)]
      simp [starWires, e, most]
  generalize most ((starWires L.form).map fun x => (node c.plan x).ready.val) = x5 at *
  simp only [bind_tc_ok]
  rw [most_loop L.parts.val (fun x => (node c.plan x.val).ready.val) _ _ _ (by simp) (by rw [word_val (by omega)]; omega)
    (fun x hx => by have := ready_le h (pw x hx); omega) ?_ ?_, bind_tc_ok, word_val (n := max (max (max x1 x2) _) _) (by omega),
    most_loop L.form.products.val (fun p => max (node c.plan p.1.val).ready.val (node c.plan p.2.val).ready.val) _ _ _ (by simp)
      (by rw [word_val (by omega)]; omega) (fun p hp => by have := ready_le h (qw p hp).1; have := ready_le h (qw p hp).2; omega) ?_ ?_,
    word_val (by omega)]
  · intro i it it' o hi e
    have := qw _ (mem_at hi)
    simp only [runs.Program.line_stands_loop1.body, e, bind_tc_ok, idx _ i hi, unc, ready_at c _ this.1, ready_at c _ this.2,
      larger_eq, wire]
  · intro it it' o e
    simp only [runs.Program.line_stands_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
  · intro i it it' o hi e
    simp only [runs.Program.line_stands_loop0.body, e, bind_tc_ok, uncurry_apply_pair, idx _ i hi, ready_at c _ (pw _ (mem_at hi)), larger_eq, wire,
      Build.word_of_val]
  · intro it it' o e
    simp only [runs.Program.line_stands_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
theorem Counting.stands_any [Mode] (h : Firm c n) (l : Slice Usize) (hl : ∀ i ∈ l.val, i.val < c.plan.lines.val.length) :
    runs.Program.stands c l = ok (word (most ((nats l.val).map fun i => standingAll c.plan (line c.plan i)))) := by
  have hs := h.small
  unfold runs.Program.stands runs.Program.stands_loop
  dsimp only
  rw [most_loop l.val (fun i => standingAll c.plan (line c.plan i.val)) _ _ _ (by simp) (by simp)
    (fun i hi => by have := standingAll_le h (mem_at (hl i hi)); unfold line; omega) ?_ ?_]
  · simp [nats, Function.comp_def]
  · intro i it it' o hi e
    have := hl _ (mem_at hi)
    simp only [runs.Program.stands_loop.body, e, bind_tc_ok, uncurry_apply_pair, sidx _ i hi, idx _ _ this, lineStands_eq h (mem_at this),
      larger_eq, line]
  · intro it it' o e
    simp only [runs.Program.stands_loop.body, e, bind_tc_ok, uncurry_apply_pair]
theorem Counting.stands_eq (h : Firm c n) (l : Slice Usize) (hl : ∀ i ∈ l.val, i.val < c.plan.lines.val.length) :
    runs.Program.stands c l = ok (word (most ((nats l.val).map fun i => standing c.plan (line c.plan i)))) := by
  rw [stands_any h l hl, List.map_congr_left fun i hi => standing_plain h ?_]
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hi
  exact mem_at (hl x hx)

theorem Counting.exists_take {α : Type} [Inhabited α] {l : List α} {i : ℕ} (h : i < l.length) (p : α → Prop) :
    (∃ x ∈ l.take (i + 1), p x) ↔ (∃ x ∈ l.take i, p x) ∨ p l[i]! := by
  rw [List.take_succ_eq_append_getElem h, getElem!_pos l i h]
  simp only [List.mem_append, List.mem_singleton, or_and_right, exists_or, exists_eq_left]
theorem Counting.shlOne_spec (j : Usize) (hj : j.val < 32) : (1#u32 <<< j : Result U32) ⦃ r => ∀ s, r.val.testBit s ↔ j.val = s ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, Nat.one_shiftLeft, U32.size, U32.numBits, Nat.mod_eq_of_lt (by exact Nat.pow_lt_pow_right (by norm_num) hj),
    Nat.testBit_two_pow]
  simp
theorem Counting.lineSlots_spec (h : Firm c n) {L : Line} (hL : L ∈ c.plan.lines.val) : runs.Program.line_slots c L ⦃ r => ∀ s, r.val.testBit s ↔
    L.slot.elim 0 (·.val) = s ∨ ∃ w ∈ L.parts.val, (node c.plan w.val).slot.val = s ⦄ := by
  obtain ⟨-, -, -, a, -, b⟩ := h.lines L hL
  have pw (x : Wire) (hx : x ∈ L.parts.val) : x.val < c.plan.nodes.val.length :=
    a _ (by simp only [lineWires, List.mem_append]; exact .inl (.inr (List.mem_map_of_mem hx)))
  have e0 : (core.option.Option.unwrap_or L.slot 0#usize).val = L.slot.elim 0 (·.val) ∧ L.slot.elim 0 (·.val) < 32 := by
    cases e : L.slot with
    | none => exact ⟨rfl, by simp⟩
    | some s => exact ⟨rfl, b s e⟩
  unfold runs.Program.line_slots runs.Program.line_slots_loop
  simp only [lift, bind_tc_ok]
  refine spec_bind (shlOne_spec _ (by omega)) fun o ho => ?_
  refine index_loop _ (fun k (x : U32) => ∀ s, x.val.testBit s ↔ L.slot.elim 0 (·.val) = s ∨
    ∃ w ∈ L.parts.val.take k, (node c.plan w.val).slot.val = s) _ _ _ _ (by simp) (by simpa [e0.1] using ho) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < L.parts.val.length := by simpa using hi
    have lt := pw _ (mem_at hi)
    simp only [runs.Program.line_slots_loop.body, e, bind_tc_ok, uncurry_apply_pair, idx _ i hi, nodeAt c _ lt, lift]
    refine spec_bind (shlOne_spec _ (h.wire lt).2.2.2.1) fun y hy => ?_
    refine (spec_ok _).2 ⟨_, rfl, fun s => ?_⟩
    rw [exists_take hi, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hx, hy, or_assoc]; rfl
  · intro it it' x e hx
    simp only [runs.Program.line_slots_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using hx⟩
/-- The slots in which some lines have parts. -/
theorem slotsOf_spec (h : Firm c n) (l : Slice Usize) (hl : ∀ i ∈ l.val, i.val < c.plan.lines.val.length) :
    runs.Program.slots_of c l ⦃ r => ∀ s, r.val.testBit s ↔ ∃ i ∈ nats l.val,
      (line c.plan i).slot.elim 0 (·.val) = s ∨ ∃ w ∈ (line c.plan i).parts.val, (node c.plan w.val).slot.val = s ⦄ := by
  unfold runs.Program.slots_of runs.Program.slots_of_loop
  refine index_loop _ (fun k (x : U32) => ∀ s, x.val.testBit s ↔ ∃ i ∈ l.val.take k,
    (line c.plan i.val).slot.elim 0 (·.val) = s ∨ ∃ w ∈ (line c.plan i.val).parts.val, (node c.plan w.val).slot.val = s) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · intro i it it' x hi e hx
    have hi : i.val < l.val.length := by simpa using hi
    have lt := hl _ (mem_at hi)
    simp only [runs.Program.slots_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, sidx _ i hi, idx _ _ lt, lift]
    refine spec_bind (lineSlots_spec h (mem_at lt)) fun y hy => ?_
    refine (spec_ok _).2 ⟨_, rfl, fun s => ?_⟩
    rw [exists_take hi, UScalar.val_or, Nat.testBit_or, Bool.or_eq_true, hx, hy]; rfl
  · intro it it' x e hx
    simp only [runs.Program.slots_of_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, fun s => ?_⟩
    rw [hx, List.take_of_length_le (by simp)]
    simp only [nats, List.mem_map, exists_exists_and_eq_and]

end Refine.SeedEngine.Batch.Full.Code
