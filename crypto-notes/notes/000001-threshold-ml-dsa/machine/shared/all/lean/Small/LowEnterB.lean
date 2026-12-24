import Small.LowEnterA
/-! New blocks on the heap, and their end. -/
namespace Small
open Threshold Threshold.Processor
open Lang Ir
variable {G : Globe} {bl B : List Blk} {m m' : Lang.St} {s s1 s' : Ir.St} {fp lo hi : Nat}

theorem apart_of_points {r q : Nat × Nat} (h : ∀ i, r.1 ≤ i → i < r.1 + r.2 → q.1 ≤ i → i < q.1 + q.2 → False) : apart r q :=
  Decidable.byContradiction (dec := by unfold apart; infer_instance) fun p => by
    unfold apart at p
    exact h (max r.1 q.1) (by omega) (by omega) (by omega) (by omega)
theorem Mem.free (hG : G.Ok) (h : Mem G bl m s fp) {a k i : Nat} (hi : inside (s.read ++ s.write) a k = true) (h1 : a ≤ i) (h2 : i < a + k) :
    ¬(fp ≤ i ∧ i < G.top) := by
  obtain ⟨r, hr, x, y⟩ := inside_iff.1 hi
  have sp := h.span
  rcases List.mem_append.1 hr with k | k
  · have := (hG.read r (h.read ▸ k)).2; simp only [Processor.apart] at this; omega
  · have := (h.safe r k).2.1; simp only [Processor.apart] at this; omega
/-- From s to s1, the range from lo to hi has become zero and may be written. -/
structure Zeroed (s s1 : Ir.St) (lo hi : Nat) : Prop where
  size : s1.mem.size = s.mem.size
  read : s1.read = s.read
  out : ∀ a, ¬(lo ≤ a ∧ a < hi) → rd s1.mem a = rd s.mem a
  zero : ∀ a, lo ≤ a → a < hi → rd s1.mem a = 0
  new : ∀ r ∈ s1.write, r ∈ s.write ∨ r = (lo, hi - lo)
  old : ∀ r ∈ s.write, r ∈ s1.write
  here : lo < hi → (lo, hi - lo) ∈ s1.write

theorem Mem.push (hG : G.Ok) (h : Mem G bl m s fp) (z : Zeroed s s1 lo hi) {g : Head} (vs : List Nat) (h1 : fp ≤ lo) (h2 : lo ≤ hi) (h3 : hi ≤ G.top)
    (hl : B.length = g.locals.length) (hb : ∀ (k : Nat) (b : Blk), B[k]? = some b → ∃ x, g.locals[k]? = some x ∧ b.size = x.size.getD 0)
    (hr : ∀ b ∈ B, lo ≤ b.a ∧ b.a + b.size * nb b.w ≤ hi ∧ b.a < hi) (hp : B.Pairwise fun b b' => b.a + b.size * nb b.w ≤ b'.a) :
    Mem G (bl ++ B) (entered g vs m) s1 hi := by
  have sp := h.span
  have sz := hG.size
  have parts : ∀ (j : Nat) (b : Blk), (bl ++ B)[j]? = some b → (j < bl.length ∧ bl[j]? = some b) ∨ (bl.length ≤ j ∧ B[j - bl.length]? = some b) :=
    fun j b e => by
      by_cases k : j < bl.length
      · exact .inl ⟨k, by rwa [List.getElem?_append_left k] at e⟩
      · exact .inr ⟨by omega, by rwa [List.getElem?_append_right (by omega)] at e⟩
  have mono : ∀ r ∈ s.read ++ s.write, r ∈ s1.read ++ s1.write := fun r k =>
    List.mem_append.2 ((List.mem_append.1 k).imp (z.read ▸ ·) (z.old r))
  have old : ∀ (j : Nat) (b : Blk), bl[j]? = some b → ∀ i, b.a ≤ i → i < b.a + b.size * nb b.w → ¬(fp ≤ i ∧ i < G.top) := fun j b e i p q => by
    obtain ⟨x1, x2, -⟩ := h.blk j b e
    exact h.free hG x2.1 p (x1 ▸ q)
  refine ⟨z.size.trans h.size, z.read.trans h.read, ⟨by omega, h3⟩, fun r k => ?_, fun a p => ?_, ?_, fun j b e => ?_, fun i j b b' e e' ne _ => ?_⟩
  · rcases z.new r k with k | rfl
    · obtain ⟨x1, x2, x3⟩ := h.safe r k
      refine ⟨x1, ?_, x3⟩
      simp only [Processor.apart] at *; omega
    · refine ⟨fun q k => ?_, ?_, by dsimp only; omega⟩
      · have := (hG.read q k).2; simp only [Processor.apart] at *; omega
      · simp only [Processor.apart]; omega
  · have := h.free hG (inside_left (h.read ▸ p)) (Nat.le_refl a) (by omega)
    rw [z.out a (by omega)]; exact h.fixed a p
  · simp [entered, Head.frame, h.len, hl]
  · rcases parts j b e with ⟨k, e⟩ | ⟨k, e⟩
    · obtain ⟨x1, x2, x3⟩ := h.blk j b e
      have ea : (entered g vs m).arr j = m.arr j := pushed_old (h.len ▸ k)
      rw [ea]
      refine ⟨x1, ⟨inside_mono x2.1 mono, fun q hq => Eq.trans (load_same fun u p1 p2 => congrArg (· % 256) (z.out u ?_)) (x2.2 q hq)⟩,
        fun w => inside_mono (x3 w) z.old⟩
      have := (x2.entry hq).1
      have := old j b e u (Nat.le_trans (Nat.le_add_right ..) p1) (by rw [← x1]; omega)
      omega
    · obtain ⟨x, x1, x2⟩ := hb _ b e
      obtain ⟨y1, y2, y3⟩ := hr b (List.mem_of_getElem? e)
      have ea : (entered g vs m).arr j = zeros (x.size.getD 0) := by
        rw [show j = m.arrs.size + (j - bl.length) by have := h.len; omega]; exact pushed_new x1
      have wi : inside s1.write b.a (b.size * nb b.w) = true := inside_iff.2 ⟨_, z.here (by omega), y1, by dsimp only; omega⟩
      rw [ea, ← x2]
      refine ⟨size_zeros, ⟨by rw [size_zeros]; exact inside_right wi, fun q hq => ?_⟩, fun _ => wi⟩
      rw [size_zeros] at hq
      have := Nat.mul_le_mul_right (nb b.w) (Nat.succ_le_of_lt hq)
      rw [Nat.succ_mul] at this
      rw [rd_zeros, shl_sh]
      exact load_zero fun u p1 p2 => by rw [z.zero u (by omega) (by omega)]
  · rcases parts i b e with ⟨k, e⟩ | ⟨k, e⟩ <;> rcases parts j b' e' with ⟨k', e'⟩ | ⟨k', e'⟩
    · exact h.apart i j b b' e e' ne ‹_›
    · have := hr b' (List.mem_of_getElem? e')
      exact apart_of_points fun u p1 p2 p3 p4 => old i b e u p1 p2 (by simp only [Blk.range] at p3 p4; omega)
    · have := hr b (List.mem_of_getElem? e)
      exact apart_of_points fun u p1 p2 p3 p4 => old j b' e' u p3 p4 (by simp only [Blk.range] at p1 p2; omega)
    · obtain ⟨l1, rfl⟩ := List.getElem?_eq_some_iff.1 e
      obtain ⟨l2, rfl⟩ := List.getElem?_eq_some_iff.1 e'
      rcases Nat.lt_or_gt_of_ne (show i - bl.length ≠ j - bl.length by omega) with q | q
      · exact .inr (.inr (.inl (List.pairwise_iff_getElem.1 hp _ _ l1 l2 q)))
      · exact .inr (.inr (.inr (List.pairwise_iff_getElem.1 hp _ _ l2 l1 q)))

theorem Mem.pop (h : Mem G bl m s fp) (z : Zeroed s s1 lo hi) (h1 : fp ≤ lo) (h3 : hi ≤ G.top)
    (hr : ∀ b ∈ B, lo ≤ b.a ∧ b.a + b.size * nb b.w ≤ hi ∧ b.a < hi) (h' : Mem G (bl ++ B) m' s' hi) (fr : Framed G (bl ++ B) fp s1 s') :
    Mem G bl (left m m') { s' with write := s.write } fp ∧ Framed G bl fp s s' := by
  have hn : m.arrs.size ≤ m'.arrs.size := by rw [← h.len, ← h'.len, List.length_append]; omega
  refine ⟨⟨h'.size, h'.read, h.span, h.safe, h'.fixed, by simp [left, Nat.min_eq_left hn, h.len], fun j b e => ?_, h.apart⟩, fun a p q => ?_⟩
  · have k : j < m.arrs.size := h.len ▸ (List.getElem?_eq_some_iff.1 e).1
    have ea : (left m m').arr j = m'.arr j := by
      simp [left, Lang.St.arr, Array.getD_eq_getD_getElem?, Array.getElem?_extract, Nat.min_eq_left hn, k, Nat.lt_of_lt_of_le k hn]
    obtain ⟨x1, x2, x3⟩ := h.blk j b e
    obtain ⟨y1, y2, -⟩ := h'.blk j b (by rw [List.getElem?_append_left (h.len ▸ k)]; exact e)
    rw [ea]
    refine ⟨y1, ⟨?_, y2.2⟩, x3⟩
    have := x2.1
    rw [x1, h.read] at this
    rw [y1]
    show inside (s'.read ++ s.write) _ _ = true
    rw [h'.read]; exact this
  · rw [fr a (fun b hb w => ?_) q, z.out a (by omega)]
    rcases List.mem_append.1 hb with hb | hb
    · exact p b hb w
    · have := hr b hb; omega
theorem Lies.append {r : Region} {w : W} {wr : Bool} {a : Nat} (h : Lies bl r w wr a) : Lies (bl ++ B) r w wr a := by
  obtain ⟨b, e, k⟩ := h
  exact ⟨b, by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e, k⟩

end Small
