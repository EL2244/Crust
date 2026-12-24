import Refine.GlazeSamples.Proof.Inner.Held
/-! # The pieces of a list of parts -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Outer
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset Own

/-- The vector and the coefficient at each place, in order. -/
def cells (ps : List inner.Piece) : List (ℕ × ℕ) := ps.flatMap fun q => (List.range' q.from.val (q.to.val - q.from.val)).map (q.vector.val, ·)
/-- Each piece reads the vector of the piece before it or the next one, and n vectors are read. -/
structure Chained (ps : List inner.Piece) (n : ℕ) : Prop where
  range : ∀ q ∈ ps, q.from.val ≤ q.to.val ∧ q.to.val ≤ 256 ∧ q.vector.val < n
  first : 0 < ps.length → ps[0]!.vector.val = 0
  next : ∀ p, p + 1 < ps.length → ps[p + 1]!.vector.val = ps[p]!.vector.val ∨ ps[p + 1]!.vector.val = ps[p]!.vector.val + 1
  last : n = if ps.length = 0 then 0 else ps[ps.length - 1]!.vector.val + 1
/-- The pieces give the list L of places. -/
structure Gives (nums read : List Usize) (ps : List inner.Piece) (L : List ℕ) : Prop where
  chain : Chained ps read.length
  short : ps.length ≤ L.length
  held : ∀ e ∈ read, e.val < nums.length
  list : L = (cells ps).map fun x => 256 * nums[read[x.1]!.val]!.val + x.2

theorem Chained.le {ps n} (h : Chained ps n) : n ≤ ps.length := by
  have : ∀ p < ps.length, ps[p]!.vector.val ≤ p := fun p => by
    induction p with
    | zero => exact fun c => (h.first c).le
    | succ p ih => exact fun c => by have := ih (by omega); have := h.next p c; omega
  rw [h.last]; split
  · omega
  · have := this (ps.length - 1) (by omega); omega
theorem cells_vector {ps n} (h : Chained ps n) : ∀ x ∈ cells ps, x.1 < n ∧ x.2 < 256 := by
  intro x hx
  obtain ⟨q, m, hx⟩ := List.mem_flatMap.1 hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have := h.range q m; have := List.mem_range'_1.1 hi
  dsimp only; omega
theorem Gives.push {nums read read' ps L} (h : Gives nums read ps L) (q : inner.Piece) (held : Usize) (hh : held.val < nums.length)
    (hr : read' = read ++ [held] ∨ (read' = read ∧ 0 < read.length ∧ read[read.length - 1]! = held)) (hv : q.vector.val + 1 = read'.length)
    (hq : q.from.val < q.to.val ∧ q.to.val ≤ 256) :
    Gives nums read' (ps ++ [q]) (L ++ List.range' (256 * nums[held.val]!.val + q.from.val) (q.to.val - q.from.val)) := by
  have c := h.chain; have last := c.last
  have len : read.length ≤ read'.length ∧ read'.length ≤ read.length + 1 := by rcases hr with r | r <;> simp [r]
  have old (e) (he : e < read.length) : read'[e]! = read[e]! := by rcases hr with r | r; rw [r, get_push, if_pos he]; rw [r.1]
  have new : read'[q.vector.val]! = held := by
    rcases hr with r | r
    · rw [r, List.length_append] at hv; rw [r, get_push, if_neg (by simp at hv; omega), if_pos (by simp at hv; omega)]
    · rw [r.1] at hv ⊢; rw [← r.2.2]; congr 1; omega
  refine ⟨⟨fun x m => ?_, fun _ => ?_, fun p hp => ?_, ?_⟩, by have := h.short; simp; omega, fun e m => ?_, ?_⟩
  · rcases List.mem_append.1 m with m | m
    · have := c.range x m; omega
    · rw [List.mem_singleton.1 m]; omega
  · rw [get_push]; split
    · exact c.first ‹_›
    · rw [if_pos (by omega)]; rw [if_pos (by omega)] at last; omega
  · rw [List.length_append, List.length_singleton] at hp
    rw [get_push, get_push, if_pos (show p < ps.length by omega)]; split
    · exact c.next p ‹_›
    · rw [if_pos (by omega)]; rw [if_neg (by omega), show ps.length - 1 = p by omega] at last; omega
  · rw [if_neg (by simp), List.length_append, List.length_singleton, Nat.add_sub_cancel, get_push, if_neg (by omega), if_pos rfl, hv]
  · rcases hr with r | r
    · rw [r] at m; rcases List.mem_append.1 m with m | m; exact h.held e m; rwa [List.mem_singleton.1 m]
    · exact h.held e (r.1 ▸ m)
  · rw [cells, List.flatMap_append, List.map_append, ← cells, List.flatMap_singleton, List.map_map]
    congr 1
    · rw [h.list]; exact List.map_congr_left fun x m => by rw [old _ (cells_vector c x m).1]
    · rw [← List.map_add_range']; exact List.map_congr_left fun x _ => by simp only [Function.comp, new]

theorem places_take {parts : List inner.Part} {p : ℕ} (h : p < parts.length) :
    places (spans (parts.take (p + 1))) = places (spans (parts.take p)) ++ List.range' parts[p]!.first.val parts[p]!.count.val := by
  rw [spans_take h, places, List.flatMap_append, List.flatMap_singleton]; rfl
theorem places_prefix (parts : List inner.Part) (p : ℕ) : places (spans (parts.take p)) <+: places (spans parts) := by
  conv_rhs => rw [← List.take_append_drop p parts, spans, List.map_append, places, List.flatMap_append]
  exact List.prefix_append _ _

theorem pieces_spec (w : Long) (nums : Slice Usize) (parts : Slice inner.Part) (h : Small (spans parts.val)) (hn : ∀ v ∈ places (spans parts.val), v / 256 ∈ nats nums.val) :
    inner.pieces nums parts ⦃ r => Gives nums.val r.2.val r.1.val (places (spans parts.val)) ⦄ := by
  have nD := degree_val; have big := w
  unfold inner.pieces inner.pieces_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec inner.Piece × alloc.vec.Vec Usize) => Gives nums.val s.2.val s.1.val (places (spans (parts.val.take k))))
    _ _ _ _ (by simp) ⟨⟨by simp, by simp, by simp, by simp⟩, by simp, by simp, by simp [places, spans, cells]⟩ ?_ ?_
  · rintro p it it' ⟨ps, read⟩ hp e I
    have hp : p.val < parts.val.length := by simpa using hp
    have top := h.2.2 _ (part_at hp)
    have pre := places_prefix parts.val (p.val + 1)
    rw [places_take hp] at pre ⊢
    have few := pre.length_le.trans h.2.1
    rw [List.length_append, List.length_range'] at few
    dsimp only at top I
    simp only [inner.pieces_loop0.body, e, bind_tc_ok]
    refine spec_bind (at_spec parts p hp) fun p1 e1 => spec_bind (at_spec parts p hp) fun p2 e2 => spec_bind (at_spec parts p hp) fun p3 e3 => ?_
    subst e1 e2 e3
    step as ⟨b, hb⟩
    generalize places (spans (parts.val.take p.val)) = L at I pre few ⊢
    generalize parts.val[p.val]!.first = a at *
    generalize parts.val[p.val]!.count = c at *
    unfold inner.pieces_loop0_loop0
    refine spec_bind (loop.spec_decr_nat (fun s => b.val - s.2.2.val) (fun s => a.val ≤ s.2.2.val ∧ s.2.2.val ≤ b.val ∧
      Gives nums.val s.2.1.val s.1.val (L ++ List.range' a.val (s.2.2.val - a.val))) (fun s => Gives nums.val s.2.val s.1.val (L ++ List.range' a.val c.val)) _ _ ?_
      ⟨le_rfl, by dsimp only; omega, by simpa using I⟩) fun s hs => (spec_ok _).2 ⟨_, rfl, hs⟩
    rintro ⟨ps, read, x⟩ ⟨h1, h2, G⟩
    dsimp only at h1 h2 G ⊢
    have sh := G.short; have le := G.chain.le
    rw [List.length_append, List.length_range'] at sh
    unfold inner.pieces_loop0_loop0.body
    split
    swap
    · next d => have d : ¬ x.val < b.val := d; exact (spec_ok _).2 (by rwa [show x.val - a.val = c.val by omega] at G)
    next d =>
    have d : x.val < b.val := d
    step as ⟨i, hi⟩
    rw [nD] at hi
    refine spec_bind (find_spec nums i) fun f ⟨f1, f2, f3⟩ => ?_
    have lt : f.val < nums.val.length := by
      obtain ⟨y, m, ey⟩ := List.mem_map.1 (hn x.val (pre.subset (List.mem_append_right _ (List.mem_range'_1.2 (by omega)))))
      have : y = i := UScalar.eq_of_val_eq (by omega)
      by_contra no; exact f3 (by omega) (this ▸ m)
    step as ⟨i1, q1⟩; step as ⟨i2, q2⟩
    rw [nD] at q2
    step as ⟨left, q3⟩; step as ⟨em, hem⟩
    refine spec_bind (Pₘ := fun r : alloc.vec.Vec Usize => r.val = read.val ++ [f] ∨ (r.val = read.val ∧ 0 < read.val.length ∧ read.val[read.val.length - 1]! = f)) ?_ fun r hr => ?_
    · split
      · step as ⟨r, hr⟩; exact .inl hr
      · next z =>
        have pos : 0 < read.val.length := by rw [hem] at z; exact List.length_pos_iff.2 (by simpa using z)
        step as ⟨i4, q4⟩
        refine spec_bind (vec_at read i4 (by scalar_tac)) fun i5 q5 => ?_
        split
        · step as ⟨r, hr⟩; exact .inl hr
        · next u => exact (spec_ok _).2 (.inr ⟨rfl, pos, by rw [← show i4.val = read.val.length - 1 by simpa using q4, ← q5]; exact UScalar.eq_of_val_eq (by simpa using u)⟩)
    refine spec_bind (Pₘ := fun t : Usize => t.val = min left.val 256) ?_ fun t ht => ?_
    · split
      · next u => have : left.val < params.DEGREE.val := u; exact (spec_ok _).2 (by omega)
      · next u => have : ¬ left.val < params.DEGREE.val := u; exact (spec_ok _).2 (by omega)
    have rl : 0 < r.val.length := by rcases hr with z | z; simp [z]; rw [z.1]; exact z.2.1
    step as ⟨i4, q4⟩; step as ⟨i5, q5⟩
    rw [nD] at q5
    step as ⟨ps', hps⟩; step as ⟨i6, q6⟩
    rw [nD] at q6
    step as ⟨i7, q7⟩; step as ⟨y, hy⟩
    refine ⟨by omega, by omega, ?_, by omega⟩
    have := G.push ⟨i4, i5, t⟩ f lt hr (by dsimp only; simp at q4; omega) (by dsimp only; omega)
    dsimp only at this
    rwa [hps, show y.val - a.val = x.val - a.val + (t.val - i5.val) by omega, ← List.range'_append_1, ← List.append_assoc,
      show a.val + (x.val - a.val) = 256 * nums.val[f.val]!.val + i5.val by rw [f2 lt]; omega]
  · rintro it it' ⟨ps, read⟩ e I
    simp only [inner.pieces_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩

end Refine.GlazeSamples.Inner.Outer
