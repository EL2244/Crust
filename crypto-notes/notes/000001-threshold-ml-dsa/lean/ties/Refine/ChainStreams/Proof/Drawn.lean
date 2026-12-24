import Refine.ChainStreams.Proof.Keeps
/-! # The chunks of one request -/
namespace Refine.ChainStreams.Spec
open Common (Bytes)

theorem Name.kind_as (n : Name) (k : ℕ) : (n.as k).kind = k := rfl
theorem Name.marked (n : Name) : 128 ≤ (n.as (n.kind ||| 128)).kind := Nat.right_le_or

theorem Streams.draw_true (n : Name) (d : Bytes) (limit left place again mark debt : ℕ) :
    (Streams.draw n d limit left place again mark debt).1.length ≤ left ∧
    ∀ m ∈ (Streams.draw n d limit left place again mark debt).1, ∃ k, place ≤ k ∧ k < d.length ∧
      (m = .chunk n d.length k ((d.drop k).take chunk) ∨ m = .chunk (n.as (n.kind ||| 128)) d.length k ((d.drop k).take chunk)) := by
  induction left generalizing place again mark debt with
  | zero => simp [Streams.draw]
  | succ left ih =>
    unfold Streams.draw
    dsimp only
    split_ifs with c1 c2 c3
    · simp
    · have := ih (place + chunk) again (max mark (place + ((d.drop place).take chunk).length)) debt
      refine ⟨by simpa using this.1, fun m hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨place, le_rfl, by omega, .inl rfl⟩
      · obtain ⟨k, h1, h2⟩ := this.2 m hm; exact ⟨k, by omega, h2⟩
    · have := ih (place + chunk) (again - 1) (max mark (place + ((d.drop place).take chunk).length))
        (debt + Streams.cost ((d.drop place).take chunk))
      refine ⟨by simpa using this.1, fun m hm => ?_⟩
      rcases List.mem_cons.1 hm with rfl | hm
      · exact ⟨place, le_rfl, by omega, .inr rfl⟩
      · obtain ⟨k, h1, h2⟩ := this.2 m hm; exact ⟨k, by omega, h2⟩
    · have := ih (place + chunk) again mark debt
      exact ⟨by omega, fun m hm => by obtain ⟨k, h1, h2⟩ := this.2 m hm; exact ⟨k, by omega, h2⟩⟩

/-- The place and length of a chunk under the name n. -/
def spanOf (n : Name) : Message → Option (ℕ × ℕ)
  | .chunk m _ place b => if m = n then some (place, b.length) else none
  | _ => none
/-- The cost of a chunk that is marked as a repeat. -/
def costOf : Message → ℕ
  | .chunk m _ _ b => if 128 ≤ m.kind then Streams.cost b else 0
  | _ => 0

theorem Streams.draw_fresh (n : Name) (hn : n.kind < 128) (d : Bytes) (limit left place again mark debt : ℕ) :
    let r := Streams.draw n d limit left place again mark debt
    mark ≤ r.2.1 ∧ (∀ x ∈ r.1.filterMap (spanOf n), mark ≤ x.1 ∧ x.1 + x.2 ≤ r.2.1) ∧
      ((r.1.filterMap (spanOf n)).Pairwise fun x y => x.1 + x.2 ≤ y.1) ∧ r.2.2 = debt + (r.1.map costOf).sum := by
  have ne : n.as (n.kind ||| 128) ≠ n := fun e => by have := n.marked; rw [e] at this; omega
  induction left generalizing place again mark debt with
  | zero => simp [Streams.draw]
  | succ left ih =>
    unfold Streams.draw
    dsimp only
    generalize (d.drop place).take chunk = b
    split_ifs with c1 c2 c3
    · simp
    · obtain ⟨h1, h2, h3, h4⟩ := ih (place + chunk) again (max mark (place + b.length)) debt
      have e : spanOf n (.chunk n d.length place b) = some (place, b.length) := by simp [spanOf]
      simp only [List.filterMap_cons, e, List.map_cons, List.sum_cons]
      refine ⟨by omega, fun x hx => ?_, List.pairwise_cons.2 ⟨fun y hy => ?_, h3⟩, by simp [h4, costOf, not_le.2 hn]⟩
      · rcases List.mem_cons.1 hx with rfl | hx
        · exact ⟨c2, by dsimp only; omega⟩
        · have := h2 x hx; omega
      · have := h2 y hy; dsimp only; omega
    · obtain ⟨h1, h2, h3, h4⟩ := ih (place + chunk) (again - 1) (max mark (place + b.length)) (debt + Streams.cost b)
      have e : spanOf n (.chunk (n.as (n.kind ||| 128)) d.length place b) = none := by simp [spanOf, ne]
      simp only [List.filterMap_cons, e, List.map_cons, List.sum_cons]
      refine ⟨by omega, fun x hx => by have := h2 x hx; omega, h3, ?_⟩
      rw [h4, costOf, if_pos n.marked]; omega
    · exact ih (place + chunk) again mark debt

theorem Streams.draw_other (m n : Name) (hn : n.kind < 128) (hm : m ≠ n) (d : Bytes) (limit left place again mark debt : ℕ) :
    (Streams.draw m d limit left place again mark debt).1.filterMap (spanOf n) = [] := by
  refine List.filterMap_eq_nil_iff.2 fun x hx => ?_
  obtain ⟨k, -, -, rfl | rfl⟩ := (Streams.draw_true m d limit left place again mark debt).2 x hx
  · simp [spanOf, hm]
  · have : m.as (m.kind ||| 128) ≠ n := fun e => by have := m.marked; rw [e] at this; omega
    simp [spanOf, this]

/-- Repeats come first, below the mark, and then each chunk of the request at or above it. -/
theorem Streams.draw_form (n : Name) (d : Bytes) (limit mark0 base : ℕ) (left j again mark debt : ℕ) (h1 : mark0 ≤ mark)
    (h2 : mark ≤ max mark0 (base + j * chunk)) : ∃ fresh rep : List ℕ,
    (rep ++ fresh).Pairwise (· < ·) ∧ rep.length ≤ again ∧
    (Streams.draw n d limit left (base + j * chunk) again mark debt).1 =
      rep.map (Asked.chunk ⟨base, 0, 0⟩ (n.as (n.kind ||| 128)) d) ++ fresh.map (Asked.chunk ⟨base, 0, 0⟩ n d) ∧
    (∀ i ∈ rep, j ≤ i ∧ i < j + left ∧ base + i * chunk < min d.length mark0) ∧
    (∀ i, i ∈ fresh ↔ j ≤ i ∧ i < j + left ∧ mark0 ≤ base + i * chunk ∧ base + i * chunk < d.length) ∧
    (0 < left → 0 < again → base + j * chunk < min d.length mark0 → 
      debt + Streams.cost ((d.drop (base + j * chunk)).take chunk) ≤ limit → j ∈ rep) := by
  induction left generalizing j again mark debt with
  | zero => exact ⟨[], [], by simp, by simp, rfl, by simp, fun i => by simp; omega, by simp⟩
  | succ left ih =>
    have e : base + j * chunk + chunk = base + (j + 1) * chunk := by rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hb : ((d.drop (base + j * chunk)).take chunk).length ≤ chunk := List.length_take_le ..
    unfold Streams.draw
    dsimp only
    rw [e]
    split_ifs with c1 c2 c3
    · exact ⟨[], [], by simp, by simp, rfl, by simp, fun i => by simp only [chunk] at *; simp; omega, fun _ _ c => by omega⟩
    · obtain ⟨fresh, rep, a1, a2, a3, a4, a5, -⟩ := ih (j + 1) again
        (max mark (base + j * chunk + ((d.drop (base + j * chunk)).take chunk).length)) debt (by omega) (by omega)
      have r : rep = [] := List.eq_nil_iff_forall_not_mem.2 fun i hi => by
        have := a4 i hi; simp only [chunk] at *; omega
      subst r
      refine ⟨j :: fresh, [], ?_, by simp, by rw [a3]; rfl, by simp, fun i => ?_, fun _ _ c => by omega⟩
      · exact List.pairwise_cons.2 ⟨fun i hi => ((a5 i).1 hi).1, by simpa using a1⟩
      · rw [List.mem_cons, a5]; simp only [chunk] at *; omega
    · obtain ⟨fresh, rep, a1, a2, a3, a4, a5, -⟩ := ih (j + 1) (again - 1)
        (max mark (base + j * chunk + ((d.drop (base + j * chunk)).take chunk).length))
        (debt + Streams.cost ((d.drop (base + j * chunk)).take chunk)) (by omega) (by omega)
      refine ⟨fresh, j :: rep, ?_, by simp; omega, by rw [a3]; rfl, fun i hi => ?_, fun i => ?_,
        fun _ _ _ _ => List.mem_cons_self⟩
      · refine List.pairwise_cons.2 ⟨fun i hi => ?_, a1⟩
        rcases List.mem_append.1 hi with hi | hi
        exacts [(a4 i hi).1, ((a5 i).1 hi).1]
      · rcases List.mem_cons.1 hi with rfl | hi
        · omega
        · have := a4 i hi; omega
      · rw [a5]; simp only [chunk] at *; omega
    · obtain ⟨fresh, rep, a1, a2, a3, a4, a5, -⟩ := ih (j + 1) again mark debt h1 (by omega)
      refine ⟨fresh, rep, a1, a2, a3, fun i hi => by have := a4 i hi; omega, fun i => ?_, fun _ g _ q => (c3 ⟨g, q⟩).elim⟩
      rw [a5]; simp only [chunk] at *; omega

theorem or_mark : ∀ k < 128, k ||| 128 = k + 128 := by decide

end Refine.ChainStreams.Spec
