import Refine.SeedEngine.Proof.Check.Base
import Refine.SeedEngine.Statement.Checks
/-! # Facts on counts and on the states of a claim -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
open Refine.Mldsa (Gives read)
variable {R T : Type} [CommRing R] {C : Checks R} {good : T → Prop} {el : T → R}
variable {P : Plan} {f : Folds}

theorem later_bounds : ∀ {l n}, Later n l → ∀ b ∈ l, 2 ≤ b ∧ b ≤ 8
  | [], _, _ => by simp
  | _ :: _, _, h => fun b hb => by
    rcases List.mem_cons.1 hb with rfl | hb
    · obtain ⟨h1, h2, -⟩ := h; omega
    · exact later_bounds h.2.2 b hb
theorem blocks_facts (h : Counts C P f) (h0 : f.blocks.val ≠ []) : P.parties.folds = true ∧ (∀ b ∈ nats f.blocks.val, 2 ≤ b ∧ b ≤ 8) ∧
    (0 < groups C P f → blocks f 0 = 8) ∧ (f.split = true → 2 ≤ f.blocks.val.length ∧ blocks f 1 = 8) := by
  obtain ⟨k, h⟩ := h
  split at h
  · next c =>
    split at h
    · next r =>
      refine ⟨c.1, h.1, fun g => absurd r.2 g.ne', fun s => ?_⟩
      have := (k.1 s).2.2
      rw [r.2] at this; simp [upto] at this
    obtain ⟨l, h⟩ := h
    have len := nats_length f.blocks.val
    have hb : 2 ≤ (if groups C P f = 0 ∧ singles C P f < 8 then singles C P f + 1 else 8) ∧
      (if groups C P f = 0 ∧ singles C P f < 8 then singles C P f + 1 else 8) ≤ 8 := by split <;> omega
    split at h
    · refine ⟨c.1, fun b hb' => ?_, fun g => ?_, fun _ => ?_⟩
      · rw [h.1] at hb'
        rcases List.mem_cons.1 hb' with rfl | hb'
        · exact hb
        rcases List.mem_cons.1 hb' with rfl | hb'
        exacts [by omega, later_bounds h.2 b hb']
      · rw [blocks, h.1, if_neg (by omega)]; rfl
      · rw [blocks, ← len, h.1]; exact ⟨by simp, rfl⟩
    · next s =>
      refine ⟨c.1, fun b hb' => ?_, fun g => ?_, fun k => absurd k s⟩
      · rw [h.1] at hb'
        rcases List.mem_cons.1 hb' with rfl | hb'
        exacts [hb, later_bounds h.2 b hb']
      · rw [blocks, h.1, if_neg (by omega)]; rfl
  · exact absurd h h0
theorem blocks_bounds (h : Counts C P f) {l : ℕ} (hl : l < f.blocks.val.length) : 2 ≤ blocks f l ∧ blocks f l ≤ 8 := by
  refine (blocks_facts h (List.ne_nil_of_length_pos (by omega))).2.1 _ ?_
  have : l < (nats f.blocks.val).length := by rwa [nats_length]
  rw [blocks, getElem!_pos (nats f.blocks.val) l this]; exact List.getElem_mem _
theorem split_facts (h : Counts C P f) (hs : f.split = true) : C.whole = .K ∧ 0 < groups C P f := by
  obtain ⟨-, k, g⟩ := h.1.1 hs
  refine ⟨k, Nat.pos_of_ne_zero fun e => ?_⟩
  rw [e] at g; simp [upto] at g
theorem _root_.Refine.SeedEngine.Batch.Check.Counts.blocks (h : Counts C P f) : All.Blocks C P f where
  bounds b hb := (blocks_facts h fun e => by simp [e, nats] at hb).2.1 b hb
  first h0 := (blocks_facts h h0).2.2.1
  split s := ⟨(split_facts h s).1, (split_facts h s).2, fun h0 => (blocks_facts h h0).2.2.2 s⟩
theorem _root_.Refine.SeedEngine.Batch.Check.All.Blocks.at (h : All.Blocks C P f) {l : ℕ} (hl : l < f.blocks.val.length) :
    2 ≤ blocks f l ∧ blocks f l ≤ 8 := by
  have : l < (nats f.blocks.val).length := by rwa [nats_length]
  exact h.bounds _ (by rw [blocks, getElem!_pos (nats f.blocks.val) l this]; exact List.getElem_mem _)
theorem flat_length {α β : Type} (l : List α) (n : ℕ) (g : α → ℕ → β) : (l.flatMap fun e => (List.range n).map (g e)).length = n * l.length := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih]; simp [Nat.mul_succ, Nat.add_comm]
theorem leftLanes_length (g : check.Groups T) (x) : (leftLanes C el g x).length = C.pack * g.entries.val.length := flat_length ..
theorem rightLanes_length (g : check.Groups T) (x) : (rightLanes C g x).length = C.pack * g.entries.val.length := flat_length ..

/-- The three states of a claim at a level: no groups, groups at the first level, and groups after the first coin. -/
theorem _root_.Refine.SeedEngine.Batch.Check.Sides.cases {l c σ} (h : Sides C P f good el l c σ) (hc : All.Blocks C P f) (hl : l < f.blocks.val.length) :
    (c.groups.entries.val = [] ∧ c.first.val = [] ∧ (f.split && l == 0) = false) ∨
    (c.groups.entries.val ≠ [] ∧ c.first.val = [] ∧ l = 0 ∧ blocks f l = 8 ∧ Waits f l) ∨
    (c.groups.entries.val ≠ [] ∧ c.first.val.length = 8 ∧ l = 1 ∧ blocks f l = 8 ∧ Waits f l ∧ C.whole = .K) := by
  have h0 : f.blocks.val ≠ [] := List.ne_nil_of_length_pos (by omega)
  have b0 := hc.first h0
  have b1 := fun s => (hc.split s).2.2 h0
  have e1 := h.grouped.2.1
  have e2 := h.first
  by_cases w : Waits f l
  · rw [if_pos w] at e1
    rcases w.2 with rfl | ⟨rfl, s⟩
    · have : c.first.val = [] := List.eq_nil_of_length_eq_zero (by simpa using e2)
      by_cases g : groups C P f = 0
      · refine .inl ⟨List.eq_nil_of_length_eq_zero (e1.trans g), this, ?_⟩
        cases s : f.split
        · rfl
        · have := (hc.split s).2.1; omega
      · exact .inr (.inl ⟨List.ne_nil_of_length_pos (by omega), this, rfl, b0 (by omega), w⟩)
    · have := hc.split s
      exact .inr (.inr ⟨List.ne_nil_of_length_pos (by omega), by simpa [w] using e2, rfl, (b1 s).2, w, this.1⟩)
  · rw [if_neg w] at e1
    refine .inl ⟨List.eq_nil_of_length_eq_zero e1, List.eq_nil_of_length_eq_zero (by simpa [w] using e2), ?_⟩
    have : l ≠ 0 := fun e => w ⟨h0, .inl e⟩
    simp [this]
theorem _root_.Refine.SeedEngine.Batch.Check.Sides.ready {l c σ x} (h : Sides C P f good el l c σ) (hg : GroupsThere P f x l) (w : Waits f l) (he : c.groups.entries.val ≠ []) :
    Ready C good P x c.groups := ⟨h.grouped.1, he, fun e m => ⟨hg w _ (h.grouped.2.2 e m).1, hg w _ (h.grouped.2.2 e m).2⟩,
      fun k => he (List.eq_nil_of_length_eq_zero (by simpa [groups, k] using h.grouped.2.1))⟩
theorem _root_.Refine.SeedEngine.Batch.Check.Sides.goods {l c σ} (h : Sides C P f good el l c σ) : good c.z ∧ (∀ a ∈ c.x.val, good a) ∧ (∀ a ∈ c.y.val, good a) ∧
    (∀ a ∈ c.others.val, good a) ∧ ∀ a ∈ c.first.val, good a :=
  ⟨h.fine _ (by simp), fun a m => h.fine a (by simp [m]), fun a m => h.fine a (by simp [m]), fun a m => h.fine a (by simp [m]),
    fun a m => h.fine a (by simp [m])⟩
theorem _root_.Refine.SeedEngine.Batch.Check.Sides.folded {l c σ} (h : Sides C P f good el l c σ) (h0 : f.blocks.val ≠ []) (x) :
    c.x.val ≠ [] ∧ (σ.main x).xw = c.x.val.map el ∧ (σ.main x).yw = c.y.val.map el ∧ (σ.main x).z = el c.z ∧
    (c.first.val = [] → (σ.main x).xs = leftLanes C el c.groups x ∧ (σ.main x).ys = rightLanes C c.groups x) ∧
    (c.first.val ≠ [] → (σ.main x).xs = blend (c.first.val.map el) (C.pack * c.groups.size.val) (leftLanes C el c.groups x) ∧
      (σ.main x).ys = blend (c.first.val.map el) (C.pack * c.groups.size.val) (rightLanes C c.groups x)) := by
  have := h.main x
  dsimp only at this
  rw [if_neg h0] at this
  obtain ⟨a, b, c, d, e⟩ := this
  exact ⟨a, b, c, d, fun k => by simpa [k] using e, fun k => by simpa [k] using e⟩
/-- The entries of groups in a block. -/
theorem _root_.Refine.SeedEngine.Batch.Check.Sides.near {l c σ} (h : Sides C P f good el l c σ) (h0 : f.blocks.val ≠ []) (hp : 0 < C.pack) (x b) :
    (σ.main x).near C b = C.pack * upto (if c.first.val = [] then c.groups.entries.val.length else c.groups.size.val) b := by
  obtain ⟨-, -, -, -, e1, e2⟩ := h.folded h0 x
  rw [Parts.near]
  split
  · next k => rw [(e1 k).1, leftLanes_length, Nat.mul_div_cancel_left _ hp]
  · next k => rw [(e2 k).1, blend_length, Nat.mul_div_cancel_left _ hp]

end Refine.SeedEngine.Batch.Check.Proof
