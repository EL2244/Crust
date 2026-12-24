import Refine.Frazil.Statement.Levers
import Refine.Frazil.Proof.Tables.Laws.General
import Refine.Frazil.Proof.Tables.Values.Base
/-! # Signs, and lanes in the clear -/
noncomputable section
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Result Rust frazil
open frazil.tables.levers (Lanes)
open _root_.MoulinCores.Circuits (Bit bitAt)

/-- Lane l of runs that stand one after another. -/
def laneOf : List ((ℕ → Bit) × Usize × Usize) → ℕ → Bit
  | [], _ => 0
  | y :: x, l => if l < y.2.2.val then y.1 (y.2.1.val + l) else laneOf x (l - y.2.2.val)
theorem laneOf_at : ∀ (x : List ((ℕ → Bit) × Usize × Usize)) (k : ℕ), ∀ y ∈ x[k]?, ∀ i < y.2.2.val,
    laneOf x (((x.take k).map (·.2.2.val)).sum + i) = y.1 (y.2.1.val + i)
  | [], _, _, h, _, _ => by simp at h
  | z :: x, 0, y, h, i, hi => by
    obtain rfl : z = y := by simpa using h
    simp [laneOf, hi]
  | z :: x, k + 1, y, h, i, hi => by
    rw [List.take_succ_cons, List.map_cons, List.sum_cons, laneOf, if_neg (by omega), ← laneOf_at x k y (by simpa using h) i hi]
    congr 1; omega

/-- Vectors of bits in the clear. -/
def clearLanes : Lanes Unit (ℕ → Bit) (ℕ → Bit) :=
  let keep (p : alloc.vec.Vec ((ℕ → Bit) × (ℕ → Bit))) (x : Option (ℕ → Bit)) : Result ((ℕ → Bit) × Unit) :=
    ok (fun l => (p.val.map fun a => a.1 l * a.2 l).sum + (x.map (· l)).getD 0, ())
  ⟨⟨⟨BuiltinClone _⟩, fun _ x one => ok (fun l => (x.val.map (· l)).sum + bit (one = true), ()), fun _ => keep, fun _ => keep⟩,
    ⟨BuiltinClone _⟩, fun _ x => ok (laneOf x.val, ()), fun _ x => ok (x, ()), fun _ x e => ok (fun l => x l * e l, ())⟩

theorem clear_lanes : InLanes clearLanes (fun _ b l v => b l = v) (fun _ b l v => b l = v) fun _ _ => True := by
  refine ⟨fun _ _ => by simp, fun c x one r e => ⟨trivial, fun l v h => ?_⟩, fun c p x r e => ⟨trivial, fun l v y h hx => ?_⟩,
    fun c x r e => ⟨trivial, fun k y hy i hi v h => ?_⟩, fun c x r e => ⟨trivial, fun l v h => ?_⟩,
    fun c x u r e => ⟨trivial, fun l v w h h' => ?_⟩⟩ <;> rw [← Result.ok_injective e]
  · obtain rfl : x.val.map (· l) = v := by rwa [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]
    rfl
  · obtain rfl : p.val.map (fun a => (a.1 l, a.2 l)) = v := by
      rw [← List.forall₂_eq_eq_eq, List.forall₂_map_left_iff]; exact h.imp fun _ _ e => Prod.ext e.1 e.2
    obtain rfl : x.map (· l) = y := by cases hx <;> simp [*]
    simp [Function.comp_def]
  · rw [← h]; exact laneOf_at x.val k y hy i hi
  · exact h
  · rw [← h, ← h']

theorem signs_hold : Signs := by
  refine ⟨fun w m s hm => ?_, clearLanes, fun _ => rfl, clear_lanes,
    fun _ _ _ _ _ _ _ => ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, _, rfl⟩⟩
  have e : (List.range w).map (fun i => bitAt m i + s) = List.ofFn fun i : Fin w => bitAt m i + s :=
    List.ext_getElem (by simp) fun i _ _ => by simp
  have f := MoulinTables.Run.Place.number_flip (fun i : Fin w => bitAt m i) s
  rw [MoulinCores.Circuits.number_bitAt hm, ← number_ofFn, ← e] at f
  intro x σ top
  change x - _ = _ at f
  have v : s.val = 0 ∧ (1 + s).val = 1 ∧ s ≠ 1 ∨ s.val = 1 ∧ (1 + s).val = 0 ∧ s = 1 := (by decide : ∀ s : Bit,
    s.val = 0 ∧ (1 + s).val = 1 ∧ s ≠ 1 ∨ s.val = 1 ∧ (1 + s).val = 0 ∧ s = 1) s
  simp only [σ, top, pow_succ]
  clear_value x
  rcases v with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · rw [h1, if_neg h3] at f
    rw [h1, h2]; push_cast at f ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rw [h1, if_pos h3] at f
    rw [h1, h2]; push_cast at f ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith

end Refine.Frazil.Tables.Proof
