import Refine.GlazeSamples.Statement.Check
import Refine.GlazeSamples.Proof.Session
import Refine.GlazeSamples.Proof.Check
import Refine.GlazeSamples.Proof.Params
import Refine.GlazeLasting.Proof.Check.Meaning
import Refine.Glaze.Proof.Base
/-! # Gates on owed writes, exact marks and lengths of messages -/
noncomputable section
namespace Refine.GlazeSamples.Guard
open Rust Classical
open glaze_lasting (error.Abort)
open Common (Bytes)
open GlazeLasting (need due)

theorem owed_gate {l : Loaded} (h : l.owed) (load set) : l.admits load set = .error (if load = l.load then .Unwritten else .Task) := by
  unfold Loaded.admits
  by_cases c : load = l.load
  · simp [need, c, h]; rfl
  · simp [need, c]; rfl
/-- A list of verdicts, one for each party, marks just the parties whose verdict is set. -/
theorem marks_iff (l : Loaded) (P : List ℕ) (F : List Bool) (h : F.length = P.length) (j) :
    (l.mark P F).2.marks.testBit j ↔ l.marks.testBit j ∨ ∃ k < P.length, P[k]! = j ∧ F[k]! = true := by
  rw [(Load.meaning.2 l).1]
  refine or_congr_right ⟨fun c => ?_, fun ⟨k, hk, a, b⟩ => ?_⟩
  · obtain ⟨k, hk, e⟩ := List.getElem_of_mem c
    rw [List.length_zip] at hk; rw [List.getElem_zip] at e
    exact ⟨k, by omega, by rw [getElem!_pos P k (by omega)]; exact congrArg Prod.fst e, by rw [getElem!_pos F k (by omega)]; exact congrArg Prod.snd e⟩
  · rw [getElem!_pos P k hk] at a; rw [getElem!_pos F k (by omega)] at b
    exact List.mem_iff_getElem.2 ⟨k, by rw [List.length_zip]; omega, by rw [List.getElem_zip, a, b]⟩
theorem true_mem (F : List Bool) : true ∈ F ↔ ∃ k < F.length, F[k]! = true :=
  ⟨fun c => let ⟨k, hk, e⟩ := List.getElem_of_mem c; ⟨k, hk, by rw [getElem!_pos F k hk, e]⟩, fun ⟨k, hk, e⟩ => by
    rw [getElem!_pos F k hk] at e; exact e ▸ List.getElem_mem hk⟩
theorem due_ok {α} {o : Option α} {a} (h : due o = .ok a) : o = some a := by
  cases o <;> cases h; rfl
theorem all_due : ∀ {K : List Macs} {T}, (K.mapM fun m => due m.columns) = .ok T → K.map (·.columns) = T.map some
  | [], _, h => by cases h; rfl
  | m :: K, T, h => by
    rw [List.mapM_cons] at h
    cases a : due m.columns with
    | error _ => rw [a] at h; cases h
    | ok x =>
      cases b : (K.mapM fun m => due m.columns) with
      | error _ => rw [a, b] at h; cases h
      | ok U => rw [a, b] at h; cases h; simp [due_ok a, all_due b]
theorem range_at {n k} (f : ℕ → Bool) (hk : k < n) : ((List.range n).map f)[k]! = f k := by
  rw [getElem!_pos _ k (by simpa using hk)]; simp
theorem counter_le (k n x rs j) : Tags.counter k n x rs j ≤ 255 := by
  unfold Tags.counter
  generalize e : (List.range 255).find? _ = o
  cases o with
  | none => exact le_rfl
  | some a => have := List.mem_range.1 (List.mem_of_find?_eq_some e); exact this.le
attribute [local irreducible] Tags.counter in
theorem span_le (k n x rs) : Packed.span (Tags.counters k n x rs) ≤ 256 * (20 * ((n + 27) / 28)) := by
  have len : (Tags.counters k n x rs).length = 20 * ((n + 27) / 28) := by
    rw [Tags.counters, List.length_flatMap]; simp only [List.length_map, List.length_range, List.map_const', List.sum_replicate, smul_eq_mul]
  have lt : ∀ t ∈ Tags.counters k n x rs, t ≤ 255 := fun t m => by
    obtain ⟨_, -, m⟩ := List.mem_flatMap.1 m
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 m
    exact counter_le ..
  have := List.sum_le_card_nsmul ((Tags.counters k n x rs).map (· + 1)) 256 fun y m => by
    obtain ⟨t, mt, rfl⟩ := List.mem_map.1 m; have := lt t mt; omega
  rw [List.length_map, len, smul_eq_mul, mul_comm] at this
  exact this
theorem hand_length (π : GlazeLasting.Pairs) (o s cx m) : (π.hand o s cx m).length = m.length + 32 := by simp [GlazeLasting.Pairs.hand, GlazeLasting.Pairs.tag, Mldsa.read]
theorem packed_length (c) : (Session.packed c).length = (148 * c.length + 7) / 8 := by simp [Session.packed, Packed.samples]
theorem counters_length (c) : (Packed.counters c).length = (Packed.span c + 7) / 8 := by simp [Packed.counters]
end Refine.GlazeSamples.Guard
