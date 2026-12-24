import Refine.Serac.Statement.Attempts
import Refine.Serac.Proof.Turns
import Refine.Serac.Proof.Profile
import Refine.NunatakCores.Proof.Batch.Bits
import Refine.NunatakCores.Proof.Parts
/-! # Origins, slots and sizes of a batch of attempts -/
noncomputable section
namespace Refine.Serac.Proof.Att
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort run.Run store.Data)
open seed_engine.program (Plan Program Wire Public Place)
open Refine.SeedEngine.Batch (listed lanesOf Planes)
open Refine.SeedEngine.Batch.Build (word vec word_val word_eq word_of_val)
open Refine.NunatakCores (lists keeps runs placesIn groupsIn block deg pairs spread Cores)
open Refine.NunatakCores.Proof (mem_listed listed_length inSlot_length inSlot_nodup mem_inSlot)
open Refine.NunatakCores.Prep (toSlot fromSlot placed originsOf HoldsQ HoldsN HoldPlanes chunk rankOf Void)
open nunatak_cores.layout (Origin Fresh Slot)
open serac.attempts (Layout)
open Refine.Serac.Attempts
variable {p : profile.Profile} {l : List Bool} {L : Layout}

/-! ## Sizes -/
theorem sized_block (c : nunatak_cores.profile.Profile) : NunatakCores.Sized c (block c) := .inr rfl
/-- The places of a block in slot s. -/
abbrev seats (c : nunatak_cores.profile.Profile) (s : ℕ) : List ℕ := NunatakCores.inSlot c (block c) s
theorem placesIn_eq (c : nunatak_cores.profile.Profile) (s : ℕ) : placesIn c 1 s = (seats c s).length := rfl
theorem block_facts (h : Row p) : stages p * block p.cores = 1536 ∧ 64 ∣ block p.cores ∧ 512 ≤ block p.cores ∧ block p.cores ≤ 1536 := by
  obtain ⟨a, b, c, d, -⟩ := h.cores.block_eq
  have := h.stages
  refine ⟨a, (show 64 ∣ 256 by decide).trans b, ?_, d⟩
  by_contra n
  have : p.cores.stages.val * block p.cores ≤ 3 * 511 := Nat.mul_le_mul this.2 (by omega)
  omega
theorem placesIn_le (p : profile.Profile) (s : ℕ) : placesIn p.cores 1 s ≤ block p.cores := inSlot_length ..
theorem deg_facts (h : Row p) : Degree (deg p.cores) ∧ 2 ≤ deg p.cores ∧ deg p.cores ≤ 8 := by
  have := h.cores.degree.1
  exact ⟨this, by unfold Degree at this; omega, by unfold Degree at this; omega⟩
theorem keeps_facts (h : Row p) : keeps p.cores = kept p + (kept p - 4) / 2 ∧ keeps p.cores ≤ 13 := by
  have := h.fields
  simp only [keeps, kept]; omega

/-! ## Origins -/
theorem origins_length (l : List Bool) : (origins l).length = l.length := by simp [origins]
theorem origins_get {i : ℕ} (h : i < l.length) : (origins l)[i]! =
    if l[i] then .Carried (word ((l.take i).count true)) (word ((l.take i).count true)) else .New (word ((l.take i).count false)) := by
  rw [getElem!_pos _ _ (by simpa [origins])]
  simp only [origins, List.getElem_mapIdx]
  cases l[i] <;> simp
theorem count_take_lt {i : ℕ} (h : i < l.length) : (l.take i).count l[i] < l.count l[i] := by
  have := congrArg (List.count l[i]) ((List.take_append_drop i l).symm.trans (congrArg _ (List.drop_eq_getElem_cons h)))
  simp only [List.count_append, List.count_cons_self] at this
  omega
theorem counts_add (l : List Bool) : l.count false + l.count true = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => cases a <;> simp <;> omega
theorem new_lt (hl : l.length < 2 ^ 32) {x} (h : Origin.New x ∈ origins l) : x.val < l.count false := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  have hi' : i < l.length := by simpa [origins] using hi
  rw [← getElem!_pos (origins l) i hi, origins_get hi'] at e
  have a := count_take_lt hi'
  have := counts_add l
  split at e <;> cases e
  rw [Bool.eq_false_iff.2 ‹¬ l[i] = true›] at a
  rwa [word_val (by omega)]
theorem carried_lt (hl : l.length < 2 ^ 32) {x a} (h : Origin.Carried x a ∈ origins l) : x.val < l.count true := by
  obtain ⟨i, hi, e⟩ := List.getElem_of_mem h
  have hi' : i < l.length := by simpa [origins] using hi
  rw [← getElem!_pos (origins l) i hi, origins_get hi'] at e
  have a := count_take_lt hi'
  have := counts_add l
  split at e <;> cases e
  rw [‹l[i] = true›] at a
  rwa [word_val (by omega)]
theorem chunks_flat {α : Type} (v : List α) (k n : ℕ) (h : v.length = n * k) : (List.range n).flatMap (chunk v k) = v := by
  induction n generalizing v with
  | zero => simpa using h
  | succ n ih =>
    have e : ∀ i ∈ List.range n, chunk v k i = chunk (v.take (n * k)) k i := fun i hi => by
      have : k * i + k ≤ n * k := by have := List.mem_range.1 hi; nlinarith
      simp only [chunk, List.drop_take, List.take_take]
      congr 1; omega
    rw [List.range_succ, List.flatMap_append, List.flatMap_congr e, ih _ (by rw [List.length_take, h]; apply min_eq_left; nlinarith)]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, chunk]
    rw [Nat.mul_comm k, List.take_of_length_le (l := v.drop _) (by rw [List.length_drop, h]; ring_nf; omega), List.take_append_drop]
theorem chunk_length {α : Type} {v : List α} {k i : ℕ} (h : k * i + k ≤ v.length) : (chunk v k i).length = k := by
  simp only [chunk, List.length_take, List.length_drop]; omega
theorem chunk_get {α : Type} [Inhabited α] (v : List α) {k i j : ℕ} (h : j < k) : (chunk v k i)[j]! = v[k * i + j]! := by
  simp only [chunk, List.getElem!_eq_getElem?_getD, List.getElem?_take, if_pos h, List.getElem?_drop]

theorem lists_two (x : Slot) : (lists x.carried.val)[1]! = (x.carried.val[1]!).val :=
  NunatakCores.Prep.map_get (fun x : alloc.vec.Vec Wire => x.val) rfl _ 1

/-! ## The shape of a layout -/
section
variable (h : Row p) (S : Shaped p l L)
include h S
/-- The count of attempts. -/
theorem Shaped.count : L.from.val.length = l.length / stages p ∧ 1 ≤ l.length / stages p ∧ l.length / stages p ≤ 128 ∧
    l.length = l.length / stages p * stages p ∧ lists L.from.val = parts p (l.length / stages p) l := by
  obtain ⟨-, -, n, a, b, c, d⟩ := S.order
  have e : l.length / stages p = n := by rw [c, Nat.mul_div_cancel _ h.stages.1]
  rw [e]
  exact ⟨by simpa [lists] using congrArg List.length d, a, b, c, d⟩
theorem Shaped.short : l.length ≤ 384 := by
  obtain ⟨-, -, a, b, -⟩ := Shaped.count h S
  have := Nat.mul_le_mul a h.stages.2
  omega
theorem Shaped.from_length : ∀ a ∈ L.from.val, a.val.length = 1 + stages p := fun a m => by
  obtain ⟨-, -, -, c, d⟩ := Shaped.count h S
  have : a.val ∈ lists L.from.val := List.mem_map_of_mem m
  rw [d] at this
  obtain ⟨k, hk, e⟩ := List.mem_map.1 this
  have := List.mem_range.1 hk
  rw [← e, List.length_cons, chunk_length (by rw [origins_length, c]; nlinarith), Nat.add_comm]
/-- The origins of the blocks, as the code finds them. -/
theorem Shaped.from_get {i : ℕ} (hi : i < l.length) : ∃ g : i / stages p < L.from.val.length,
    1 + i % stages p < (L.from.val[i / stages p]).val.length ∧ (L.from.val[i / stages p]).val[1 + i % stages p]! = (origins l)[i]! := by
  obtain ⟨a, -, -, c, d⟩ := Shaped.count h S
  have pos := h.stages.1
  have g : i / stages p < L.from.val.length := by rw [a]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
  have m := Nat.mod_lt i pos
  refine ⟨g, by rw [Shaped.from_length h S _ (List.getElem_mem g)]; omega, ?_⟩
  have e : (lists L.from.val)[i / stages p]? = some (L.from.val[i / stages p]).val := by simp [lists, g]
  rw [d, List.getElem?_map, List.getElem?_range (a ▸ g), Option.map_some] at e
  rw [← Option.some.inj e, Nat.add_comm 1, List.getElem!_cons_succ, chunk_get _ m, Nat.div_add_mod]
theorem Shaped.originsOf : originsOf (L.from.val.map (·.val)) 1 = origins l := by
  obtain ⟨-, -, -, c, d⟩ := Shaped.count h S
  rw [show L.from.val.map (·.val) = _ from d, NunatakCores.Prep.originsOf, List.flatMap_map]
  exact chunks_flat _ _ _ (by rw [origins_length]; exact c)
omit h in
/-- Slot s. -/
theorem Shaped.slot {s : ℕ} (hs : s < slots p) : let x := L.slots.val[s]!
    pairs x.runs.val[1]! = runs p.cores (block p.cores) s ∧ (x.counts.val[1]!).val = placesIn p.cores 1 s ∧
    (x.blocks.isSome ↔ 0 < l.count false) ∧ (∀ y ∈ x.blocks, Makes p.cores s y) ∧
    (x.carried.val[1]!).val.length = (if 0 < l.count true then keeps p.cores else 0) ∧
    x.dithers.val.length = 4 * (f p + 1) ∧ x.j.val.length = p.cores.middle.val ∧ x.w.val.length = 4 := by
  have g : s < L.slots.val.length := S.slots.1 ▸ hs
  rw [getElem!_pos L.slots.val s g]
  obtain ⟨a, b, c, d, e, r⟩ := S.slots.2 s g
  refine ⟨a, ?_, c, d, ?_, r⟩
  · exact (NunatakCores.Prep.map_get (fun x : Usize => x.val) rfl _ 1).symm.trans b
  · rw [← e, lists_two]
end
theorem spread_slot (h : Row p) {s : ℕ} (hs : s < slots p) : spread (runs p.cores (block p.cores) s) = seats p.cores s :=
  h.cores.spread_runs (sized_block _) hs
theorem rank_lt {S j k : ℕ} (hS : Chosen p S) (hj : j < 32) (e : rankOf S j = some k) : k < T p ∧ (listed S)[k]! = j := by
  unfold rankOf at e
  split at e <;> cases e
  have m : j ∈ listed S := mem_listed.2 (mem_members.2 ⟨hj, ‹_›⟩)
  have lt := List.idxOf_lt_length_of_mem m
  exact ⟨hS.length ▸ lt, by rw [getElem!_pos (listed S) _ lt, List.getElem_idxOf]⟩

end Refine.Serac.Proof.Att
