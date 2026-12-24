import Refine.NunatakCores.Proof.Layout.Runs.Base
/-! # The form of a slot before and after its lower part -/
noncomputable section
namespace Refine.NunatakCores.Proof.Lay
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust nunatak_cores Refine.SeedEngine Classical
open seed_engine.program (Plan Program Wire Public Place Family Form Factors Kind)
open Refine.SeedEngine.Batch (Ring listed)
open Refine.SeedEngine.Batch.Build (word word_val set_val word_eq set_eq word_of_val)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Origin Fresh Piece Masks Ties Slot Layout)
open Build
open Refine.SeedEngine.Batch.Build (vec)

/-- A slot with its new items alone. -/
def blank (p : Profile) (s : ℕ) (nonces blocks : Option Fresh) : Slot :=
  let runs (side : ℕ) := vec ((runs p (size p side) s).map fun x => (word x.1, word x.2))
  ⟨.make 2#usize [runs 0, runs 1], .make 2#usize [word (placesIn p 0 s), word (placesIn p 1 s)], nonces, blocks,
    .make 2#usize [vec [], vec []], vec [], none, none, vec [], vec []⟩
/-- The sizes of a piece. -/
def Sized' (x : Piece) : Prop := 9 ≤ x.odd.val ∧ x.odd.val ≤ 63 ∧ x.inputs.val.length = Nat.clog 2 x.odd.val ∧ x.random.val.length ≤ 5
/-- What the lower part fixes. -/
structure Shape (p : Profile) (o : items.Order) (s : ℕ) (l : Slot) : Prop where
  counts : nats l.counts.val = [placesIn p 0 s, placesIn p 1 s]
  j : l.j.val = []
  dithers : l.dithers.val.length = 4 * T p
  masks : (l.masks.isSome ↔ p.form = .Exact) ∧ ∀ m ∈ l.masks, (m.joint.isSome ↔ 0 < jointBits p (lanes p o 0 s) (lanes p o 1 s)) ∧
    ∀ y ∈ m.pieces.val, Sized' y.1 ∧ Sized' y.2
/-- The order has at most 64 attempts of the right length. -/
def Short (p : Profile) (o : items.Order) : Prop := attempts o ≤ 64 ∧ ∀ a ∈ o.attempts.val, a.val.length = 1 + p.stages.val

theorem placesIn_le {p : Profile} (hp : Row p) (side s : ℕ) : placesIn p side s ≤ 1536 := by
  have := hp.block_eq
  refine (inSlot_length ..).trans ?_
  unfold size; split <;> omega
theorem entries_length (l : List (List Bool)) : (entries l).length = (l.map List.length).sum := by simp [entries, List.length_flatMap]
theorem carries_le {p : Profile} {o} (hp : Row p) (h : Short p o) {l : List (List Bool)} (hl : l.length ≤ attempts o + 1)
    (hm : ∀ a ∈ l, a.length ≤ 1 + p.stages.val) : (entries l).length ≤ 455 := by
  have := hp.block_eq
  have := h.1
  rw [entries_length]
  refine (List.sum_le_card_nsmul _ 7 fun x hx => ?_).trans (by simp; omega)
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
  have := hm a ha; omega
theorem carries_mem {p : Profile} {o} (h : Short p o) : ∀ a ∈ carries o, a.length = 1 + p.stages.val := by
  intro a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
  simpa using h.2 x hx
theorem carries_length (o : items.Order) : (carries o).length = attempts o := by simp [carries, attempts]
theorem tally_le {p : Profile} {o} (hp : Row p) (h : Short p o) (side b) : tally o side b ≤ 455 :=
  List.count_le_length.trans (carries_le hp h (by rw [carries_length]; omega) fun a ha => (carries_mem h a ha).le)
theorem before_le {p : Profile} {o} (hp : Row p) (h : Short p o) (k i : ℕ) :
    (entries ((carries o).take k ++ [(carries o)[k]!.take i])).length ≤ 455 := by
  refine carries_le hp h (by simp [carries_length]) fun a ha => ?_
  rcases List.mem_append.1 ha with ha | ha
  · exact (carries_mem h a (List.mem_of_mem_take ha)).le
  · obtain rfl := List.mem_singleton.1 ha
    by_cases c : k < (carries o).length
    · rw [getElem!_pos (carries o) k c]; exact List.length_take_le' .. |>.trans (carries_mem h _ (List.getElem_mem c)).le
    · rw [getElem!_neg (carries o) k c]; simp [default]
/-- The numbers of items are small, and each attempt has all its parts. -/
theorem origins_small {p : Profile} {o} (hp : Row p) (h : Short p o) : (origins o).length = attempts o ∧ ∀ a ∈ origins o,
    a.length = 1 + p.stages.val ∧ ∀ x ∈ a, match x with | .New y => y.val ≤ 455 | .Carried y _ => y.val ≤ 455 := by
  refine ⟨by simp [origins, carries_length], fun a ha => ?_⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_mapIdx.1 ha
  refine ⟨by simpa using carries_mem h _ (List.getElem_mem hk), fun x hx => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  have := before_le hp h k i
  have b (y) := (List.count_le_length (a := y)).trans this
  unfold origin; dsimp only
  split_ifs <;> dsimp only <;> rw [word_val ((b _).trans_lt (by norm_num))] <;> exact b _

end Refine.NunatakCores.Proof.Lay
