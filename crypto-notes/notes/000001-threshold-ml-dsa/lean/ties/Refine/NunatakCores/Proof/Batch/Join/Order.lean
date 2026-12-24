import Refine.NunatakCores.Proof.Batch.Base
/-! # The parts of an order in one list -/
noncomputable section
namespace Refine.NunatakCores.Prep.Join
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open nunatak_cores.profile (Profile Form Roles)
open nunatak_cores.layout (Origin)
open Refine.NunatakCores.Proof
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan)
open nunatak_cores.layout (Layout Slot Fresh Piece)

theorem word_val {n : ℕ} (h : n < 2 ^ 32) : (Build.word n).val = n :=
  usize_mk_val _ (by rcases System.Platform.numBits_eq with e | e <;> rw [Usize.max, Usize.numBits, UScalarTy.numBits, e] <;> omega)
theorem bang {α : Type} [Inhabited α] (l : List α) {i : ℕ} (h : i < l.length) : l[i]! = l[i] := getElem!_pos l i h
theorem bang_of {α : Type} [Inhabited α] {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) : l[i]! = a := by
  rw [List.getElem!_eq_getElem?_getD, h]; rfl
/-- Item number k of runs of equal length. -/
theorem blocks_get {α β : Type} (f : α → List β) {n : ℕ} (G : List α) (h : ∀ y ∈ G, (f y).length = n) (k : ℕ) {y : α} (hy : G[k / n]? = some y)
    (hn : 0 < n) : (G.flatMap f)[k]? = (f y)[k % n]? := by
  induction G generalizing k with
  | nil => simp at hy
  | cons a G ih =>
    have la := h a (by simp)
    by_cases c : k < n
    · rw [Nat.div_eq_of_lt c] at hy
      obtain rfl : a = y := by simpa using hy
      rw [List.flatMap_cons, List.getElem?_append_left (by omega), Nat.mod_eq_of_lt c]
    · obtain ⟨j, rfl⟩ : ∃ j, k = j + n := ⟨k - n, by omega⟩
      rw [Nat.add_div_right _ hn, List.getElem?_cons_succ] at hy
      rw [List.flatMap_cons, List.getElem?_append_right (by omega), la, Nat.add_sub_cancel, ih (fun y hy => h y (by simp [hy])) j hy,
        Nat.add_mod_right]
theorem blocks_length {α β : Type} (f : α → List β) {n : ℕ} (G : List α) (h : ∀ y ∈ G, (f y).length = n) : (G.flatMap f).length = G.length * n := by
  induction G with
  | nil => simp
  | cons a G ih => rw [List.flatMap_cons, List.length_append, h a (by simp), ih fun y hy => h y (by simp [hy]), List.length_cons]; ring
theorem ranged_get {β : Type} (f : ℕ → List β) {n c : ℕ} (h : ∀ k < c, (f k).length = n) {j : ℕ} (hj : j < c * n) :
    ((List.range c).flatMap f)[j]? = (f (j / n))[j % n]? := by
  have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; omega)
  exact blocks_get f _ (fun y hy => h y (List.mem_range.1 hy)) j (List.getElem?_range (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]))) hn
theorem ranged_length {β : Type} (f : ℕ → List β) {n c : ℕ} (h : ∀ k < c, (f k).length = n) : ((List.range c).flatMap f).length = c * n := by
  rw [blocks_length f _ fun y hy => h y (List.mem_range.1 hy), List.length_range]
theorem reduce_get {α : Type} (L : List (Option α)) (i : ℕ) {a : α} (h : L[i]? = some (some a)) :
    L.reduceOption[(L.take i).countP (·.isSome)]? = some a := by
  induction L generalizing i with
  | nil => simp at h
  | cons x L ih =>
    cases i with
    | zero => obtain rfl : x = some a := by simpa using h
              simp
    | succ i => cases x <;> simpa [List.countP_cons] using ih i (by simpa using h)

variable {o : items.Order} {π : ℕ}
/-- All attempts have π parts. -/
def Even (o : items.Order) (π : ℕ) : Prop := 0 < π ∧ π ≤ 7 ∧ attempts o ≤ 64 ∧ ∀ a ∈ o.attempts.val, a.val.length = π
/-- The name at part number i, over all attempts. -/
def nameAt (o : items.Order) (π i : ℕ) : Option items.Name := ((o.attempts.val[i / π]!).val)[i % π]!
/-- The counts of the carried items of a side, and of all carried items, among the first i parts. -/
def seenOf (o : items.Order) (side i : ℕ) : ℕ := ((entries (carries o)).take i).count (side, true)
def seenAll (o : items.Order) (i : ℕ) : ℕ := ((entries (carries o)).take i).countP (·.2)
theorem Even.rows (h : Even o π) : ∀ a ∈ carries o, a.length = π := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
  simpa using h.2.2.2 b hb
theorem Even.length (h : Even o π) : (entries (carries o)).length = attempts o * π := by
  rw [entries, blocks_length _ _ fun a ha => by rw [List.length_mapIdx, h.rows a ha]]; simp [carries, attempts]
theorem Even.lt (h : Even o π) {i : ℕ} (hi : i < attempts o * π) : i / π < o.attempts.val.length ∧ i % π < π :=
  ⟨Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]), Nat.mod_lt _ h.1⟩
theorem Even.row (h : Even o π) {k : ℕ} (hk : k < o.attempts.val.length) : (o.attempts.val[k]!).val.length = π := by
  rw [bang _ hk]; exact h.2.2.2 _ (List.getElem_mem hk)
theorem carry {k : ℕ} (hk : k < o.attempts.val.length) : (carries o)[k]? = some ((o.attempts.val[k]!).val.map (·.isSome)) := by
  simp [carries, hk]
theorem Even.entry (h : Even o π) {i : ℕ} (hi : i < attempts o * π) :
    (entries (carries o))[i]? = some (min (i % π) 1, (nameAt o π i).isSome) := by
  obtain ⟨h1, h2⟩ := h.lt hi
  have := h.row h1
  rw [entries, blocks_get _ _ (fun a ha => by rw [List.length_mapIdx, h.rows a ha]) i (carry h1) h.1, nameAt, bang _ (show i % π < _ by omega)]
  rw [List.getElem?_mapIdx, List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl
theorem take_entries (l : List (List Bool)) (h : ∀ a ∈ l, a.length = π) (k j : ℕ) (hk : k < l.length) (hj : j ≤ π) :
    entries (l.take k ++ [l[k]!.take j]) = (entries l).take (k * π + j) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    have la := h a (by simp)
    cases k with
    | zero =>
      simp only [entries, List.take_zero, List.nil_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, Nat.zero_mul, Nat.zero_add]
      rw [List.take_append_of_le_length (by simpa [la] using hj)]
      refine List.ext_getElem? fun i => ?_
      simp only [List.getElem!_cons_zero, List.getElem?_mapIdx, List.getElem?_take]
      split <;> simp
    | succ k =>
      have := ih (fun b hb => h b (by simp [hb])) k (by simpa using hk)
      simp only [entries, List.take_succ_cons, List.cons_append, List.flatMap_cons, List.getElem!_cons_succ] at this ⊢
      rw [this, show (k + 1) * π + j = (a.mapIdx fun i b => (min i 1, b)).length + (k * π + j) by simp [la]; ring, List.take_length_add_append]
theorem seen_le (o : items.Order) (side i : ℕ) : seenOf o side i ≤ i ∧ seenAll o i ≤ i :=
  ⟨List.count_le_length.trans (List.length_take_le ..), List.countP_le_length.trans (List.length_take_le ..)⟩
/-- The origin of part number i. -/
theorem Even.origin (h : Even o π) {i : ℕ} (hi : i < attempts o * π) :
    if (nameAt o π i).isSome then ∃ x a, ((origins o)[i / π]!)[i % π]! = .Carried x a ∧ x.val = seenOf o (min (i % π) 1) i ∧ a.val = seenAll o i
    else ∃ x, ((origins o)[i / π]!)[i % π]! = .New x := by
  obtain ⟨h1, h2⟩ := h.lt hi
  have lr := h.row h1
  have lc : i / π < (carries o).length := by simpa [carries] using h1
  have e1 : (carries o)[i / π]! = (o.attempts.val[i / π]!).val.map (·.isSome) := by
    exact bang_of (carry h1)
  have e : ((origins o)[i / π]!)[i % π]! = NunatakCores.origin o (i / π) (i % π) := by
    rw [bang (origins o) (by simpa [origins] using lc)]
    refine bang_of ?_
    simp only [origins, List.getElem_mapIdx, List.getElem?_map]
    rw [List.getElem?_range (by rwa [h.rows _ (List.getElem_mem lc)])]; rfl
  have e2 : ((carries o)[i / π]!)[i % π]! = (nameAt o π i).isSome := by
    rw [e1, nameAt, bang _ (show i % π < (o.attempts.val[i / π]!).val.length by omega)]
    exact bang_of (by rw [List.getElem?_map, List.getElem?_eq_getElem (by omega)]; rfl)
  have e3 := take_entries _ h.rows _ _ lc h2.le
  rw [Nat.mul_comm, Nat.div_add_mod] at e3
  have b : i < 2 ^ 32 := by have := h.2.1; have := h.2.2.1; nlinarith
  have := seen_le o (min (i % π) 1) i
  rw [e, NunatakCores.origin]
  simp only [e2, e3]
  split
  · exact ⟨_, _, rfl, word_val (by unfold seenOf at this; omega), word_val (by unfold seenAll at this; omega)⟩
  · exact ⟨_, rfl⟩
theorem Even.succ (h : Even o π) {i : ℕ} (hi : i < attempts o * π) (side : ℕ) :
    seenOf o side (i + 1) = seenOf o side i + (if (nameAt o π i).isSome ∧ min (i % π) 1 = side then 1 else 0) ∧
    seenAll o (i + 1) = seenAll o i + if (nameAt o π i).isSome then 1 else 0 := by
  simp only [seenOf, seenAll, List.take_add_one, h.entry hi, Option.toList_some, List.count_append, List.countP_append, List.count_singleton,
    List.countP_singleton, beq_iff_eq, Prod.mk.injEq, and_comm]
  exact ⟨trivial, trivial⟩
theorem Even.last (h : Even o π) (side : ℕ) : seenOf o side (attempts o * π) = tally o side true ∧
    seenAll o (attempts o * π) = tally o 0 true + tally o 1 true := by
  have all : ∀ i ≤ attempts o * π, seenAll o i = seenOf o 0 i + seenOf o 1 i := by
    intro i hi
    induction i with
    | zero => simp [seenAll, seenOf]
    | succ i ih =>
      rw [(h.succ hi 0).2, (h.succ hi 0).1, (h.succ hi 1).1, ih (by omega)]
      split_ifs <;> simp_all <;> omega
  have one : ∀ side, seenOf o side (attempts o * π) = tally o side true := fun side => by rw [seenOf, ← h.length, List.take_length, tally]
  exact ⟨one side, by rw [all _ le_rfl, one, one]⟩
theorem seen_mono (o : items.Order) (side : ℕ) {i j : ℕ} (h : i ≤ j) : seenOf o side i ≤ seenOf o side j ∧ seenAll o i ≤ seenAll o j :=
  ⟨(List.take_sublist_take_left h).count_le _, (List.take_sublist_take_left h).countP_le⟩
theorem Even.name (h : Even o π) {i : ℕ} (hi : i < attempts o * π) {n : items.Name} (e : nameAt o π i = some n) :
    (carried o)[seenAll o i]? = some (nameId n) := by
  obtain ⟨h1, h2⟩ := h.lt hi
  have lr := h.row h1
  have rows : ∀ a ∈ named o, (id a).length = π := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 ha
    simpa using h.2.2.2 b hb
  have e1 : (named o).flatten[i]? = some (some (nameId n)) := by
    rw [← List.flatMap_id, blocks_get id _ rows i (y := (o.attempts.val[i / π]!).val.map (·.map nameId)) (by simp [named, h1]) h.1]
    rw [nameAt, bang _ (show i % π < (o.attempts.val[i / π]!).val.length by omega)] at e
    rw [id, List.getElem?_map, List.getElem?_eq_getElem (by omega), e]; rfl
  have e2 : (entries (carries o)).map (·.2) = (named o).flatten.map (·.isSome) := by
    simp only [entries, carries, named, List.flatMap_def, List.map_flatten, List.map_map]
    congr 1
    refine List.map_congr_left fun a _ => List.ext_getElem? fun j => ?_
    simp [List.getElem?_mapIdx, Function.comp_def]
  have e3 : seenAll o i = ((named o).flatten.take i).countP (·.isSome) := by
    have := congrArg (fun l => (l.take i).countP id) e2
    simpa only [← List.map_take, List.countP_map, Function.comp_def, id, seenAll] using this
  rw [carried, e3]; exact reduce_get _ i e1
theorem _root_.Refine.NunatakCores.Lays.even {p A l P} (h : Lays p o A l P) : Even o (1 + p.stages.val) :=
  ⟨by omega, by have := h.row.block_eq; omega, h.accepts.2.1, h.accepts.1.2.2.2.2⟩

end Refine.NunatakCores.Prep.Join
