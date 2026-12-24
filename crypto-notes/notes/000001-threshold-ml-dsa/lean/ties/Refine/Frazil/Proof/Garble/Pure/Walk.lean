import Refine.Frazil.Proof.Garble.Kit
/-! # The walk on the tables of a garbler -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
variable {p : Profile} {nm : Bytes} {g : ℕ} {κ Δ Δ' : List ℕ}

/-- Row x of a first table, from the covers u. -/
def rowOn (p : Profile) (Δ' : List ℕ) (u : List (List ℕ)) (t x : ℕ) : List ℕ := vecMod (lastPrime p) (lastCount p) fun i =>
  nth _ u[x]! i - nth _ u[0]! i + (shareOf p t x : ZMod (lastPrime p)) * nth _ Δ' i
/-- The cover c_d, from the first tables F. -/
def coverOn (p : Profile) (nm : Bytes) (g : ℕ) (Δ' : List ℕ) (F : List (List ℕ × Bytes)) (d : ℕ) : Bytes :=
  lastCover p nm g d (vecMod (lastPrime p) (lastCount p) fun i => (d : ZMod (lastPrime p)) * nth _ Δ' i - ∑ t ∈ Finset.range 5, nth _ F[t]!.1 i)

theorem firstTable_some {t y} (e : firstTable p nm g κ Δ Δ' t = some y) : ∃ u,
    (List.range (primeAt p t)).mapM (fun x => firstCover p nm g t x (primeLabel p κ Δ t x)) = some u ∧ y.1 = u[0]! ∧
    y.2 = (List.range' 1 (primeAt p t - 1)).flatMap fun x => packed (lastPrime p) (rowOn p Δ' u t x) := by
  simp only [firstTable, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨u, hu, rfl⟩ := e
  exact ⟨u, hu, rfl, rfl⟩
theorem tables_some {seed T keys} (e : tables p nm g κ Δ seed = some (T, keys)) : ∃ Δ' j F,
    manyBelowM (lastPrime p) seed (lastCount p) 0 = some (Δ', j) ∧ (List.range 5).mapM (firstTable p nm g κ Δ Δ') = some F ∧
    T = F.flatMap (·.2) ++ (laterRows p).flatMap (fun d => xorBytes (coverOn p nm g Δ' F d) (coverOn p nm g Δ' F (firstOf p (arcOf p d)))) ∧
    keys = (List.range (cells p)).map fun i => coverOn p nm g Δ' F (firstOf p i) := by
  simp only [tables, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Option.map_eq_some_iff,
    Prod.mk.injEq] at e
  obtain ⟨_, ⟨⟨Δ', j⟩, h1, rfl⟩, F, h2, rfl, rfl⟩ := e
  exact ⟨Δ', j, F, h1, h2, rfl, rfl⟩
@[simp] theorem coverOn_len (F d) : (coverOn p nm g Δ' F d).length = 32 := by simp [coverOn, lastCover]
theorem firstTable_len {t y} (e : firstTable p nm g κ Δ Δ' t = some y) : y.2.length = 33 * (primeAt p t - 1) := by
  obtain ⟨u, -, -, h⟩ := firstTable_some e
  rw [h, flatMap_len (n := 33) fun _ _ => packed_length _ _, List.length_range']
theorem flatMap_range {α β : Type} [Inhabited α] (l : List α) (f : α → List β) : l.flatMap f = (List.range l.length).flatMap fun i => f l[i]! := by
  rw [List.flatMap_def, List.flatMap_def]
  congr 1
  exact List.ext_getElem (by simp) fun i h _ => by
    rw [List.getElem_map, List.getElem_map, List.getElem_range, getElem!_pos l i (by simpa using h)]
theorem offset_eq (p : Profile) {t : ℕ} (ht : t ≤ 5) :
    (((List.range 5).take t).map fun s => primeAt p s - 1).sum = ((primes p).take t).sum - t := by
  unfold primeAt
  rcases primes_mem p with ⟨-, a, -⟩ | ⟨-, a, -⟩ <;> rw [a] <;> interval_cases t <;> rfl
theorem firsts_len {F} (e : (List.range 5).mapM (firstTable p nm g κ Δ Δ') = some F) : (F.flatMap (·.2)).length = firstBytes p := by
  obtain ⟨h1, h2⟩ := mapM_range e
  have a := offset_eq p le_rfl
  rw [List.take_of_length_le (by simp), List.take_of_length_le (primes_length p).le] at a
  rw [flatMap_range, h1, List.length_flatMap, firstBytes, ← a, ← List.sum_map_mul_left]
  exact congrArg _ (List.map_congr_left fun t ht => firstTable_len (h2 t (List.mem_range.1 ht)))
theorem tables_sizes (h : InTwo p) {nm g K Δ seed T keys} (e : tables p nm g K Δ seed = some (T, keys)) :
    T.length = tableBytes p ∧ keys.length = cells p ∧ ∀ k ∈ keys, k.length = 32 := by
  obtain ⟨Δ', j, F, -, h2, rfl, rfl⟩ := tables_some e
  refine ⟨?_, by simp, fun k hk => ?_⟩
  · rw [List.length_append, firsts_len h2, flatMap_len (n := 32) fun _ _ => by simp, laterRows_length h, tableBytes]
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hk
    simp

theorem mapM_of {α β : Type} {f : α → Option β} {k : α → β} : ∀ {l : List α}, (∀ a ∈ l, f a = some (k a)) → l.mapM f = some (l.map k)
  | [], _ => rfl
  | a :: l, h => by
    simp only [List.mapM_cons, h a List.mem_cons_self, mapM_of fun b hb => h b (List.mem_cons_of_mem _ hb)]
    rfl
theorem labelAt_mod (t v : ℕ) : primeLabel p κ Δ t (v % primeAt p t) = primeLabel p κ Δ t v := by simp [primeLabel]
theorem shareOf_zero {t : ℕ} (ht : t < 5) : shareOf p t 0 = 0 := by
  have := (primeAt_facts p ht).2.1
  simp only [shareOf, Nat.zero_mul, Nat.zero_mod, Nat.mul_zero, Nat.zero_add]
  rw [Nat.div_eq_of_lt (by omega), Nat.zero_mod]
theorem map_range_get {β : Type} [Inhabited β] (k : ℕ → β) {n t : ℕ} (ht : t < n) : ((List.range n).map k)[t]! = k t := by simp [ht]

/-- What the walk reads in the table for prime number t. -/
theorem rowAt_tables (h : InTwo p) {F} (e : (List.range 5).mapM (firstTable p nm g κ Δ Δ') = some F) (rest : Bytes) {t x : ℕ} (ht : t < 5)
    (hx : x < primeAt p t) : ∃ c r, firstCover p nm g t x (primeLabel p κ Δ t x) = some c ∧ rowAt p (F.flatMap (·.2) ++ rest) t x = some r ∧
      ∀ i < lastCount p, nth (lastPrime p) r i - nth _ c i = (shareOf p t x : ZMod (lastPrime p)) * nth _ Δ' i - nth _ F[t]!.1 i := by
  obtain ⟨h1, h2⟩ := mapM_range e
  obtain ⟨u, hu, e1, e2⟩ := firstTable_some (h2 t ht)
  have hc := (mapM_range hu).2 x hx
  have pos := (last_pos h).1
  rcases Nat.eq_zero_or_pos x with rfl | x1
  · refine ⟨_, _, hc, if_pos rfl, fun i hi => ?_⟩
    rw [e1, shareOf_zero ht]
    simp [nth, hi]
  · refine ⟨_, rowOn p Δ' u t x, hc, ?_, fun i hi => by rw [rowOn, nth_residues pos _ hi, e1]; ring⟩
    have a := chunk_parts (n := 33) (fun s => F[s]!.2) (fun s => primeAt p s - 1) rest (x - 1) (List.range 5) t (by simpa)
      (fun s hs => firstTable_len (h2 s (List.mem_range.1 hs))) (by rw [List.getElem_range]; omega)
    have b := chunk_flatMap (n := 33) (fun x => packed (lastPrime p) (rowOn p Δ' u t x)) [] (List.range' 1 (primeAt p t - 1)) (x - 1)
      (by rw [List.length_range']; omega) fun _ _ => packed_length _ _
    rw [List.getElem_range, offset_eq p ht.le, e2] at a
    rw [List.append_nil, List.getElem_range', show 1 + 1 * (x - 1) = x by omega] at b
    rw [rowAt, if_neg (by omega), flatMap_range, h1, a, b]
    have l : (rowOn p Δ' u t x).length = lastCount p := residues_len ..
    have := unpacked_packed (m := lastPrime p) (by rcases h.last with c | c <;> omega) (rowOn p Δ' u t x) (residues_lt pos _)
      (l ▸ h.count.2)
    rwa [l] at this

theorem walkFinds_holds : WalkFinds := by
  intro p h nm g κ Δ seed T keys rest v e
  refine ⟨(tables_sizes h e).1, ?_⟩
  obtain ⟨Δ', j, F, -, h2, rfl, rfl⟩ := tables_some e
  have pos := (last_pos h).1
  have hx : ∀ t < 5, v % primeAt p t < primeAt p t := fun t ht => Nat.mod_lt _ (by have := (primeAt_facts p ht).2.1; omega)
  rw [List.append_assoc]
  generalize hL : (laterRows p).flatMap (fun d => xorBytes (coverOn p nm g Δ' F d) (coverOn p nm g Δ' F (firstOf p (arcOf p d)))) ++ rest = L
  choose! c r hc hr hs using fun t ht => rowAt_tables h h2 L (t := t) ht (hx t ht)
  have a : (List.range 5).mapM (fun t => firstCover p nm g t (v % primeAt p t) ((List.range 5).map fun t => primeLabel p κ Δ t v)[t]!) =
      some ((List.range 5).map c) := mapM_of fun t ht => by
    rw [map_range_get _ (List.mem_range.1 ht), ← labelAt_mod]; exact hc t (List.mem_range.1 ht)
  have b : (List.range 5).mapM (fun t => rowAt p (F.flatMap (·.2) ++ L) t (v % primeAt p t)) = some ((List.range 5).map r) :=
    mapM_of fun t ht => hr t (List.mem_range.1 ht)
  have k : lastCover p nm g (endOf p v) (vecMod (lastPrime p) (lastCount p) fun i => ∑ t ∈ Finset.range 5,
      (nth _ ((List.range 5).map r)[t]! i - nth _ ((List.range 5).map c)[t]! i)) = coverOn p nm g Δ' F (endOf p v) := by
    refine congrArg _ (residues_congr fun i hi => ?_)
    rw [Finset.sum_congr rfl fun t ht => by
      rw [map_range_get _ (Finset.mem_range.1 ht), map_range_get _ (Finset.mem_range.1 ht), hs t (Finset.mem_range.1 ht) i hi]]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, endOf, ZMod.natCast_mod, Nat.cast_sum]
  have arc := arcOf_lt h (endOf p v)
  simp only [walkTo, a, b, Option.bind_eq_bind, Option.bind_some, Option.pure_def, k, Option.some.injEq]
  rw [List.getElem?_map, List.getElem?_range arc, Option.map_some, Option.some.injEq]
  cases o : (laterRows p).idxOf? (endOf p v) with
  | none =>
    have : endOf p v ∉ laterRows p := List.idxOf?_eq_none_iff.1 o
    have : firstOf p (arcOf p (endOf p v)) = endOf p v := by simpa [laterRows, endOf_lt h v] using this
    rw [Option.elim_none, this]
  | some row =>
    obtain ⟨lt, get, -⟩ := List.idxOf?_eq_some_iff.1 o
    rw [Option.elim_some, ← firsts_len h2, List.drop_left, ← hL, chunk_flatMap _ _ _ _ lt fun _ _ => by simp, get, xorBytes_comm',
      xorBytes_comm' (coverOn ..), xorBytes_cancel (by simp)]

end Refine.Frazil.Proof
