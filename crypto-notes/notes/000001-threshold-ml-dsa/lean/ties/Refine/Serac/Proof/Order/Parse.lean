import Refine.Serac.Proof.Order.Write
/-! # A body fixes its order -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile)
open Common (Bytes)
open Refine.NunatakCores (Ident firsts partBytes Dg batchesIn batchesIn_length firsts_concat mem_firsts nodup_firsts digest_inj flatten_take_length digests_loop
  le_two partBytes_length parts_length le_one_cast byteAt byteAt_drop byteAt_bytes le_one_eq le_two_eq flatten_length flatten_inj drop_flatten four_at)

/-- The place of entry j after L listed batches, in the bytes that follow the turn. -/
def entryAt (L j : ℕ) : ℕ := 1 + 64 * L + 3 * j
def indexAt (b : Bytes) (L j : ℕ) : ℕ := byteAt b (entryAt L j + 1) + 256 * byteAt b (entryAt L j + 2)
/-- Listed batch number e, from 1. -/
def batchAt (b : Bytes) (e : ℕ) : Bytes := (b.drop (1 + 64 * (e - 1))).take 64
def partAt (b : Bytes) (L j : ℕ) : Option Ident :=
  if byteAt b (entryAt L j) = 0 ∨ L < byteAt b (entryAt L j) then none else some (batchAt b (byteAt b (entryAt L j)), indexAt b L j)
def partsAt (b : Bytes) (L n : ℕ) : List (Option Ident) := (List.range n).map (partAt b L)
/-- The tests on the first n entries. -/
def GoodParts (b : Bytes) (L parts n : ℕ) : Prop :=
  (∀ j < n, byteAt b (entryAt L j) ≤ L ∧ 0 < byteAt b (entryAt L j) + j % parts) ∧ (partsAt b L n).reduceOption.Nodup

theorem partsAt_succ (b : Bytes) (L n : ℕ) : partsAt b L (n + 1) = partsAt b L n ++ [partAt b L n] := by
  simp [partsAt, List.range_succ]
theorem good_succ (b : Bytes) (L parts n : ℕ) : GoodParts b L parts (n + 1) ↔ GoodParts b L parts n ∧
    (byteAt b (entryAt L n) ≤ L ∧ 0 < byteAt b (entryAt L n) + n % parts) ∧ ∀ x ∈ partAt b L n, x ∉ (partsAt b L n).reduceOption := by
  simp only [GoodParts, partsAt_succ, List.reduceOption_append, List.reduceOption_singleton, List.nodup_append, Nat.forall_lt_succ_right]
  cases partAt b L n with
  | none => simp only [Option.toList_none, List.nodup_nil, List.not_mem_nil, Option.mem_def, reduceCtorEq]; tauto
  | some x =>
    simp only [Option.toList_some, List.nodup_singleton, List.mem_singleton, true_and, Option.mem_def, Option.some.injEq, forall_eq']
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      exact ⟨⟨h1, h3⟩, h2, fun h => h4 _ h _ rfl rfl⟩
    · rintro ⟨⟨h1, h3⟩, h2, h4⟩
      exact ⟨⟨h1, h2⟩, h3, fun a ha b' hb e => h4 (by rw [← hb, ← e]; exact ha)⟩

theorem batches_read (b : Bytes) (L n : ℕ) : (batchesIn (partsAt b L n)).length ≤ L := by
  have : batchesIn (partsAt b L n) ⊆ (List.range L).map fun e => batchAt b (e + 1) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (mem_firsts.1 hx)
    obtain ⟨j, -, hj⟩ := List.mem_map.1 (List.reduceOption_mem_iff.1 hy)
    unfold partAt at hj
    split at hj
    · cases hj
    · cases hj
      exact List.mem_map.2 ⟨byteAt b (entryAt L j) - 1, List.mem_range.2 (by omega), by congr 1; omega⟩
  simpa using ((nodup_firsts _).subperm this).length_le
theorem index_read {b : Bytes} {L n : ℕ} {x : Ident} (h : x ∈ (partsAt b L n).reduceOption) : x.2 < 2 ^ 16 := by
  obtain ⟨j, -, e⟩ := List.mem_map.1 (List.reduceOption_mem_iff.1 h)
  unfold partAt at e
  split at e
  · cases e
  · cases e
    have h1 : byteAt b (entryAt L j + 1) < 256 := Fin.isLt _
    have h2 : byteAt b (entryAt L j + 2) < 256 := Fin.isLt _
    simp only [indexAt]; omega

/-- What the readers find in a listing. -/
theorem read_listing {l : List (Option Ident)} (h64 : ∀ x ∈ l.reduceOption, x.1.length = 64) (hi : ∀ x ∈ l.reduceOption, x.2 < 2 ^ 16)
    (hf : (batchesIn l).length ≤ 255) : byteAt (listing l) 0 = (batchesIn l).length ∧ (listing l).length = entryAt (batchesIn l).length l.length ∧
    partsAt (listing l) (batchesIn l).length l.length = l ∧ ∀ j (hj : j < l.length),
      byteAt (listing l) (entryAt (batchesIn l).length j) ≤ (batchesIn l).length ∧
      (l[j] ≠ none → 0 < byteAt (listing l) (entryAt (batchesIn l).length j)) := by
  have sized : ∀ a ∈ batchesIn l, a.length = 64 := fun a ha => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (mem_firsts.1 ha); exact h64 y hy
  have hB := flatten_length _ 64 sized
  set B := batchesIn l with hBo
  have form : listing l = Fin.ofNat 256 B.length :: (B.flatten ++ ((l.map (partBytes B)).flatten ++ [])) := by
    simp only [listing, le_one_eq, List.flatMap_def, List.cons_append, List.nil_append, List.append_nil, ← hBo]
  have d1 : (listing l).drop 1 = B.flatten ++ ((l.map (partBytes B)).flatten ++ []) := by rw [form]; rfl
  have dE : (listing l).drop (entryAt B.length 0) = (l.map (partBytes B)).flatten ++ [] := by
    rw [entryAt, Nat.mul_zero, Nat.add_zero, ← List.drop_drop, d1]; exact List.drop_left' (by omega)
  have three : ∀ a ∈ l.map (partBytes B), a.length = 3 := fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha; exact partBytes_length _ _
  have hE := flatten_length _ _ three
  rw [List.length_map] at hE
  have entry : ∀ j (hj : j < l.length), partAt (listing l) B.length j = l[j] ∧
      byteAt (listing l) (entryAt B.length j) ≤ B.length ∧ (l[j] ≠ none → 0 < byteAt (listing l) (entryAt B.length j)) := by
    intro j hj
    obtain ⟨rest, dj⟩ : ∃ rest, (listing l).drop (entryAt B.length j) = partBytes B l[j] ++ rest := by
      rw [show entryAt B.length j = entryAt B.length 0 + 3 * j by simp [entryAt], ← List.drop_drop, dE,
        drop_flatten 3 _ three _ j (by rwa [List.length_map]), List.getElem_map]
      exact ⟨_, rfl⟩
    have b0 := byteAt_drop (listing l) (entryAt B.length j) 0
    have b1 := byteAt_drop (listing l) (entryAt B.length j) 1
    have b2 := byteAt_drop (listing l) (entryAt B.length j) 2
    rw [dj] at b0 b1 b2
    rw [Nat.add_zero] at b0
    rw [partAt, indexAt, b0, b1, b2]
    have hm := List.getElem_mem hj
    generalize l[j] = x at hm
    cases x with
    | none => simp [partBytes, byteAt]
    | some x =>
      have hc : x ∈ l.reduceOption := List.reduceOption_mem_iff.2 hm
      have hx := hi x hc
      have hxB : x.1 ∈ B := mem_firsts.2 (List.mem_map_of_mem hc)
      have hlt := List.idxOf_lt_length_iff.2 hxB
      have v0 : byteAt (partBytes B (some x) ++ rest) 0 = B.idxOf x.1 + 1 := by
        rw [partBytes, le_one_eq]; exact Nat.mod_eq_of_lt (by omega)
      have v1 : byteAt (partBytes B (some x) ++ rest) 1 = x.2 % 256 := by rw [partBytes, le_one_eq, le_two_eq]; rfl
      have v2 : byteAt (partBytes B (some x) ++ rest) 2 = x.2 / 256 % 256 := by rw [partBytes, le_one_eq, le_two_eq]; rfl
      rw [v0, v1, v2, if_neg (by omega), show x.2 % 256 + 256 * (x.2 / 256 % 256) = x.2 by omega]
      refine ⟨?_, by omega, fun _ => by omega⟩
      rw [batchAt, Nat.add_sub_cancel, ← List.drop_drop, d1, drop_flatten 64 B sized _ _ hlt, List.getElem_idxOf,
        List.take_left' (sized _ hxB)]
  refine ⟨by rw [form]; exact Nat.mod_eq_of_lt (by omega), ?_, ?_, fun j hj => (entry j hj).2⟩
  · rw [form]
    simp only [List.length_append, List.length_cons, hB, hE, entryAt, List.length_nil]
    omega
  · refine List.ext_getElem (by simp [partsAt]) fun j h1 h2 => ?_
    simp only [partsAt, List.getElem_map, List.getElem_range]
    exact (entry j h2).1

/-- The first item of piece i. -/
theorem flatten_head {α : Type} [Inhabited α] {m : ℕ} (hm : 0 < m) {l : List (List α)} (h : ∀ a ∈ l, a.length = m) {i : ℕ} (hi : i < l.length) :
    l.flatten[m * i]! = l[i][0]! := by
  have := drop_flatten m l h [] i hi
  have hl := h _ (List.getElem_mem hi)
  rw [List.append_nil] at this
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, ← Nat.add_zero (m * i), ← List.getElem?_drop, this,
    List.getElem?_append_left (by omega)]

theorem nameId_inj : Function.Injective nameId := by
  rintro ⟨a, i⟩ ⟨b, j⟩ e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl : a = b := digest_inj e1
  obtain rfl : i = j := UScalar.eq_of_val_eq e2
  rfl
theorem partsOf_inj {v v' : alloc.vec.Vec (alloc.vec.Vec (Option order.Name))} (h : partsOf v.val = partsOf v'.val) : v = v' :=
  have inj : Function.Injective rowOf := fun _ _ e =>
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (Option.map_injective nameId_inj) e)
  alloc.vec.Vec.ext v v' (List.map_injective_iff.2 inj h)
theorem named_64 {v : List (alloc.vec.Vec (Option order.Name))} : ∀ x ∈ (partsOf v).flatten.reduceOption, x.1.length = 64 := fun y hy => by
  obtain ⟨a, ha, hy⟩ := List.mem_flatten.1 (List.reduceOption_mem_iff.1 hy)
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨z, -, hz⟩ := List.mem_map.1 hy
  cases z with
  | none => cases hz
  | some z => cases hz; simp [nameId]

/-- What the reader of attempts finds after the turn of an accepted order. -/
theorem read_attempts {p : Profile} {S : U32} {τ : Usize} {v : alloc.vec.Vec (alloc.vec.Vec (Option order.Name))}
    (h : Ordered p ⟨S, .Attempts τ v⟩) : let t := listing (partsOf v.val).flatten; let n := v.val.length * (1 + stages p)
    t.length = entryAt (byteAt t 0) n ∧ partsAt t (byteAt t 0) n = (partsOf v.val).flatten ∧ GoodParts t (byteAt t 0) (1 + stages p) n := by
  intro t n
  have hp : ∀ a ∈ partsOf v.val, a.length = 1 + stages p := fun a ha => (h.parts a ha).1
  have hn : (partsOf v.val).flatten.length = n := by rw [flatten_length _ _ hp]; simp [partsOf, n]
  obtain ⟨r1, r2, r3, r4⟩ := read_listing named_64 h.index h.few
  rw [← r1, hn] at r2 r3
  rw [← r1] at r4
  refine ⟨r2, r3, fun j hj => ⟨(r4 j (hn ▸ hj)).1, ?_⟩, r3 ▸ h.once⟩
  by_cases c : j % (1 + stages p) = 0
  · have hi : j / (1 + stages p) < (partsOf v.val).length := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; simpa [partsOf] using hj
    have := flatten_head (by omega) hp hi
    rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero c), getElem!_pos _ j (hn ▸ hj)] at this
    exact Nat.add_pos_left ((r4 j (hn ▸ hj)).2 (this ▸ (h.parts _ (List.getElem_mem hi)).2)) _
  · omega

/-- The bytes after the kind, the signers and the count. -/
def restOf : order.Task → Bytes
  | .Attempts τ v => le 1 τ.val ++ listing (partsOf v.val).flatten
  | .Nonces _ pool => pool.elim [] (bytes ·.val)
  | .Kits _ => []
theorem body_eq (o : order.Order) : body o = le 1 (kindOf o.task) ++ (le 4 o.signers.val ++ (le 2 (countOf o.task) ++ restOf o.task)) := by
  obtain ⟨S, t⟩ := o
  cases t with
  | Attempts τ v => rw [body_attempts]; simp only [List.append_assoc]; rfl
  | Nonces n pool => simp only [body, List.append_assoc]; rfl
  | Kits n => simp only [body, List.append_assoc]; rfl
theorem kind_le (t : order.Task) : kindOf t ≤ 2 := by cases t <;> simp [kindOf]
theorem count_le {p : Profile} {o : order.Order} (h : Ordered p o) : countOf o.task ≤ 1024 := by
  have := h.count.2
  cases e : o.task <;> simp only [e, kindOf] at this ⊢ <;> exact this.trans (by decide)

theorem read_head {p : Profile} {o : order.Order} (h : Ordered p o) : 7 ≤ (body o).length ∧ byteAt (body o) 0 = kindOf o.task ∧
    number (((body o).drop 1).take 4) = o.signers.val ∧ byteAt (body o) 5 + 256 * byteAt (body o) 6 = countOf o.task ∧
    (body o).drop 7 = restOf o.task := by
  have hk := kind_le o.task
  have hc := count_le h
  have d1 : (body o).drop 1 = le 4 o.signers.val ++ (le 2 (countOf o.task) ++ restOf o.task) := by rw [body_eq]; exact List.drop_left' (by simp)
  have d5 : (body o).drop 5 = le 2 (countOf o.task) ++ restOf o.task := by
    rw [show 5 = 1 + 4 from rfl, ← List.drop_drop, d1]; exact List.drop_left' (by simp)
  refine ⟨by rw [body_eq]; simp; omega, by rw [body_eq, le_one_eq]; exact Nat.mod_eq_of_lt (by omega), ?_, ?_, ?_⟩
  · rw [d1, List.take_left' (by simp), number_le]
    exact Nat.mod_eq_of_lt (by have := o.signers.hBounds; simpa using this)
  · rw [show 6 = 5 + 1 from rfl, byteAt_drop, show byteAt (body o) 5 = byteAt (body o) (5 + 0) from rfl, byteAt_drop, d5, le_two_eq]
    show countOf o.task % 256 + 256 * (countOf o.task / 256 % 256) = _
    omega
  · rw [show 7 = 5 + 2 from rfl, ← List.drop_drop, d5]; exact List.drop_left' (by simp)

theorem pool_inj {x y : Option Dg} (e : x.elim [] (bytes ·.val) = y.elim [] (bytes ·.val)) : x = y := by
  have := congrArg List.length e
  cases x <;> cases y
  · rfl
  · simp at this
  · simp at this
  · exact congrArg some (digest_inj e)

theorem body_inj {p : Profile} (_ : stages p ≤ 3) {o o' : order.Order} (h : Ordered p o) (h' : Ordered p o') (e : body o = body o') : o = o' := by
  obtain ⟨-, k, s, c, r⟩ := read_head h
  obtain ⟨-, k', s', c', r'⟩ := read_head h'
  rw [← e] at k' s' c' r'
  obtain ⟨S, t⟩ := o
  obtain ⟨S', t'⟩ := o'
  obtain rfl : S = S' := UScalar.eq_of_val_eq (s.symm.trans s')
  have k := k.symm.trans k'
  have c := c.symm.trans c'
  have r := r.symm.trans r'
  cases t <;> cases t' <;> simp only [kindOf, countOf, restOf] at k c r <;> try omega
  · obtain ⟨e1, e2⟩ := List.append_inj r (by simp)
    have e1 := congrArg number e1
    rw [number_le, number_le, pow_one, Nat.mod_eq_of_lt (h.turn _ _ rfl), Nat.mod_eq_of_lt (h'.turn _ _ rfl)] at e1
    have a := (read_attempts h).2.1
    have a' := (read_attempts h').2.1
    rw [← e2, ← c] at a'
    rw [UScalar.eq_of_val_eq e1, partsOf_inj (flatten_inj _ _ _ (fun a ha => (h.parts a ha).1) (fun a ha => (h'.parts a ha).1)
      (by simpa [named, partsOf] using c) (a.symm.trans a'))]
  · rw [UScalar.eq_of_val_eq c, pool_inj r]
  · rw [UScalar.eq_of_val_eq c]

end Refine.Serac.Proof
