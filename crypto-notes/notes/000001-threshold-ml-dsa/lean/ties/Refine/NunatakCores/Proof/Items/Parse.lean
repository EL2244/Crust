import Refine.NunatakCores.Proof.Items.Write
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open seed_engine (Abort)
open Common (Bytes)

/-! # A body fixes its order -/
/-- The byte at place i. -/
def byteAt (b : Bytes) (i : ℕ) : ℕ := (b.getD i 0).val
/-- The place of entry j, after L listed batches. -/
def entryAt (L j : ℕ) : ℕ := 6 + 64 * L + 3 * j
def indexAt (b : Bytes) (L j : ℕ) : ℕ := byteAt b (entryAt L j + 1) + 256 * byteAt b (entryAt L j + 2)
/-- Listed batch number e, from 1. -/
def batchAt (b : Bytes) (e : ℕ) : Bytes := (b.drop (6 + 64 * (e - 1))).take 64
def partAt (b : Bytes) (L j : ℕ) : Option Ident :=
  if byteAt b (entryAt L j) = 0 ∨ L < byteAt b (entryAt L j) then none else some (batchAt b (byteAt b (entryAt L j)), indexAt b L j)
def partsAt (b : Bytes) (L n : ℕ) : List (Option Ident) := (List.range n).map (partAt b L)
/-- The tests on the first n entries. -/
def GoodParts (b : Bytes) (L parts n : ℕ) : Prop :=
  (∀ j < n, byteAt b (entryAt L j) ≤ L ∧ indexAt b L j < 64 * parts) ∧ (partsAt b L n).reduceOption.Nodup

theorem partsAt_succ (b : Bytes) (L n : ℕ) : partsAt b L (n + 1) = partsAt b L n ++ [partAt b L n] := by
  simp [partsAt, List.range_succ]
theorem good_succ (b : Bytes) (L parts n : ℕ) : GoodParts b L parts (n + 1) ↔ GoodParts b L parts n ∧
    (byteAt b (entryAt L n) ≤ L ∧ indexAt b L n < 64 * parts) ∧ ∀ x ∈ partAt b L n, x ∉ (partsAt b L n).reduceOption := by
  simp only [GoodParts, partsAt_succ, List.reduceOption_append, List.reduceOption_singleton, List.nodup_append, Nat.forall_lt_succ_right]
  cases partAt b L n with
  | none => simp; tauto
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

theorem flatten_length {α : Type} (l : List (List α)) (m : ℕ) (h : ∀ a ∈ l, a.length = m) : l.flatten.length = l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatten_cons, List.length_append, ih fun b hb => h b (List.mem_cons_of_mem _ hb), h a List.mem_cons_self,
      List.length_cons, Nat.succ_mul, Nat.add_comm]
theorem flatten_inj {α : Type} (m : ℕ) : ∀ l l' : List (List α), (∀ a ∈ l, a.length = m) → (∀ a ∈ l', a.length = m) →
    l.length = l'.length → l.flatten = l'.flatten → l = l'
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by cases h
  | _ :: _, [], _, _, h, _ => by cases h
  | a :: l, a' :: l', h, h', e, f => by
    obtain ⟨rfl, f'⟩ := List.append_inj f ((h a List.mem_cons_self).trans (h' a' List.mem_cons_self).symm)
    rw [flatten_inj m l l' (fun b hb => h b (List.mem_cons_of_mem _ hb)) (fun b hb => h' b (List.mem_cons_of_mem _ hb))
      (by simpa using e) f']
/-- Piece i of pieces of m items. -/
theorem drop_flatten {α : Type} (m : ℕ) (l : List (List α)) (h : ∀ a ∈ l, a.length = m) (rest : List α) (i : ℕ) (hi : i < l.length) :
    (l.flatten ++ rest).drop (m * i) = l[i] ++ ((l.drop (i + 1)).flatten ++ rest) := by
  induction l generalizing i with
  | nil => cases hi
  | cons a l ih =>
    cases i with
    | zero => simp
    | succ i =>
      have := h a List.mem_cons_self
      rw [List.flatten_cons, List.append_assoc, Nat.mul_succ, Nat.add_comm, ← this, List.drop_length_add_append, this,
        ih (fun b hb => h b (List.mem_cons_of_mem _ hb)) i (by simpa using hi)]
      rfl

theorem batch_length {o : items.Order} {x : Bytes} (h : x ∈ batchesOf o) : x.length = 64 := by
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (mem_firsts.1 h)
  obtain ⟨a, ha, hy⟩ := List.mem_flatten.1 (List.reduceOption_mem_iff.1 hy)
  obtain ⟨v, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨z, -, hz⟩ := List.mem_map.1 hy
  cases z with
  | none => cases hz
  | some z => cases hz; simp [nameId]

theorem byteAt_drop (b : Bytes) (i j : ℕ) : byteAt b (i + j) = byteAt (b.drop i) j := by
  simp [byteAt, List.getD_eq_getElem?_getD]
theorem le_one_eq (n : ℕ) : le 1 n = [Fin.ofNat 256 n] := by rw [le_succ]; rfl
theorem le_two_eq (n : ℕ) : le 2 n = [Fin.ofNat 256 n, Fin.ofNat 256 (n / 256)] := by rw [le_succ, le_succ]; rfl

/-- What the readers find in the body of an accepted order. -/
structure BodyRead (p : profile.Profile) (o : items.Order) (b : Bytes) : Prop where
  count : byteAt b 4 = (named o).length
  listed : byteAt b 5 = (batchesOf o).length
  length : b.length = entryAt (byteAt b 5) (byteAt b 4 * (1 + p.stages.val)) + if p.approvers.val = 0 then 0 else 4
  signers : number (b.take 4) = o.signers.val
  approvers : number (b.drop (entryAt (byteAt b 5) (byteAt b 4 * (1 + p.stages.val)))) = o.approvers.val
  parts : partsAt b (byteAt b 5) (byteAt b 4 * (1 + p.stages.val)) = (named o).flatten
  good : GoodParts b (byteAt b 5) (1 + p.stages.val) (byteAt b 4 * (1 + p.stages.val))

theorem members_empty {x : U32} : (members x.val).card = 0 ↔ x.val = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, members]⟩
  have := (Naming.members_below x 0).1 fun j hj => by rw [Finset.card_eq_zero.1 h] at hj; cases hj
  simpa using this

theorem read_body {p : profile.Profile} (hs : p.stages.val ≤ 6) {o : items.Order} (h : Ordered p o) : BodyRead p o (body o) := by
  obtain ⟨⟨c1, c2⟩, hp, hi, ho, hf, ha⟩ := h
  have hfl := flatten_length _ _ hp
  have hB := flatten_length (batchesOf o) 64 fun a => batch_length
  set B := batchesOf o with hBo
  set tail : Bytes := if o.approvers.val = 0 then [] else le 4 o.approvers.val with ht
  have form : body o = le 4 o.signers.val ++ (Fin.ofNat 256 (named o).length :: Fin.ofNat 256 B.length ::
      (B.flatten ++ (((named o).flatten.map (partBytes B)).flatten ++ tail))) := by
    simp only [body, le_one_eq, List.flatMap_def, List.append_assoc, List.cons_append, List.nil_append, ← hBo, ← ht]
  have d4 : (body o).drop 4 = Fin.ofNat 256 (named o).length :: Fin.ofNat 256 B.length ::
      (B.flatten ++ (((named o).flatten.map (partBytes B)).flatten ++ tail)) := by rw [form]; exact List.drop_left' (by simp)
  have d6 : (body o).drop 6 = B.flatten ++ (((named o).flatten.map (partBytes B)).flatten ++ tail) := by
    rw [show 6 = 4 + 2 from rfl, ← List.drop_drop, d4]; rfl
  have e4 : byteAt (body o) 4 = (named o).length := by
    rw [show 4 = 4 + 0 from rfl, byteAt_drop, d4]; exact Nat.mod_eq_of_lt (by omega)
  have e5 : byteAt (body o) 5 = B.length := by
    rw [show 5 = 4 + 1 from rfl, byteAt_drop, d4]; exact Nat.mod_eq_of_lt (by omega)
  have dE : (body o).drop (entryAt B.length 0) = ((named o).flatten.map (partBytes B)).flatten ++ tail := by
    rw [entryAt, Nat.mul_zero, Nat.add_zero, ← List.drop_drop, d6]; exact List.drop_left' (by omega)
  have three : ∀ a ∈ (named o).flatten.map (partBytes B), a.length = 3 := fun a ha => by
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 ha; exact partBytes_length _ _
  have hE := flatten_length _ _ three
  rw [List.length_map] at hE
  have dT : (body o).drop (entryAt B.length ((named o).length * (1 + p.stages.val))) = tail := by
    rw [show entryAt B.length ((named o).length * (1 + p.stages.val)) = entryAt B.length 0 + 3 * ((named o).length * (1 + p.stages.val)) by
      simp [entryAt], ← List.drop_drop, dE]
    exact List.drop_left' (by omega)
  have zero : o.approvers.val = 0 ↔ p.approvers.val = 0 := by rw [← ha.1, members_empty]
  have entry : ∀ j (hj : j < (named o).flatten.length), partAt (body o) B.length j = (named o).flatten[j] ∧
      byteAt (body o) (entryAt B.length j) ≤ B.length ∧ indexAt (body o) B.length j < 64 * (1 + p.stages.val) := by
    intro j hj
    obtain ⟨rest, dj⟩ : ∃ rest, (body o).drop (entryAt B.length j) = partBytes B (named o).flatten[j] ++ rest := by
      rw [show entryAt B.length j = entryAt B.length 0 + 3 * j by simp [entryAt], ← List.drop_drop, dE,
        drop_flatten 3 _ three _ j (by rwa [List.length_map]), List.getElem_map]
      exact ⟨_, rfl⟩
    have b0 := byteAt_drop (body o) (entryAt B.length j) 0
    have b1 := byteAt_drop (body o) (entryAt B.length j) 1
    have b2 := byteAt_drop (body o) (entryAt B.length j) 2
    rw [dj] at b0 b1 b2
    rw [Nat.add_zero] at b0
    rw [partAt, indexAt, b0, b1, b2]
    have hm := List.getElem_mem hj
    generalize (named o).flatten[j] = x at hm
    cases x with
    | none => simp [partBytes, byteAt]
    | some x =>
      have hc : x ∈ carried o := List.reduceOption_mem_iff.2 hm
      have hx := hi x hc
      have hxB : x.1 ∈ B := mem_firsts.2 (List.mem_map_of_mem hc)
      have hlt := List.idxOf_lt_length_iff.2 hxB
      have v0 : byteAt (partBytes B (some x) ++ rest) 0 = B.idxOf x.1 + 1 := by
        rw [partBytes, le_one_eq]; exact Nat.mod_eq_of_lt (by omega)
      have v1 : byteAt (partBytes B (some x) ++ rest) 1 = x.2 % 256 := by rw [partBytes, le_one_eq, le_two_eq]; rfl
      have v2 : byteAt (partBytes B (some x) ++ rest) 2 = x.2 / 256 % 256 := by rw [partBytes, le_one_eq, le_two_eq]; rfl
      rw [v0, v1, v2, if_neg (by omega), show x.2 % 256 + 256 * (x.2 / 256 % 256) = x.2 by omega]
      refine ⟨?_, by omega, hx⟩
      rw [batchAt, Nat.add_sub_cancel, ← List.drop_drop, d6, drop_flatten 64 B (fun a => batch_length) _ _ hlt, List.getElem_idxOf,
        List.take_left' (batch_length hxB)]
  have parts : partsAt (body o) B.length ((named o).length * (1 + p.stages.val)) = (named o).flatten := by
    refine List.ext_getElem (by simp [partsAt, hfl]) fun j h1 h2 => ?_
    simp only [partsAt, List.getElem_map, List.getElem_range]
    exact (entry j h2).1
  refine ⟨e4, e5, ?_, ?_, ?_, ?_, ?_⟩ <;> try rw [e4, e5]
  · rw [form]
    simp only [List.length_append, le_length, List.length_cons, hB, hE, hfl, entryAt, ht]
    by_cases c : p.approvers.val = 0
    · simp only [c, zero.2 c, if_true, List.length_nil]; omega
    · simp only [c, mt zero.1 c, if_false, le_length]; omega
  · rw [form, List.take_left' (by simp), number_le]
    exact Nat.mod_eq_of_lt (by have := o.signers.hBounds; simpa using this)
  · rw [dT, ht]
    split
    · rename_i c; rw [c]; rfl
    · rw [number_le]; exact Nat.mod_eq_of_lt (by have := o.approvers.hBounds; simpa using this)
  · exact parts
  · exact ⟨fun j hj => (entry j (by omega)).2, by rw [parts]; exact ho⟩

theorem nameId_inj : Function.Injective nameId := by
  rintro ⟨a, i⟩ ⟨b, j⟩ e
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain rfl : a = b := digest_inj e1
  obtain rfl : i = j := UScalar.eq_of_val_eq e2
  rfl
theorem named_inj {o o' : items.Order} (h1 : o.signers.val = o'.signers.val) (h2 : o.approvers.val = o'.approvers.val)
    (h3 : named o = named o') : o = o' := by
  obtain ⟨s, a, v⟩ := o
  obtain ⟨s', a', v'⟩ := o'
  have inj : Function.Injective partsOf := fun x y e =>
    alloc.vec.Vec.ext _ _ (List.map_injective_iff.2 (Option.map_injective nameId_inj) e)
  obtain rfl : s = s' := UScalar.eq_of_val_eq h1
  obtain rfl : a = a' := UScalar.eq_of_val_eq h2
  obtain rfl : v = v' := alloc.vec.Vec.ext v v' (List.map_injective_iff.2 inj h3)
  rfl

theorem body_inj {p : profile.Profile} (hs : p.stages.val ≤ 6) {o o' : items.Order} (h : Ordered p o) (h' : Ordered p o')
    (e : body o = body o') : o = o' := by
  have r := read_body hs h
  have r' := read_body hs h'
  rw [← e] at r'
  exact named_inj (r.signers.symm.trans r'.signers) (r.approvers.symm.trans r'.approvers)
    (flatten_inj _ _ _ h.parts h'.parts (r.count.symm.trans r'.count) (r.parts.symm.trans r'.parts))

end Refine.NunatakCores
