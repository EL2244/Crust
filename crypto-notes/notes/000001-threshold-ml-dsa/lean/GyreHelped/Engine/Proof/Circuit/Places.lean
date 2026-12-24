import GyreHelped.Engine.Statement.Circuit
/-! # The places of a group's tape

Every fresh value has a place on the tape, and so has the mask of every show that the circuit keeps. The lists have the
lengths that the design prints. -/
noncomputable section
namespace GyreHelped.Engine.Circuit
open Classical Finset Function Common
open Ahead (BitPlace TritPlace)

/-! ## Members -/

theorem mem_cands (c : Cand) : c ∈ cands := by
  rcases c with i | k <;> simp [cands]

theorem mem_bitList (p : BitPlace) : p ∈ bitList := by
  simp only [bitList, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  rcases p with ⟨i, b⟩ | ⟨k, b⟩ | ⟨k, b⟩ | ⟨i, b⟩ | k | ⟨k, j⟩
  · exact .inl (.inl (.inl (.inl ⟨.inl i, mem_cands _, b, rfl⟩)))
  · exact .inl (.inl (.inl (.inl ⟨.inr k, mem_cands _, b, rfl⟩)))
  · exact .inl (.inl (.inr ⟨k, b, rfl⟩))
  · exact .inl (.inl (.inl (.inr ⟨i, b, rfl⟩)))
  · exact .inl (.inr ⟨k, rfl⟩)
  · exact .inr ⟨k, j, rfl⟩

theorem mem_tritList (p : TritPlace) : p ∈ tritList := by
  simp only [tritList, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons, List.not_mem_nil,
    or_false]
  rcases p with ⟨i, j⟩ | ⟨k, j⟩
  · refine .inl ⟨i, ?_⟩
    fin_cases j
    · exact .inr rfl
    · exact .inl rfl
  · refine .inr ⟨k, ?_⟩
    fin_cases j
    · exact .inr rfl
    · exact .inl rfl

theorem mem_testList (t : TestPlace) : t ∈ testList := by
  simp only [testList, List.mem_flatMap, List.mem_map, List.mem_finRange, true_and]
  exact ⟨t.1, t.2, rfl⟩

theorem mem_freshList (p : Fresh) : p ∈ freshList := by
  simp only [freshList, List.mem_append, List.mem_map]
  rcases p with p | p | c | t
  · exact .inl (.inl (.inl ⟨p, mem_bitList p, rfl⟩))
  · exact .inl (.inl (.inr ⟨p, mem_tritList p, rfl⟩))
  · exact .inl (.inr ⟨c, mem_cands c, rfl⟩)
  · exact .inr ⟨t, mem_testList t, rfl⟩

/-- The shows that are kept with any number of lanes: the products. -/
def Kept.Always : Kept → Prop
  | .tritSq _ | .testSq _ | .testA _ | .times _ _ => True
  | _ => False

theorem mem_pairs {X : Type} (g : Cand → Fin 2 → X) (c : Cand) (h : Fin 2) :
    g c h ∈ cands.flatMap fun c => [g c 0, g c 1] := by
  simp only [List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨c, mem_cands c, ?_⟩
  fin_cases h
  · exact .inl rfl
  · exact .inr rfl

/-- The kept shows as one list. -/
theorem keptList_eq (κ : ℕ) : keptList κ = tritList.map .tritSq ++ testList.map .testSq ++
    (if κ = 1 then [] else cands.flatMap fun c => [.sum c 0, .sum c 1]) ++ testList.map .testA ++
    cands.flatMap (fun c => [.times c 0, .times c 1]) ++
    (if κ = 1 then [] else (List.finRange (5 * 256)).map .xi ++ (List.finRange (6 * 256)).map .r ++
      (List.finRange (5 * 256)).map .short ++ (List.finRange 3).flatMap (fun j => (List.finRange (6 * 256)).map (.form j)) ++
      (List.finRange (6 * 256)).map .e) := by
  have h3 : List.finRange 3 = [0, 1, 2] := rfl
  unfold keptList keptRounds
  split_ifs <;> simp only [h3, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
    List.nil_append, List.flatMap_cons, List.flatMap_nil]

/-- A show's mask is on the tape if the show is a product, or if there are two lanes or more. -/
theorem mem_keptList {κ : ℕ} (k : Kept) (h : k.Always ∨ κ ≠ 1) : k ∈ keptList κ := by
  simp only [keptList_eq, List.mem_append]
  rcases k with p | t | ⟨c, j⟩ | t | ⟨c, j⟩ | i | k | i | ⟨j, k⟩ | k
  · exact .inl (.inl (.inl (.inl (.inl (List.mem_map_of_mem (mem_tritList p))))))
  · exact .inl (.inl (.inl (.inl (.inr (List.mem_map_of_mem (mem_testList t))))))
  · have h1 : κ ≠ 1 := h.resolve_left id
    refine .inl (.inl (.inl (.inr ?_)))
    rw [if_neg h1]
    exact mem_pairs Kept.sum c j
  · exact .inl (.inl (.inr (List.mem_map_of_mem (mem_testList t))))
  · exact .inl (.inr (mem_pairs Kept.times c j))
  all_goals
    have h1 : κ ≠ 1 := h.resolve_left id
    refine .inr ?_
    rw [if_neg h1]
    simp

/-- A fresh value's place lies among the fresh places. -/
theorem fresh_lt (p : Fresh) : freshList.idxOf p < freshList.length := List.idxOf_lt_length_of_mem (mem_freshList p)

theorem fresh_lt_size (κ : ℕ) (p : Fresh) : freshList.idxOf p < size κ := by
  have := fresh_lt p
  unfold size
  omega

theorem mask_lt_size {κ : ℕ} (k : Kept) (h : k.Always ∨ κ ≠ 1) : freshList.length + (keptList κ).idxOf k < size κ := by
  have := List.idxOf_lt_length_of_mem (mem_keptList k h)
  unfold size
  omega

/-! ## Lengths -/

theorem length_flatMap_const {X Y : Type} (l : List X) (g : X → List Y) (n : ℕ) (h : ∀ x, (g x).length = n) :
    (l.flatMap g).length = l.length * n := by
  induction l with
  | nil => simp
  | cons x l ih => rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons]; ring

theorem length_cands : cands.length = 2842 := by
  simp only [cands, List.length_append, List.length_map, List.length_finRange]

theorem length_pairs {X : Type} (g g' : Cand → X) : (cands.flatMap fun c => [g c, g' c]).length = 5684 := by
  rw [length_flatMap_const _ _ 2 fun _ => rfl, length_cands]

theorem length_bitList : bitList.length = 85334 := by
  simp only [bitList, List.length_append, List.length_map]
  rw [length_flatMap_const _ _ 23 fun _ => by simp, length_flatMap_const _ _ 6 fun _ => by simp,
    length_flatMap_const _ _ 4 fun _ => by simp, length_flatMap_const _ _ 3 fun _ => by simp, length_cands]
  simp only [List.length_finRange]

theorem length_tritList : tritList.length = 5632 := by
  simp only [tritList, List.length_append]
  rw [length_flatMap_const _ _ 2 fun _ => rfl, length_flatMap_const _ _ 2 fun _ => rfl]
  simp only [List.length_finRange]

theorem length_testList : testList.length = 4608 := by
  rw [testList, length_flatMap_const _ _ 3 fun _ => by simp]
  simp only [List.length_finRange]

theorem length_freshList : freshList.length = 98416 := by
  simp only [freshList, List.length_append, List.length_map, length_bitList, length_tritList, length_cands, length_testList]

theorem length_keptList (κ : ℕ) : (keptList κ).length = if κ = 1 then 20532 else 36456 := by
  rw [keptList_eq]
  split_ifs
  · simp only [List.length_append, List.length_map, List.length_nil, length_tritList, length_testList, length_pairs]
  · simp only [List.length_append, List.length_map, length_tritList, length_testList, length_pairs, List.length_finRange]
    rw [length_flatMap_const _ _ (6 * 256) fun _ => by simp]
    simp only [List.length_finRange]

/-- The shows of a group: 120,484 with one lane, and 136,408 otherwise. -/
theorem shows_eq (κ : ℕ) : shows κ = if κ = 1 then 120484 else 136408 := by
  rw [shows, length_bitList, length_tritList, length_cands, length_testList, length_keptList]
  split_ifs <;> rfl

/-- The places of a group's tape: 118,948 with one lane, and 134,872 otherwise. -/
theorem size_eq (κ : ℕ) : size κ = if κ = 1 then 118948 else 134872 := by
  rw [size, length_freshList, length_keptList]
  split_ifs <;> rfl

/-! ## The places of a batch -/

/-- The tape and the place on it that go to place `j` of the joined tape. -/
def unspot (B : ℕ) : List ℕ → ℕ → ℕ × ℕ
  | [], j => (0, j)
  | n :: l, j => if j < B * n then (j / n, j % n) else ((unspot B l (j - B * n)).1, n + (unspot B l (j - B * n)).2)

theorem spot_lt {B b : ℕ} (hb : b < B) : ∀ (l : List ℕ) {i : ℕ}, i < l.sum → spot B b l i < B * l.sum
  | [], _, h => absurd h (by simp)
  | n :: l, i, h => by
    rw [List.sum_cons] at h ⊢
    rw [spot, Nat.mul_add]
    split_ifs with hi
    · have : (b + 1) * n ≤ B * n := Nat.mul_le_mul_right _ hb
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    · have := spot_lt hb l (i := i - n) (by omega)
      omega

theorem unspot_spot {B b : ℕ} (hb : b < B) : ∀ (l : List ℕ) {i : ℕ}, i < l.sum → unspot B l (spot B b l i) = (b, i)
  | [], _, h => absurd h (by simp)
  | n :: l, i, h => by
    rw [List.sum_cons] at h
    rw [spot]
    split_ifs with hi
    · have : (b + 1) * n ≤ B * n := Nat.mul_le_mul_right _ hb
      rw [Nat.add_mul, Nat.one_mul] at this
      rw [unspot, if_pos (by omega), Nat.add_comm (b * n), Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi, Nat.zero_add]
    · rw [unspot, if_neg (by omega), Nat.add_sub_cancel_left, unspot_spot hb l (i := i - n) (by omega)]
      exact Prod.ext rfl (by simp only; omega)

theorem spot_unspot {B : ℕ} : ∀ (l : List ℕ) {j : ℕ}, j < B * l.sum →
    (unspot B l j).1 < B ∧ (unspot B l j).2 < l.sum ∧ spot B (unspot B l j).1 l (unspot B l j).2 = j
  | [], _, h => absurd h (by simp)
  | n :: l, j, h => by
    rw [List.sum_cons, Nat.mul_add] at h
    rw [List.sum_cons, unspot]
    split_ifs with hj
    · have hn : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at hj
      have hm := Nat.mod_lt j hn
      refine ⟨(Nat.div_lt_iff_lt_mul hn).2 hj, by simp only; omega, ?_⟩
      rw [spot, if_pos hm, Nat.div_add_mod']
    · obtain ⟨h1, h2, h3⟩ := spot_unspot (B := B) l (j := j - B * n) (by omega)
      refine ⟨h1, by simp only; omega, ?_⟩
      rw [spot, if_neg (by simp only; omega)]
      simp only [Nat.add_sub_cancel_left, h3]
      omega

theorem spot_one : ∀ (l : List ℕ) (i : ℕ), spot 1 0 l i = i
  | [], _ => rfl
  | n :: l, i => by
    rw [spot]
    split_ifs with hi
    · omega
    · rw [spot_one l]; omega

/-- The parts of a group's tape. -/
def parts (κ : ℕ) : List ℕ := freshList.length :: (keptRounds κ).map List.length
theorem sum_parts (κ : ℕ) : (parts κ).sum = size κ := by
  rw [parts, List.sum_cons, size, keptList, List.length_flatten]
/-- The group and its place that stand at place `j` of a batch's tape. -/
def unplace (κ B j : ℕ) : ℕ × ℕ := unspot B (parts κ) j

theorem place_lt {κ B b i : ℕ} (hb : b < B) (hi : i < size κ) : place κ B b i < B * size κ := by
  rw [← sum_parts] at hi ⊢; exact spot_lt hb _ hi
theorem unplace_place {κ B b i : ℕ} (hb : b < B) (hi : i < size κ) : unplace κ B (place κ B b i) = (b, i) := by
  rw [← sum_parts] at hi; exact unspot_spot hb _ hi
theorem place_unplace {κ B j : ℕ} (hj : j < B * size κ) :
    (unplace κ B j).1 < B ∧ (unplace κ B j).2 < size κ ∧ place κ B (unplace κ B j).1 (unplace κ B j).2 = j := by
  rw [← sum_parts] at hj ⊢; exact spot_unspot _ hj
/-- One group reads the tape as it stands. -/
theorem place_one (κ i : ℕ) : place κ 1 0 i = i := spot_one _ i
end GyreHelped.Engine.Circuit
