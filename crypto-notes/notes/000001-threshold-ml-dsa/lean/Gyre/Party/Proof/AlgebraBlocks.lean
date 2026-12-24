import Gyre.Party.Proof.AlgebraSeeded
/-! # Blocks of values and their groups -/
noncomputable section
namespace Gyre.Party
open Common Classical Finset
open Gyre.Engine (Setup)
variable {p : Setup}

/-! ## Blocks -/
/-- The places of block b among m blocks of n values, and the block of place i. -/
def places (n m b : ℕ) : List ℕ := (List.range (b * n / m - (b - 1) * n / m)).map ((b - 1) * n / m + ·)
def blockOf (n m i : ℕ) : ℕ := ((i + 1) * m + n - 1) / n

theorem lt_block_end {n m i b : ℕ} (hm : 0 < m) (hi : i < n) : i < b * n / m ↔ blockOf n m i ≤ b := by
  rw [← Nat.add_one_le_iff, Nat.le_div_iff_mul_le hm, blockOf, Nat.div_le_iff_le_mul (by omega)]; omega
theorem blockOf_mem {n m i : ℕ} (hm : 0 < m) (hi : i < n) : blockOf n m i ∈ upTo m := by
  refine mem_upTo.2 ⟨not_le.1 fun h => by simpa using (lt_block_end hm hi).2 h, (lt_block_end hm hi).1 ?_⟩
  rwa [Nat.mul_div_cancel_left _ hm]
theorem mem_places {n m b i : ℕ} : i ∈ places n m b ↔ (b - 1) * n / m ≤ i ∧ i < b * n / m := by
  simp only [places, List.mem_map, List.mem_range]
  exact ⟨fun ⟨c, hc, e⟩ => by omega, fun h => ⟨i - (b - 1) * n / m, by omega, by omega⟩⟩
/-- Each place below n lies in one block, and no other place lies in any. -/
theorem mem_places_iff {n m b i : ℕ} (hb : b ∈ upTo m) : i ∈ places n m b ↔ i < n ∧ blockOf n m i = b := by
  obtain ⟨pos, le⟩ := mem_upTo.1 hb
  have hm : 0 < m := by omega
  have top : b * n / m ≤ n := Nat.div_le_of_le_mul (Nat.mul_le_mul_right n le)
  rw [mem_places]
  refine ⟨fun ⟨a, c⟩ => ⟨by omega, ?_⟩, fun ⟨hi, e⟩ => ⟨?_, (lt_block_end hm hi).2 e.le⟩⟩
  · have h1 := (lt_block_end hm (by omega : i < n)).1 c
    have h2 := (lt_block_end (b := b - 1) hm (by omega : i < n)).not.1 a.not_gt
    omega
  · exact not_lt.1 fun h => by have := (lt_block_end hm hi).1 h; omega
theorem places_rise (n m b : ℕ) : (places n m b).Pairwise (· < ·) :=
  List.pairwise_map.2 (List.pairwise_lt_range.imp fun h => Nat.add_lt_add_left h _)
/-- The places of a rising list of blocks, each kept or dropped whole, in order. -/
theorem flatMap_places {n m : ℕ} {blocks : List ℕ} (rise : blocks.Pairwise (· < ·)) (mem : ∀ b ∈ blocks, b ∈ upTo m)
    (keep : ℕ → Prop) [DecidablePred keep] :
    (blocks.flatMap fun b => if keep b then places n m b else []) =
      (List.range n).filter fun i => blockOf n m i ∈ blocks ∧ keep (blockOf n m i) := by
  refine eq_of_rises (List.pairwise_flatMap.2 ⟨fun b _ => ?_, rise.imp fun {a b} lt x hx y hy => ?_⟩)
    (List.pairwise_lt_range.filter _) fun i => ?_
  · split_ifs
    · exact places_rise ..
    · exact .nil
  · split_ifs at hx hy <;> simp only [List.not_mem_nil, mem_places] at hx hy
    exact hx.2.trans_le ((Nat.div_le_div_right (Nat.mul_le_mul_right n (by omega))).trans hy.1)
  · simp only [List.mem_flatMap, List.mem_filter, List.mem_range, decide_eq_true_eq]
    constructor
    · rintro ⟨b, hb, hi⟩
      split_ifs at hi with k
      · obtain ⟨lt, rfl⟩ := (mem_places_iff (mem b hb)).1 hi; exact ⟨lt, hb, k⟩
      · cases hi
    · rintro ⟨lt, hb, k⟩
      exact ⟨_, hb, by rw [if_pos k]; exact (mem_places_iff (mem _ hb)).2 ⟨lt, rfl⟩⟩
/-- The blocks partition the places. -/
theorem places_partition {n m : ℕ} (hm : 0 < m) : (upTo m).flatMap (places n m) = List.range n := by
  have := flatMap_places (n := n) (blocks := upTo m) List.pairwise_lt_range' (fun _ h => h) fun _ => True
  simp only [if_true, and_true] at this
  rw [this, List.filter_eq_self]
  exact fun i hi => decide_eq_true (blockOf_mem hm (List.mem_range.1 hi))

/-! ## Groups -/
theorem request_some {b : Bytes} {i f : ℕ} {members : List ℕ} {req : Request} (h : request b i members f = some req) :
    parties b i members = some req.active ∧ parties b (i + 1 + req.active.length) (upTo members.length) = some req.blocks ∧
      2 * f < req.active.length ∧ b.length = i + 2 + req.active.length + req.blocks.length := by
  simp only [request, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨a, ha, c, hc, h⟩ := h
  split_ifs at h with k
  cases h
  exact ⟨ha, hc, k⟩
theorem group_length {r : Request} {f : ℕ} (many : 2 * f < r.active.length) (b : ℕ) : (r.group f b).length = 2 * f + 1 := by
  have s := Nat.mod_lt (b - 1) (show 0 < r.active.length by omega)
  rw [Request.group, List.length_map, ← List.toFinset_card_of_nodup (List.nodup_range.filter _), List.toFinset_filter,
    List.toFinset_range, ← card_range (2 * f + 1)]
  generalize (b - 1) % r.active.length = a at *
  generalize r.active.length = n at *
  refine card_nbij' (fun k => (k + n - a) % n) (fun g => (g + a) % n) (fun k hk => ?_) (fun g hg => ?_) (fun k hk => ?_) fun g hg => ?_
  all_goals simp only [coe_filter, mem_range, coe_range, Set.mem_ofPred_eq, Set.mem_Iio, decide_eq_true_eq] at *
  · omega
  · refine ⟨Nat.mod_lt _ (by omega), ?_⟩
    rw [mod_wrap (x := g + a) (by omega)]; split_ifs <;> rw [mod_wrap (by omega)] <;> split_ifs <;> omega
  · rw [mod_wrap (x := k + n - a) (by omega)]; split_ifs <;> rw [mod_wrap (by omega)] <;> split_ifs <;> omega
  · rw [mod_wrap (x := g + a) (by omega)]; split_ifs <;> rw [mod_wrap (by omega)] <;> split_ifs <;> omega
theorem group_sublist (r : Request) (f b : ℕ) : (r.group f b).Sublist r.active := by
  have : (List.range r.active.length).map (r.active.getD · 0) = r.active := List.ext_getElem (by simp) fun k _ h => by simp [h]
  conv_rhs => rw [← this]
  exact List.filter_sublist.map _

/-- The group that opens place i of n, if the request wants its block. -/
def groups (p : Setup) (r : Request) (n m : ℕ) (i : ℕ) : Option (Finset (Engine.Party p)) :=
  if i < n ∧ blockOf n m i ∈ r.blocks then some (setOf p (r.group p.f (blockOf n m i))) else none

variable {b : Bytes} {k : ℕ} {D : Finset (Engine.Party p)} {req : Request}
/-- The group of a block is the rising list of 2f + 1 dealers. -/
theorem group_spec (h : request b k (rising D) p.f = some req) (c : ℕ) :
    rising (setOf p (req.group p.f c)) = req.group p.f c ∧ setOf p (req.group p.f c) ⊆ D ∧
      #(setOf p (req.group p.f c)) = 2 * p.f + 1 := by
  obtain ⟨act, -, many, -⟩ := request_some h
  obtain ⟨-, -, -, rise, mem⟩ := parties_some act
  have sub := group_sublist req p.f c
  have e : rising (setOf p (req.group p.f c)) = req.group p.f c := rising_setOf (rise.sublist sub) fun x hx => by
    obtain ⟨j, -, e⟩ := mem_rising.1 (mem x (sub.subset hx)).2.2
    exact exists_num.1 ⟨j, e⟩
  exact ⟨e, fun j hj => num_mem_rising.1 (mem _ (sub.subset (mem_setOf.1 hj))).2.2, by rw [← length_rising, e, group_length many]⟩
theorem groups_spec (h : request b k (rising D) p.f = some req) (n m i : ℕ) :
    ∀ G ∈ groups p req n m i, G ⊆ D ∧ #G = 2 * p.f + 1 := by
  intro G hG
  unfold groups at hG
  split_ifs at hG
  · cases hG; exact (group_spec h _).2
  · cases hG
/-- The values that member j sends, block by block, are those at the places whose group holds it, in order. -/
theorem blocks_eq (h : request b k (rising D) p.f = some req) (j : Engine.Party p) (n : ℕ) {α : Type} (F : ℕ → ℕ → α) :
    (req.blocks.flatMap fun c => if num j ∈ req.group p.f c then
        (List.range (c * n / #D - (c - 1) * n / #D)).map (F c) else []) =
      ((List.range n).filter fun i => ∃ G ∈ groups p req n #D i, j ∈ G).map fun i =>
        F (blockOf n #D i) (i - (blockOf n #D i - 1) * n / #D) := by
  obtain ⟨-, blk, -, -⟩ := request_some h
  obtain ⟨-, -, -, rise, mem⟩ := parties_some blk
  have mem : ∀ c ∈ req.blocks, c ∈ upTo #D := fun c hc => length_rising D ▸ (mem c hc).2.2
  have := flatMap_places (n := n) rise mem fun c => num j ∈ req.group p.f c
  rw [List.filter_congr (q := fun i => blockOf n #D i ∈ req.blocks ∧ num j ∈ req.group p.f (blockOf n #D i)) fun i hi => by
    simp [groups, List.mem_range.1 hi], ← this, List.map_flatMap]
  refine List.flatMap_congr fun c hc => ?_
  split_ifs
  · rw [places, List.map_map]
    refine List.map_congr_left fun x hx => ?_
    have : blockOf n #D ((c - 1) * n / #D + x) = c :=
      ((mem_places_iff (mem c hc)).1 (List.mem_map_of_mem (f := ((c - 1) * n / #D + ·)) hx)).2
    simp [this]
  · rfl
end Gyre.Party
