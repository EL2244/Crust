import Refine.LargeEngine.Proof.Informs.Zeros
import Refine.LargeEngine.Proof.Informs.Down
/-! # The slots fix the unknowns -/
noncomputable section
namespace Refine.LargeEngine.Proof.Informs
open Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.supply (Kind)
variable {σ : Ring}

/-! ## The unknowns of one slot -/
/-- The points are independent. -/
def Free (b : List (Pt σ)) : Prop :=
  ∀ a : ℕ → ℤ, ∑ i ∈ range b.length, (a i : Pt σ) * b.getD i 0 = 0 → ∀ i < b.length, (a i : ZMod (pub σ)) = 0
theorem coord_comb {n : ℕ} {a : ℕ → ℤ} {y : ℕ → Pt σ} (h : ∑ i ∈ range n, (a i : Pt σ) * y i = 0) (c : ℕ) :
    ∑ i ∈ range n, (a i : ZMod (pub σ)) * coord σ (y i) c = 0 := by
  rw [← coord_zero_mod (ρ := σ) c, ← h, coord_sum]
  simp only [coord_scale]
theorem free_nil : Free ([] : List (Pt σ)) := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
theorem free_one : Free [(1 : Pt σ)] := fun a h i hi => by
  obtain rfl : i = 0 := by simpa using hi
  simpa [coord_one_mod] using coord_comb h 0
theorem free_powers : Free ((List.range (coords σ)).map (zed σ ^ ·)) := fun a h i hi => by
  simp only [List.length_map, List.length_range] at h hi
  have := coord_comb h i
  rw [sum_congr rfl fun k hk => by
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range, coord_power (mem_range.1 hk)]] at this
  simpa [hi] using this
theorem outAt_comb {n : ℕ} {a : ℕ → ℤ} {y : ℕ → Pt σ} (h : ∑ i ∈ range n, (a i : Pt σ) * y i = 0) (b : ℕ) :
    ∑ i ∈ range n, (a i : ZMod (pub σ)) * outAt σ b (y i) = 0 := by
  simp only [outAt, Int.cast_sum, Int.cast_mul, mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun c _ => ?_
  simp only [mul_left_comm (a _ : ZMod (pub σ))]
  rw [← mul_sum, coord_comb h, mul_zero]
theorem free_lanes (ne : σ ≠ .Huge) : Free ((List.range (lanes σ)).map (laneIn σ)) := fun a h i hi => by
  simp only [List.length_map, List.length_range] at h hi
  have e : ∑ k ∈ range (lanes σ), (a k : Pt σ) * (laneIn σ k * laneIn σ i) = 0 := by
    rw [← zero_mul (laneIn σ i), ← h, sum_mul]
    exact sum_congr rfl fun k hk => by rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map, List.getElem_range, mul_assoc]
  have := outAt_comb e i
  rw [sum_congr rfl fun k hk => by rw [(laned_holds σ ne).2.1 k (mem_range.1 hk) i hi i hi]] at this
  simpa [hi] using this
theorem free_trace : Free (basis .Bit (.Wire .OneTrace)) := by
  obtain ⟨g, e, at'⟩ : ∃ g : ℕ → Pt .Bit, basis .Bit (.Wire .OneTrace) = [0, 1, 2, 3, 4, 6, 7].map g ∧
      ∀ c < 8, ∀ d ≠ 5, (coord .Bit (g c) d : ZMod (pub .Bit)) = if d = c then 1 else 0 := by
    refine ⟨fun c => zed .Bit ^ c - traceRatio .Bit c * zed .Bit ^ 5, rfl, fun c hc d hd => ?_⟩
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective ((traceAt .Bit c 1 : ZMod (pub .Bit)) * Ring.inverse (traceAt .Bit 5 1 : ZMod (pub .Bit)))
    dsimp only
    rw [traceRatio, ← hn, of_int, coord_sub, coord_scale, coord_power hc, coord_power (show 5 < 8 by norm_num), if_neg hd, mul_zero, sub_zero]
  intro a h i hi
  rw [e] at h hi
  have := coord_comb h ([0, 1, 2, 3, 4, 6, 7].getD i 0)
  simp only [List.length_map, List.length_cons, List.length_nil] at hi
  interval_cases i <;> simpa [sum_range_succ, at'] using this
/-- Coordinate d of z^c less in of out. -/
def zeroAt (c d : ℕ) : ZMod (pub .Bit) :=
  (if d = c then 1 else 0) - (∑ b ∈ range 4, entry large_engine.points.OUT b c * entry large_engine.points.IN b d : ℤ)
theorem zeroAt_free : ∀ a b c e : ZMod (pub .Bit), (∀ d < 8, a * zeroAt 1 d + b * zeroAt 2 d + c * zeroAt 4 d + e * zeroAt 5 d = 0) →
    a = 0 ∧ b = 0 ∧ c = 0 ∧ e = 0 := by
  unfold zeroAt large_engine.points.IN large_engine.points.OUT pub
  decide +kernel
theorem free_zero : Free (basis .Bit (.Zero false)) := by
  obtain ⟨g, e, at'⟩ : ∃ g : ℕ → Pt .Bit, basis .Bit (.Zero false) = [1, 2, 4, 5].map g ∧
      ∀ c < 8, ∀ d < 8, (coord .Bit (g c) d : ZMod (pub .Bit)) = zeroAt c d := by
    refine ⟨fun c => zed .Bit ^ c - aim .Bit (zed .Bit ^ c), if_neg (by simp), fun c hc d hd => ?_⟩
    dsimp only
    rw [aim, coord_sub, coord_power hc, coord_sum, zeroAt, Int.cast_sum]
    refine congrArg₂ (· - ·) rfl (sum_congr rfl fun b _ => ?_)
    rw [coord_scale, laneIn_eq (by simp), coord_elem_mod _ hd, outAt, laneOut_eq (by simp)]
    simp [coord_power (ρ := .Bit) hc, coords, hc]
  intro a h i hi
  rw [e] at h hi
  have := zeroAt_free (a 0) (a 1) (a 2) (a 3) fun d hd => by simpa [sum_range_succ, at', hd] using coord_comb h d
  simp only [List.length_map, List.length_cons, List.length_nil] at hi
  interval_cases i
  exacts [this.1, this.2.1, this.2.2.1, this.2.2.2]
theorem free_basis (p : Prime σ) {κ : Kind} (h : κ = .Wire .OneTrace → σ ≠ .Q) : Free (basis σ κ) := by
  have ne : σ ≠ .Huge := by rcases p with rfl | rfl <;> simp
  unfold basis
  split
  all_goals first | exact free_lanes ne | exact free_powers | exact free_nil | exact free_one | skip
  · rcases p with rfl | rfl
    exacts [free_trace, absurd rfl (h rfl)]
  · rcases p with rfl | rfl
    exacts [free_zero, (if_pos rfl).symm ▸ free_nil]

/-! ## All unknowns -/
/-- What an unknown puts into slot s, and what all do with the values a. -/
def partAt (u : Unknown σ) (s : ℕ) : Pt σ := (u.map fun x => if x.1 = s then x.2 else 0).sum
def slotSum (l : List (Unknown σ)) (a : ℕ → ℤ) (s : ℕ) : Pt σ := ∑ u ∈ range l.length, a u * partAt (l.getD u []) s
/-- The slots that unknowns enter. -/
def reach (t : Terms) : Kind → ℕ
  | .Wire (.Low k) => k.val
  | κ => slotsOf t κ
theorem reach_eq {t : Terms} {κ : Kind} (h : ∀ k, κ = .Wire (.Low k) → False) : reach t κ = slotsOf t κ := by
  unfold reach
  split
  exacts [(h _ rfl).elim, rfl]
theorem weighted (w : ℕ → Pt σ) {m : ℕ} {u : Unknown σ} (h : ∀ x ∈ u, x.1 < m) :
    (u.map fun x => w x.1 * x.2).sum = ∑ s ∈ range m, w s * partAt u s := by
  induction u with
  | nil => simp [partAt]
  | cons x u ih =>
    rw [List.map_cons, List.sum_cons, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp [partAt, mul_add, sum_add_distrib, h x List.mem_cons_self]
theorem below_reach (t : Terms) (κ : Kind) (last : List (Pt σ)) : ∀ u ∈ unknowns t σ κ last, ∀ x ∈ u, x.1 < reach t κ := by
  unfold unknowns
  split
  iterate 5 simp +contextual [reach, slotsOf, Single]
  next low _ =>
    simp only [reach_eq low, List.mem_flatMap, List.mem_map, List.mem_range]
    rintro _ ⟨s, hs, e, -, rfl⟩ x hx
    rwa [List.mem_singleton.1 hx]
theorem blocks {β : Type} {f : ℕ → List β} {n : ℕ} (h : ∀ s, (f s).length = n) (m : ℕ) (z : β) : ((List.range m).flatMap f).length = m * n ∧
    ∀ s < m, ∀ i < n, ((List.range m).flatMap f).getD (s * n + i) z = (f s).getD i z := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, ih.1, h, Nat.succ_mul], fun s hs i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with lt | rfl
    · rw [List.getD_append _ _ _ _ (by rw [ih.1]; nlinarith), ih.2 s lt i hi]
    · rw [List.getD_append_right _ _ _ _ (by rw [ih.1]; omega), ih.1, Nat.add_sub_cancel_left]
/-- The slots under both counts fix the unknowns. -/
def Held (l : List (Unknown σ)) (m : ℕ) : Prop :=
  ∀ a : ℕ → ℤ, (∀ s < m, s < l.length → slotSum l a s = 0) → ∀ u < l.length, (a u : ZMod (pub σ)) = 0
theorem held_blocks {b : List (Pt σ)} (free : Free b) (m : ℕ) : Held ((List.range m).flatMap fun s => b.map fun e => [(s, e)]) m := by
  obtain ⟨len, at'⟩ := blocks (f := fun s => b.map fun e => [(s, e)]) (n := b.length) (fun _ => List.length_map _) m []
  intro a h u hu
  rw [len] at hu
  have pos : 0 < b.length := Nat.pos_of_ne_zero fun e => by simp [e] at hu
  have lt : u / b.length < m := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have := h _ lt (by rw [len]; exact (Nat.div_le_self ..).trans_lt hu)
  rw [slotSum, len, sum_blocks, sum_eq_single_of_mem _ (mem_range.2 lt)] at this
  · rw [← Nat.div_add_mod' u b.length]
    refine free (fun i => a (u / b.length * b.length + i)) (Eq.trans (sum_congr rfl fun i hi => ?_) this) _ (Nat.mod_lt _ pos)
    rw [at' _ lt i (mem_range.1 hi)]
    simp [partAt, mem_range.1 hi]
  · refine fun s hs ne => sum_eq_zero fun i hi => ?_
    rw [at' _ (mem_range.1 hs) i (mem_range.1 hi)]
    simp [partAt, mem_range.1 hi, ne]
theorem held_each {b : List (Pt σ)} (free : Free b) {m : ℕ} (pos : 0 < m) : Held (b.map fun e => (List.range m).map fun s => (s, e)) m := by
  intro a h u hu
  rw [List.length_map] at hu
  have := h 0 pos (by rw [List.length_map]; omega)
  rw [slotSum, List.length_map] at this
  refine free a (Eq.trans (sum_congr rfl fun i hi => ?_) this) u hu
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  simp [partAt, mem_range.1 hi, List.range_succ_eq_map, Function.comp_def]
theorem held_unknowns (p : Prime σ) {t : Terms} (pos : 0 < t.slots.val) {κ : Kind} (gate : κ ≠ .Gate) (h : κ = .Wire .OneTrace → σ ≠ .Q)
    (last : List (Pt σ)) : Held (unknowns t σ κ last) (reach t κ) := by
  unfold unknowns
  split
  · exact absurd rfl gate
  · simpa [reach, slotsOf, Single] using held_each (σ := σ) free_one pos
  · simpa [reach, slotsOf, Single, Function.comp_def] using held_each (σ := σ) free_powers pos
  · simpa [reach, List.flatMap_singleton', List.map_eq_flatMap] using held_blocks (σ := σ) free_one _
  · exact fun _ _ _ h => absurd h (Nat.not_lt_zero _)
  next low _ => exact reach_eq low ▸ held_blocks (free_basis p h) _
theorem reach_le {t : Terms} {ρ : Ring} {κ : Kind} (h : InUse t ρ κ) : reach t κ ≤ slotsOf t κ := by
  unfold reach
  split
  · by_cases e : ρ = .Huge <;> simp_all [InUse, CodeOk, Admits, slotsOf, Single]
  · rfl
theorem trace_bits {t : Terms} {ρ : Ring} {κ : Kind} (h : InUse t ρ κ) (e : κ = .Wire .OneTrace) : primeOf ρ ≠ .Q := by
  subst e
  cases ρ <;> simp_all [InUse, CodeOk, Admits, primeOf]
theorem slotsOf_le {t : Terms} (pos : 0 < t.slots.val) (κ : Kind) : 0 < slotsOf t κ ∧ slotsOf t κ ≤ t.slots.val := by
  unfold slotsOf
  split <;> (try split) <;> omega
theorem basis_Q (κ : Kind) : (basis .Q κ).length ≤ 1 := by
  unfold basis
  split <;> simp [lanes, coords, List.range_succ]
theorem length_blocks (b : List (Pt σ)) (m : ℕ) : ((List.range m).flatMap fun s => b.map fun e => [(s, e)]).length = m * b.length :=
  (blocks (fun _ => List.length_map _) m []).1
/-- The count of unknowns modulo q. -/
theorem count_Q {t : Terms} (pos : 0 < t.slots.val) (κ : Kind) (last : List (Pt .Q)) : let d := (unknowns t .Q κ last).length
    d ≤ reach t κ ∧ (2 ≤ d → κ ≠ .Gate ∧ reach t κ ≤ d) := by
  unfold unknowns
  split
  iterate 5 simp [reach, slotsOf, Single, coords] <;> omega
  next gate _ _ low _ =>
    have := basis_Q κ
    simp only [reach_eq low, length_blocks]
    refine ⟨(Nat.mul_le_mul_left _ this).trans_eq (mul_one _), fun h => ⟨gate, Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero fun e => ?_)⟩⟩
    simp [e] at h

end Refine.LargeEngine.Proof.Informs
