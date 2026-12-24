import Refine.LargeEngine.Proof.Informs.Bases
import Refine.LargeEngine.Proof.Informs.Rank
/-! # The extra columns of a frame fix its unknowns -/
noncomputable section
namespace Refine.LargeEngine.Proof.Informs
open Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
variable {σ ρ : Ring} {F : Frame}

theorem counts (v : Valid F.t) : F.free + F.others = F.t.n.val ∧ slotsOf F.t F.κ ≤ F.others := by
  have := v.majority
  have := v.slots
  have := slotsOf_le v.slots.1 F.κ
  simp only [deg, Frame.others, Frame.free] at *
  split <;> omega
theorem holder_lt (v : Valid F.t) (a : ℕ) : F.holder a < F.t.n.val := Nat.mod_lt _ (Nat.zero_lt_of_lt v.majority)
theorem holder_ne {a b : ℕ} (ha : a < F.t.n.val) (hb : b < F.t.n.val) (ne : a ≠ b) : F.holder a ≠ F.holder b :=
  fun e => ne (Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_left_cancel' _ e) ha hb)
theorem nodes_length : (F.nodes σ).length = slotsOf F.t F.κ + F.free := by simp [Frame.nodes, slotsAt]
theorem nodes_at {i : ℕ} (h : i < (F.nodes σ).length) : (F.nodes σ).getD i 0 =
    if i < slotsOf F.t F.κ then slotAt σ i else pointAt F.t σ (F.holder (i - slotsOf F.t F.κ)) := by
  rw [nodes_length] at h
  rw [Frame.nodes, slotsAt]
  split
  next c => rw [List.getD_append _ _ _ _ (by simpa using c)]; simp [c]
  next c => rw [List.getD_append_right _ _ _ _ (by simpa using c)]; simp [show i - slotsOf F.t F.κ < F.free by omega]
/-- The values at the first m others fix those at the first m slots, if the other nodes hold zeros. -/
theorem slots_zero (p : Prime σ) (v : Valid F.t) {m : ℕ} (le : m ≤ slotsOf F.t F.κ) {y : ℕ → Pt σ}
    (h : ∀ r < m, ∑ s ∈ range m, F.weight σ r s * y s = 0) : ∀ s < m, y s = 0 := by
  have := domain p
  have n := counts v
  have s := slotsOf_le v.slots.1 F.κ
  have b := v.slots.2.1
  have lt := slot_lt v
  have len := nodes_length (σ := σ) (F := F)
  have mixed {i : ℕ} (hi : i < slotsOf F.t F.κ) (a : ℕ) := unit_slot_point σ v (s := i) (by omega) (holder_lt v a)
  have apart {a b : ℕ} (ha : a < F.t.n.val) (hb : b < F.t.n.val) (ne : a ≠ b) :=
    unit_points σ v (holder_lt v a) (holder_lt v b) (holder_ne ha hb ne)
  refine zero_of_weights (by omega) (fun i hi k hk ne => ?_) (fun r hr k hk => ?_) (fun r hr s hs e => ?_) h
  · rw [nodes_at hi, nodes_at hk]
    split <;> split
    · exact unit_slots σ (by omega) (by omega) ne
    · exact mixed ‹_› _
    · exact neg_sub (slotAt σ k) _ ▸ (mixed ‹_› _).neg
    · exact apart (by omega) (by omega) (by omega)
  · rw [nodes_at hk]
    split
    · exact (sub_ne_zero.1 (mixed ‹_› _).ne_zero).symm
    · exact sub_ne_zero.1 (apart (by omega) (by omega) (by omega)).ne_zero
  · exact not_not.1 fun ne => sub_ne_zero.1 (apart (a := F.free + r) (b := F.free + s) (by omega) (by omega) (by omega)).ne_zero e
/-- The columns of the first others fix the unknowns. -/
theorem fixes_columns (p : Prime σ) (v : Valid F.t) (le : reach F.t F.κ ≤ slotsOf F.t F.κ) (gate : F.κ ≠ .Gate)
    (trace : F.κ = .Wire .OneTrace → σ ≠ .Q) {l : List (ℕ × ℕ)} (sub : ∀ r < reach F.t F.κ, ∀ c < coords σ, (r, c) ∈ l) :
    Fixes (pub σ) (F.unknown σ).length (F.row σ) l := by
  refine fun a ha => held_unknowns p v.slots.1 gate trace _ a fun s hs _ => slots_zero p v le (fun r hr => point_ext fun c hc => ?_) s hs
  rw [coord_zero_mod, ← ha _ (sub r hr c hc)]
  simp only [slotSum, mul_sum]
  rw [sum_comm, coord_sum]
  refine sum_congr rfl fun u hu => ?_
  have below := below_reach F.t F.κ (F.last σ) _ (List.getD_eq_getElem _ [] (mem_range.1 hu) ▸ List.getElem_mem (mem_range.1 hu))
  rw [Frame.row, if_neg fun c => gate c.1]
  simp only [Frame.onColumns, block_div _ hc, block_mod _ hc, mul_left_comm (F.weight σ r _)]
  rw [← mul_sum, coord_scale, mul_comm, weighted _ below]
  rfl
theorem mem_columns {r c d : ℕ} (hr : r < F.others) (hc : c < coords ρ) (hd : r * coords ρ + c < d) : (r, c) ∈ (F.columns ρ).take d := by
  obtain ⟨len, at'⟩ := blocks (f := fun r => (List.range (coords ρ)).map fun c => (r, c)) (n := coords ρ) (fun _ => by simp) F.others (0, 0)
  have lt : r * coords ρ + c < (F.columns ρ).length := by rw [Frame.columns, len]; nlinarith
  refine List.mem_take_iff_getElem.2 ⟨_, lt_min hd lt, ?_⟩
  rw [← List.getD_eq_getElem _ (0, 0), Frame.columns, at' r hr c hc]
  simp [hc]
theorem coords_prime (ρ : Ring) : coords (primeOf ρ) = coords ρ := by cases ρ <;> rfl
theorem size_prime (ρ : Ring) : size (primeOf ρ) = pub (primeOf ρ) := by cases ρ <;> rfl
theorem prime_eq (h : ρ ≠ .Q) : primeOf ρ = .Bit := by cases ρ <;> first | rfl | exact absurd rfl h
theorem length_prime (ρ : Ring) (F : Frame) : (F.unknown (primeOf ρ)).length = (F.unknown ρ).length := by
  by_cases h : ρ = .Q
  · subst h; rfl
  · rw [prime_eq h, ← toBit_unknown h, List.length_map]
theorem row_prime (ρ : Ring) (F : Frame) (x : ℕ × ℕ) (u : ℕ) : (F.row (primeOf ρ) x u : ZMod (size (primeOf ρ))) = F.row ρ x u := by
  cases ρ <;> first | exact row_bit (by simp) F x u | rfl

theorem informed (ok : F.Ok ρ) : F.Informed ρ := by
  obtain ⟨v, use, -⟩ := ok
  have n := counts v
  have le := reach_le use
  have some {d : ℕ} (gate : F.κ ≠ .Gate) (hd : reach F.t F.κ * coords ρ ≤ d) :
      Fixes (size (primeOf ρ)) (F.unknown (primeOf ρ)).length (F.row (primeOf ρ)) ((F.columns ρ).take d) := by
    rw [size_prime]
    refine fixes_columns (prime_primeOf ρ) v le gate (trace_bits use) fun r hr c hc => ?_
    rw [coords_prime] at hc
    exact mem_columns (by omega) hc (by nlinarith)
  have all : Fixes (size (primeOf ρ)) (F.unknown (primeOf ρ)).length (F.row (primeOf ρ)) (F.columns ρ) := by
    by_cases gate : F.κ = .Gate
    · have pos := (slotsOf_le v.slots.1 F.κ).1
      refine fixes_of_units fun k hk => ⟨(F.others - 1, k), List.mem_of_mem_take (mem_columns (by omega) ?_ (Nat.lt_succ_self _)), fun u => ?_⟩
      · simpa [Frame.unknown, gate, unknowns, coords_prime] using hk
      · exact if_pos ⟨gate, by omega⟩
    · exact (some gate le_rfl).mono fun _ => List.mem_of_mem_take
  have len : (F.extra ρ).length = _ := all.taken.1
  refine ⟨len.trans (length_prime ρ F), unit_lifts ρ (unit_of_fixes ?_), fun h => ?_⟩
  · have : Fixes _ _ (F.square ρ).val (List.range (F.extra ρ).length) := (all.taken.2.places (0, 0)).congr fun i _ u _ => row_prime ρ F _ u
    rwa [← len] at this
  · rw [← length_prime]
    have : F.κ ≠ .Gate ∧ reach F.t F.κ * coords ρ ≤ (F.unknown ρ).length := by
      rcases h with h | h | ⟨rfl, h⟩
      iterate 2 simp [Frame.unknown, h, unknowns, reach, basis, List.length_flatMap]
      exact ((count_Q v.slots.1 F.κ _).2 h).imp_right (Nat.mul_one _).trans_le
    exact (some this.1 (this.2.trans_eq (length_prime ρ F).symm)).first

end Refine.LargeEngine.Proof.Informs
