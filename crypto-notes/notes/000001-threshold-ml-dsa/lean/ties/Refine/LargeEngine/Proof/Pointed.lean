import Refine.LargeEngine.Proof.Pointed.Elems
/-! # The rings are those of specs/large-engine.md, and lanes multiply -/
noncomputable section
namespace Refine.LargeEngine.Proof
open Aeneas Aeneas.Std Rust Finset Refine.SeedEngine
open large_engine.base (Ring)

theorem pointed_holds : Pointed := by
  refine fun ρ => ⟨size_dvd_pub ρ, elem_coord, fun f c => coord_elem f, fun y c => coord_past y, fun t v => ?_⟩
  have lt := slot_lt v
  rw [List.pairwise_append, List.pairwise_map, List.pairwise_map]
  refine ⟨List.pairwise_lt_range.imp_of_mem fun ha hb h => ?_, List.pairwise_lt_range.imp_of_mem fun ha hb h => ?_, fun x hx y hy => ?_⟩
  · exact unit_slots ρ ((List.mem_range.1 ha).trans lt) ((List.mem_range.1 hb).trans lt) h.ne
  · exact unit_points ρ v (List.mem_range.1 ha) (List.mem_range.1 hb) h.ne
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hy
    exact unit_slot_point ρ v ((List.mem_range.1 hs).trans_le v.slots.2.1) (List.mem_range.1 hj)
/-- The coordinates of a product. -/
def timesAt (f g : ℕ → ℤ) (d : ℕ) : ℤ := ∑ i ∈ range 8, ∑ j ∈ range 8, f i * g j * powerAt (i + j) d
theorem elem_timesAt {ρ : Ring} (h : ρ ≠ .Q) (f g : ℕ → ℤ) : elem ρ (timesAt f g) = elem ρ f * elem ρ g := by
  unfold timesAt
  rw [elem_sum, elem, elem, coords_eq h, sum_mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [elem_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [elem_scale, elem_powerAt _ fun e => absurd e h, pow_add]
  push_cast; ring
/-- Entry c of row b of a table. -/
def entry (T : Array Element 4#usize) (b c : ℕ) : ℤ := ((nats (T.val[b]!).val).getD c 0 : ℕ)
theorem laneIn_eq {ρ : Ring} (h : ρ ≠ .Q) (b : ℕ) : laneIn ρ b = elem ρ (entry large_engine.points.IN b) := by
  cases ρ <;> first | rfl | exact absurd rfl h
theorem laneOut_eq {ρ : Ring} (h : ρ ≠ .Q) (b : ℕ) : laneOut ρ b = entry large_engine.points.OUT b := by
  cases ρ <;> first | rfl | exact absurd rfl h
theorem in_sum : ∀ c < 8, (∑ b ∈ range 4, entry large_engine.points.IN b c) % 2 ^ 64 = if c = 0 then 1 else 0 := by
  unfold large_engine.points.IN
  decide +kernel
theorem in_out : ∀ a < 4, ∀ b < 4, ∀ c < 4, (∑ d ∈ range 8, entry large_engine.points.OUT c d *
    timesAt (entry large_engine.points.IN a) (entry large_engine.points.IN b) d) % 2 ^ 64 = if a = b ∧ b = c then 1 else 0 := by
  unfold large_engine.points.IN large_engine.points.OUT
  decide +kernel
theorem of_wide {ρ : Ring} (h : ρ ≠ .Q) (h' : ρ ≠ .Huge) {a b : ℤ} (e : a % 2 ^ 64 = b) : (a : ZMod (pub ρ)) = b := by
  have : (pub ρ : ℤ) ∣ 2 ^ 64 := by cases ρ <;> first | exact absurd rfl h | exact absurd rfl h' | norm_num [pub]
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub, ← e, Int.emod_def]
  exact (this.mul_right (-(a / 2 ^ 64))).trans (dvd_of_eq (by ring))

theorem laned_holds : Laned := by
  refine fun ρ h' => ⟨?_, fun a ha b hb c hc => ?_, expand_times⟩
  all_goals by_cases h : ρ = .Q
  · subst h; simp [lanes, laneIn]
  · have four : lanes ρ = 4 := by cases ρ <;> first | rfl | exact absurd rfl h
    simp only [four, laneIn_eq h]
    rw [← elem_sum, ← Int.cast_one, ← elem_const]
    exact elem_congr fun c hc => of_wide h h' (in_sum c (coords_eq h ▸ hc))
  · subst h
    simp only [lanes, Nat.lt_one_iff] at ha hb hc
    simp [ha, hb, hc, outAt, coords, laneOut, laneIn, coord_one_mod]
  · have four : lanes ρ = 4 := by cases ρ <;> first | rfl | exact absurd rfl h
    rw [four] at ha hb hc
    have := of_wide h h' (in_out a ha b hb c hc)
    rw [outAt, laneIn_eq h, laneIn_eq h, laneOut_eq h, ← elem_timesAt h, coords_eq h]
    push_cast at this ⊢
    rw [← this]
    exact sum_congr rfl fun d hd => by rw [coord_elem_mod _ (coords_eq h ▸ mem_range.1 hd)]

end Refine.LargeEngine.Proof
