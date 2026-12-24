import Aggregate.Circuit.Statement.WordBytes
import Aggregate.Unregistered.Proof.Key.Ren
import Aggregate.Unregistered.Statement.Key.WideDefs

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Unregistered.Wide

open Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Slot

theorem rc_length : Zerocheck.RC.length = 24 := rfl

theorem block_unit (u : Call) (hu : u ∈ blockCirc.units) : u.rc.length = 24 ∧ u.t0 ≤ 96 := by
  simp only [blockCirc, List.mem_map, List.mem_range] at hu
  obtain ⟨i, hi, rfl⟩ := hu
  exact ⟨rc_length, by simp only [blockUnit]; omega⟩

theorem sponge_unit (tl u0 : ℕ) (lanes : List WordExpr) (u : Call) (hu : u ∈ spongeUnits tl u0 lanes) :
    u.rc.length = 24 ∧ ∃ b < (spongeUnits tl u0 lanes).length, u.t0 = 24 * (u0 + b) := by
  unfold spongeUnits at hu ⊢
  simp only [List.mem_map, List.mem_range] at hu
  obtain ⟨b, hb, rfl⟩ := hu
  exact ⟨rc_length, b, by simpa using hb, rfl⟩

theorem pair_unit (u : Call) (hu : u ∈ pairCirc.units) : u.rc.length = 24 ∧ ∃ i < 10, u.t0 = 24 * i := by
  simp only [pairCirc, List.mem_append, List.mem_singleton] at hu
  rcases hu with ((hu | rfl) | hu) | hu
  · obtain ⟨h, b, hb, ht⟩ := sponge_unit _ _ _ u hu
    rw [spongeUnits_length] at hb
    simp only [List.length_append, List.length_map, List.length_range] at hb
    exact ⟨h, b, by omega, by omega⟩
  · exact ⟨rc_length, 1, by omega, rfl⟩
  · obtain ⟨h, b, hb, ht⟩ := sponge_unit _ _ _ u hu
    rw [length_sponge _ _ _ _ (by simp)] at hb
    exact ⟨h, 2 + b, by omega, ht⟩
  · obtain ⟨h, b, hb, ht⟩ := sponge_unit _ _ _ u hu
    rw [length_sponge _ _ _ _ (by simp)] at hb
    exact ⟨h, 9 + b, by omega, ht⟩

theorem sig_unit (u : Call) (hu : u ∈ sigCirc.units) : u.rc.length = 24 ∧ u.t0 ≤ 224 := by
  simp only [sigCirc, List.mem_map] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  obtain ⟨h, i, hi, ht⟩ := pair_unit v hv
  refine ⟨h, ?_⟩
  simp only [renU, sigStep, ht]
  split_ifs <;> omega

theorem block_units_ok (z : ℕ → W) (b : ℕ) :
    (∀ u ∈ blockCirc.units.map (renU (128 * b + ·) (blockWord b)), u.Ok 12 z) ↔
      ∀ u ∈ blockCirc.units, u.Ok 7 (z ∘ blockWord b) :=
  Ren.units_ok 7 12 _ _ z _ fun u hu r hr l hl => by
    obtain ⟨h1, h2⟩ := block_unit u hu
    unfold blockWord
    omega

theorem sig_units_ok (z : ℕ → W) :
    (∀ u ∈ sigCirc.units.map (renU (3840 + ·) sigWord), u.Ok 12 z) ↔ ∀ u ∈ sigCirc.units, u.Ok 8 (z ∘ sigWord) :=
  Ren.units_ok 8 12 _ _ z _ fun u hu r hr l hl => by
    obtain ⟨h1, h2⟩ := sig_unit u hu
    unfold sigWord
    omega

theorem default_ok (z : ℕ → W) : (default : GenRow).Ok z := by
  show GenRow.Ok ⟨kc 0, kc 0, kc 0, kc 0, kc 0, kc 0⟩ z
  simp [GenRow.Ok]

theorem filled_ok (n : ℕ) (rows : List GenRow) (z : ℕ → W) : (∀ g ∈ filled n rows, g.Ok z) ↔ ∀ g ∈ rows, g.Ok z := by
  unfold filled
  constructor
  · exact fun h g hg => h g (List.mem_append_left _ hg)
  · intro h g hg
    rcases List.mem_append.1 hg with hg | hg
    · exact h g hg
    · rw [List.eq_of_mem_replicate hg]; exact default_ok z

theorem forall_flat {α : Type} (n : ℕ) (f : ℕ → List α) (l : List α) (P : α → Prop) :
    (∀ x ∈ (List.range n).flatMap f ++ l, P x) ↔ (∀ b < n, ∀ x ∈ f b, P x) ∧ ∀ x ∈ l, P x := by
  simp only [List.mem_append, List.mem_flatMap, List.mem_range]
  constructor
  · exact fun h => ⟨fun b hb x hx => h x (Or.inl ⟨b, hb, hx⟩), fun x hx => h x (Or.inr hx)⟩
  · rintro ⟨h1, h2⟩ x (⟨b, hb, hx⟩ | hx)
    · exact h1 b hb x hx
    · exact h2 x hx

theorem full_units : fullCirc.units =
    (List.range 30).flatMap (fun b => blockCirc.units.map (renU (128 * b + ·) (blockWord b))) ++
      sigCirc.units.map (renU (3840 + ·) sigWord) := by simp only [fullCirc]
theorem full_rows : fullCirc.genRows =
    (List.range 30).flatMap (fun b => filled 2048 (blockCirc.genRows.map (renG (blockWord b)))) ++
      filled 4096 (sigCirc.genRows.map (renG sigWord)) := by simp only [fullCirc]
theorem full_tl : fullCirc.tl = 12 := by simp only [fullCirc]
theorem block_tl : blockCirc.tl = 7 := by simp only [blockCirc]
theorem sig_tl : sigCirc.tl = 8 := by simp only [sigCirc]

theorem full_iff (z : ℕ → W) :
    fullCirc.check z ↔ (∀ b < 30, blockCirc.check (z ∘ blockWord b)) ∧ sigCirc.check (z ∘ sigWord) := by
  unfold CCirc.check
  rw [full_units, full_rows, full_tl, block_tl, sig_tl, forall_flat, forall_flat, sig_units_ok, filled_ok, Ren.rows_ok]
  simp only [block_units_ok, filled_ok, Ren.rows_ok]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3, h4⟩; exact ⟨fun b hb => ⟨h1 b hb, h3 b hb⟩, h2, h4⟩
  · rintro ⟨h1, h2, h4⟩; exact ⟨⟨fun b hb => (h1 b hb).1, h2⟩, fun b hb => (h1 b hb).2, h4⟩

end Aggregate.Circuit.Unregistered.Wide
