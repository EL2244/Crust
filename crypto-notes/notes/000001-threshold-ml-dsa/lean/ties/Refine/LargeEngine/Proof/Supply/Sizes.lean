import Refine.LargeEngine.Proof.Supply.Listing
import Refine.LargeEngine.Statement.Dealing
/-! Planes, lanes and lengths of draws and lists. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls

theorem lanes_length (t : Terms) (ρ : Ring) (y : List (Pt ρ)) : (unknowns t ρ (.Wire .Lanes) y).length = t.slots.val * lanes ρ := by
  simp [unknowns, basis, slotsOf, Single, List.length_flatMap, Function.comp_def]
theorem gate_length (t : Terms) (ρ : Ring) (y : List (Pt ρ)) : (unknowns t ρ .Gate y).length = coords ρ := by simp [unknowns]
theorem whole_length (t : Terms) (ρ : Ring) (y : List (Pt ρ)) : (unknowns t ρ (.Wire .Whole) y).length = t.slots.val * coords ρ ∧
    (unknowns t ρ (.Wire .OneWhole) y).length = coords ρ := by
  simp [unknowns, basis, slotsOf, Single, List.length_flatMap, Function.comp_def]
theorem complete_shape (F : Frame) (ρ : Ring) (x values : Option Grid) (count : ℕ) : let y := F.complete ρ x values count
    y.1.planes = F.others * coords ρ ∧ y.1.count = count ∧ y.2.planes = (F.extra ρ).length ∧ y.2.count = count := by
  cases x <;> cases values <;> exact ⟨rfl, rfl, rfl, rfl⟩
theorem allWeights_length (t : Terms) (ρ : Ring) : (allWeights t ρ).length = t.slots.val * t.n.val := by
  simp [allWeights, weightTable, pointsOf, slotsAt, List.length_flatMap, Function.comp_def]
theorem flatMap_le {α β : Type} (l : List α) (f : α → List β) {n : ℕ} (h : ∀ a ∈ l, (f a).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  rw [List.length_flatMap]
  simpa using List.sum_le_card_nsmul (l.map fun a => (f a).length) n (by simpa using h)
variable {p : Pool} {me : ℕ}
theorem read_shape {s : Taps} {y} (fit : s.Fit p.t) (h : p.read me s = some y) : y.1.planes = p.t.n.val * coords p.ρ ∧ y.1.count = p.words ∧
    y.2.1.count = coords p.ρ * p.groups ∧ y.2.2.Fit p.t ∧ y.2.2.trio = s.trio := by
  simp only [Pool.read, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨out, ho, inn, hi, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, ⟨by simpa [fit.1] using (drawEach_at ho).1, by simpa [fit.2] using (drawEach_at hi).1⟩, rfl⟩
theorem mix_shape (hp : p.Ok) {g : Grid} (h : g.count = coords p.ρ * p.groups) : (p.mix g).planes = coords p.ρ ∧ (p.mix g).count = p.count :=
  ⟨by simp only [Pool.mix, h]; exact Nat.mul_div_cancel _ (sized hp).groups.1, rfl⟩
theorem tight (hp : p.Ok) : p.t.n.val * coords p.ρ * p.groups ≤ 2 * p.count + 2048 := by
  have t := sizes hp.1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (sized hp).groups.1
  have lt : k * ((p.t.n.val - p.t.f.val) * coords p.ρ) < p.count :=
    (lt_upTo (Nat.mul_pos (by omega) (coords_pos _))).1 (show k < p.groups by omega)
  have a : p.t.n.val * coords p.ρ * k ≤ 2 * (p.t.n.val - p.t.f.val) * coords p.ρ * k :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  have b : 2 * (p.t.n.val - p.t.f.val) * coords p.ρ * k = 2 * (k * ((p.t.n.val - p.t.f.val) * coords p.ρ)) := by ring
  have c : p.t.n.val * coords p.ρ ≤ 256 * 8 := Nat.mul_le_mul (by omega) (coords_le _)
  rw [hk, Nat.mul_succ]; omega
/-- The bits of all planes of all holders. -/
theorem all_bits (hp : p.Ok) {k : ℕ} (hk : k ≤ p.t.n.val * coords p.ρ) : k * (p.words * bitsOf p.ρ) ≤ 1664 * p.count + 2 ^ 21 :=
  calc _ ≤ p.t.n.val * coords p.ρ * (coords p.ρ * p.groups * 104) := Nat.mul_le_mul hk (Nat.mul_le_mul_left _ (bits_le _).2)
    _ = p.t.n.val * coords p.ρ * p.groups * (coords p.ρ * 104) := by ring
    _ ≤ (2 * p.count + 2048) * (8 * 104) := Nat.mul_le_mul (tight hp) (Nat.mul_le_mul_right _ (coords_le _))
    _ ≤ _ := by omega
theorem list_shape (hp : p.Ok) (sent : Grid) {pile : Grid} (κ : Kind) (values : Option Grid) (h : pile.count = coords p.ρ * p.groups) :
    let y := p.list me sent pile κ values
    y.1.planes = coords p.ρ ∧ y.1.count = p.count ∧ y.2.1.count = p.words ∧ y.2.2.length ≤ 1664 * p.count + 2 ^ 21 ∧
      y.2.1.planes = if p.Deals me then (Frame.extra ⟨p.t, κ, (me + 1) % p.t.n.val⟩ p.ρ).length else p.t.slots.val * lanes p.ρ := by
  unfold Pool.list
  split
  · have c := complete_shape ⟨p.t, κ, (me + 1) % p.t.n.val⟩ p.ρ (some sent) values p.words
    refine ⟨(mix_shape hp h).1, rfl, c.2.2.2, (flatMap_le _ _ fun _ _ => (planeText_length ..).le).trans (all_bits hp ?_), c.2.2.1⟩
    exact (List.length_filter_le ..).trans (by rw [List.length_range]; exact Nat.mul_le_mul_right _ (by simp only [Frame.others]; omega))
  · exact ⟨(mix_shape hp h).1, rfl, rfl, by simp, rfl⟩
/-- The unknowns that a list gives. -/
theorem list_planes (hp : p.Ok) (fr : Framing p.t) {κ : Kind} (use : InUse p.t p.ρ κ) :
    (Frame.extra ⟨p.t, κ, (me + 1) % p.t.n.val⟩ p.ρ).length = (unknowns p.t p.ρ κ (Frame.last ⟨p.t, κ, (me + 1) % p.t.n.val⟩ p.ρ)).length :=
  (fr _ _ _ ⟨hp.1, use, Nat.mod_lt _ (by have := sizes hp.1; omega)⟩).length
theorem covered_shape (hp : p.Ok) (c : Grid) : (p.covered me c).planes = p.t.slots.val * lanes p.ρ ∧ (p.covered me c).count = c.count := ⟨rfl, rfl⟩
theorem kind_in_use {t : Terms} {code : Code} (h : CodeOk t.slots.val code) : InUse t (ringOf code) (kindOf code) := by
  rcases code with ⟨ρ, s⟩ | ρ | ⟨ρ, _ | _⟩ | ρ
  · exact h
  · exact h
  · rcases h with rfl | rfl <;> simp [InUse, kindOf, ringOf]
  · exact h
  · rcases h with rfl | rfl <;> simp [InUse, kindOf, ringOf, CodeOk, Admits]
theorem bits_ok (hp : p.Ok) : Pool.Ok { p with ρ := .Bit } := hp
theorem bits_words (h : p.ρ ≠ .Q) : Pool.words { p with ρ := .Bit } = p.words := by
  simp only [Pool.words, Pool.groups, groupCount, coords_eq h]; rfl
theorem bits_deals (h : p.ρ ≠ .Q) (j : ℕ) : Pool.Deals { p with ρ := .Bit } j ↔ p.Deals j := by
  simp only [Pool.Deals, Pool.dealers, dealersOf, groupCount, coords_eq h, Pool.rank]; rfl
theorem zeroCover_shape (hp : p.Ok) {values : Grid} {s : Taps} {y} (fit : s.Fit p.t) (h : p.zeroCover me values s = some y) :
    (∃ g, y.1 = some (.Bit, g) ∧ g.planes = coords .Bit ∧ g.count = p.count) ∧ y.2.1.length ≤ 1664 * p.count + 2 ^ 21 ∧ y.2.2.Fit p.t ∧
      y.2.2.trio = s.trio := by
  simp only [Pool.zeroCover, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨x, hx, rfl⟩ := h
  have r := read_shape (p := { p with ρ := .Bit }) fit hx
  have l := list_shape (me := me) (bits_ok hp) x.1 (.Zero false) (some (parity p.ρ values)) r.2.2.1
  exact ⟨⟨_, rfl, l.1, l.2.1⟩, l.2.2.2.1, r.2.2.2⟩

end Refine.LargeEngine.Proof.Supply
