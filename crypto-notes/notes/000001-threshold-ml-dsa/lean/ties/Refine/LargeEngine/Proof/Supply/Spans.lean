import Refine.LargeEngine.Proof.Supply.Sizes
import Refine.LargeEngine.Proof.Framed.Steps
/-! Planes, lanes and lengths in the wedge. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls

theorem foldl_keeps {α β γ : Type} (v : α → γ) (f : α → β → α) (h : ∀ a b, v (f a b) = v a) (l : List β) (a : α) : v (l.foldl f a) = v a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => rw [List.foldl_cons, ih, h]
theorem extend_count (ρ : Ring) (x : Grid) (y : List (Pt ρ)) (nodes : ℕ) (spans : List (ℕ × ℕ × ℕ)) : (extend ρ x y nodes spans).1.count = x.count :=
  foldl_keeps Grid.count _ (fun _ _ => by split <;> rfl) _ _
theorem listedAt_le {words s i : ℕ} (h : i ≤ s) : listedAt words s i ≤ words := by
  have := Nat.div_add_mod' words s
  have := Nat.mul_le_mul_left (words / s) h
  unfold listedAt; omega
variable {p : Pool} {me : ℕ} {κ : Kind}
theorem words_lt (hp : p.Ok) : p.words < 2 ^ 37 := by
  have := (sized hp).all
  have := hp.2.2.1
  have t := sizes hp.1
  have : 3 * p.words ≤ p.t.n.val * coords p.ρ * p.groups := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)
  omega
theorem wedge_shape (hp : p.Ok) {pile : Grid} {s : List Source} {y} (hs : s.length = (groupsOf p.t.n.val me).length) (h : p.wedge κ me pile s = some y) :
    y.1.count = pile.count ∧ y.2.2.1.length ≤ 1664 * p.count + 2 ^ 21 ∧ y.2.2.2.length = s.length ∧
      if p.Deals me then ∃ g, y.2.1 = some g ∧ g.planes = slotsOf p.t κ * coords p.ρ ∧ g.count = p.words else y.2.1 = none := by
  simp only [Pool.wedge, Pool.wedgeRows, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨x, ⟨got, hg, rfl⟩, rfl⟩ := h
  have len : (got.map (·.2)).length = s.length := by simpa [hs] using (mapM_some hg).length_eq.symm
  have c (f : Grid → (ℕ × ℕ) × ℕ → Grid) (h : ∀ a b, (f a b).count = a.count) (g) := foldl_keeps Grid.count f h (p.blocks me).zipIdx g
  split
  · refine ⟨c _ (fun _ _ => by split <;> rfl) _, (flatMap_le _ _ (n := p.words * bitsOf p.ρ) fun k hk => ?_).trans (all_bits hp ?_), len,
      _, rfl, rfl, (extend_count ..).trans (c _ (fun _ _ => by split <;> rfl) _)⟩
    · rw [planeText_length]
      have := List.mem_range.1 (List.mem_of_mem_drop hk)
      exact Nat.mul_le_mul_right _ (listedAt_le (Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; omega)))
    · rw [List.length_drop, List.length_range]
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_right _ (by unfold perDeal; omega))
  · exact ⟨c _ (fun _ _ => by split <;> rfl) _, by simp, len, rfl⟩
theorem aimed_shape (hp : p.Ok) {slots : Grid} (h : slots.count = p.words) (cover : Option (Grid × Grid)) :
    let y := aimed p.t p.ρ κ me slots cover
    y.1.planes = (aimMap p.t p.ρ κ me).cols ∧ y.1.count = p.words ∧ y.2.length ≤ 1664 * p.count + 2 ^ 21 := by
  have t := sizes hp.1
  have := Frames.slots_pos hp.1 κ
  have e : ((cover.map fun x => slots.addScaled ((aimMap p.t p.ρ (.Wire .Lanes) me).times x.1) (-1)).getD slots).count = p.words := by
    cases cover <;> exact h
  refine ⟨rfl, e, (flatMap_le _ _ fun _ _ => by rw [planeText_length, e]).trans (all_bits hp ?_)⟩
  exact (List.length_filter_le ..).trans (by rw [List.length_range]; exact Nat.mul_le_mul_right _ (by omega))
theorem bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {y : β} (h : x >>= f = .ok y) : ∃ a, x = .ok a ∧ f a = .ok y := by
  cases x with
  | error _ => cases h
  | ok a => exact ⟨a, rfl, h⟩
theorem map_ok {ε α β : Type} {x : Except ε α} {f : α → β} {y : β} (h : f <$> x = .ok y) : ∃ a, x = .ok a ∧ f a = y := by
  cases x <;> cases h
  exact ⟨_, rfl, rfl⟩
theorem takeGrid_shape {ρ : Ring} {bits planes count : ℕ} {l : Bits} {y} (h : takeGrid ρ bits planes count l = .ok y) :
    y.1.planes = planes ∧ y.1.count = count := by
  have key : ∀ (k : ℕ) (x : List (List ℕ) × Bits), ((List.range k).foldlM (init := ([], l)) fun x _ =>
      (fun y => (x.1 ++ [y.1], y.2)) <$> takeValues ρ bits count x.2) = .ok x → x.1.length = k := by
    intro k
    induction k with
    | zero => rintro x ⟨⟩; rfl
    | succ k ih =>
      intro x h
      rw [List.range_succ, List.foldlM_append] at h
      obtain ⟨u, hu, h⟩ := bind_ok h
      rw [List.foldlM_cons] at h
      obtain ⟨v, hv, h⟩ := bind_ok h
      obtain ⟨w, -, rfl⟩ := map_ok hv
      cases h
      simp [ih u hu]
  obtain ⟨u, e, rfl⟩ := map_ok h
  exact ⟨key _ _ e, rfl⟩
theorem takeWedge_shape {t : Terms} {ρ : Ring} {j words : ℕ} {l : Bits} {y} (h : takeWedge t ρ κ j words l = .ok y) :
    y.1.planes = (t.n.val + slotsOf t κ) * coords ρ ∧ y.1.count = words := by
  obtain ⟨_, -, h⟩ := bind_ok h
  obtain ⟨_, -, h⟩ := bind_ok h
  cases h
  exact ⟨rfl, rfl⟩

end Refine.LargeEngine.Proof.Supply
