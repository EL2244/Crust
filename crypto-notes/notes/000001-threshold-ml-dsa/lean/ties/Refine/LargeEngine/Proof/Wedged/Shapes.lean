import Refine.LargeEngine.Proof.Unwedged.Column
import Refine.LargeEngine.Proof.Supply.Draws
import Refine.LargeEngine.Proof.Supply.Pools
/-! Planes, lanes and lengths of what the wedge gives. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Wedge
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine Refine.SeedEngine.Proof
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open large_engine.text (Text)
open seed_engine (Abort)
open Calls Supply
open Gr (aget)
open Roots (set_same set_other sget vget vget' vmut vmut' bne_val eq_val)

theorem flatMap_le {α β : Type} (l : List α) (f : α → List β) {n : ℕ} (h : ∀ x ∈ l, (f x).length ≤ n) : (l.flatMap f).length ≤ l.length * n := by
  rw [List.length_flatMap]
  simpa using List.sum_le_card_nsmul (l.map fun x => (f x).length) n (by simpa using h)
theorem fold_shape {α : Type} (l : List α) (f : Grid → α → Grid) (h : ∀ g x, (f g x).planes = g.planes ∧ (f g x).count = g.count) (g : Grid) :
    (l.foldl f g).planes = g.planes ∧ (l.foldl f g).count = g.count := by
  induction l generalizing g with
  | nil => exact ⟨rfl, rfl⟩
  | cons x l ih => rw [List.foldl_cons, (ih _).1, (ih _).2]; exact h g x
theorem extend_shape (ρ : Ring) (x : Grid) (y : List (Pt ρ)) (nodes : ℕ) (spans : List (ℕ × ℕ × ℕ)) :
    (extend ρ x y nodes spans).1.planes = y.length / nodes * coords ρ ∧ (extend ρ x y nodes spans).1.count = x.count ∧
    (extend ρ x y nodes spans).2.planes = x.planes ∧ (extend ρ x y nodes spans).2.count = x.count := by
  refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp only [extend, times_count, rows_count]
  all_goals first | refine (fold_shape _ _ (fun g y => ?_) _).1 | refine (fold_shape _ _ (fun g y => ?_) _).2
  all_goals split <;> exact ⟨rfl, rfl⟩
theorem wide_le {ρ : Ring} (ne : ρ ≠ .Huge) : coords ρ * bitsOf ρ ≤ 512 := by cases ρ <;> simp_all [coords, bitsOf]
/-- The planes of up to n points, with all words of a dealer. -/
theorem list_le {p : Pool} (hp : p.Ok) (ne : p.ρ ≠ .Huge) {k : ℕ} (h : k ≤ p.t.n.val) :
    k * coords p.ρ * (p.words * bitsOf p.ρ) ≤ 2 ^ 10 * p.count + 2 ^ 21 := by
  have c := Nat.mul_le_mul (sized hp).all (wide_le ne)
  have d := Nat.mul_le_mul_right (coords p.ρ * p.groups * (coords p.ρ * bitsOf p.ρ)) h
  have e (k : ℕ) : k * coords p.ρ * (p.words * bitsOf p.ρ) = k * (coords p.ρ * p.groups * (coords p.ρ * bitsOf p.ρ)) := by unfold Pool.words; ring
  have f : p.t.n.val * coords p.ρ * p.groups * (coords p.ρ * bitsOf p.ρ) = p.t.n.val * (coords p.ρ * p.groups * (coords p.ρ * bitsOf p.ρ)) := by ring
  rw [e]; omega
theorem wedge_shape {p : Pool} {κ : Kind} {me : ℕ} {pile : Grid} {s : List Source} {y} (hp : p.Ok) (ne : p.ρ ≠ .Huge)
    (hs : s.length = (groupsOf p.t.n.val me).length) (h : p.wedge κ me pile s = some y) :
    y.1.planes = pile.planes ∧ y.1.count = pile.count ∧ (y.2.1.isSome ↔ p.Deals me) ∧
      (∀ g ∈ y.2.1, g.planes = slotsOf p.t κ * coords p.ρ ∧ g.count = p.words) ∧ y.2.2.1.length ≤ 2 ^ 10 * p.count + 2 ^ 21 ∧
      y.2.2.2.length = s.length := by
  simp only [Pool.wedge, Pool.wedgeRows, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, ⟨got, hg, rfl⟩, rfl⟩ := h
  have lg := (mapM_some hg).length_eq
  rw [List.length_zip, hs, min_self] at lg
  have pile' := fold_shape (p.blocks me).zipIdx
  split
  · refine ⟨(pile' _ (fun g b => ?_) _).1, (pile' _ (fun g b => ?_) _).2, by simpa, ?_, ?_, by simp [lg, hs]⟩
    · split <;> exact ⟨rfl, rfl⟩
    · split <;> exact ⟨rfl, rfl⟩
    · rintro g ⟨⟩
      refine ⟨rfl, (extend_shape ..).2.1.trans (pile' _ (fun g b => ?_) _).2⟩
      split <;> exact ⟨rfl, rfl⟩
    · refine (flatMap_le _ _ (n := p.words * bitsOf p.ρ) fun k hk => ?_).trans ?_
      · rw [planeText_length]
        refine Nat.mul_le_mul_right _ (listed_le (Nat.div_le_of_le_mul ?_))
        rw [mul_comm]; exact (List.mem_range.1 (List.mem_of_mem_drop hk)).le
      · exact (Nat.mul_le_mul_right _ (by simp)).trans (list_le hp ne (show perDeal p.t κ ≤ _ by unfold perDeal; omega))
  · refine ⟨(pile' _ (fun g b => ?_) _).1, (pile' _ (fun g b => ?_) _).2, by simpa, by simp, Nat.zero_le _, by simp [lg, hs]⟩
    all_goals split <;> exact ⟨rfl, rfl⟩
theorem aimed_shape (t : Terms) (ρ : Ring) (κ : Kind) (j : ℕ) (slots : Grid) (cover : Option (Grid × Grid)) :
    (aimed t ρ κ j slots cover).1.planes = (unknowns t ρ κ (if κ = .Gate then weightsOf t ρ j else [])).length ∧
      (aimed t ρ κ j slots cover).1.count = slots.count ∧
      (aimed t ρ κ j slots cover).2.length ≤ slotsOf t κ * coords ρ * (slots.count * bitsOf ρ) := by
  refine ⟨rfl, by cases cover <;> rfl, (flatMap_le _ _ fun r _ => ?_).trans (Nat.mul_le_mul_right _ ?_)⟩
  · rw [planeText_length]; cases cover <;> rfl
  · exact (List.length_filter_le ..).trans List.length_range.le
theorem takeWedge_shape {t : Terms} {ρ : Ring} {κ : Kind} {j words : ℕ} {l : Bits} {y} (h : takeWedge t ρ κ j words l = .ok y) :
    y.1.planes = (t.n.val + slotsOf t κ) * coords ρ ∧ y.1.count = words := by
  simp only [takeWedge, Bind.bind, Except.bind] at h
  split at h
  · cases h
  split at h <;> cases h
  exact ⟨rfl, rfl⟩

end Refine.LargeEngine.Proof.Wedge
