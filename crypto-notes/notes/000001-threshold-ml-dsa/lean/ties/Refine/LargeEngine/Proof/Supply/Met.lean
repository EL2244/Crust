import Refine.LargeEngine.Proof.Supply.Draws
import Refine.LargeEngine.Proof.Informs
import Refine.LargeEngine.Proof.Copies
import Refine.LargeEngine.Statement.Supplies
/-! The premises on streams and pools can be met. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls

/-- Draws in the ring ρ have a value on the tape of s. -/
def Wet (ρ : Ring) (s : Source) : Prop := ρ = .Q → Rich s
theorem many_some {τ : Tape} (h : ∀ i, (belowQ τ i).isSome) : ∀ n i, (manyBelowQ τ n i).isSome
  | 0, _ => rfl
  | n + 1, i => by
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (h i)
    simpa [manyBelowQ, e] using many_some h n a.2
theorem plane_some {ρ : Ring} {s : Source} (h : Wet ρ s) (bits count : ℕ) : ∃ y, drawPlane ρ bits count s = some y ∧ y.2.1 = s.1 := by
  cases ρ
  case Q =>
    obtain ⟨a, e⟩ := Option.isSome_iff_exists.1 (many_some (h rfl) count s.2)
    exact ⟨_, by simp only [drawPlane, e]; rfl, rfl⟩
  all_goals exact ⟨_, rfl, rfl⟩
theorem fold_some {α β : Type} {τ : Tape} (f : α × Source → β → Option (α × Source)) (h : ∀ x b, x.2.1 = τ → ∃ y, f x b = some y ∧ y.2.1 = τ) :
    ∀ (l : List β) (x : α × Source), x.2.1 = τ → ∃ y, l.foldlM f x = some y ∧ y.2.1 = τ
  | [], x, e => ⟨x, rfl, e⟩
  | b :: l, x, e => by
    obtain ⟨y, hy, e'⟩ := h x b e
    simpa [hy] using fold_some f h l y e'
theorem wet_of {ρ : Ring} {s s' : Source} (h : Wet ρ s) (e : s'.1 = s.1) : Wet ρ s' := fun c i => e ▸ h c i
theorem grid_some {ρ : Ring} {s : Source} (h : Wet ρ s) (planes count : ℕ) : ∃ y, drawGrid ρ planes count s = some y ∧ Wet ρ y.2 := by
  obtain ⟨y, hy, e⟩ := fold_some (τ := s.1) (fun (x : List (List ℕ) × Source) (_ : ℕ) =>
    (fun y => (x.1 ++ [y.1], y.2)) <$> drawPlane ρ (bitsOf ρ) count x.2) (fun x _ e => by
      obtain ⟨y, hy, e'⟩ := plane_some (wet_of h e) (bitsOf ρ) count
      exact ⟨_, by rw [hy]; rfl, e'.trans e⟩) (List.range planes) ([], s) rfl
  exact ⟨_, by rw [drawGrid, hy]; rfl, wet_of h e⟩
theorem map_some {α β : Type} {f : α → Option β} {P : β → Prop} : ∀ {l : List α}, (∀ a ∈ l, ∃ b, f a = some b ∧ P b) →
    ∃ r, l.mapM f = some r ∧ ∀ b ∈ r, P b
  | [], _ => ⟨[], rfl, by simp⟩
  | a :: l, h => by
    obtain ⟨b, hb, pb⟩ := h a (by simp)
    obtain ⟨r, hr, pr⟩ := map_some (l := l) fun a ha => h a (by simp [ha])
    exact ⟨b :: r, by simp [hb, hr], by simpa using ⟨pb, pr⟩⟩
theorem each_some {ρ : Ring} {l : List Source} (h : ∀ s ∈ l, Wet ρ s) (planes count : ℕ → ℕ) :
    ∃ r, drawEach ρ planes count l = some r ∧ ∀ s ∈ r.map (·.2), Wet ρ s := by
  obtain ⟨r, e, h⟩ := map_some (l := l.zipIdx) (P := fun y : Grid × Source => Wet ρ y.2) fun x hx =>
    grid_some (h _ (List.fst_mem_of_mem_zipIdx hx)) (planes x.2) (count x.2)
  exact ⟨r, e, by simpa using fun a b c => h (b, a) c⟩
variable {p : Pool} {me : ℕ}
theorem read_some {s : Taps} (h : ∀ x ∈ s.out ++ s.inn, Wet p.ρ x) : ∃ y, p.read me s = some y ∧ ∀ x ∈ y.2.2.out ++ y.2.2.inn, Wet p.ρ x := by
  obtain ⟨a, ea, ha⟩ := each_some (fun x hx => h x (List.mem_append_left _ hx)) (fun _ => if p.Deals me then coords p.ρ else 0) fun _ => p.words
  obtain ⟨b, eb, hb⟩ := each_some (fun x hx => h x (List.mem_append_right _ hx)) (fun l => if l ≠ me ∧ p.Deals l then coords p.ρ else 0) fun _ => p.words
  exact ⟨_, by simp only [Pool.read, ea, eb]; rfl, fun x hx => (List.mem_append.1 hx).elim (ha x) (hb x)⟩
theorem zero_some (values : Grid) (s : Taps) : (p.zeroCover me values s).isSome := by
  obtain ⟨y, e, -⟩ := read_some (p := { p with ρ := .Bit }) (me := me) (s := s) fun _ _ c => by cases c
  simp [Pool.zeroCover, e]
theorem wedge_some (κ : Kind) (pile : Grid) {s : List Source} (h : ∀ x ∈ s, Wet p.ρ x) : (p.wedge κ me pile s).isSome := by
  have (n : ℕ) := map_some (l := (groupsOf p.t.n.val me).zip s) (f := fun x => p.drawTrio n x.1 x.2) (P := fun _ => True) fun x hx => by
    obtain ⟨y, e, -⟩ := fold_some (τ := x.2.1) (fun (z : List (List ℕ) × Source) (j : ℕ) => if p.Deals j then
      (fun y => (z.1 ++ [y.1], y.2)) <$> drawPlane p.ρ (bitsOf p.ρ) n z.2 else some (z.1 ++ [[]], z.2)) (fun z j e => by
        split
        · obtain ⟨y, hy, e'⟩ := plane_some (wet_of (h _ (List.of_mem_zip hx).2) e) (bitsOf p.ρ) n
          exact ⟨_, by rw [hy]; rfl, e'.trans e⟩
        · exact ⟨_, rfl, e⟩) x.1 ([], x.2) rfl
    exact ⟨y, e, trivial⟩
  obtain ⟨r, e, -⟩ := this (coords p.ρ * upTo p.words (perDeal p.t κ))
  simp [Pool.wedge, Pool.wedgeRows, e]
theorem deal_some (code : Code) {s : Taps} (h : ∀ x ∈ s.out ++ s.inn ++ s.trio, Wet p.ρ x) :
    (p.onPairs me code s).isSome ∧ (p.onGroups me code s).isSome := by
  have h₁ : ∀ x ∈ s.out ++ s.inn, Wet p.ρ x := fun x hx => h x (List.mem_append_left _ hx)
  obtain ⟨x, ex, hx⟩ := read_some (me := me) h₁
  obtain ⟨c, ec, -⟩ := read_some (me := me) hx
  obtain ⟨w, ew⟩ := Option.isSome_iff_exists.1 (wedge_some (me := me) (kindOf code) (p.empty (coords p.ρ)) fun x hx => h x (List.mem_append_right _ hx))
  obtain ⟨d, ed, -⟩ := read_some (me := me) (s := { s with trio := w.2.2.2 }) h₁
  simp only [Pool.onPairs, Pool.onGroups, ex, ew, Option.bind_eq_bind, Option.bind_some]
  cases code <;> simp [ec, ed, Option.isSome_bind, zero_some]
theorem supplyMet_holds : SupplyMet := by
  refine ⟨fun t me s ρ h => ⟨fun code count first e _ => ?_, fun shape runs values => ?_⟩, fun i => ?_, fun t ht => ?_⟩
  · have := deal_some (p := ⟨t, ringOf code, count, first⟩) (me := me) code (s := s) fun x hx c => h (e ▸ c) x hx
    unfold deal
    dsimp only
    split
    exacts [this.2, this.1]
  · obtain ⟨a, ea, -⟩ := each_some (ρ := ρ) (l := s.out) (fun x hx c => h c x (by simp [hx])) (fun l => if l = me then 0 else coords ρ)
      fun _ => (runs.getD me ([], 0)).2
    obtain ⟨b, eb, -⟩ := each_some (ρ := ρ) (l := s.inn) (fun x hx c => h c x (by simp [hx])) (fun l => if l = me then 0 else coords ρ)
      fun l => (runs.getD l ([], 0)).2
    simp only [choose, ea, eb]; rfl
  · rw [belowQ, dif_pos ⟨0, by simp [triple, Mldsa.read, number, q, Nat.ofDigits]⟩]; rfl
  · have v := termsMet_holds t (.inl ht)
    obtain ⟨n, f, s, -⟩ := ht
    refine ⟨⟨v, by simp, by simp, by simp [n]⟩, informs_holds t v, ?_⟩
    simp [Serves, Wedges, perDeal, degreeIn, slotsOf, Single, Pool.words, Pool.groups, Pool.Deals, Pool.rank, Pool.dealers, dealersOf, groupCount,
      upTo, coords, n, f, s]

end Refine.LargeEngine.Proof.Supply
