import Refine.LargeEngine.Proof.Supply.Kit
import Refine.LargeEngine.Proof.Lanes
/-! Draws of planes from lists of streams. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Supply
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Refine.LargeEngine.Calls

/-- The places of a stream between its planes. -/
theorem drawGrid_steps {ρ : Ring} {count : ℕ} {s : Source} : ∀ {k : ℕ} {y : Grid × Source}, drawGrid ρ k count s = some y →
    y.1.planes = k ∧ y.1.count = count ∧ (∀ i, k ≤ i → ∀ j, y.1.val i j = 0) ∧ ∃ S : ℕ → Source, S 0 = s ∧ S k = y.2 ∧
      ∀ i < k, ∃ v, drawPlane ρ (bitsOf ρ) count (S i) = some (v, S (i + 1)) ∧ ∀ j, y.1.val i j = (v.getD j 0 : ℕ) := by
  have key : ∀ (k : ℕ) (x : List (List ℕ) × Source), ((List.range k).foldlM (init := ([], s)) fun x _ =>
      (fun y => (x.1 ++ [y.1], y.2)) <$> drawPlane ρ (bitsOf ρ) count x.2) = some x → x.1.length = k ∧ ∃ S : ℕ → Source, S 0 = s ∧ S k = x.2 ∧
      ∀ i < k, drawPlane ρ (bitsOf ρ) count (S i) = some (x.1.getD i [], S (i + 1)) := by
    intro k
    induction k with
    | zero => rintro x ⟨⟩; exact ⟨rfl, fun _ => s, rfl, rfl, by simp⟩
    | succ k ih =>
      intro x h
      rw [List.range_succ, List.foldlM_append] at h
      obtain ⟨u, hu, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨l, S, h0, h1, h2⟩ := ih u hu
      simp only [List.foldlM_cons, List.foldlM_nil, bind_pure, Option.map_eq_map, Option.map_eq_some_iff] at h
      obtain ⟨w, hw, rfl⟩ := h
      refine ⟨by simp [l], fun i => if i ≤ k then S i else w.2, by simpa using h0, by simp, fun i hi => ?_⟩
      rcases Nat.lt_or_ge i k with c | c
      · simp only [if_pos c.le, if_pos (Nat.succ_le_of_lt c), h2 i c, List.getD_append _ _ _ _ (l ▸ c)]
      · obtain rfl : i = k := by omega
        subst l
        simp [h1, hw]
  intro k y h
  simp only [drawGrid, Option.map_eq_map, Option.map_eq_some_iff] at h
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨l, S, h0, h1, h2⟩ := key k x hx
  exact ⟨l, rfl, fun i hi j => by rw [ofLists_val, List.getD_eq_default _ _ (l ▸ hi : x.1.length ≤ i)]; rfl, S, h0, h1, fun i hi => ⟨_, h2 i hi, fun _ => rfl⟩⟩
theorem mapM_some {α β : Type} {f : α → Option β} : ∀ {l : List α} {r : List β}, l.mapM f = some r → List.Forall₂ (fun a b => f a = some b) l r
  | [], r, h => by cases h; exact .nil
  | a :: l, r, h => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨b, hb, m, hm, rfl⟩ := h
    exact .cons hb (mapM_some hm)
theorem drawEach_at {ρ : Ring} {planes count : ℕ → ℕ} {l : List Source} {r : List (Grid × Source)} (h : drawEach ρ planes count l = some r) :
    r.length = l.length ∧ ∀ i < l.length, drawGrid ρ (planes i) (count i) (l.getD i default) = some (drawnAt r i, (r.map (·.2)).getD i default) := by
  obtain ⟨e, h⟩ := List.forall₂_iff_get.1 (mapM_some h)
  rw [List.length_zipIdx] at e
  refine ⟨e.symm, fun i hi => ?_⟩
  have := h i (by simpa using hi) (by omega)
  simpa [drawnAt, List.getD_eq_getElem?_getD, hi, show i < r.length by omega] using this
/-- Streams at the places S. -/
def Taped (v : List mldsa.keccak.Stream) (n : ℕ) (S : ℕ → Source) : Prop := v.length = n ∧ ∀ i (h : i < v.length), From v[i] (S i)
theorem taped_iff {v : List mldsa.keccak.Stream} {l : List Source} : List.Forall₂ From v l ↔ Taped v l.length (l.getD · default) := by
  rw [List.forall₂_iff_get]
  refine and_congr_right fun e => ⟨fun h i hi => ?_, fun h i hi hi' => ?_⟩
  · simpa [List.getD_eq_getElem?_getD, show i < l.length by omega] using h i hi (by omega)
  · simpa [List.getD_eq_getElem?_getD, hi'] using h i hi
theorem Taped.congr {v n S S'} (h : Taped v n S) (e : ∀ i < n, S i = S' i) : Taped v n S' := ⟨h.1, fun i hi => e i (h.1 ▸ hi) ▸ h.2 i hi⟩
theorem Taped.set {v n S} (h : Taped v n S) (i : ℕ) {x s} (hx : From x s) : Taped (v.set i x) n (Function.update S i s) := by
  refine ⟨by simpa using h.1, fun j hj => ?_⟩
  rw [List.getElem_set, Function.update_apply]
  split
  · rwa [if_pos (by omega)]
  · rw [if_neg (by omega)]; exact h.2 j _
/-- A stream is lent and given back. -/
theorem lend {v : alloc.vec.Vec mldsa.keccak.Stream} {n S} (h : Taped v.val n S) (i : Usize) (hi : i.val < n) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice _) v i ⦃ x back =>
      From x (S i.val) ∧ ∀ y s, From y s → Taped (back y).val n (Function.update S i.val s) ⦄ := by
  have := h.1
  step as ⟨x, back, hx, hb⟩
  exact ⟨hx ▸ h.2 _ _, fun y s hy => by rw [hb]; simpa using h.set i.val hy⟩
theorem lend_slice {v : Slice mldsa.keccak.Stream} {n S} (h : Taped v.val n S) (i : Usize) (hi : i.val < n) :
    Slice.index_mut_usize v i ⦃ x back => From x (S i.val) ∧ ∀ y s, From y s → Taped (back y).val n (Function.update S i.val s) ⦄ := by
  have := h.1
  step as ⟨x, back, hx, hb⟩
  exact ⟨hx ▸ h.2 _ _, fun y s hy => by rw [hb]; simpa using h.set i.val hy⟩

end Refine.LargeEngine.Proof.Supply
