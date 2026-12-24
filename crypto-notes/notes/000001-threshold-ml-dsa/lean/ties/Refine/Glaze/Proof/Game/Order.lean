import Refine.Glaze.Statement.GameParts
import Mathlib.Data.List.MinMax
/-! # Least and largest entries of lists -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical
open Common (Bytes Fq q Prog Two Out Dig Pad Pair call sample each)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting
variable {α β : Type}

theorem argAux_map (φ : α → β) (r : α → α → Prop) (s : β → β → Prop) [DecidableRel r] [DecidableRel s] (h : ∀ a b, r a b ↔ s (φ a) (φ b))
    (l : List α) (o : Option α) : (l.map φ).foldl (List.argAux s) (o.map φ) = (l.foldl (List.argAux r) o).map φ := by
  induction l generalizing o with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, ← ih]
    congr 1
    cases o with
    | none => rfl
    | some c => simp only [List.argAux, Option.map_some, ← h]; split <;> rfl
theorem argmin_map {γ δ : Type} [LinearOrder γ] [LinearOrder δ] (φ : α → β) (f : α → γ) (g : β → δ)
    (h : ∀ a b, f a < f b ↔ g (φ a) < g (φ b)) (l : List α) : (l.map φ).argmin g = (l.argmin f).map φ := argAux_map φ _ _ h l none
theorem argmax_map (φ : α → β) (g : β → ℤ) (l : List α) : (l.map φ).argmax g = (l.argmax (g ∘ φ)).map φ :=
  argAux_map φ _ _ (fun _ _ => .rfl) l none
/-- In a rising list, the first largest entry is the least one. -/
theorem argmax_rising {n : ℕ} {f : Fin n → ℤ} {l : List (Fin n)} (hl : l.Pairwise (· < ·)) {m} (hm : m ∈ l) (h1 : ∀ a ∈ l, f a ≤ f m)
    (h2 : ∀ a ∈ l, f m ≤ f a → m ≤ a) : l.argmax f = some m := by
  refine List.argmax_eq_some_iff.2 ⟨hm, h1, fun a ha e => not_lt.1 fun c => ?_⟩
  have := List.pairwise_iff_getElem.1 hl _ _ (List.idxOf_lt_length_of_mem ha) (List.idxOf_lt_length_of_mem hm) c
  rw [List.getElem_idxOf, List.getElem_idxOf] at this
  exact absurd (h2 a ha e) (not_le.2 this)
/-- Entry i of the sorted list is the first largest among those that do not come before it. -/
theorem argmax_sorted {n : ℕ} (f : Fin n → ℤ) (s : List (Fin n)) (hs : s = (List.finRange n).insertionSort fun i j => f j ≤ f i)
    (i : ℕ) (hi : i < s.length) : ((List.finRange n).filter (· ∉ s.take i)).argmax f = some s[i] := by
  have : Std.Total fun i j => f j ≤ f i := ⟨fun _ _ => le_total _ _⟩
  have : IsTrans _ fun i j => f j ≤ f i := ⟨fun _ _ _ a b => b.trans a⟩
  have perm : s.Perm (List.finRange n) := hs ▸ List.perm_insertionSort _ _
  have nd : s.Nodup := perm.nodup_iff.2 (List.nodup_finRange _)
  have sorted : s.Pairwise fun i j => f j ≤ f i := hs ▸ List.pairwise_insertionSort _ _
  have late : ∀ a ∈ (List.finRange n).filter (· ∉ s.take i), ∃ j, ∃ hj : j < s.length, i ≤ j ∧ a = s[j] := fun a ha => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (perm.mem_iff.2 (List.mem_finRange a))
    refine ⟨j, hj, not_lt.1 fun c => ?_, rfl⟩
    exact of_decide_eq_true (List.mem_filter.1 ha).2 (List.mem_take_iff_getElem.2 ⟨j, by omega, rfl⟩)
  refine argmax_rising ((List.pairwise_lt_finRange n).filter _) (List.mem_filter.2 ⟨List.mem_finRange _, decide_eq_true fun c => ?_⟩)
    (fun a ha => ?_) fun a ha e => not_lt.1 fun c => ?_
  · obtain ⟨j, hj, e⟩ := List.mem_take_iff_getElem.1 c
    have := (List.Nodup.getElem_inj_iff nd).1 e
    omega
  · obtain ⟨j, hj, le, rfl⟩ := late a ha
    rcases le.eq_or_lt with rfl | lt
    · rfl
    · exact List.pairwise_iff_getElem.1 sorted _ _ hi hj lt
  · obtain ⟨j, hj, le, rfl⟩ := late a ha
    have sub : [s[j], s[i]].Sublist (List.finRange n) := List.sublist_of_subperm_of_pairwise (r := (· < ·))
      (List.subperm_of_subset (by simp [c.ne]) fun x _ => List.mem_finRange x) (by simp [c]) (List.pairwise_lt_finRange n)
    have sub' : [s[j], s[i]].Sublist s := by
      have := List.pair_sublist_insertionSort (r := fun i j => f j ≤ f i) e sub
      rwa [← hs] at this
    have idx : s.Pairwise fun a b => s.idxOf a < s.idxOf b := List.pairwise_iff_getElem.2 fun a b ha hb lt => by
      rwa [nd.idxOf_getElem, nd.idxOf_getElem]
    have := List.pairwise_pair.1 (idx.sublist sub')
    rw [nd.idxOf_getElem, nd.idxOf_getElem] at this
    omega
/-- A place of the flat vector, as row and column. -/
def place {m : ℕ} (x : Fin (m * 256)) : ℕ × ℕ := (x.val / 256, x.val % 256)
theorem place_inj {m : ℕ} {x y : Fin (m * 256)} (h : place x = place y) : x = y := by
  simp only [place, Prod.mk.injEq] at h
  exact Fin.ext (by omega)
theorem grid_eq (m : ℕ) : Steering.grid m 256 = (List.finRange (m * 256)).map place := by
  rw [← List.ofFn_eq_map, List.ofFn_mul, Steering.grid, ← List.map_coe_finRange_eq_range (n := m), List.flatMap_map,
    List.ofFn_eq_map,
    ← List.flatMap_def]
  refine List.flatMap_congr fun i _ => ?_
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  refine List.map_congr_left fun j _ => ?_
  have := j.isLt
  simp only [place, Function.comp, Prod.mk.injEq]
  omega
theorem sum_grid (m : ℕ) (f : ℕ → ℕ → ℤ) :
    ∑ k ∈ Finset.range m, ∑ i ∈ Finset.range 256, f k i = ∑ x : Fin (m * 256), f (x.val / 256) (x.val % 256) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range fun k => ∑ i ∈ Finset.range 256, f k i]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  have := i.isLt
  simp only [finProdFinEquiv_apply_val]
  congr 1 <;> omega

end Refine.Glaze.Play
