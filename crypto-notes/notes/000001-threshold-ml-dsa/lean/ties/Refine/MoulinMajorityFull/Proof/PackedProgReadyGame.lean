import Refine.MoulinMajorityFull.Proof.PackedProgIs
import MoulinMajority.Proof.Packed.ShapeCoins
import MoulinMajority.Proof.Packed.ShapeCount
open MoulinMajority MoulinMajority.Packed
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical MoulinMajority
variable {G : Setup} {t : MoulinMajority.Task G}

def valuesTo (t : MoulinMajority.Task G) (n : ℕ) : List (ℕ × ℕ) :=
  (List.range' 3 (n - 3)).flatMap fun e => (List.range (openedIn t e)).map (e, ·)
def noClaim : SlotRelation := ⟨[], 0, 0⟩
def checkAt (t : MoulinMajority.Task G) (γ : ℕ → Broadcast G) (e j : ℕ) : List SlotRelation :=
  if e = 3 then [⟨[(plainValue t j - given t false 3 j, plainValue t j + given t false 3 j)], 0, 0⟩,
    ⟨[(given t false 3 (roots t + j), given t false 3 j)], -1, 0⟩]
  else [(checkedAt t γ e)[j]?.getD noClaim]

theorem roundsTo_eq (r : Broadcast G) (n : ℕ) :
    roundsTo t r n = (valuesTo t n).map fun x => (kindAt t r x.1 x.2, coverOf t r x.1 x.2) := by
  unfold roundsTo opensIn valuesTo
  simp [List.map_flatMap, Function.comp_def]

theorem sum_range' (f : ℕ → ℕ) : ∀ m k, ((List.range' m k).map f).sum = ∑ i ∈ Finset.range k, f (m + i)
  | m, 0 => by simp
  | m, k + 1 => by
    rw [List.range'_succ, List.map_cons, List.sum_cons, sum_range' f (m + 1) k, Finset.sum_range_succ']
    simp only [Nat.add_zero]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc, Nat.add_comm 1 i]

theorem placesTo_eq (n : ℕ) : placesTo t n = (valuesTo t n).length := by
  simp only [placesTo, valuesTo, List.length_flatMap, List.length_map, List.length_range]
  rw [Finset.sum_Ico_eq_sum_range, sum_range']

theorem map_by_place {α β : Type} (l : List α) (d : α) (f : α → β) : l.map f = (List.range l.length).map fun j => f (l[j]?.getD d) := by
  apply List.ext_getElem
  · simp
  · intro i p _; simp [List.getElem?_eq_getElem (by simpa using p)]
theorem flatMap_single {α β : Type} (l : List α) (g : α → β) : (l.flatMap fun j => [g j]) = l.map g := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem showsTo_eq (ht : Ok t) (r : Broadcast G) {n : ℕ} (hn : n ≤ 12) {β : Type} (f : SlotRelation → β) :
    (List.range' 3 (n - 3)).flatMap (fun e => (showsAt t r e).map f) =
      (valuesTo t n).map fun x => f ((showsAt t r x.1)[x.2]?.getD noClaim) := by
  unfold valuesTo
  rw [List.map_flatMap]
  refine List.flatMap_congr fun e he => ?_
  rw [List.mem_range'_1] at he
  rw [map_by_place _ noClaim, shows_len ht.facts coins_prof r (by simp; omega), List.map_map]
  rfl

theorem checked_eq (ht : Ok t) (γ : ℕ → Broadcast G) :
    checked t γ = (valuesTo t 12).flatMap fun x => checkAt t γ x.1 x.2 := by
  unfold checked valuesTo
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun e he => ?_
  rw [List.mem_range'_1] at he
  rw [List.flatMap_map]
  by_cases h3 : e = 3
  · subst h3
    simp [checkedAt, checkAt, openedIn, Packed.ahead, zeroed]
  · have hl := checked_len ht.facts coins_prof γ (n := e) (by simp; omega)
    have hm : checkedAt t γ e = (List.range (openedIn t e)).map fun j => (checkedAt t γ e)[j]?.getD noClaim := by
      conv_lhs => rw [← List.map_id (checkedAt t γ e)]
      rw [map_by_place _ noClaim id, hl]; rfl
    conv_lhs => rw [hm]
    simp only [checkAt, h3, if_false]
    rw [flatMap_single]

theorem find_range' (P : ℕ → Bool) : ∀ (m k e : ℕ), m ≤ e → e < m + k → P e = true → (∀ e', m ≤ e' → e' < e → P e' = false) →
    (List.range' m k).find? P = some e
  | _, 0, _, h1, h2, _, _ => by omega
  | m, k + 1, e, h1, h2, hP, hn => by
    rw [List.range'_succ, List.find?_cons]
    by_cases hm : e = m
    · subst hm; simp [hP]
    · rw [hn m le_rfl (by omega)]
      exact find_range' P (m + 1) k e (by omega) (by omega) hP fun e' a b => hn e' (by omega) b

theorem placesTo_succ {e : ℕ} (h : 3 ≤ e) : placesTo t (e + 1) = placesTo t e + openedIn t e := by
  simp only [placesTo]; rw [Finset.sum_Ico_succ_top h]
theorem placesTo_mono {a b : ℕ} (h : a ≤ b) : placesTo t a ≤ placesTo t b :=
  Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right h)

theorem roundAt_eq {e j : ℕ} (h3 : 3 ≤ e) (h11 : e ≤ 11) (hj : j < openedIn t e) :
    roundAt t (placesTo t e + j) = (e, j) := by
  unfold roundAt
  rw [find_range' _ 3 9 e h3 (by omega) (by simp [placesTo_succ h3]; omega)]
  · simp
  · intro e' h1 h2
    have := placesTo_mono (t := t) (show e' + 1 ≤ e by omega)
    simp; omega

theorem valuesTo_get {e j : ℕ} (h3 : 3 ≤ e) (h11 : e ≤ 11) (hj : j < openedIn t e) :
    (valuesTo t 12)[placesTo t e + j]? = some (e, j) := by
  have hs : List.range' 3 (12 - 3) = List.range' 3 (e - 3) ++ [e] ++ List.range' (e + 1) (11 - e) := by
    interval_cases e <;> rfl
  have hv : valuesTo t 12 = valuesTo t e ++ ((List.range (openedIn t e)).map (e, ·) ++
      (List.range' (e + 1) (11 - e)).flatMap fun e => (List.range (openedIn t e)).map (e, ·)) := by
    unfold valuesTo; rw [hs]; simp [List.flatMap_append]
  rw [hv, placesTo_eq, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa using hj)]
  simp [hj]

end Refine.MoulinMajorityFull.Packed
