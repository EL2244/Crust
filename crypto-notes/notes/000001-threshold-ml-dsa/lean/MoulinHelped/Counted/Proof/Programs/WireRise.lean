import MoulinHelped.Counted.Proof.Programs.WireCut
import MoulinHelped.Counted.Proof.Programs.WireLong
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 20000
set_option synthInstance.maxHeartbeats 100000
set_option linter.unusedVariables false
namespace MoulinHelped.Counted.Programs.Wire
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
variable {G : Setup} {k : Kit G} {E : Library} {X Y : Type} {v w : Val} {c c' c'' : Code} {a b i m m' m'' β π : ℕ} {l : Link G}

def spotsOf (y : Bytes) : Finset ℕ := (y.tail.map (·.val)).toFinset
def rises (y : Bytes) : Prop := y = counted ((spotsOf y).sort (· ≤ ·))
theorem zip_rising : ∀ l : List ℕ, (∀ z ∈ l.zip (l.drop 1), z.1 < z.2) ↔ l.Pairwise (· < ·)
  | [] | [_] => by simp
  | a :: b :: l => by
    have := zip_rising (b :: l)
    rw [← List.isChain_iff_pairwise] at this ⊢
    simp only [List.drop_succ_cons, List.drop_zero, List.zip_cons_cons, List.forall_mem_cons, List.isChain_cons_cons] at this ⊢
    exact and_congr_right fun _ => this
theorem vals_le1 : ∀ l : List ℕ, (∀ x ∈ l, x < 256) → (l.flatMap (le 1)).map (·.val) = l
  | [], _ => rfl
  | x :: l, h => by
    rw [List.flatMap_cons, List.map_append, vals_le1 l fun y m => h y (by simp [m])]
    simp [le, Nat.mod_eq_of_lt (h x (by simp))]
theorem rises_sort {y : Bytes} (h : rises y) : (spotsOf y).sort (· ≤ ·) = y.tail.map (·.val) := by
  have e : y.tail = ((spotsOf y).sort (· ≤ ·)).flatMap (le 1) := congrArg List.tail h
  rw [e, vals_le1 _ fun x m => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ((mem_sort _).1 m)); exact z.isLt]
theorem rises_short {y : Bytes} (h : rises y) : y.length ≤ 257 := by
  have e := congrArg List.length (rises_sort h)
  have : #(spotsOf y) ≤ 256 := by
    simpa using card_le_card (show spotsOf y ⊆ range 256 from fun x m => by
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 m); exact mem_range.2 z.isLt)
  simp only [length_sort, List.length_map, List.length_tail] at e; omega
theorem rises_iff (y : Bytes) : rises y ↔ y = le 1 (y.drop 1).length ++ y.drop 1 ∧
    ∀ z ∈ ((y.drop 1).map (·.val)).zip (((y.drop 1).map (·.val)).drop 1), z.1 < z.2 := by
  rw [zip_rising, List.drop_one, ← counted_val]
  refine ⟨fun h => ⟨by rw [← rises_sort h]; exact h, by rw [← rises_sort h]; exact (sortedLT_sort _).pairwise⟩, fun ⟨h, e⟩ => ?_⟩
  rw [rises, spotsOf, (List.toFinset_sort _ (e.imp ne_of_lt)).2 (e.imp le_of_lt)]; exact h
theorem evCells {y : Bytes} (h : Ev E v y (sized a) c m) (e : y.length ≤ 256) :
    Ev E v (y.map (·.val)) (many (sized 9) 256) (.comp cells_made.code c) (m + 2 ^ 28) :=
  (((evShort (b := 2050) h (by omega)).comp fun u p => cells_made.spec E _ _ u (by decide) p).as fun _ p => p.1.le (by simpa using e)).le (by omega)
theorem rises_made : Made (2 ^ 13 + 2 ^ 11) fun g => ∀ E a (y : Bytes) w, a < 2 ^ 257 → sized a y w → Ev E w (rises y) (sized 2) g (2 * a + 2 ^ 29 + 2 ^ 20) := by
  apply Exists.intro; refine ⟨fun E a y w ha h => ?_, ?_⟩
  · have : Has _ y w := ⟨h⟩
    have := wd_small ha
    apply Ev.le
    · apply (Ev.wantCode (e := y.length ≤ 257)).branch (fun _ => test_zero)
      · intro e
        have Y := evShort (b := 2058) (ev_id (E := E) h) (by omega)
        have D := evShort (b := 2050) (inferInstance : Ev E w (y.drop 1) _ _ _) (by rw [List.length_drop]; omega)
        have C := evCells D (by rw [List.length_drop]; omega)
        exact Ev.test Ev.wantCode (rises_iff y).symm
      · exact fun e => ⟨num 0, 1, (rfl : run E (.num 0) _ = _), ⟨by simp [code, mt rises_short e], by decide⟩, le_rfl⟩
    · simp only [show wd 2058 = 13 ∧ wd 2050 = 13 ∧ wd 10 = 5 ∧ wd 257 = 10 by decide +kernel, sizes]; omega
  · exact Sized.out.trans (by decide +kernel)
theorem evRises [L : Lends E G k β π] {y : Bytes} (h : Ev E v y (sized β) c m) :
    Ev E v (rises y) (sized 2) (.comp rises_made.code c) (m + (2 * β + 2 ^ 29 + 2 ^ 20) + 1) := h.comp fun u => rises_made.spec E β y u L.large.2.2
theorem spots_size {y : Bytes} (g : rises y) : (code (spotsOf y)).size ≤ 2600 := by
  have := rises_short g
  change (code ((spotsOf y).sort (· ≤ ·))).size ≤ _
  rw [rises_sort g]
  exact (list_size (b := 9) fun x m => by obtain ⟨z, -, rfl⟩ := List.mem_map.1 m; exact size_le_of_lt (d := 8) z.isLt).trans (by simp; omega)
theorem evSpots {y : Bytes} (g : rises y) (h : Ev E v (y.drop 1) (sized a) c m) :
    Ev E v (spotsOf y) (sized 2600) (.comp cells_made.code c) (m + 2 ^ 28) :=
  (evCells h (by have := rises_short g; rw [List.length_drop]; omega)).as fun _ p =>
    have e : _ = code (spotsOf y) := (code_of_many p).1.trans (by rw [List.drop_one, ← rises_sort g]; rfl)
    ⟨e, e ▸ spots_size g⟩
end MoulinHelped.Counted.Programs.Wire
