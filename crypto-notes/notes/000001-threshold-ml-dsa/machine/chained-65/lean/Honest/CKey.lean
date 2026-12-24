import Honest.CGen
/-! The law of the key. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical Skel
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
open E2E.PE
namespace CK
def kept (B : Nat → Bool) : List Nat := (List.range 7800).filter fun j => !(B (2 * j) && B (2 * j + 1))
def pat (B : Nat → Bool) (j : Nat) : Fin 3 := if B (2 * j) then 2 else if B (2 * j + 1) then 0 else 1
def On (B : Nat → Bool) (j : Nat) : Prop := j ∈ kept B ∧ (kept B).idxOf j < 5632
instance (B : Nat → Bool) (j : Nat) : Decidable (On B j) := by unfold On; infer_instance
def turn (r : Nat → Fin 3) (B : Nat → Bool) (m : Nat) : Bool :=
  if On B (m / 2) then (if m % 2 = 0 then decide (pat B (m / 2) + r ((kept B).idxOf (m / 2)) = 2)
    else decide (pat B (m / 2) + r ((kept B).idxOf (m / 2)) = 0)) else B m
variable (r : Nat → Fin 3) (B : Nat → Bool)
theorem turn0 (j : Nat) : turn r B (2 * j) = if On B j then decide (pat B j + r ((kept B).idxOf j) = 2) else B (2 * j) := by
  unfold turn; rw [show 2 * j / 2 = j by omega, if_pos (show 2 * j % 2 = 0 by omega)]
theorem turn1 (j : Nat) : turn r B (2 * j + 1) = if On B j then decide (pat B j + r ((kept B).idxOf j) = 0) else B (2 * j + 1) := by
  unfold turn; rw [show (2 * j + 1) / 2 = j by omega, if_neg (show ¬ (2 * j + 1) % 2 = 0 by omega)]
theorem mem_kept {j : Nat} : j ∈ kept B ↔ j < 7800 ∧ (!(B (2 * j) && B (2 * j + 1))) = true := by
  unfold kept; rw [List.mem_filter, List.mem_range]
theorem kept_turn : kept (turn r B) = kept B := by
  unfold kept
  refine List.filter_congr fun j _ => ?_
  rw [turn0, turn1]
  by_cases c : On B j
  · rw [if_pos c, if_pos c, ((mem_kept B).1 c.1).2]
    generalize pat B j + r ((kept B).idxOf j) = t
    revert t; decide
  · rw [if_neg c, if_neg c]
theorem on_turn (j : Nat) : On (turn r B) j ↔ On B j := by unfold On; rw [kept_turn]
theorem pat_turn {j : Nat} (c : On B j) : pat (turn r B) j = pat B j + r ((kept B).idxOf j) := by
  have e : ∀ t : Fin 3, (if decide (t = 2) = true then (2 : Fin 3) else if decide (t = 0) = true then 0 else 1) = t := by decide
  conv => lhs; unfold pat
  rw [turn0, turn1, if_pos c, if_pos c, e]
theorem turn_turn (r' : Nat → Fin 3) (h : ∀ n, r n + r' n = 0) : turn r' (turn r B) = B := funext fun m => by
  have key : ∀ j, On B j → pat (turn r B) j + r' ((kept (turn r B)).idxOf j) = pat B j := fun j c => by
    rw [pat_turn r B c, kept_turn]
    exact (by decide : ∀ x y z : Fin 3, y + z = 0 → x + y + z = x) _ _ _ (h _)
  obtain ⟨j, rfl | rfl⟩ : ∃ j, m = 2 * j ∨ m = 2 * j + 1 := ⟨m / 2, by omega⟩
  · rw [turn0]
    by_cases c : On B j
    · rw [if_pos ((on_turn r B j).2 c), key j c]
      unfold pat; cases B (2 * j) <;> cases B (2 * j + 1) <;> decide
    · rw [if_neg fun x => c ((on_turn r B j).1 x), turn0, if_neg c]
  · rw [turn1]
    by_cases c : On B j
    · have k := ((mem_kept B).1 c.1).2
      rw [if_pos ((on_turn r B j).2 c), key j c]
      unfold pat; revert k; cases B (2 * j) <;> cases B (2 * j + 1) <;> decide
    · rw [if_neg fun x => c ((on_turn r B j).1 x), turn1, if_neg c]
theorem nth {n : Nat} (hn : n < (kept B).length) : (kept B).getD n 0 ∈ kept B ∧ (kept B).idxOf ((kept B).getD n 0) = n := by
  have nd : (kept B).Nodup := List.nodup_range.filter _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
  exact ⟨List.getElem_mem hn, nd.idxOf_getElem n hn⟩
def lift (r : Fin 5632 → Fin 3) (b : Fin 18728 → Bool) : Fin 18728 → Bool := fun m => turn (ofFin r 0) (ofFin b false) m
theorem of_lift (r : Fin 5632 → Fin 3) (b : Fin 18728 → Bool) : ofFin (lift r b) false = turn (ofFin r 0) (ofFin b false) := funext fun m => by
  by_cases c : m < 18728
  · exact dif_pos c
  · have : ¬ On (ofFin b false) (m / 2) := fun x => by have := ((mem_kept _).1 x.1).1; omega
    unfold turn; rw [if_neg this]; unfold ofFin; rw [dif_neg c, dif_neg c]
theorem lift_lift (r r' : Fin 5632 → Fin 3) (h : ∀ n, r n + r' n = 0) (b : Fin 18728 → Bool) : lift r' (lift r b) = b := funext fun m => by
  show turn (ofFin r' 0) (ofFin (lift r b) false) m = b m
  rw [of_lift, turn_turn _ _ _ fun n => by unfold ofFin; split; exact h _; rfl]
  exact dif_pos m.isLt
def trits (b : Fin 18728 → Bool) (n : Fin 5632) : Fin 3 := pat (ofFin b false) ((kept (ofFin b false)).getD n 0)
theorem trits_le (G : (Fin 5632 → Fin 3) → Rat) (hG : ∀ x, 0 ≤ G x) :
    (unifT (Fin 18728 → Bool)).E (fun b => if 5632 ≤ (kept (ofFin b false)).length then G (trits b) else 0) ≤ (unifT (Fin 5632 → Fin 3)).E G := by
  haveI : Nonempty (Fin 18728 → Bool) := ⟨fun _ => false⟩
  haveI : Nonempty (Fin 5632 → Fin 3) := ⟨fun _ => 0⟩
  have a1 : ∀ x : Fin 3, x + -x = 0 := by decide
  have a2 : ∀ x : Fin 3, -x + x = 0 := by decide
  have a3 : ∀ x y : Fin 3, x + y - x = y := by decide
  have a4 : ∀ x y : Fin 3, x + (y - x) = y := by decide
  refine le_of_shift (fun b : Fin 18728 → Bool => 5632 ≤ (kept (ofFin b false)).length) trits lift (fun r => lift fun n => - r n)
    (fun x r n => x n + r n) (fun x c n => c n - x n) (fun r b => lift_lift _ _ (fun n => a1 _) b) (fun r b => lift_lift _ _ (fun n => a2 _) b)
    (fun r b x => ?_) (fun r b x => funext fun n => ?_) (fun x r => funext fun n => a3 _ _) (fun x c => funext fun n => a4 _ _) G hG
  · rwa [of_lift, kept_turn] at x
  · obtain ⟨m, e⟩ := nth (ofFin b false) (Nat.lt_of_lt_of_le n.isLt x)
    unfold trits
    rw [of_lift, kept_turn, pat_turn _ _ ⟨m, by rw [e]; exact n.isLt⟩, e]
    exact congrArg _ (dif_pos n.isLt)
def keyOfT (x : Fin 5632 → Fin 3) (i : Nat) : Int :=
  if i < 2816 then 3 * ((ofFin x 0 (2 * i + 0)).val : Int) + (ofFin x 0 (2 * i + 1)).val - 4 else 0
attribute [local irreducible] unifT unifNat draws in
theorem law (g : (Nat → Int) → Rat) : (unifT (Fin 5632 → Fin 3)).E (fun x => g (keyOfT x)) = keyLaw.E g := by
  unfold keyLaw
  exact unifT_groups (N := 5632) (a := 2816) (b := 2) rfl (0 : Fin 3)
    (fun v => 3 * ((v 0).val : Int) + (v 1).val - 4) (fun e e' h => by simp only [h 0 (by omega), h 1 (by omega)]) 0
    (fun G => by
      rw [Dist.E_map, ← unifT_trits]
      exact Dist.E_congr _ fun w => congrArg G (by simp only [Int.natCast_add, Int.natCast_mul]; rfl)) g
theorem trit_pat {j : Nat} (h : j ∈ kept B) : ((B (2 * j)).toNat : Int) - (B (2 * j + 1)).toNat = (pat B j).val - 1 := by
  have k := ((mem_kept B).1 h).2
  unfold pat; revert k; cases B (2 * j) <;> cases B (2 * j + 1) <;> decide
end CK
open CK

theorem key_le (R : Par) (h : AllHonest R) (k : R.kind = .keygen) (g : (Nat → Int) → Rat) (hg : ∀ x, 0 ≤ g x) :
    (unifT (Ix → FP)).E (fun w => if FewK R w then 0 else g fun n => if n < 2816 then keyK R w n else 0) ≤ keyLaw.E g := by
  rw [← law g]
  refine Rat.le_trans ?_ (trits_le (fun x => g (keyOfT x)) fun _ => hg _)
  refine Rat.le_trans ?_ (signs_le 18728 _ fun b => by split; exact hg _; exact Rat.le_refl)
  rw [← dealtK_unif h k 18728 (by decide)]
  refine Dist.E_mono _ fun w => ?_
  by_cases c : FewK R w
  · rw [if_pos c]; split
    · split; exact hg _; exact Rat.le_refl
    · exact Rat.le_refl
  rw [if_neg c]
  have c1 : ∀ i : Fin 18728, dealtK R w i ≠ 0 := fun i e => c (.inl ⟨i, i.isLt, e⟩)
  have c2 : 5632 ≤ (keptK R w).length := Nat.le_of_not_lt fun x => c (.inr (.inl x))
  generalize hB : ofFin (fun i : Fin 18728 => bitOf (dealtK R w i)) false = B
  have hb : ∀ n, n < 18728 → B n = bitOf (dealtK R w n) := fun n hn => by rw [← hB]; exact dif_pos hn
  have ek : kept B = keptK R w := List.filter_congr fun j hj => by
    have := List.mem_range.1 hj
    rw [hb _ (by omega), hb _ (by omega)]
  rw [if_pos c1, if_pos (ek ▸ c2)]
  have tr : ∀ n (hn : n < 5632), tritK R w n = ((ofFin (trits fun i : Fin 18728 => bitOf (dealtK R w i)) 0 n).val : Int) - 1 := fun n hn => by
    have m := (nth B (n := n) (by rw [ek]; omega)).1
    have l := ((mem_kept B).1 m).1
    have e : ofFin (trits fun i : Fin 18728 => bitOf (dealtK R w i)) 0 n = pat B ((kept B).getD n 0) := by
      unfold ofFin; rw [dif_pos hn]; unfold trits; rw [hB]
    rw [e, ← trit_pat B m, hb _ (by omega), hb _ (by omega), ek]; rfl
  refine (show ∀ a b : Rat, a = b → a ≤ b from fun _ _ e => e ▸ Rat.le_refl) _ _ (congrArg g (funext fun n => ?_))
  unfold keyOfT keyK
  split
  · rw [tr _ (by omega), tr _ (by omega)]; simp only [Nat.add_zero]; omega
  · rfl
end Threshold.Moulin.Hon
