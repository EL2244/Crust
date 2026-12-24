import Honest.CGen
/-! The law of the key. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical Skel
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
open E2E.PE
namespace CK
def val3 (a b c : Bool) : Nat := a.toNat + 2 * b.toNat + 4 * c.toNat
def num3 (B : Nat → Bool) (j : Nat) : Nat := val3 (B (3 * j)) (B (3 * j + 1)) (B (3 * j + 2))
def kept (B : Nat → Bool) : List Nat := (List.range 6500).filter fun j => num3 B j < 5
def pat (B : Nat → Bool) (j : Nat) : Fin 5 := Fin.ofNat 5 (num3 B j)
def On (B : Nat → Bool) (j : Nat) : Prop := j ∈ kept B ∧ (kept B).idxOf j < 3840
instance (B : Nat → Bool) (j : Nat) : Decidable (On B j) := by unfold On; infer_instance
def turn (r : Nat → Fin 5) (B : Nat → Bool) (m : Nat) : Bool :=
  if On B (m / 3) then (pat B (m / 3) + r ((kept B).idxOf (m / 3))).val.testBit (m % 3) else B m
variable (r : Nat → Fin 5) (B : Nat → Bool)
theorem turn_at (j t : Nat) (ht : t < 3) :
    turn r B (3 * j + t) = if On B j then (pat B j + r ((kept B).idxOf j)).val.testBit t else B (3 * j + t) := by
  unfold turn; rw [show (3 * j + t) / 3 = j by omega, show (3 * j + t) % 3 = t by omega]
theorem mem_kept {j : Nat} : j ∈ kept B ↔ j < 6500 ∧ num3 B j < 5 := by
  unfold kept; rw [List.mem_filter, List.mem_range, decide_eq_true_eq]
theorem bits5 : ∀ x : Fin 5, val3 (x.val.testBit 0) (x.val.testBit 1) (x.val.testBit 2) = x.val := by decide
theorem back3 : ∀ a b c : Bool, val3 a b c < 5 → ((Fin.ofNat 5 (val3 a b c)).val.testBit 0 = a ∧
    (Fin.ofNat 5 (val3 a b c)).val.testBit 1 = b ∧ (Fin.ofNat 5 (val3 a b c)).val.testBit 2 = c) := by decide
theorem num_turn (j : Nat) : num3 (turn r B) j = if On B j then (pat B j + r ((kept B).idxOf j)).val else num3 B j := by
  have t0 := turn_at r B j 0 (by omega); have t1 := turn_at r B j 1 (by omega); have t2 := turn_at r B j 2 (by omega)
  rw [Nat.add_zero] at t0
  unfold num3
  rw [t0, t1, t2]
  by_cases c : On B j
  · simp only [if_pos c]; exact bits5 _
  · simp only [if_neg c]
theorem kept_turn : kept (turn r B) = kept B := by
  unfold kept
  refine List.filter_congr fun j _ => ?_
  rw [num_turn]
  by_cases c : On B j
  · rw [if_pos c]; exact decide_eq_decide.2 ⟨fun _ => ((mem_kept B).1 c.1).2, fun _ => Fin.isLt _⟩
  · rw [if_neg c]
theorem on_turn (j : Nat) : On (turn r B) j ↔ On B j := by unfold On; rw [kept_turn]
theorem pat_turn {j : Nat} (c : On B j) : pat (turn r B) j = pat B j + r ((kept B).idxOf j) := by
  conv => lhs; unfold pat
  rw [num_turn, if_pos c]
  exact (by decide : ∀ x : Fin 5, Fin.ofNat 5 x.val = x) _
theorem turn_turn (r' : Nat → Fin 5) (h : ∀ n, r n + r' n = 0) : turn r' (turn r B) = B := funext fun m => by
  have key : ∀ j, On B j → pat (turn r B) j + r' ((kept (turn r B)).idxOf j) = pat B j := fun j c => by
    rw [pat_turn r B c, kept_turn]
    exact (by decide : ∀ x y z : Fin 5, y + z = 0 → x + y + z = x) _ _ _ (h _)
  obtain ⟨j, t, ht, rfl⟩ : ∃ j t, t < 3 ∧ m = 3 * j + t := ⟨m / 3, m % 3, by omega, by omega⟩
  rw [turn_at _ _ _ _ ht]
  by_cases c : On B j
  · rw [if_pos ((on_turn r B j).2 c), key j c]
    obtain ⟨a0, a1, a2⟩ := back3 _ _ _ ((mem_kept B).1 c.1).2
    have : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases this with rfl | rfl | rfl
    · exact a0
    · exact a1
    · exact a2
  · rw [if_neg fun x => c ((on_turn r B j).1 x), turn_at _ _ _ _ ht, if_neg c]
theorem nth {n : Nat} (hn : n < (kept B).length) : (kept B).getD n 0 ∈ kept B ∧ (kept B).idxOf ((kept B).getD n 0) = n := by
  have nd : (kept B).Nodup := List.nodup_range.filter _
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hn, Option.getD_some]
  exact ⟨List.getElem_mem hn, nd.idxOf_getElem n hn⟩
def lift (r : Fin 3840 → Fin 5) (b : Fin 22628 → Bool) : Fin 22628 → Bool := fun m => turn (ofFin r 0) (ofFin b false) m
theorem of_lift (r : Fin 3840 → Fin 5) (b : Fin 22628 → Bool) : ofFin (lift r b) false = turn (ofFin r 0) (ofFin b false) := funext fun m => by
  by_cases c : m < 22628
  · exact dif_pos c
  · have : ¬ On (ofFin b false) (m / 3) := fun x => by have := ((mem_kept _).1 x.1).1; omega
    unfold turn; rw [if_neg this]; unfold ofFin; rw [dif_neg c, dif_neg c]
theorem lift_lift (r r' : Fin 3840 → Fin 5) (h : ∀ n, r n + r' n = 0) (b : Fin 22628 → Bool) : lift r' (lift r b) = b := funext fun m => by
  show turn (ofFin r' 0) (ofFin (lift r b) false) m = b m
  rw [of_lift, turn_turn _ _ _ fun n => by unfold ofFin; split; exact h _; rfl]
  exact dif_pos m.isLt
def trits (b : Fin 22628 → Bool) (n : Fin 3840) : Fin 5 := pat (ofFin b false) ((kept (ofFin b false)).getD n 0)
theorem trits_le (G : (Fin 3840 → Fin 5) → Rat) (hG : ∀ x, 0 ≤ G x) :
    (unifT (Fin 22628 → Bool)).E (fun b => if 3840 ≤ (kept (ofFin b false)).length then G (trits b) else 0) ≤ (unifT (Fin 3840 → Fin 5)).E G := by
  haveI : Nonempty (Fin 22628 → Bool) := ⟨fun _ => false⟩
  haveI : Nonempty (Fin 3840 → Fin 5) := ⟨fun _ => 0⟩
  have a1 : ∀ x : Fin 5, x + -x = 0 := by decide
  have a2 : ∀ x : Fin 5, -x + x = 0 := by decide
  have a3 : ∀ x y : Fin 5, x + y - x = y := by decide
  have a4 : ∀ x y : Fin 5, x + (y - x) = y := by decide
  refine le_of_shift (fun b : Fin 22628 → Bool => 3840 ≤ (kept (ofFin b false)).length) trits lift (fun r => lift fun n => - r n)
    (fun x r n => x n + r n) (fun x c n => c n - x n) (fun r b => lift_lift _ _ (fun n => a1 _) b) (fun r b => lift_lift _ _ (fun n => a2 _) b)
    (fun r b x => ?_) (fun r b x => funext fun n => ?_) (fun x r => funext fun n => a3 _ _) (fun x c => funext fun n => a4 _ _) G hG
  · rwa [of_lift, kept_turn] at x
  · obtain ⟨m, e⟩ := nth (ofFin b false) (Nat.lt_of_lt_of_le n.isLt x)
    unfold trits
    rw [of_lift, kept_turn, pat_turn _ _ ⟨m, by rw [e]; exact n.isLt⟩, e]
    exact congrArg _ (dif_pos n.isLt)
def keyOfT (x : Fin 3840 → Fin 5) (i : Nat) : Int := if i < 3840 then ((ofFin x 0 (1 * i + 0)).val : Int) - 2 else 0
attribute [local irreducible] unifT unifNat draws in
theorem law (g : (Nat → Int) → Rat) : (unifT (Fin 3840 → Fin 5)).E (fun x => g (keyOfT x)) = keyLaw.E g := by
  unfold keyLaw
  exact unifT_groups (N := 3840) (a := 3840) (b := 1) rfl (0 : Fin 5)
    (fun v => ((v 0).val : Int) - 2) (fun e e' h => by simp only [h 0 (by omega)]) 0
    (fun G => by
      rw [Dist.E_map, ← unifT_fin 5 fun x => G ((x : Int) - 2)]
      exact unifT_bij (α := Fin 1 → Fin 5) (β := Fin 5) (fun a => a 0) (fun x _ => x)
        (fun a => funext fun i => congrArg a (Fin.ext (by have := i.isLt; simp only [Fin.val_zero]; omega))) (fun _ => rfl)
        fun x => G ((x.val : Int) - 2)) g
theorem num_pat {j : Nat} (h : j ∈ kept B) : (pat B j).val = num3 B j := Nat.mod_eq_of_lt ((mem_kept B).1 h).2
theorem num_sum (b : Nat → Bool) (j : Nat) : ((List.range 3).map fun t => 2 ^ t * (b (3 * j + t)).toNat).sum = num3 b j := by
  show 2 ^ 0 * (b (3 * j + 0)).toNat + (2 ^ 1 * (b (3 * j + 1)).toNat + (2 ^ 2 * (b (3 * j + 2)).toNat + 0)) = _
  unfold num3 val3; rw [Nat.add_zero]; omega
end CK
open CK

theorem key_le (R : Par) (h : AllHonest R) (k : R.kind = .keygen) (g : (Nat → Int) → Rat) (hg : ∀ x, 0 ≤ g x) :
    (unifT (Ix → FP)).E (fun w => if FewK R w then 0 else g fun n => if n < 3840 then keyK R w n else 0) ≤ keyLaw.E g := by
  rw [← law g]
  refine Rat.le_trans ?_ (trits_le (fun x => g (keyOfT x)) fun _ => hg _)
  refine Rat.le_trans ?_ (signs_le 22628 _ fun b => by split; exact hg _; exact Rat.le_refl)
  rw [← dealtK_unif h k 22628 (by decide)]
  refine Dist.E_mono _ fun w => ?_
  by_cases c : FewK R w
  · rw [if_pos c]; split
    · split; exact hg _; exact Rat.le_refl
    · exact Rat.le_refl
  rw [if_neg c]
  have c1 : ∀ i : Fin 22628, dealtK R w i ≠ 0 := fun i e => c (.inl ⟨i, i.isLt, e⟩)
  have c2 : 3840 ≤ (keptK R w).length := Nat.le_of_not_lt fun x => c (.inr (.inl x))
  generalize hB : ofFin (fun i : Fin 22628 => bitOf (dealtK R w i)) false = B
  have hb : ∀ n, n < 22628 → B n = bitOf (dealtK R w n) := fun n hn => by rw [← hB]; exact dif_pos hn
  have en : ∀ j, j < 6500 → num3 B j = tripK R w j := fun j hj => by
    unfold tripK; rw [num_sum fun n => bitOf (dealtK R w n)]; unfold num3; rw [hb _ (by omega), hb _ (by omega), hb _ (by omega)]
  have ek : kept B = keptK R w := List.filter_congr fun j hj => by rw [en j (List.mem_range.1 hj)]
  rw [if_pos c1, if_pos (ek ▸ c2)]
  have tr : ∀ n (hn : n < 3840), tripK R w ((keptK R w).getD n 0) = (ofFin (trits fun i : Fin 22628 => bitOf (dealtK R w i)) 0 n).val := fun n hn => by
    have m := (nth B (n := n) (by rw [ek]; omega)).1
    have l := ((mem_kept B).1 m).1
    have e : ofFin (trits fun i : Fin 22628 => bitOf (dealtK R w i)) 0 n = pat B ((kept B).getD n 0) := by
      unfold ofFin; rw [dif_pos hn]; unfold trits; rw [hB]
    rw [e, num_pat B m, en _ l, ek]
  refine (show ∀ a b : Rat, a = b → a ≤ b from fun _ _ e => e ▸ Rat.le_refl) _ _ (congrArg g (funext fun n => ?_))
  unfold keyOfT keyK
  split
  · rw [tr _ (by omega), Nat.one_mul, Nat.add_zero]
  · rfl
end Threshold.Moulin.Hon
