import Aggregate.Circuit.Proof.Slot.Sib
import Aggregate.Circuit.Statement.MessageRows

open Aggregate.Circuit Aggregate.Circuit.Compact

namespace Aggregate.Circuit.Rounds.Circ.Slot.Each

open Aggregate.Circuit.Rounds.Circ Aggregate.Circuit.Rounds.Circ.Ball8

theorem remap_remap (c : CCirc) (f f' : ℕ × ℕ → W → W) (g g' : W → W) :
    remap (remap c f g) f' g' = remap c (fun p k => f' p (f p k)) (g' ∘ g) := by
  simp only [remap, List.mapIdx_mapIdx, List.length_mapIdx, Function.comp_def, List.map_map]

theorem mapIdx_self {α : Type} (f : ℕ → α → α) (l : List α) (h : ∀ i < l.length, ∀ a, f i a = a) :
    l.mapIdx f = l :=
  List.ext_getElem (by simp) fun i h1 h2 => by rw [List.getElem_mapIdx]; exact h i h2 _

theorem linStep_cons (e : WordExpr) (n a : ℕ) (x : AndW) (l : List AndW) (hx : ¬ 15 ≤ lz x.2.2.2) :
    linStep e n (x :: l) a = (x :: (linStep e n l a).1, (linStep e n l a).2) := by
  have hd : decide (15 ≤ lz x.2.2.2) = false := decide_eq_false hx
  unfold linStep
  simp only [List.any_cons, hd, Bool.false_or]
  split_ifs <;>
    simp only [List.cons_append, List.findIdx_cons, hd, Bool.false_eq_true, ↓reduceIte, List.getD_cons_succ, List.set_cons_succ]

theorem linearAux_cons (e : WordExpr) (n : ℕ) (x : AndW) (hx : ¬ 15 ≤ lz x.2.2.2) (l : List AndW) (a : ℕ) :
    linearAux e n (x :: l) a = x :: linearAux e n l a := by
  fun_induction linearAux e n l a with
  | case1 l a h ih => rw [linearAux, if_pos h, linStep_cons e n a x l hx, ih]
  | case2 l a h => rw [linearAux, if_neg h]

theorem linear_cons (e : WordExpr) (n : ℕ) (x : AndW) (l : List AndW) (hx : ¬ 15 ≤ lz x.2.2.2) :
    linear (x :: l) e n = x :: linear l e n := linearAux_cons e n x hx _ _

theorem pairUp_cons (T : List AndW) :
    ∃ a b c rest, ∀ x : AndW, pairUp (x :: T) = ⟨x.1, x.2.1, x.2.2.1, a, b, c⟩ :: rest := by
  cases T with
  | nil => exact ⟨_, _, _, _, fun _ => rfl⟩
  | cons y T => exact ⟨_, _, _, _, fun _ => rfl⟩

def x0 (m : List Octet) : AndW := pushW (kc 0) (kc 0) (wd selW ^^^ kc (sw m 26)) ones

theorem rows_shape : ∃ a b c rest, ∀ m,
    (slotCirc m).genRows = ⟨(x0 m).1, (x0 m).2.1, (x0 m).2.2.1, a, b, c⟩ :: rest := by
  obtain ⟨a, b, c, rest, h⟩ := pairUp_cons (linear (linear (linear (glueAnds ++ selAnds ++ sibAnds8 sL)
    (linCol sL.proj) 49) (linSp sL.proj) 49) (linSign sL.proj) 49 ++ b3Ands)
  refine ⟨a, b, c, rest, fun m => ?_⟩
  have hx : ¬ 15 ≤ lz (x0 m).2.2.2 := (by decide : ¬ 15 ≤ lz ones)
  have h0 : row0 m ++ glueAnds ++ selAnds ++ sibAnds8 sL = x0 m :: (glueAnds ++ selAnds ++ sibAnds8 sL) := by
    simp only [row0, push, x0, pushW, List.nil_append, List.cons_append]
  rw [slotCirc_rows, ← h, ands, andsA, h0, linear_cons _ _ _ _ hx, linear_cons _ _ _ _ hx, linear_cons _ _ _ _ hx,
    List.cons_append]

def U0 (m : List Octet) : Call :=
  ⟨0, Zerocheck.RC, fun l => if l.val < 8 then kc 0 ^^^ wd (trW l.val) else if l.val < 17 then kc 0 ^^^ kc (sw m (l.val - 8))
    else kc 0⟩

theorem u0_eq (m : List Octet) : u0 m = [U0 m] := by
  simp only [u0, spongeUnits, U0, List.length_append, List.length_map, List.length_range, Nat.reduceAdd, Nat.reduceDiv,
    List.range_one, List.map_cons, List.map_nil, List.cons.injEq, and_true, Call.mk.injEq, true_and]
  funext l
  fin_cases l <;> rfl

theorem units_shape : ∃ rest : List Call, rest.length = 8 ∧ ∀ m, (slotCirc m).units = U0 m :: u1 m :: rest :=
  ⟨u2 ++ u3, by simp [u2, u3, spongeUnits, padL], fun m => by
    rw [slotCirc_units, u0_eq]; simp only [List.cons_append, List.nil_append]⟩

theorem units_length (m : List Octet) : (slotCirc m).units.length = 10 := by
  obtain ⟨rest, h, hu⟩ := units_shape
  rw [hu m]; simp [h]

theorem xor_mk (a b : WordExpr) : a ^^^ b = ⟨a.terms ++ b.terms, a.konst ^^^ b.konst⟩ := rfl

theorem pub0 : ∀ l : Fin 25, ((0, l.val) ∈ pub ↔ ¬ l.val < 8 ∧ l.val < 17) ∧
    (l.val < 17 → ¬ l.val < 8 → pub.idxOf (0, l.val) = l.val - 8) := by decide
theorem pub1 : ∀ l : Fin 25, ((1, l.val) ∈ pub ↔ l.val < 17) ∧ (l.val < 17 → pub.idxOf (1, l.val) = 9 + l.val) := by
  decide
theorem pub_units : ∀ k < 8, ∀ l : Fin 25, (k + 1 + 1, l.val) ∉ pub := by decide
theorem pub_rows (k e : ℕ) : (10 + (k + 1), e) ∉ pub := by
  intro h
  simp only [pub, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq, List.mem_singleton] at h
  rcases h with ⟨i, hi, h, -⟩ | ⟨h, -⟩ <;> omega

theorem with_words (m : List Octet) :
    remap eachCirc (fun p k => if p ∈ pub then k ^^^ sw m (pub.idxOf p) else k) id = slotCirc m := by
  obtain ⟨a, b, c, rest, hr⟩ := rows_shape
  obtain ⟨us, hl, hu⟩ := units_shape
  have e : ∀ m, slotCirc m = ⟨tl, U0 m :: u1 m :: us, ⟨(x0 m).1, (x0 m).2.1, (x0 m).2.2.1, a, b, c⟩ :: rest⟩ :=
    fun m => by rw [← hu m, ← hr m, ← slotCirc_tl m]
  rw [eachCirc, remap_remap, e m, e []]
  simp only [remap, List.mapIdx_cons, List.length_cons, hl, CCirc.mk.injEq, List.cons.injEq, true_and,
    Function.comp_def, id, List.map_id', Nat.reduceAdd, Nat.add_zero, Nat.zero_add]
  refine ⟨⟨?_, ?_, mapIdx_self _ _ fun i hi u => ?_⟩, ?_, mapIdx_self _ _ fun i _ r => ?_⟩
  · simp only [U0, Call.mk.injEq, true_and]
    funext l
    by_cases h8 : l.val < 8
    · simp [(pub0 l).1, h8]
    · by_cases h17 : l.val < 17
      · simp [(pub0 l).1, (pub0 l).2 h17 h8, h8, h17, xor_mk, kc]
      · simp [(pub0 l).1, h8, h17]
  · simp only [u1, Call.mk.injEq, true_and]
    funext l
    by_cases h17 : l.val < 17
    · simp [(pub1 l).1, (pub1 l).2 h17, h17, xor_mk, kc, wd]
    · simp [(pub1 l).1, h17]
  · simp only [pub_units i (hl ▸ hi), if_false]
  · have h : (10, 0) ∉ pub ∧ (10, 1) ∉ pub ∧ (10, 2) ∈ pub ∧ (10, 3) ∉ pub ∧ (10, 4) ∉ pub ∧ (10, 5) ∉ pub ∧
      pub.idxOf (10, 2) = 26 := by decide
    simp only [h, if_true, if_false, x0, pushW, GenRow.mk.injEq, and_true, true_and]
    show _ = (⟨_, ((0 : W) ^^^ sw m 26) &&& ones⟩ : WordExpr)
    rw [and_ones]; rfl
  · simp only [pub_rows, if_false]

end Aggregate.Circuit.Rounds.Circ.Slot.Each
