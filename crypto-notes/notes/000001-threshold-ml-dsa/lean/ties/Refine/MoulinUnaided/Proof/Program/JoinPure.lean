import Refine.MoulinUnaided.Proof.Program.NoisePure
/-! # The joins of sets of top bits, as finite tables -/
noncomputable section
namespace Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin Rust moulin_unaided moulin_mpc Finset
open Classical _root_.MoulinUnaided.Layout
open _root_.MoulinUnaided.Box (Trit Tn)

variable {k : Kind} {a : ℕ} {V : View}

instance (A B T : Finset (Fin 7)) : Decidable (MoulinUnaided.Box.Joins A B T) :=
  inferInstanceAs (Decidable (T ⊆ A ∪ B ∧ (T ∩ A).Nonempty ∧ (T ∩ B).Nonempty))
/-- The join that makes a set, and the place of its blind, in a form that can be computed. -/
def joinBy (T : Finset (Fin 7)) : Option (Finset (Fin 7) × Finset (Fin 7)) :=
  if MoulinUnaided.Box.Joins {5, 6} {3, 4} T then some ({5, 6}, {3, 4}) else if MoulinUnaided.Box.Joins {1, 2} {0} T then some ({1, 2}, {0})
  else if MoulinUnaided.Box.Joins {3, 4, 5, 6} {0, 1, 2} T then some ({3, 4, 5, 6}, {0, 1, 2}) else none
def joinPlace (c : ℕ) (T : Finset (Fin 7)) : ℕ := let t := bitsOf T
  (if MoulinUnaided.Box.Joins {3, 4, 5, 6} {0, 1, 2} T then 835 + 105 * c else 648 + 12 * c) +
    if MoulinUnaided.Box.Joins {5, 6} {3, 4} T then 3 * (t / 32 - 1) + (t % 32 / 8 - 1) else if MoulinUnaided.Box.Joins {1, 2} {0} T then 9 + (t / 2 - 1)
    else 7 * (t / 8 - 1) + (t % 8 - 1)
theorem joinOf_eq (T : Finset (Fin 7)) : joinOf T = joinBy T := by
  unfold joinOf joinBy; split_ifs <;> rfl
theorem join_no (i : Tn) (c : Fin 2) (T : Finset (Fin 7)) : k.blindNo (.join i c T) = k.tryAt i + 764 + joinPlace c T := by
  simp only [Kind.blindNo, joinNo, joinPlace]; split_ifs <;> rfl
/-- The parts of the set's join need no join. -/
def Flat (T : Finset (Fin 7)) : Bool := (joinBy T).all fun j => (joinBy (T ∩ j.1)).isNone && (joinBy (T ∩ j.2)).isNone
theorem sets_succ (i c n T) : V.sets i c (n + 1) T = (joinBy T).elim (V.sets i c 0 T) fun j =>
    V.both (.join i c T) (V.sets i c n (T ∩ j.1)) (V.sets i c n (T ∩ j.2)) := by
  rw [← joinOf_eq, View.sets.eq_2]
theorem sets_none {i c T} (h : joinBy T = none) (n : ℕ) : V.sets i c n T = V.sets i c 0 T := by
  cases n
  · rfl
  · rw [sets_succ, h]; rfl
theorem sets_flat {i c T} (h : Flat T) : V.sets i c 2 T = V.sets i c 1 T := by
  unfold Flat at h
  rw [sets_succ i c 1, sets_succ i c 0]
  cases e : joinBy T
  · rfl
  · simp only [e, Option.all_some, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    simp only [Option.elim, sets_none h.1 1, sets_none h.2 1]

/-- The candidate and the two sets of each product, in the code's order. -/
def trips (js : List (ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  (List.range 2).flatMap fun c => js.flatMap fun j => (joinPairs j.1 j.2).map (Prod.mk c)
def tripBlind (a : ℕ) (t : ℕ × ℕ × ℕ) : Blind := .join (tn a) (.ofNat 2 t.1) (setOf (t.2.1 ||| t.2.2))
theorem join_ties (a : ℕ) (js : List (ℕ × ℕ)) :
    joinTies a js = ties (trips js).length fun i => .blind (tripBlind a (trips js)[i]!) := by
  rw [ties, map_range_eq (l := trips js) (f := fun t => Lab.tie (.blind (tripBlind a t))) rfl fun i t e => by
    rw [List.getElem!_eq_getElem?_getD, e]; rfl]
  simp only [joinTies, trips, List.map_flatMap, List.map_map, Function.comp_def, tripBlind]
  rfl
/-- The product joins its two sets, which stand before. -/
def Joinable (Before : ℕ → Bool) (t : ℕ × ℕ × ℕ) : Bool := t.1 < 2 && t.2.1 < 128 && t.2.2 < 128 && (t.2.1 ||| t.2.2) < 128 &&
  Before t.2.1 && Before t.2.2 && Flat (setOf t.2.1) && Flat (setOf t.2.2) && (joinBy (setOf (t.2.1 ||| t.2.2))).any fun j =>
    setOf (t.2.1 ||| t.2.2) ∩ j.1 = setOf t.2.1 && setOf (t.2.1 ||| t.2.2) ∩ j.2 = setOf t.2.2
/-- The joins js take the sets Before to the sets After, with n masks from first on. -/
def Fine (js : List (ℕ × ℕ)) (Before After : ℕ → Bool) (first n : ℕ) : Prop :=
  (trips js).all (Joinable Before) ∧ (trips js).map (fun t => joinPlace t.1 (setOf (t.2.1 ||| t.2.2))) = List.range' first n ∧
    ∀ c < 2, ∀ x < 128, After x → Before x ∨ 128 * c + x ∈ (trips js).map fun t => 128 * t.1 + (t.2.1 ||| t.2.2)
def Given (x : ℕ) : Bool := x ∈ [1, 2, 4, 8, 16, 32, 64, 6, 24, 96]
def Halves (x : ℕ) : Bool := x ≠ 0 ∧ (x &&& 120 = x ∨ x &&& 7 = x)
theorem fine_first : Fine [(96, 24), (6, 1)] Given Halves 648 24 := by unfold Fine; decide +kernel
theorem fine_second : Fine [(120, 7)] Halves (· ≠ 0) 835 210 := by unfold Fine; decide +kernel
theorem Joinable.spec {Before t} (m : Joinable Before t) (hb : k.Block (tn a).1) :
    (t.1 < 2 ∧ t.2.1 < 128 ∧ t.2.2 < 128 ∧ (t.2.1 ||| t.2.2) < 128) ∧ Before t.2.1 ∧ Before t.2.2 ∧ (tripBlind a t).Uses k ∧
    let S (x : ℕ) := V.sets (tn a) (.ofNat 2 t.1) 2 (setOf x)
    V.blinded (tripBlind a t) = S t.2.1 + S t.2.2 ∧ V.both (tripBlind a t) (S t.2.1) (S t.2.2) = S (t.2.1 ||| t.2.2) := by
  simp only [Joinable, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at m
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, b1⟩, b2⟩, f1⟩, f2⟩, j, hj, e1, e2⟩ := m
  refine ⟨⟨h1, h2, h3, h4⟩, b1, b2, ⟨hb, by rw [joinOf_eq, hj]; rfl⟩, ?_, ?_⟩
  · simp only [tripBlind, View.blinded, joinOf_eq, hj, Option.elim, e1, e2, sets_flat f1, sets_flat f2]
  · beta_reduce
    rw [sets_flat f1, sets_flat f2, sets_succ _ _ 1, hj]
    simp only [Option.elim, e1, e2, tripBlind]

/-- The sets that need no join. -/
theorem sets_bit (c : Fin 2) {b : ℕ} (hb : b < 7) :
    V.sets (tn a) c 2 (setOf (2 ^ b)) = bitOf V (.cand (.try (tn a) c)) (37 + b) := by
  have e : ∀ b : Fin 7, setOf (2 ^ b.val) = {b} ∧ joinBy {b} = none ∧ ({b} : Finset (Fin 7)) ≠ ∅ ∧ ({b} : Finset (Fin 7)) ≠ {1, 2} ∧
    ({b} : Finset (Fin 7)) ≠ {3, 4} ∧ ({b} : Finset (Fin 7)) ≠ {5, 6} := by decide
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := e ⟨b, hb⟩
  rw [e0, sets_none e1, View.sets, MoulinUnaided.Layout.given, if_neg e2, if_neg e3, if_neg e4, if_neg e5, sum_singleton]
  rfl
theorem sets_pairs (c : Fin 2) : V.sets (tn a) c 2 (setOf 6) = pairOf V (.cand (.try (tn a) c)) 19 ∧
    V.sets (tn a) c 2 (setOf 24) = pairOf V (.cand (.try (tn a) c)) 20 ∧
    V.sets (tn a) c 2 (setOf 96) = pairOf V (.cand (.try (tn a) c)) 21 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show setOf 6 = {1, 2} by decide, sets_none (by decide), View.sets, MoulinUnaided.Layout.given, if_neg (by decide), if_pos rfl]; rfl
  · rw [show setOf 24 = {3, 4} by decide, sets_none (by decide), View.sets, MoulinUnaided.Layout.given, if_neg (by decide), if_neg (by decide),
      if_pos rfl]; rfl
  · rw [show setOf 96 = {5, 6} by decide, sets_none (by decide), View.sets, MoulinUnaided.Layout.given, if_neg (by decide), if_neg (by decide),
      if_neg (by decide), if_pos rfl]; rfl
theorem sets_empty (c : Fin 2) : V.sets (tn a) c 2 (setOf 0) = 1 := by
  rw [show setOf 0 = ∅ by decide, sets_none (by decide), View.sets, MoulinUnaided.Layout.given, if_pos rfl]
theorem and_not {w : ℕ} (x l : BitVec w) : x &&& ~~~l = 0#w ↔ x &&& l = x := by
  constructor <;> intro h <;> ext i hi <;> have := congrArg (·[i]) h <;> simp only [BitVec.getElem_and, BitVec.getElem_not,
    BitVec.getElem_zero] at this ⊢ <;> revert this <;> cases x[i] <;> cases l[i] <;> simp
theorem outside (x l : Usize) : x &&& ~~~l = 0#usize ↔ x.val &&& l.val = x.val := by
  rw [← UScalar.val_and, ← UScalar.eq_equiv, UScalar.eq_equiv_bv_eq, UScalar.eq_equiv_bv_eq]
  exact and_not _ _
/-- The indicators of the cells from the products of the sets. -/
theorem hot_eq (c : Fin 2) {i : ℕ} (hi : i < 120) : ∑ j ∈ range 128, mat .OneHot i j • ev V.k (V.sets (tn a) c 2 (setOf j)) =
    ev V.k (V.hot (tn a) c (.ofNat _ i)) := by
  have one : ∀ T : Finset (Fin 7), bitsOf T < 128 ∧ setOf (bitsOf T) = T := by decide +kernel
  have two : ∀ j < 128, bitsOf (setOf j) = j := by decide +kernel
  have three : ∀ i < 120, ∀ j < 128, (i &&& j = i ↔ setOf i ⊆ setOf j) ∧ (i &&& j = i → ones (j - i) 7 = #(setOf j \ setOf i)) := by
    decide +kernel
  rw [View.hot, map_sum, sum_filter, Fin.val_ofNat, Nat.mod_eq_of_lt hi]
  refine sum_nbij' setOf bitsOf (by simp) (fun T _ => mem_range.2 (one T).1) (fun j hj => two j (mem_range.1 hj))
    (fun T _ => (one T).2) fun j hj => ?_
  obtain ⟨h1, h2⟩ := three i hi j (mem_range.1 hj)
  show _ = if setOf i ⊆ setOf j then ev V.k ((-1 : Fp) ^ #(setOf j \ setOf i) • _) else 0
  simp only [mat]
  by_cases e : i &&& j = i
  · rw [if_pos e, if_pos (h1.1 e), h2 e, map_smul]
  · rw [if_neg e, if_neg (mt h1.2 e), zero_smul]
end Refine.MoulinUnaided.Prog
