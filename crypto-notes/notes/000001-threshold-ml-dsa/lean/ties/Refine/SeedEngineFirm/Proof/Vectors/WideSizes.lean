import Refine.SeedEngineFirm.Proof.Vectors.Cover
/-! # The units of the covers modulo 2^n -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof.Vectors
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open Refine.SeedEngine.Proof hiding cell
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Finset (range Ico)
open Refine.SeedEngine.Batch.Check (upto)
variable {P : Plan} {r m : ℕ} {l : Load}

/-- A bundle modulo 2^n, and the units of its cover. -/
def Wide (l : Load) : Prop := l.Packed ∧ ∃ n, l.ring = .Z n
def unitsOf (m : ℕ) (l : Load) : ℕ := if l.Packed then (match l.ring with | .Z n => units n.val * m * l.count | _ => 0) else 0
theorem coverAt_eq (all : List Load) (i : ℕ) : coverAt m all i = ((all.take i).map (unitsOf m)).sum := by
  unfold coverAt
  induction all.take i with
  | nil => rfl
  | cons a L ih => by_cases e : a.Packed <;> simp [unitsOf, e, ih]; cases a.ring <;> rfl
theorem coverAt_succ {all : List Load} {i : ℕ} (h : i < all.length) : coverAt m all (i + 1) = coverAt m all i + unitsOf m all[i]! := by
  rw [coverAt_eq, coverAt_eq, List.take_succ_eq_append_getElem h, List.map_append, List.sum_append, getElem!_pos all i h]; simp
theorem coverAt_le (all : List Load) (i : ℕ) : coverAt m all i ≤ coverAt m all all.length := by
  rw [coverAt_eq, coverAt_eq, List.take_length]
  exact ((List.take_sublist i all).map _).sum_le_sum fun _ _ => Nat.zero_le _
theorem unitsOf_narrow (h : ¬ Wide l) : unitsOf m l = 0 := by
  unfold unitsOf
  split
  · split
    · exact (h ⟨‹_›, _, ‹_›⟩).elim
    · rfl
  · rfl
theorem unitsOf_wide {n} (h : l.Packed) (e : l.ring = .Z n) : unitsOf m l = units n.val * (m * l.count) := by
  rw [unitsOf, if_pos h, e]; exact Nat.mul_assoc ..

theorem word_val {n : ℕ} (h : n < 64) : (⟨.ofNat _ n⟩ : Usize).val = n := by
  rcases System.Platform.numBits_eq with e | e <;> simp [UScalar.val, e] <;> omega
theorem sum_firsts (L : List ℕ) (f : ℕ → Option (ℕ × ℕ)) (q : ℕ → Bool) (c : ℕ → ℕ) (h : ∀ p a, f p = some a → a.1 = p ∧ q p) :
    ((L.filterMap f).map fun a => c a.1).sum ≤ ((L.filter q).map c).sum := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases e : f a with
    | none => rw [List.filterMap_cons_none e]; exact ih.trans ((((List.sublist_cons_self a L).filter q).map c).sum_le_sum fun _ _ => Nat.zero_le _)
    | some b => simp [List.filterMap_cons_some e, List.filter_cons_of_pos (h a b e).2, (h a b e).1, ih]
/-- The lanes of the places of round r in a ring. -/
def ringLanes (P : Plan) (r : ℕ) (ring : Batch.Ring) : ℕ := (((places P r).filter fun p => (step P p).ring = ring).map fun p => (step P p).count.val).sum
theorem units_le (hm : 2 ≤ deg P ∧ deg P ≤ 8) {n first len : ℕ} (hn : n < 64) :
    (bundleOn P r (zRing n) first len).elim 0 (unitsOf (deg P)) ≤ 4 * (ringLanes P r (zRing n) + 8) := by
  unfold bundleOn
  extract_lets all lanes most count
  split
  · simp
  have : most ≤ ringLanes P r (zRing n) := Finset.sup_le fun s _ => le_trans
    ((((List.filter_sublist (l := all.take all.length)).trans (List.take_sublist ..)).map _).sum_le_sum fun _ _ => Nat.zero_le _)
    (sum_firsts _ _ _ (fun p => (step P p).count.val) fun p a e => by
      obtain ⟨k, c, rfl⟩ := Option.map_eq_some_iff.1 e
      exact ⟨rfl, decide_eq_true (of_decide_eq_true (Option.filter_eq_some_iff.1 c).2).1⟩)
  have u : units n ≤ 4 := by unfold units upto; omega
  have c : deg P * count ≤ most + 8 := by
    have := Nat.mul_div_le (most + deg P - 1) (deg P)
    show deg P * ((most + deg P - 1) / deg P) ≤ _
    omega
  rw [Option.elim_some, unitsOf_wide (n := ⟨.ofNat _ n⟩) ⟨_, rfl⟩ rfl, word_val hn]
  exact Nat.mul_le_mul u (c.trans (by omega))
theorem rings_le (L : List ℕ) (ρ : ℕ → Batch.Ring) (c : ℕ → ℕ) :
    ∑ n ∈ range 64, ((L.filter fun p => ρ p = zRing n).map c).sum ≤ (L.map c).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have one : ∑ n ∈ range 64, (if ρ a = zRing n then c a else 0) ≤ c a := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      refine (Nat.mul_le_mul_right _ (Finset.card_le_one.2 fun x hx y hy => ?_)).trans (by simp)
      obtain ⟨x1, x2⟩ := Finset.mem_filter.1 hx
      obtain ⟨y1, y2⟩ := Finset.mem_filter.1 hy
      rw [← word_val (Finset.mem_range.1 x1), ← word_val (Finset.mem_range.1 y1), Ring.Z.inj (x2.symm.trans y2)]
    rw [List.map_cons, List.sum_cons]
    refine le_trans (le_of_eq ?_) (Nat.add_le_add one ih)
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun n _ => by by_cases e : ρ a = zRing n <;> simp [e]
theorem sum_filterMap {α β : Type} (L : List α) (f : α → Option β) (g : β → ℕ) :
    ((L.filterMap f).map g).sum = (L.map fun a => (f a).elim 0 g).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => cases e : f a <;> simp [e, ih]
theorem fold_units (L : List ℕ) (init : List Load) (h : ∀ p w, unitsOf m (single P p w) = 0) : ((L.foldl (init := init) fun out p =>
    out ++ [single P p (out.filter (·.word.isSome)).length]).map (unitsOf m)).sum = (init.map (unitsOf m)).sum := by
  induction L generalizing init with
  | nil => rfl
  | cons a L ih => rw [List.foldl_cons, ih, List.map_append, List.sum_append]; simp [h]
/-- All covers of a round read fewer than 2^40 units. -/
theorem cover_lt (h : Spaced P) (h1 : 1 ≤ r) (h2 : r ≤ rounds P) : coverAt (deg P) (loads P r) (loads P r).length < 2 ^ 40 := by
  have hm : 2 ≤ deg P ∧ deg P ≤ 8 := ⟨(degree_of h.terms.1).1.bounds.1, (degree_of h.terms.1).1.bounds.2.1⟩
  have s16 : P.terms.slots.val ≤ 16 := by obtain ⟨_, _, _, _, _, _, _⟩ := h.terms.1; omega
  have lt := (counts_lt h h1 h2 (.refl _)).1
  rw [cap_eq] at lt
  rw [coverAt_eq, List.take_length, loads, fold_units _ _ fun p w => unitsOf_narrow fun ⟨⟨s, e⟩, _⟩ => by
    unfold single at e
    dsimp only at e
    split_ifs at e, bundles]
  rw [show ∀ (L : List Load) (w : ℕ → Option ℕ), (L.mapIdx fun i l => { l with word := w i }).map (unitsOf (deg P)) = L.map (unitsOf (deg P))
    from fun L w => List.ext_getElem (by simp) fun i _ _ => by simp only [List.getElem_map, List.getElem_mapIdx]; rfl,
    List.map_flatMap, List.flatMap_def, List.sum_flatten, List.map_map]
  refine (List.sum_le_card_nsmul _ (2 ^ 35) fun x hx => ?_).trans_lt ?_
  · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
    have narrow : ∀ ring first len, (∀ n, ring ≠ .Z n) → (bundleOn P r ring first len).elim 0 (unitsOf (deg P)) = 0 := fun ring a b e => by
      unfold bundleOn
      extract_lets
      split
      · rfl
      · exact unitsOf_narrow fun ⟨_, n, c⟩ => e n c
    have := rings_le (places P r) (fun p => (step P p).ring) fun p => (step P p).count.val
    simp only [Function.comp, sum_filterMap, List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      narrow _ _ _ (show ∀ n, Ring.Bit ≠ .Z n from nofun), narrow _ _ _ (show ∀ n, Ring.Residue ≠ .Z n from nofun),
      narrow _ _ _ (show ∀ n, Ring.Short ≠ .Z n from nofun), List.map_map, Nat.zero_add]
    refine le_trans (show _ ≤ ∑ n ∈ range 64, 4 * (ringLanes P r (zRing n) + 8) from
      Finset.sum_le_sum (s := range 64) fun n hn => units_le hm (Finset.mem_range.1 hn)) ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp only [ringLanes, Finset.sum_const, Finset.card_range, smul_eq_mul]
    omega
  · have : upto P.terms.slots.val (span P) ≤ 16 := by
      have := h.terms.2
      refine Nat.div_le_of_le_mul ?_
      omega
    simp only [List.length_map, List.length_range, smul_eq_mul]
    omega

end Refine.SeedEngineFirm.Proof.Vectors
