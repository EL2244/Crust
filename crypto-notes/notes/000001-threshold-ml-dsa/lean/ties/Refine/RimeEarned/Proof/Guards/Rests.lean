import Refine.RimeEarned.Statement.Guards
import Refine.RimeEarned.Proof.Pieces.Sets.Lists
/-! # The two forms of a rest agree -/
noncomputable section
namespace Refine.RimeEarned.Guards
open Classical Finset Rust RimeCapped
open RimeCappedAny (Parties subsets holding)
open Pieces (mem_sets mem_holding)

/-- The sum of f over the choices of k items among a marked and b plain ones, by the number of marked items. -/
def conv (a b k : ℕ) (f : ℕ → ℤ) : ℤ := ∑ x ∈ antidiagonal k, f x.1 * a.choose x.1 * b.choose x.2
theorem conv_left (a b k f) : conv (a + 1) b (k + 1) f = conv a b k (fun j => f (j + 1)) + conv a b (k + 1) f := by
  simp only [conv, Finset.Nat.sum_antidiagonal_succ, Nat.choose_succ_succ', Nat.choose_zero_right]
  push_cast
  simp only [mul_add, add_mul, sum_add_distrib]
  ring
theorem conv_right (a b k f) : conv a (b + 1) (k + 1) f = conv a b k f + conv a b (k + 1) f := by
  simp only [conv, Finset.Nat.sum_antidiagonal_succ', Nat.choose_succ_succ', Nat.choose_zero_right]
  push_cast
  simp only [mul_add, add_mul, sum_add_distrib]
  ring
theorem count (p q : ℕ → Bool) : ∀ (l : List ℕ) (k : ℕ) (f : ℕ → ℤ),
    ((subsets k l).map fun G => if G.all p then f (G.countP q) else 0).sum =
      conv ((l.filter p).countP q) ((l.filter p).countP fun x => !q x) k f
  | l, 0, f => by rw [subsets]; simp [conv]
  | [], k + 1, f => by rw [subsets]; simp [conv, Finset.Nat.sum_antidiagonal_succ]
  | a :: l, k + 1, f => by
    rw [subsets, List.map_append, List.sum_append, List.map_map, count p q l (k + 1) f]
    cases hp : p a
    · simp [Function.comp_def, hp]
    · cases hq : q a
      · rw [List.filter_cons_of_pos hp, List.countP_cons_of_neg (by simp [hq]), List.countP_cons_of_pos (by simp [hq]), conv_right,
          ← count p q l k f]
        simp only [Function.comp_def, List.all_cons, hp, Bool.true_and, List.countP_cons_of_neg (p := q) (a := a) (by simp [hq])]
      · rw [List.filter_cons_of_pos hp, List.countP_cons_of_pos hq, List.countP_cons_of_neg (by simp [hq]), conv_left,
          ← count p q l k fun j => f (j + 1)]
        simp only [Function.comp_def, List.all_cons, hp, Bool.true_and, List.countP_cons_of_pos hq]
theorem conv_sub (a b k f) : conv (a + 1) b k f - conv a b k f =
    ∑ j ∈ Icc 1 k, f j * ((a.choose (j - 1) * b.choose (k - j) : ℕ) : ℤ) := by
  cases k with
  | zero => simp [conv]
  | succ k =>
    rw [conv_left, add_sub_cancel_right, conv, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_eq_sum_range]
    refine sum_congr (by simp) fun j _ => ?_
    rw [show k + 1 - (1 + j) = k - j by omega, show 1 + j - 1 = j by omega, add_comm 1 j]
    push_cast; ring
variable {ρ : Row}
theorem filter_eq {U : List ℕ} (h : U.Pairwise (· < ·)) (h' : ∀ j ∈ U, 1 ≤ j ∧ j ≤ ρ.N) :
    (List.range' 1 ρ.N).filter (fun x => decide (x ∈ U)) = U :=
  (List.Pairwise.filter _ List.pairwise_lt_range').eq_of_mem_iff h fun j => by
    rw [List.mem_filter, List.mem_range'_1, decide_eq_true_iff]
    exact ⟨And.right, fun c => ⟨by have := h' j c; omega, c⟩⟩
theorem inter_count (G S : List ℕ) : (G ∩ S).length = G.countP fun x => decide (x ∈ S) := by
  rw [List.countP_eq_length_filter]
  induction G with
  | nil => simp
  | cons a G ih => by_cases c : a ∈ S <;> simp [c, ih]
/-- The groups of size k that hold i and lie in U, weighed by the number of their signers. -/
theorem inside {U S : List ℕ} {i} (hU : U ∈ ρ.sets ρ.g) (hi : i ∈ U) (hS : i ∈ S) (k : ℕ) :
    ((ρ.sets k).map fun G => if i ∈ G ∧ G ⊆ U then (ρ.w G.length (G ∩ S).length : ℤ) else 0).sum =
      ∑ j ∈ Icc 1 k, (ρ.w k j : ℤ) * ((((U ∩ S).length - 1).choose (j - 1) * (ρ.g - (U ∩ S).length).choose (k - j) : ℕ) : ℤ) := by
  obtain ⟨u1, u2, u3⟩ := mem_sets.1 hU
  have a := count (fun x => decide (x ∈ U)) (fun x => decide (x ∈ S)) (List.range' 1 ρ.N) k fun j => ρ.w k j
  have b := count (fun x => decide (x ∈ U.erase i)) (fun x => decide (x ∈ S)) (List.range' 1 ρ.N) k fun j => ρ.w k j
  rw [filter_eq u2 u3] at a
  rw [filter_eq (u2.sublist List.erase_sublist) fun j hj => u3 j (List.mem_of_mem_erase hj)] at b
  have pm := List.perm_cons_erase hi
  have e1 := pm.countP_eq fun x => decide (x ∈ S)
  have e2 := pm.countP_eq fun x => !decide (x ∈ S)
  rw [List.countP_cons_of_pos (by simpa using hS)] at e1
  rw [List.countP_cons_of_neg (by simpa using hS)] at e2
  have e3 : U.length = U.countP (fun x => decide (x ∈ S)) + U.countP fun x => !decide (x ∈ S) := by
    simpa using List.length_eq_countP_add_countP (fun x => decide (x ∈ S)) (l := U)
  rw [e1, e2] at a
  rw [inter_count U S, e1, Nat.add_sub_cancel, show ρ.g - _ = (U.erase i).countP fun x => !decide (x ∈ S) by omega,
    ← conv_sub, ← a, ← b, eq_sub_iff_add_eq, Row.sets, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun G hG => ?_)
  have lk : G.length = k := (Pieces.mem_subsets.1 hG).1
  have c1 : (G.all fun x => decide (x ∈ U)) = true ↔ G ⊆ U := by simp [List.subset_def]
  have c2 : (G.all fun x => decide (x ∈ U.erase i)) = true ↔ G ⊆ U ∧ i ∉ G := by
    simp only [List.all_eq_true, decide_eq_true_iff, u2.nodup.mem_erase_iff, List.subset_def]
    exact ⟨fun h => ⟨fun c => (h _ c).2, fun c => (h _ c).1 rfl⟩, fun h x c => ⟨fun e => h.2 (e ▸ c), h.1 c⟩⟩
  simp only [c1, c2, inter_count, lk]
  by_cases x : G ⊆ U <;> by_cases y : i ∈ G <;> simp [x, y]
theorem sum_filter (l : List ℕ) (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℤ) :
    ((l.filter (P ·)).map f).sum = (l.map fun a => if P a then f a else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases c : P a <;> simp [c, ih]
theorem sum_holding (L : List Parties) (G : Parties) (f : Parties → ℤ) :
    ((holding L G).map fun n => f L[n]!).sum = (L.map fun U => if G ⊆ U then f U else 0).sum := by
  have e : L = (List.range L.length).map (L[·]!) := List.ext_getElem (by simp) fun n h _ => by simp [h]
  rw [holding, sum_filter]
  conv_rhs => rw [e, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun n _ => ?_)
  simp only [Function.comp_def]
theorem swap (A B : List ℕ) (f : ℕ → ℕ → ℤ) :
    (A.map fun a => (B.map fun b => f a b).sum).sum = (B.map fun b => (A.map fun a => f a b).sum).sum := by
  induction A with
  | nil => simp
  | cons a A ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]
theorem holding_filter (L : List Parties) {G : Parties} {i} (h : i ∈ G) :
    holding L G = (holding L [i]).filter (G ⊆ L[·]!) := by
  simp only [holding, List.filter_filter]
  refine List.filter_congr fun m _ => ?_
  generalize L[m]! = U
  simpa using fun c : G ⊆ U => c h
theorem sum_flat {α β : Type} (l : List α) (g : α → List β) (f : β → ℤ) :
    ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]
theorem weights {S : List ℕ} {i m} (hm : m ∈ ρ.held i) (hS : i ∈ S) :
    ((ρ.own i).map fun n => if ρ.groups[n]! ⊆ ρ.holders[m]! then (ρ.w ρ.groups[n]!.length (ρ.groups[n]! ∩ S).length : ℤ) else 0).sum =
      ((ρ.sizes.map fun s => ∑ j ∈ Icc 1 s.k, ρ.w s.k j * (((ρ.holders[m]! ∩ S).length - 1).choose (j - 1) *
        (ρ.g - (ρ.holders[m]! ∩ S).length).choose (s.k - j))).sum : ℕ) := by
  obtain ⟨h1, h2⟩ := mem_holding.1 hm
  have hU : ρ.holders[m]! ∈ ρ.sets ρ.g := by rw [getElem!_pos ρ.holders m h1]; exact List.getElem_mem h1
  generalize ρ.holders[m]! = U at *
  rw [Row.own, sum_holding ρ.groups [i] fun G => if G ⊆ U then (ρ.w G.length (G ∩ S).length : ℤ) else 0, Row.groups, sum_flat,
    Nat.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun s _ => ?_)
  simp only [Function.comp_def, Nat.cast_sum, Nat.cast_mul (ρ.w _ _)]
  rw [← inside hU (by simpa using h2) hS]
  refine congrArg List.sum (List.map_congr_left fun G _ => ?_)
  by_cases x : G ⊆ U <;> by_cases y : i ∈ G <;> simp [x, y]
theorem regroup (H O : List ℕ) (d A x w y z : ℕ → ℤ) (o : ℤ) (e : (O.map fun n => w n * z n).sum = (H.map fun m => A m * x m).sum) :
    (H.map fun m => (d m - o * A m) * x m).sum + (O.map fun n => -o * w n * y n).sum =
      (H.map fun m => d m * x m).sum - o * (O.map fun n => w n * (y n + z n)).sum := by
  have a : (H.map fun m => (d m - o * A m) * x m) = H.map fun m => d m * x m + -o * (A m * x m) := List.map_congr_left fun _ _ => by ring
  have b : (O.map fun n => -o * w n * y n) = O.map fun n => -o * (w n * y n) := List.map_congr_left fun _ _ => by ring
  rw [a, b, List.sum_map_add, List.sum_map_mul_left, List.sum_map_mul_left, ← e]
  simp only [mul_add, List.sum_map_add]
  ring
theorem rests_agree : RestsAgree := by
  intro ρ _ _ s i S _ hi p
  have e : ((ρ.own i).map fun n => (ρ.w ρ.groups[n]!.length (ρ.groups[n]! ∩ S).length : ℤ) *
      ((holding ρ.holders ρ.groups[n]!).map (s.piece · p)).sum).sum =
      ((ρ.held i).map fun m => ((ρ.sizes.map fun s => ∑ j ∈ Icc 1 s.k, ρ.w s.k j * (((ρ.holders[m]! ∩ S).length - 1).choose (j - 1) *
        (ρ.g - (ρ.holders[m]! ∩ S).length).choose (s.k - j))).sum : ℕ) * s.piece m p).sum := by
    rw [List.map_congr_left (l := ρ.held i) fun m hm => by rw [← weights hm hi, ← List.sum_map_mul_right], swap]
    refine congrArg List.sum (List.map_congr_left fun n hn => ?_)
    have hn : i ∈ ρ.groups[n]! := by simpa using (mem_holding.1 hn).2
    rw [holding_filter _ hn, sum_filter, ← List.sum_map_mul_left, Row.held]
    refine congrArg List.sum (List.map_congr_left fun m _ => ?_)
    split_ifs <;> simp
  unfold Pieces.Shares.rest Pieces.Shares.restByGroups Pieces.Shares.estimate Row.pieceWeight Row.noiseWeight
  exact regroup _ _ _ _ _ _ _ _ _ e
end Refine.RimeEarned.Guards
