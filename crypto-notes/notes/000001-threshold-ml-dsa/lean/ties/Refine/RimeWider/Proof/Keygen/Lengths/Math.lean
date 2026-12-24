import Refine.RimeWider.Proof.Keygen.Base
/-! # Dealers and the lengths of entries -/
noncomputable section
namespace Refine.RimeWider.Lengths
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

variable {φ : Fns} {ρ : Row}
theorem mem_dealt {i l m : ℕ} : m ∈ ρ.dealt φ i l ↔ m ∈ ρ.held φ l ∧ l ≠ i ∧ ρ.Deals φ i m := by
  simp [Row.dealt]
theorem held_nodup (i : ℕ) : (ρ.held φ i).Nodup := (holding_sorted _ _).imp fun h => h.ne
theorem sum_succ (f : ℕ → ℕ) {l : ℕ} (h : 1 ≤ l) :
    ((List.range' 1 (l + 1 - 1)).map f).sum = ((List.range' 1 (l - 1)).map f).sum + f l := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  rw [List.range'_concat]; simp [Nat.add_comm]
theorem sum_mono (f : ℕ → ℕ) {l l' : ℕ} (h : l ≤ l') :
    ((List.range' 1 (l - 1)).map f).sum ≤ ((List.range' 1 (l' - 1)).map f).sum := by
  induction h with
  | refl => exact le_rfl
  | @step k hk ih =>
    rcases Nat.eq_zero_or_pos k with rfl | c
    · simpa using ih
    · exact ih.trans (by rw [Nat.succ_eq_add_one, sum_succ f c]; omega)
theorem sent_succ (j : ℕ) {l : ℕ} (h : 1 ≤ l) : ρ.sent φ j (l + 1) = ρ.sent φ j l + (ρ.dealt φ j l).length := sum_succ _ h
theorem sent_mono (j : ℕ) {l l' : ℕ} (h : l ≤ l') : ρ.sent φ j l ≤ ρ.sent φ j l' := sum_mono _ h
theorem entryAt_succ (r : ℕ) {j : ℕ} (h : 1 ≤ j) : ρ.entryAt φ r (j + 1) = ρ.entryAt φ r j + ρ.bodyLen φ r j + 4627 := by
  unfold Row.entryAt; rw [sum_succ _ h, Nat.add_assoc]
theorem entryAt_mono (r : ℕ) {j j' : ℕ} (h : j ≤ j') : ρ.entryAt φ r j ≤ ρ.entryAt φ r j' := sum_mono _ h

/-- If each member of L meets P for one index at most, the parts of L by index are no longer than L together. -/
theorem parts_le (J : List ℕ) (hJ : J.Nodup) (P : ℕ → ℕ → Prop) (h : ∀ j j' m, P j m → P j' m → j = j') :
    ∀ L : List ℕ, (J.map fun j => (L.filter (P j ·)).length).sum ≤ L.length
  | [] => by simp
  | m :: L => by
    have one : (J.map fun j => if P j m then 1 else 0).sum ≤ 1 := by
      induction J with
      | nil => simp
      | cons a J ih =>
        have ⟨ha, hn⟩ := List.nodup_cons.1 hJ
        rw [List.map_cons, List.sum_cons]
        split_ifs with c
        · refine (Nat.add_le_add_left (List.sum_eq_zero fun x hx => ?_).le 1).trans le_rfl
          obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
          exact if_neg fun c' => ha (h _ _ _ c c' ▸ hb)
        · simpa using ih hn
    have e : (J.map fun j => ((m :: L).filter (P j ·)).length) =
        J.map fun j => (L.filter (P j ·)).length + if P j m then 1 else 0 :=
      List.map_congr_left fun j _ => by by_cases c : P j m <;> simp [c]
    rw [e, List.sum_map_add, List.length_cons]
    exact Nat.add_le_add (parts_le J hJ P h L) one
theorem sum_swap (J L : List ℕ) (f : ℕ → ℕ → ℕ) :
    (J.map fun j => (L.map (f j)).sum).sum = (L.map fun l => (J.map (f · l)).sum).sum := by
  induction J with
  | nil => simp
  | cons a J ih => simp only [List.map_cons, List.sum_cons, ih, List.sum_map_add]
theorem sum_le_mul (J : List ℕ) (f : ℕ → ℕ) (B : ℕ) (h : ∀ j ∈ J, f j ≤ B) : (J.map f).sum ≤ J.length * B := by
  have := List.sum_le_card_nsmul (J.map f) B (by simpa using h)
  simpa using this
theorem most_few (hρ : ρ ∈ rows) : ρ.N * ρ.most ≤ 18386775 := by
  have := (tame hρ).counts.1
  by_cases c : ρ.N ≤ 25
  · nlinarith
  · obtain ⟨ρ, h9, z₀, rfl⟩ := rows_cases hρ
    simp only [nine, List.mem_cons, List.not_mem_nil, or_false] at h9
    rcases h9 with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases z₀ <;> first
      | exact absurd (by decide) c
      | (unfold Row.most; rw [if_pos (by decide), Nat.choose_eq_descFactorial_div_factorial]; decide)
theorem all_sent (hρ : ρ ∈ rows) : (ρ.parties.map fun j => ρ.sent φ j (ρ.N + 1)).sum ≤ ρ.N * ρ.most := by
  unfold Row.sent
  rw [sum_swap ρ.parties _ fun j l => (ρ.dealt φ j l).length]
  refine (sum_le_mul _ _ ρ.most fun l _ => ?_).trans (by simp)
  refine (parts_le ρ.parties List.nodup_range' (fun j m => l ≠ j ∧ ρ.Deals φ j m) (fun j j' m a b => ?_) (ρ.held φ l)).trans
    (held_length hρ l) |>.trans' (le_of_eq ?_)
  · exact Option.some.inj (a.2.symm.trans b.2)
  · simp only [Row.dealt]; congr!
/-- A reply has fewer than 2^31 bytes. -/
theorem entryAt_lt (hρ : ρ ∈ rows) (r : ℕ) : ρ.entryAt φ r (ρ.N + 1) < 2 ^ 31 := by
  have t := tame hρ
  have ⟨_, _, hN, _⟩ := t.sizes
  have hm := most_few hρ
  have hg : ρ.grid ≤ 10 := by rcases t.grid with c | c <;> omega
  have small (B : ℕ) (h : ∀ j, ρ.bodyLen φ r j ≤ B) : ρ.entryAt φ r (ρ.N + 1) ≤ ρ.N * (B + 4627) := by
    unfold Row.entryAt
    exact (sum_le_mul _ _ (B + 4627) fun j _ => Nat.add_le_add_right (h j) _).trans (by simp)
  by_cases c2 : r = 2
  · subst c2
    have := all_sent (φ := φ) hρ
    unfold Row.entryAt
    simp only [Row.bodyLen, Nat.add_sub_cancel, List.sum_map_add, List.sum_map_mul_left, List.map_const', List.sum_replicate,
      List.length_range', smul_eq_mul]
    unfold Row.parties at this
    omega
  by_cases c3 : r = 3
  · subst c3
    have := small (64 * ρ.most) fun j => Nat.mul_le_mul_left _ (held_length hρ j)
    nlinarith
  have := small 100000 fun j => by unfold Row.bodyLen; split <;> omega
  omega
theorem bodyLen_lt (hρ : ρ ∈ rows) (r : ℕ) {j : ℕ} (hj : j ∈ ρ.parties) : ρ.bodyLen φ r j + 4627 < 2 ^ 31 := by
  have ⟨h1, h2⟩ := mem_parties.1 hj
  have := entryAt_lt (φ := φ) hρ r
  have := entryAt_succ (φ := φ) (ρ := ρ) r h1
  have := entryAt_mono (φ := φ) (ρ := ρ) r (show j + 1 ≤ ρ.N + 1 by omega)
  omega

/-- The least member heads the rising list. -/
theorem head_members {S : Parties} {j : ℕ} : (members S).head? = some j ↔ j ∈ S ∧ ∀ i ∈ S, j ≤ i := by
  have hs : (members S).Pairwise (· ≤ ·) := Finset.pairwise_sort S _
  have hm : ∀ i, i ∈ members S ↔ i ∈ S := fun _ => mem_members
  rcases e : members S with _ | ⟨a, l⟩
  · rw [e] at hm
    simp only [List.head?_nil, reduceCtorEq, false_iff, not_and]
    exact fun h => absurd ((hm j).2 h) (by simp)
  · rw [e] at hm hs
    have least : ∀ i ∈ S, a ≤ i := fun i hi => by
      rcases List.mem_cons.1 ((hm i).2 hi) with rfl | h
      exacts [le_rfl, List.rel_of_pairwise_cons hs h]
    simp only [List.head?_cons, Option.some.injEq]
    exact ⟨fun h => h ▸ ⟨(hm a).1 (by simp), least⟩, fun ⟨h1, h2⟩ => le_antisymm (least j h1) (h2 a ((hm a).1 (by simp)))⟩
/-- All seeds that j sends, counted by piece. -/
theorem sent_all (hs : ∀ S ∈ ρ.holders φ, S ⊆ Finset.Icc 1 ρ.N) (j : ℕ) : ρ.sent φ j (ρ.N + 1) =
    ((List.range (ρ.holders φ).length).map fun m => if ρ.Deals φ j m then ((ρ.holders φ)[m]!).card - 1 else 0).sum := by
  have count (p : ℕ → Prop) [DecidablePred p] (L : List ℕ) : (L.filter (p ·)).length = (L.map fun a => if p a then 1 else 0).sum := by
    induction L with
    | nil => rfl
    | cons a L ih => by_cases c : p a <;> simp [c, ih, Nat.add_comm]
  have e (l : ℕ) : (ρ.dealt φ j l).length = ((List.range (ρ.holders φ).length).map fun m =>
      if l ∈ (ρ.holders φ)[m]! ∧ l ≠ j ∧ ρ.Deals φ j m then 1 else 0).sum := by
    rw [← count fun m => l ∈ (ρ.holders φ)[m]! ∧ l ≠ j ∧ ρ.Deals φ j m, Row.dealt, Row.held, holding, List.filter_filter]
    exact congrArg _ (List.filter_congr fun m _ => by simp [and_comm, Bool.and_assoc])
  rw [Row.sent, Nat.add_sub_cancel, List.map_congr_left fun l _ => e l, sum_swap]
  refine congrArg _ (List.map_congr_left fun m hm => ?_)
  have hm := List.mem_range.1 hm
  have sub := hs _ (getElem!_pos (ρ.holders φ) m hm ▸ List.getElem_mem hm)
  rw [← count fun l => l ∈ (ρ.holders φ)[m]! ∧ l ≠ j ∧ ρ.Deals φ j m]
  split_ifs with c
  · rw [← Finset.card_erase_of_mem (head_members.1 c).1, ← List.toFinset_card_of_nodup ((List.nodup_range' ..).filter _)]
    refine congrArg _ (Finset.ext fun l => ?_)
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range'_1, decide_eq_true_eq, Finset.mem_erase, c, and_true]
    exact ⟨fun k => ⟨k.2.2, k.2.1⟩, fun k => ⟨have := Finset.mem_Icc.1 (sub k.2); by omega, k.2, k.1⟩⟩
  · simp [c]
theorem mem_held {i m : ℕ} : m ∈ ρ.held φ i ↔ m < (ρ.holders φ).length ∧ i ∈ (ρ.holders φ)[m]! := by
  rw [Row.held, mem_holding, Finset.singleton_subset_iff]
/-- The dealer of a piece holds it. The dealer of a piece of i is a party up to i, and no other party deals that piece. -/
theorem deals_held {i m : ℕ} (h : ρ.Deals φ i m) : m ∈ ρ.held φ i := by
  have hi := (head_members.1 h).1
  refine mem_held.2 ⟨?_, hi⟩
  by_contra c
  rw [getElem!_neg (ρ.holders φ) m c] at hi
  exact absurd hi (Finset.notMem_empty i)
theorem dealer_of (hF : Fills φ ρ) (hρ : ρ ∈ rows) {i m : ℕ} (h : m ∈ ρ.held φ i) : let j := (members (ρ.holders φ)[m]!).head!
    j ∈ ρ.parties ∧ j ≤ i ∧ ∀ l, ρ.Deals φ l m ↔ l = j := by
  intro j
  have ⟨hm, hi⟩ := mem_held.1 h
  have hU : (ρ.holders φ)[m]! ∈ ρ.holders φ := by rw [getElem!_pos (ρ.holders φ) m hm]; exact List.getElem_mem hm
  have e : (members (ρ.holders φ)[m]!).head? = some j := by
    have := mem_members.2 hi
    simp only [j]
    rcases k : members (ρ.holders φ)[m]! with _ | ⟨a, l⟩
    · rw [k] at this; simp at this
    · rfl
  have ⟨h1, h2⟩ := head_members.1 e
  refine ⟨mem_parties.2 (Finset.mem_Icc.1 ((holders_mem hF hρ hU).2 h1)), h2 i hi, fun l => ?_⟩
  unfold Row.Deals; rw [e]; simp [eq_comm]
end Refine.RimeWider.Lengths
