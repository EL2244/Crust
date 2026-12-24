import Refine.MoulinMajorityFull.Proof.CodeMath
import Refine.MoulinMajorityFull.Proof.Quorum
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Gauss.Numbers.Bridge
import Moulin.Proof.Oracle.Lifted.Base
/-! # The places of a quorum as the game's parties

A place counts the parties of a run from 0: first the old parties and then the new ones, each in rising order. -/
open MoulinMajority MoulinMajority.Packed
open moulin_majority_full.quorum
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset
variable {G : Setup}

def allParties (t : MoulinMajority.Task G) : List (Party G) := t.partyList ++ t.receiverList
/-- The new party at place k among the new parties, counted from 0, has the evaluation point k + 1. -/
def NewPoints (t : MoulinMajority.Task G) : Prop := ∀ k (h : k < t.receiverList.length), G.point t.receiverList[k] = k + 1
def inSide (t : MoulinMajority.Task G) (s : Side) (p : ℕ) : Prop := (placesOf t s).1 ≤ p ∧ p < (placesOf t s).2
instance (t : MoulinMajority.Task G) (s : Side) (p : ℕ) : Decidable (inSide t s p) :=
  inferInstanceAs (Decidable (_ ∧ _))
def targetOf (t : MoulinMajority.Task G) (s : Side) : ℕ × ℕ :=
  if t.slots = 0 ∨ s = .New then placesOf t s else ((placesOf t s).1, min (placesOf t s).2 t.signers.card)
def inTarget (t : MoulinMajority.Task G) (s : Side) (p : ℕ) : Prop := (targetOf t s).1 ≤ p ∧ p < (targetOf t s).2
instance (t : MoulinMajority.Task G) (s : Side) (p : ℕ) : Decidable (inTarget t s p) :=
  inferInstanceAs (Decidable (_ ∧ _))
def circleSide : Side → Side | .New => .New | _ => .Dealers
def degreeOf (t : MoulinMajority.Task G) : Side → ℕ | .New => newF t | _ => t.f
def seededOf (t : MoulinMajority.Task G) (s : Side) (i : ℕ) : List ℕ :=
  let a := (placesOf t (circleSide s)).1; let w := (placesOf t (circleSide s)).2 - a
  (List.range' 1 (degreeOf t s + 1)).map fun k => a + (i + k) % w
def partnersOf (t : MoulinMajority.Task G) (p : ℕ) : List ℕ :=
  let s := if p < dealersEnd t ∨ t.slots ≠ 0 then Side.All else .Dealers
  (List.range' (placesOf t s).1 ((placesOf t s).2 - (placesOf t s).1)).erase p
def dealSide (t : MoulinMajority.Task G) (b : Bool) : Side := if b then (if t.receivers = ∅ then .Old else .New) else .Dealers

variable {t : MoulinMajority.Task G}

theorem news_nil_of (h : ¬ ∃ S k ρ, t = .reshare S k ρ) : t.receiverList = [] := by
  cases t with
  | reshare S k ρ => exact absurd ⟨S, k, ρ, rfl⟩ h
  | keygen ρ => simp [Task.receiverList, Task.receivers]
  | batch S k K => simp [Task.receiverList, Task.receivers]

theorem olds_nodup' (t : MoulinMajority.Task G) : t.partyList.Nodup := Finset.sort_nodup _ _
theorem news_nodup (t : MoulinMajority.Task G) : t.receiverList.Nodup := Finset.sort_nodup _ _
theorem mem_olds {j : Party G} : j ∈ t.partyList ↔ j ∈ t.parties := Finset.mem_sort _
theorem mem_news {j : Party G} : j ∈ t.receiverList ↔ j ∈ t.receivers := Finset.mem_sort _

theorem olds_news_disjoint (ht : t.Ok) {j : Party G} (h : j ∈ t.partyList) : j ∉ t.receiverList := by
  cases t with
  | reshare S key ρ =>
    intro hn
    have a : j ∈ G.members key.committee := ht.1 (mem_olds.1 h)
    have b : j ∈ G.members ρ := mem_news.1 hn
    simp only [Setup.members, Finset.mem_filter, Finset.mem_univ, true_and] at a b
    exact ht.2.2.2.1 (b ▸ a)
  | keygen ρ => simp [Task.receiverList, Task.receivers]
  | batch S k K => simp [Task.receiverList, Task.receivers]

theorem allParties_nodup (ht : t.Ok) : (allParties t).Nodup :=
  List.nodup_append.2 ⟨olds_nodup' t, news_nodup t, fun _ ha _ hb e => olds_news_disjoint ht ha (e ▸ hb)⟩

theorem dealersEnd_le (t : MoulinMajority.Task G) : dealersEnd t ≤ t.partyList.length := by
  cases t <;> simp [dealersEnd]

theorem take_min_len {α} (l : List α) (n : ℕ) : l.take (min l.length n) = l.take n := by
  rcases le_total l.length n with h | h
  · rw [min_eq_left h, List.take_length, List.take_of_length_le h]
  · rw [min_eq_right h]
theorem dealers_eq (t : MoulinMajority.Task G) : t.dealers = t.partyList.take (dealersEnd t) := by
  cases t with
  | reshare S key ρ => simp [dealersEnd, Task.dealers, Task.partyList, Task.parties]
  | keygen ρ => simp only [dealersEnd, Task.dealers]; exact (take_min_len _ _).symm
  | batch S k K => simp only [dealersEnd, Task.dealers]; exact (take_min_len _ _).symm

theorem getElem_mem_cut {α} {l : List α} (hl : l.Nodup) {p a b : ℕ} (hp : p < l.length) (hab : a ≤ b) :
    l[p] ∈ (l.drop a).take (b - a) ↔ a ≤ p ∧ p < b := by
  constructor
  · intro m
    obtain ⟨q, hq, e⟩ := List.getElem_of_mem m
    simp only [List.getElem_take, List.getElem_drop] at e
    have := (hl.getElem_inj_iff).1 e
    simp only [List.length_take, List.length_drop] at hq
    omega
  · rintro ⟨h1, h2⟩
    refine List.mem_iff_getElem.2 ⟨p - a, by simp; omega, ?_⟩
    simp only [List.getElem_take, List.getElem_drop]
    congr 1; omega

theorem placesOf_le (t : MoulinMajority.Task G) (s : Side) : (placesOf t s).1 ≤ (placesOf t s).2 := by
  cases s <;> simp [placesOf]

theorem inSide_iff (ht : t.Ok) (s : Side) {p : ℕ} (hp : p < (allParties t).length) :
    inSide t s p ↔ (allParties t)[p] ∈ sideParties t s := by
  rw [← placesOf_parties, inSide]
  exact (getElem_mem_cut (allParties_nodup ht) hp (placesOf_le t s)).symm

theorem dealersEnd_parties (ht : t.Ok) {p : ℕ} (hp : p < (allParties t).length) :
    p < dealersEnd t ↔ (allParties t)[p] ∈ t.dealers := by
  have := inSide_iff ht .Dealers hp
  simp only [inSide, placesOf, Nat.zero_le, true_and, sideParties] at this
  exact this

theorem placesOf_le_length (t : MoulinMajority.Task G) (s : Side) : (placesOf t s).2 ≤ (allParties t).length := by
  have := dealersEnd_le t
  have := signers_le t
  cases s <;> simp only [placesOf, allParties, List.length_append] <;> omega

theorem range_map_getElem {α} (l : List α) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ l.length) :
    (List.range' a (b - a)).map (l[·]?) = ((l.drop a).take (b - a)).map some := by
  apply List.ext_getElem (by simp; omega)
  intro q h1 h2
  simp only [List.length_map, List.length_range'] at h1
  simp only [List.getElem_map, List.getElem_range', List.getElem_take, List.getElem_drop]
  rw [List.getElem?_eq_getElem (by omega)]
  simp

theorem sideParties_map (t : MoulinMajority.Task G) (s : Side) :
    (List.range' (placesOf t s).1 ((placesOf t s).2 - (placesOf t s).1)).map ((allParties t)[·]?) =
      (sideParties t s).map some := by
  rw [range_map_getElem _ (placesOf_le t s) (placesOf_le_length t s)]
  unfold allParties
  rw [placesOf_parties]

theorem dealSide_parties (t : MoulinMajority.Task G) (b : Bool) : sideParties t (dealSide t b) = t.holders b := by
  cases b
  · rfl
  · by_cases h : t.receivers = ∅ <;> simp [dealSide, sideParties, Task.holders, Task.partyList, Task.receiverList, h]

theorem map_getElem_erase {α} {L : List α} (hL : L.Nodup) {l : List ℕ} (hb : ∀ x ∈ l, x < L.length) {p : ℕ}
    (hp : p < L.length) : (l.erase p).map (L[·]?) = (l.map (L[·]?)).erase (some L[p]) := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx : x < L.length := hb x (by simp)
    rw [List.erase_cons, List.map_cons, List.erase_cons, List.getElem?_eq_getElem hx]
    by_cases e : x = p
    · subst e; simp
    · have ne : ¬ (some L[x] == some L[p]) = true := by
        simp only [beq_iff_eq, Option.some.injEq]; exact fun h => e ((hL.getElem_inj_iff).1 h)
      have ne' : ¬ (x == p) = true := by simpa using e
      rw [if_neg ne', if_neg ne, List.map_cons, List.getElem?_eq_getElem hx, ih fun y hy => hb y (by simp [hy])]

theorem partnersOf_parties (ht : t.Ok) {p : ℕ} (hp : p < (allParties t).length) :
    (partnersOf t p).map ((allParties t)[·]?) = (t.partners (allParties t)[p]).map some := by
  have hd := dealersEnd_parties ht hp
  have e : ∀ s, s = (if p < dealersEnd t ∨ t.slots ≠ 0 then Side.All else .Dealers) →
      sideParties t s = if (allParties t)[p] ∈ t.dealers ∨ t.slots ≠ 0 then t.partyList ++ t.receiverList else t.dealers := by
    rintro s rfl; split_ifs with a b b <;> first | rfl | exact absurd (a.imp_left hd.1) b | exact absurd (b.imp_left hd.2) a
  unfold partnersOf Task.partners
  dsimp only
  rw [← e _ rfl, map_getElem_erase (allParties_nodup ht) _ hp, sideParties_map,
    List.map_erase (Option.some_injective _)]
  · convert rfl
  intro x hx; rw [List.mem_range'_1] at hx; have := placesOf_le_length t (if p < dealersEnd t ∨ t.slots ≠ 0 then .All else .Dealers); omega

theorem others_parties (ht : t.Ok) (s : Side) {p : ℕ} (hp : p < (allParties t).length) :
    (sideParties t s).length - (if inSide t s p then 1 else 0) = ((sideParties t s).erase (allParties t)[p]).length := by
  by_cases h : inSide t s p
  · rw [if_pos h, List.length_erase_of_mem ((inSide_iff ht s hp).1 h)]
  · rw [if_neg h, List.erase_of_not_mem (fun m => h ((inSide_iff ht s hp).2 m))]; rfl

theorem targetOf_zero (h : t.slots = 0) (s : Side) : targetOf t s = placesOf t s := if_pos (.inl h)
theorem news_nil_of_packed (h : t.slots ≠ 0) : t.receiverList = [] := news_nil_of fun ⟨_, _, _, e⟩ => h (e ▸ rfl)
theorem targetOf_le (t : MoulinMajority.Task G) (s : Side) : (targetOf t s).1 ≤ (targetOf t s).2 ∧ (targetOf t s).2 ≤ (allParties t).length := by
  have a := placesOf_le t s
  have b := placesOf_le_length t s
  unfold targetOf
  split
  · exact ⟨a, b⟩
  · cases s <;> simp_all [placesOf] <;> omega
theorem targetOf_parties (t : MoulinMajority.Task G) (s : Side) :
    ((allParties t).drop (targetOf t s).1).take ((targetOf t s).2 - (targetOf t s).1) = targetParties t s := by
  have e := placesOf_parties t s
  unfold targetOf targetParties allParties
  by_cases z : t.slots = 0
  · rw [if_pos (.inl z), if_pos z, e]
  · rw [if_neg z, ← e]
    by_cases n : s = .New
    · subst n; simp [placesOf, news_nil_of_packed z]
    · have s0 : (placesOf t s).1 = 0 := by cases s <;> first | rfl | exact absurd rfl n
      rw [if_neg (by simp [z, n]), List.take_take, s0, Nat.sub_zero, Nat.sub_zero, min_comm]

theorem inTarget_iff (ht : t.Ok) (s : Side) {p : ℕ} (hp : p < (allParties t).length) :
    inTarget t s p ↔ (allParties t)[p] ∈ targetParties t s := by
  rw [inTarget, ← targetOf_parties, getElem_mem_cut (allParties_nodup ht) hp (targetOf_le t s).1]
theorem others_targets (ht : t.Ok) (s : Side) {p : ℕ} (hp : p < (allParties t).length) :
    (targetParties t s).length - (if inTarget t s p then 1 else 0) = ((targetParties t s).erase (allParties t)[p]).length := by
  by_cases h : inTarget t s p
  · rw [if_pos h, List.length_erase_of_mem ((inTarget_iff ht s hp).1 h)]
  · rw [if_neg h, List.erase_of_not_mem (fun m => h ((inTarget_iff ht s hp).2 m))]; rfl
theorem targetParties_nodup (ht : t.Ok) (s : Side) : (targetParties t s).Nodup := by
  rw [← targetOf_parties]
  exact (allParties_nodup ht).sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _))
theorem signers_parties (ht : t.Ok) {p : ℕ} (hp : p < (allParties t).length) : p < t.signers.card ↔ (allParties t)[p] ∈ holders t true := by
  have := inSide_iff ht .Signers hp
  simpa only [inSide, placesOf, Nat.zero_le, true_and, sideParties] using this

theorem targetParties_old (h : t.slots ≠ 0) : targetParties t .Old = holders t true := by
  rw [targetParties, if_neg h, signers_sort]; rfl
theorem targetParties_signers (t : MoulinMajority.Task G) : targetParties t .Signers = holders t true := by
  unfold targetParties; split
  · rfl
  · exact List.take_of_length_le (by simp [sideParties, holders])
theorem targetParties_length (t : MoulinMajority.Task G) (s : Side) : (targetParties t s).length = (targetOf t s).2 - (targetOf t s).1 := by
  have := targetOf_le t s
  rw [← targetOf_parties, List.length_take, List.length_drop]; omega

end Refine.MoulinMajorityFull
