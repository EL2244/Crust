import Refine.MoulinMajorityFull.Proof.LinkLists
open Common MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof
variable {G : Setup}

def listedTest (j : Party G) (y : MoulinMajority.Field G × Option (Party G)) : Bool := decide (y.2 = some j ∧ ¬ y.1 matches .sum ..)
def ListsAt (t : MoulinMajority.Task G) (j : Party G) (f : MoulinMajority.Field G) : Bool := Listed f && decide (j ∈ f.senders t)

def fieldSlots (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) : List (MoulinMajority.Field G × Option (Party G)) :=
  (((f.senders t).map some ++ [none]).zip (f.common t)).map fun (y : Option (Party G) × (Form × ℕ)) => (f, y.1)

theorem commonSlots_cons (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) (F : List (MoulinMajority.Field G)) :
    commonSlots t (f :: F) = fieldSlots t f ++ commonSlots t F := by
  simp [commonSlots, fieldSlots]

theorem fieldSlots_length (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) : (fieldSlots t f).length = (f.common t).length := by
  simp only [fieldSlots, List.length_map, List.length_zip, List.length_append, List.length_map, List.length_singleton]
  have := common_length_le t f
  omega

theorem zip_senders {α β : Type} (f : MoulinMajority.Field G) (g : α → β) (c : List (Option α)) : ∀ s : List α,
    ((s.map some ++ c).zip (s.map g)).map (fun (y : Option α × β) => (f, y.1)) = s.map fun x => (f, some x)
  | [] => by simp
  | x :: s => by simp only [List.map_cons, List.cons_append, List.zip_cons_cons]; rw [zip_senders f g c s]

theorem fieldSlots_listed (t : MoulinMajority.Task G) (f : MoulinMajority.Field G) (hf : Listed f = true) :
    fieldSlots t f = (f.senders t).map fun s => (f, some s) := by
  cases f <;> simp only [Listed, Bool.false_eq_true] at hf
  · exact zip_senders _ (fun _ => ([], 64)) [none] (t.partyList ++ t.receiverList)
  · exact zip_senders _ _ [none] _
  · exact zip_senders _ _ [none] _

theorem listsAt_of_test (t : MoulinMajority.Task G) (j : Party G) (f : MoulinMajority.Field G) (y : MoulinMajority.Field G × Option (Party G))
    (hy : y ∈ fieldSlots t f) (ht : listedTest j y = true) : ListsAt t j f = true := by
  by_cases hl : Listed f = true
  · rw [fieldSlots_listed t f hl] at hy
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hy
    simp only [listedTest, Option.some.injEq, decide_eq_true_eq] at ht
    rw [← ht.1] at *
    simp [ListsAt, hl, hs]
  · exfalso
    have hf1 : y.1 = f := by
      unfold fieldSlots at hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.1 hy
      rfl
    simp only [listedTest, hf1, decide_eq_true_eq] at ht
    cases f <;> simp_all [fieldSlots, Field.common, Field.senders, Listed, List.zip]

theorem not_sum_of_listed (f : MoulinMajority.Field G) : Listed f = true → ¬ (f matches .sum ..) := by
  cases f <;> intro h <;> first | (simp; done) | cases h

theorem find_block (f : MoulinMajority.Field G) (j : Party G) (hsum : ¬ (f matches .sum ..)) : ∀ (s : List (Party G)) (P : List Bytes),
    P.length = s.length → j ∈ s →
    (((s.map fun x => (f, some x)).zip P).find? fun y => listedTest j y.1) = some ((f, some j), P.getD (s.idxOf j) [])
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: s, [], h, _ => by simp at h
  | x :: s, p :: P, h, hj => by
    simp only [List.map_cons, List.zip_cons_cons, List.find?_cons]
    by_cases e : x = j
    · subst e
      simp [listedTest, hsum, List.idxOf_cons_self]
    · have hj' : j ∈ s := by
        rcases List.mem_cons.1 hj with h' | h'
        · exact absurd h'.symm e
        · exact h'
      have ht : listedTest j (f, some x) = false := by simp [listedTest, e]
      simp only [ht]
      rw [find_block f j hsum s P (by simpa using h) hj']
      have hx : List.idxOf j (x :: s) = List.idxOf j s + 1 := by
        simp [e]
      rw [hx]
      rfl

theorem zip_append_any {α β : Type} : ∀ (A B : List α) (P : List β),
    (A ++ B).zip P = A.zip (P.take A.length) ++ B.zip (P.drop A.length)
  | [], B, P => by simp
  | a :: A, B, [] => by simp
  | a :: A, B, p :: P => by simp [zip_append_any A B P]

theorem find_block_none (t : MoulinMajority.Task G) (j : Party G) (f : MoulinMajority.Field G) (hf : ListsAt t j f = false) (P : List Bytes) :
    (((fieldSlots t f).zip P).find? fun y => listedTest j y.1) = none := by
  refine List.find?_eq_none.2 fun y hy ht => ?_
  have := listsAt_of_test t j f y.1 (List.of_mem_zip hy).1 ht
  rw [hf] at this; exact Bool.false_ne_true this

theorem find_slots_none (t : MoulinMajority.Task G) (j : Party G) : ∀ (F : List (MoulinMajority.Field G)) (P : List Bytes),
    (∀ f ∈ F, ListsAt t j f = false) → (((commonSlots t F).zip P).find? fun y => listedTest j y.1) = none
  | [], _, _ => by simp [commonSlots]
  | f :: F, P, h => by
    rw [commonSlots_cons, zip_append_any, List.find?_append,
      find_block_none t j f (h f List.mem_cons_self) _,
      find_slots_none t j F _ (fun g hg => h g (List.mem_cons_of_mem _ hg))]
    rfl

theorem find_slots_some (t : MoulinMajority.Task G) (j : Party G) : ∀ (F : List (MoulinMajority.Field G)) (P : List Bytes) (i0 : ℕ) (hi : i0 < F.length),
    P.length = (commonSlots t F).length → ListsAt t j F[i0] = true → (∀ i (h : i < F.length), i < i0 → ListsAt t j F[i] = false) →
    (((commonSlots t F).zip P).find? fun y => listedTest j y.1) =
      some ((F[i0], some j), P.getD ((commonSlots t (F.take i0)).length + (F[i0].senders t).idxOf j) [])
  | [], _, i0, hi, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | f :: F, P, 0, _, hP, hL, _ => by
    simp only [List.getElem_cons_zero] at hL ⊢
    have hl : Listed f = true ∧ j ∈ f.senders t := by simpa [ListsAt] using hL
    have hs := fieldSlots_listed t f hl.1
    have hlen : (fieldSlots t f).length = (f.senders t).length := by rw [hs, List.length_map]
    rw [commonSlots_cons, List.length_append] at hP
    have hk : (f.senders t).idxOf j < (f.senders t).length := List.idxOf_lt_length_of_mem hl.2
    rw [commonSlots_cons, zip_append_any, List.find?_append, hs,
      find_block f j (not_sum_of_listed f hl.1) (f.senders t) (P.take _) (by rw [List.length_take, List.length_map]; omega) hl.2]
    simp only [Option.some_or, List.take_zero, commonSlots, List.flatMap_nil, List.length_nil, Nat.zero_add]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take]
    simp only [List.length_map, hk, if_true]
  | f :: F, P, i + 1, hi, hP, hL, hU => by
    simp only [List.getElem_cons_succ] at hL ⊢
    have h0 : ListsAt t j f = false := by
      have := hU 0 (by simp) (by omega); rwa [List.getElem_cons_zero] at this
    rw [commonSlots_cons, List.length_append] at hP
    have hU' : ∀ i' (h' : i' < F.length), i' < i → ListsAt t j F[i'] = false := fun i' h' ne => by
      have := hU (i' + 1) (by simp; omega) (by omega); rwa [List.getElem_cons_succ] at this
    rw [commonSlots_cons, zip_append_any, List.find?_append, find_block_none t j f h0 _, Option.none_or,
      find_slots_some t j F (P.drop _) i (by simpa using hi) (by rw [List.length_drop]; omega) hL hU']
    simp only [List.take_succ_cons, commonSlots_cons, List.length_append]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_assoc]
end Refine.MoulinMajorityFull
