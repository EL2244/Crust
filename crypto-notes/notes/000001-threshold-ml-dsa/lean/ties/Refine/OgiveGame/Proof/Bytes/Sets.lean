import Refine.OgiveGame.Proof.Bytes.Numbers
/-! # Sets, seats and places -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Function
open Common hiding part
open Rust (le number fix)
open Fips204 (part)
open Refine.Mldsa (read)
open _root_.Ogive (Bits Hash Key Salt Word Counts Bodies Seats below Resp pack20)
variable {N : ℕ} {f : Shape} {Y : Setup f}

/-! ## Sets -/
theorem setOf_eq (G : Finset (Fin N)) : setOf G = wordOf N fun e => decide (∃ h : e < N, ⟨e, h⟩ ∈ G) := by
  rw [setOf, wordOf, ← Fin.sum_univ_eq_sum_range (fun e => if decide (∃ h : e < N, ⟨e, h⟩ ∈ G) then 2 ^ e else 0) N, ← sum_filter]
  exact sum_congr (by ext i; simp) fun _ _ => rfl
theorem setOf_lt (G : Finset (Fin N)) : setOf G < 2 ^ N := setOf_eq G ▸ wordOf_lt _
theorem testBit_setOf' (G : Finset (Fin N)) (e : ℕ) : (setOf G).testBit e ↔ ∃ h : e < N, ⟨e, h⟩ ∈ G := by
  rw [setOf_eq, testBit_wordOf]; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨fun h => h.2, fun h => ⟨h.1, h⟩⟩
theorem testBit_setOf (G : Finset (Fin N)) (i : Fin N) : (setOf G).testBit i ↔ i ∈ G := by rw [testBit_setOf']; simp
theorem setOf_injective : Injective (setOf : Finset (Fin N) → ℕ) := fun G H h => by
  ext i; rw [← testBit_setOf, ← testBit_setOf, h]
theorem has_setOf (hN : N ≤ 16) (G : Finset (Fin N)) (i : Fin N) : has (setOf G) (i + 1) ↔ i ∈ G := by
  have := i.2
  rw [has, Nat.add_sub_cancel, testBit_setOf]; exact ⟨fun h => h.2.2, fun h => ⟨by omega, by omega, h⟩⟩
theorem has_setOf' (hN : N ≤ 16) (G : Finset (Fin N)) (j : ℕ) : has (setOf G) j ↔ ∃ i ∈ G, j = i.val + 1 := by
  refine ⟨fun h => ?_, fun ⟨i, hi, e⟩ => e ▸ (has_setOf hN G i).2 hi⟩
  obtain ⟨c, k⟩ := (testBit_setOf' G _).1 h.2.2
  exact ⟨_, k, by have := h.1; simp; omega⟩
theorem setOf_le (hN : N ≤ 16) (G : Finset (Fin N)) : setOf G < 2 ^ 16 := (setOf_lt G).trans_le (Nat.pow_le_pow_right (by decide) hN)
/-- Two numbers below 2^16 with the same members are equal. -/
theorem set_ext {S T : ℕ} (hS : S < 2 ^ 16) (hT : T < 2 ^ 16) (h : ∀ j, has S j ↔ has T j) : S = T :=
  Nat.eq_of_testBit_eq fun e => by
    by_cases c : e < 16
    · have := h (e + 1)
      simp only [has, Nat.add_sub_cancel, show 1 ≤ e + 1 by omega, show e + 1 ≤ 16 by omega, true_and] at this
      exact Bool.eq_iff_iff.2 this
    · have p : 2 ^ 16 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
      rw [Nat.testBit_lt_two_pow (hS.trans_le p), Nat.testBit_lt_two_pow (hT.trans_le p)]
theorem setOf_filter (hN : N ≤ 16) {S : ℕ} (hS : S < 2 ^ 16) (h : ∀ j, has S j → j ≤ N) : setOf {i : Fin N | has S (i + 1)} = S :=
  set_ext (setOf_le hN _) hS fun j => by
    rw [has_setOf' hN]
    refine ⟨fun ⟨i, hi, e⟩ => e ▸ (mem_filter.1 hi).2, fun k => ?_⟩
    have := h j k; have := k.1
    exact ⟨⟨j - 1, by omega⟩, mem_filter.2 ⟨mem_univ _, by simpa [show j - 1 + 1 = j by omega] using k⟩, by simp; omega⟩
theorem filter_setOf (hN : N ≤ 16) (G : Finset (Fin N)) : ({i : Fin N | has (setOf G) (i + 1)} : Finset _) = G := by
  ext i; simp [has_setOf hN]
theorem size_setOf (hN : N ≤ 16) (G : Finset (Fin N)) : size (setOf G) = #G := by
  rw [size, ← List.toFinset_card_of_nodup (members_nodup _), ← card_image_of_injective G (f := fun i => i.val + 1) fun a b h => Fin.ext (by simpa using h)]
  congr 1; ext j
  simp only [List.mem_toFinset, mem_members, has_setOf' hN, mem_image, eq_comm]
theorem setOf_singleton (i : Fin N) : setOf {i} = single (i + 1) := by simp [setOf, single]
theorem setOf_union (hN : N ≤ 16) (G H : Finset (Fin N)) : setOf (G ∪ H) = setOf G ||| setOf H :=
  set_ext (setOf_le hN _) (Nat.or_lt_two_pow (setOf_le hN _) (setOf_le hN _)) fun j => by
    simp only [has_or, has_setOf' hN, mem_union, or_and_right, exists_or]
theorem setOf_inter (hN : N ≤ 16) (G H : Finset (Fin N)) : setOf (G ∩ H) = setOf G &&& setOf H :=
  set_ext (setOf_le hN _) (Nat.and_lt_two_pow _ (setOf_le hN _)) fun j => by
    simp only [has_and, has_setOf' hN, mem_inter]
    exact ⟨fun ⟨i, h, e⟩ => ⟨⟨i, h.1, e⟩, i, h.2, e⟩, fun ⟨⟨i, h, e⟩, l, k, e'⟩ => ⟨i, ⟨h, (Fin.ext (by omega) : l = i) ▸ k⟩, e⟩⟩
theorem setOf_pair (hN : N ≤ 16) (i l : Fin N) : setOf {i, l} = single (i + 1) ||| single (l + 1) := by
  rw [insert_eq, setOf_union hN, setOf_singleton, setOf_singleton]
theorem members_sorted (S : ℕ) : (members S).Pairwise (· < ·) := (List.pairwise_lt_range').filter _
theorem sorted_ext {a b : List ℕ} (ha : a.Pairwise (· < ·)) (hb : b.Pairwise (· < ·)) (h : ∀ x, x ∈ a ↔ x ∈ b) : a = b :=
  List.Perm.eq_of_pairwise (fun _ _ _ _ u v => absurd u (Nat.lt_asymm v)) ha hb
    ((List.perm_ext_iff_of_nodup (ha.imp Nat.ne_of_lt) (hb.imp Nat.ne_of_lt)).2 h)
theorem keyName_comm (i l : ℕ) : keyName i l = keyName l i := by rw [keyName, keyName, min_comm, max_comm]
@[simp] theorem keyName_length (i l : ℕ) : (keyName i l).length = 32 := by simp [keyName, zeros]

/-! ## Setups -/
theorem formOf_three : formOf f = .three ↔ f = .three := by rcases f with _ | _ | _ <;> simp [formOf]
theorem formOf_slots : formOf f = .slots ↔ f = .pairs true := by rcases f with _ | _ | _ <;> simp [formOf]
theorem Setup.Fit.small (h : Y.Fit) : Y.N ≤ 16 := (Terms.Fit.N h.1).2.1
theorem Setup.Fit.row (h : Y.Fit) : Y.ρ ∈ rows := h.1.1
theorem Setup.Fit.three (h : Y.Fit) : f = .three ↔ Y.ρ.n ≠ 0 := formOf_three.symm.trans (Terms.Fit.three h.1)
theorem width_eq (Y : Setup f) : Y.τ.width = f.places := by rcases f with _ | _ | _ <;> rfl
theorem slots_iff (w : ℕ) : f.Slots w ↔ if formOf f = .slots then 1 ≤ w ∧ w ≤ 8 else w = 0 := by
  rcases f with _ | _ | _ <;> simp [formOf, _root_.Ogive.Form.Slots]

/-! ## Seats -/
theorem four_cases : ∀ l : Fin 4, l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by decide
theorem three_cases : ∀ l : Fin 3, l = 0 ∨ l = 1 ∨ l = 2 := by decide
variable {S S' : Seats f Y.Γ}
theorem seated_injective (h : _root_.Ogive.Seated f S) : Injective S := by
  rcases f with _ | s
  · exact StrictMono.injective h
  · obtain ⟨a, b, c, d, e, g⟩ := h
    intro x y k
    fin_cases x <;> fin_cases y <;> first | rfl | (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at k; exfalso; grind)
theorem has_seats (h : Y.Fit) (S : Seats f Y.Γ) (j : ℕ) : has (seats S) j ↔ ∃ l, j = (S l).val + 1 := by
  simp [seats, has_setOf' h.small]
theorem has_seats_party (h : Y.Fit) (S : Seats f Y.Γ) (i : Y.Party) : has (seats S) (i.val + 1) ↔ ∃ l, S l = i := by
  simp [seats, has_setOf h.small]
theorem seats_lt (h : Y.Fit) (S : Seats f Y.Γ) : seats S < 2 ^ 16 := setOf_le h.small _
theorem places_seats (h : Y.Fit) (hS : _root_.Ogive.Seated f S) : Y.τ.places (seats S) = List.ofFn fun l => (S l).val + 1 := by
  have team (i : Y.Party) : has Y.τ.team (i.val + 1) ↔ i ∈ Y.team := has_setOf h.small _ i
  rcases f with _ | s
  · refine (if_pos rfl).trans <| sorted_ext (members_sorted _) (List.pairwise_ofFn.2 fun i j c => Nat.succ_lt_succ (hS c)) fun x => ?_
    simp only [mem_members, has_seats h, List.mem_ofFn, eq_comm]
  · obtain ⟨a, b, c, d, e, g⟩ := hS
    have n : Y.τ.form ≠ .three := by cases s <;> simp [formOf, Setup.τ]
    rw [Terms.places, if_neg n, sorted_ext ((members_sorted _).filter _) (b := [(S 0).val + 1, (S 1).val + 1]) (by simpa using a) fun x => ?_,
      sorted_ext ((members_sorted _).filter _) (b := [(S 2).val + 1, (S 3).val + 1]) (by simpa using b) fun x => ?_]
    · simp [List.ofFn_succ]
    all_goals
      simp only [List.mem_filter, mem_members, has_seats h, decide_eq_true_eq, List.mem_cons, List.not_mem_nil, or_false]
      refine ⟨fun ⟨⟨l, k⟩, t⟩ => ?_, fun k => ?_⟩
      · subst k; rw [team] at t
        rcases four_cases l with rfl | rfl | rfl | rfl <;> simp_all
      · rcases k with rfl | rfl <;> exact ⟨⟨_, rfl⟩, by rwa [team]⟩
theorem places_get (S : Seats f Y.Γ) (l : Fin f.places) : (List.ofFn fun l => (S l).val + 1)[l.val]! = (S l).val + 1 := by simp
theorem seats_inj (h : Y.Fit) (hS : _root_.Ogive.Seated f S) (hS' : _root_.Ogive.Seated f S') (e : seats S = seats S') : S = S' := funext fun l => by
  have := congrFun (List.ofFn_injective ((places_seats h hS).symm.trans (e ▸ places_seats h hS'))) l
  exact Fin.ext (by simpa using this)
theorem seatsOf_seats (h : Y.Fit) (hS : _root_.Ogive.Seated f S) : seatsOf (Y := Y) (seats S) = .ok S := by
  rw [seatsOf, anyOf_eq (x := S) ⟨hS, rfl⟩ fun _ k => seats_inj h k.1 hS k.2]; rfl
theorem idxOf_place (h : Y.Fit) (hS : _root_.Ogive.Seated f S) (p : Fin f.places) : (Y.τ.places (seats S)).idxOf ((S p).val + 1) = p := by
  have := List.Nodup.idxOf_getElem (Terms.places_nodup (τ := Y.τ) (seats S)) p (by rw [places_seats h hS]; simp)
  simpa [places_seats h hS] using this
theorem serves_seats (h : Y.Fit) (hS : _root_.Ogive.Seated f S) : Y.τ.Serves (seats S) := by
  refine ⟨setOf_lt _, by rw [seats, size_setOf h.small, card_image_of_injective _ (seated_injective hS), width_eq]; simp, ?_⟩
  rcases f with _ | s
  · exact .inl rfl
  · obtain ⟨a, b, c, d, e, g⟩ := hS
    refine .inr ?_
    rw [seats, show Y.τ.team = setOf Y.team from rfl, ← setOf_inter h.small, size_setOf h.small, show univ.image S ∩ Y.team = {S 0, S 1} from ?_,
      card_pair a.ne]
    ext i
    simp only [mem_inter, mem_image, mem_univ, true_and, mem_insert, mem_singleton]
    refine ⟨fun ⟨⟨l, k⟩, t⟩ => ?_, fun k => by rcases k with rfl | rfl <;> exact ⟨⟨_, rfl⟩, ‹_›⟩⟩
    subst k; rcases four_cases l with rfl | rfl | rfl | rfl <;> simp_all
/-- The partners of a place, in rising order. -/
theorem partners_eq (p : Fin f.places) : partners (formOf f) p = ((List.finRange f.places).filter (f.Partners p ·)).map (·.val) := by
  rcases f with _ | _ | _ <;> fin_cases p <;>
    simp [partners, formOf, _root_.Ogive.Form.Partners, _root_.Ogive.Form.Holds, List.finRange_succ, List.filter_cons,
      Fin.exists_fin_succ] <;> decide
theorem group_three {Y : Setup .three} (S : Seats .three Y.Γ) (g : Fin 3) : S.group g = {S g, S (g + 1)} := by
  ext i; simp [Seats.group, _root_.Ogive.Form.Holds, eq_comm]
theorem seat_iff : ∀ (g : Fin 2) (l : Fin 4), l.val / 2 = g.val ↔ l = Ogive.Pairs.seat g 0 ∨ l = Ogive.Pairs.seat g 1 := by decide
theorem group_pairs {s : Bool} {Y : Setup (.pairs s)} (S : Seats (.pairs s) Y.Γ) (g : Fin 2) :
    S.group g = {S (Ogive.Pairs.seat g 0), S (Ogive.Pairs.seat g 1)} := by
  have : (univ.filter ((_root_.Ogive.Form.pairs s).Holds · g)) = {Ogive.Pairs.seat g 0, Ogive.Pairs.seat g 1} := by
    ext l
    rw [mem_insert, mem_singleton]
    exact (@mem_filter _ _ (_) _ _).trans ((and_iff_right (mem_univ _)).trans (seat_iff g l))
  rw [Seats.group, this]; simp
end Refine.Ogive.Play
