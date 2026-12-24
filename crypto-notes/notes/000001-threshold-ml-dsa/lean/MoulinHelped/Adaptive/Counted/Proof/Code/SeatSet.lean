-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.SeatSet`.
import MoulinHelped.Adaptive.Counted.Proof.Code.SeatWorld
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 100000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Moulin.Proof MoulinHelped Cost.Val
open Cost.Data (code)
variable {G : Setup} {k : Kit G} {α γ : Type} {E : Library} {v w : Val} {c c' c'' : Code} {a b m m' m'' n s β π : ℕ}
variable [Fair G] {S T : Finset (Party G)} {j : Party G} {l : List (Party G)}

abbrev seat : _root_.Cost.Rep (Party G) := sized 257
theorem _root_.Cost.Ev.party (h : Ev E v j (sized b) c m) : Ev E v j seat c m := h.as fun _ u => ⟨u.1, u.1 ▸ seat_size j⟩
theorem many_seats (h : l.length ≤ n) : many seat n l (code l) := (many_code fun j _ => ⟨rfl, seat_size j⟩).le h
theorem seatSet_sort (h : seatSet S w) (e : #S ≤ n) : many seat n (S.sort (· ≤ ·)) w := h.1 ▸ many_seats (by simpa using e)
instance : Narrow' (seatSet (G := G)) (2 ^ 17) := ⟨fun S _ h => by have := set_size S; have := h.2; rw [h.1]; omega⟩
instance : _root_.Cost.Sub (seatSet (G := G)) (sized (2 ^ 17)) := ⟨fun _ _ h => ⟨h.1, Narrow'.out _ _ h⟩⟩
omit [Fair G] in
instance : InParts (seatSet (G := G)) := ⟨⟩
instance : Encodes (seatSet (G := G)) (2 ^ 17) .id 1 := ⟨fun _ z => ev_id (Sub.out _ _ z.ok)⟩
omit [Fair G] in
theorem sort_eq_of (h : l.Pairwise (· < ·)) (e : ∀ j, j ∈ S ↔ j ∈ l) : S.sort (· ≤ ·) = l :=
  List.Pairwise.eq_of_mem_iff (sortedLT_sort S).pairwise h fun j => by rw [mem_sort, e]
omit [Fair G] in
theorem _root_.Cost.Ev.rising (h : Ev E v l (many (sized b) n) c m) (e : S.sort (· ≤ ·) = l) (g : #S ≤ 256) : Ev E v S seatSet c m :=
  h.as fun _ u => ⟨by rw [(code_of_many u).1, ← e]; rfl, g⟩
theorem _root_.Cost.Ev.card (h : Ev E v S seatSet c m) : #S ≤ 256 := let ⟨_, _, _, u, _⟩ := h.out; u.2
instance evSort [h : Ev E v S seatSet c m] : Ev E v (S.sort (· ≤ ·)) (many seat 256) c m := h.as fun _ u => seatSet_sort u u.2
omit [Fair G] in
instance : Ev E v (∅ : Finset (Party G)) seatSet (.num 0) 1 := ⟨_, _, rfl, ⟨by simp [code], by simp⟩, le_rfl⟩
omit [Fair G] in
instance : Blank seatSet (∅ : Finset (Party G)) := ⟨by simp [code], by simp⟩
omit [Fair G] in
instance (priority := 1100) [h : Ev E v l.length (upto n) c m] : Ev E v l.length (sized (wd n)) c m := h.as fun _ => upto_sized
instance [h : Ev E v (S.sort (· ≤ ·)).length (upto 256) c m] : Ev E v #S (upto 256) c m := h.as fun _ u => by simpa using u
instance [h : Ev E v S seatSet c m] : Ev E v (S = ∅) (sized 2) (.ite c (.num 0) (.num 1)) (m + max 1 2 + 1) :=
  have := evSort (h := h)
  Ev.test (p := S.sort (· ≤ ·) = []) inferInstance (by rw [← List.length_eq_zero_iff, length_sort, card_eq_zero])
instance [h : Ev E v (¬ S = ∅) (sized a) c m] : Ev E v S.Nonempty (sized 2) c m := h.test nonempty_iff_ne_empty.symm
omit [Fair G] in
theorem min_eq_head (S : Finset (Party G)) : (S.min : Option (Party G)) = (S.sort (· ≤ ·)).head? := by
  rcases S.eq_empty_or_nonempty with rfl | h
  · simp; rfl
  · have e : 0 < (S.sort (· ≤ ·)).length := by rw [length_sort]; exact h.card_pos
    rw [← coe_min' h, List.head?_eq_getElem?, List.getElem?_eq_getElem e, sorted_zero_eq_min']; rfl
instance [h : Ev E v (S.sort (· ≤ ·)).head? (maybe seat) c m] : Ev (α := Option (Party G)) E v S.min (maybe seat) c m :=
  min_eq_head S ▸ h
instance {p : Party G → Prop} [h : Ev E v (∀ j ∈ S.sort (· ≤ ·), p j) (sized a) c m] : Ev E v (∀ j ∈ S, p j) (sized 2) c m :=
  h.test (by simp)
instance evFilter {p : Party G → Prop} {d : ∀ j, PLift (Decidable (p j))} [g : Ev E v S seatSet c' m']
    [h : Ev E v ((S.sort (· ≤ ·)).filter fun j => decide (p j)) (many (sized b) n) c m] :
    Ev E v (@filter _ p (fun j => (d j).down) S) seatSet c m :=
  h.rising (sort_eq_of ((sortedLT_sort S).pairwise.filter _) (by simp)) ((card_le_card (@filter_subset _ p (fun j => (d j).down) S)).trans g.card)

theorem mem_made : Made 128 fun c => ∀ (G : Setup) [Fair G] E (S : Finset (Party G)) j u w, seatSet S u → seat j w →
    Ev E (pair u w) (j ∈ S) (sized 2) c (2 ^ 18) :=
  ⟨_, fun G _ E S j u w h h' => by
    have : Has seatSet S u := ⟨h⟩; have : Has seat j w := ⟨h'⟩
    exact (Ev.test (p := j ∈ S.sort (· ≤ ·)) inferInstance (by simp)).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evIn [h : Ev E v S seatSet c m] [h' : Ev E v j (sized b) c' m'] :
    Ev E v (j ∈ S) (sized 2) (.comp mem_made.code (.pair c c')) (m + m' + 1 + 2 ^ 18 + 1) :=
  (h.two h'.party).comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ mem_made.spec G E S j u w g g'
theorem erase_made : Made 128 fun c => ∀ (G : Setup) [Fair G] E (S : Finset (Party G)) j u w, seatSet S u → seat j w →
    Ev E (pair u w) (S.erase j) seatSet c (2 ^ 18) :=
  ⟨_, fun G _ E S j u w h h' => by
    have : Has seatSet S u := ⟨h⟩; have : Has seat j w := ⟨h'⟩
    rw [← filter_ne']; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Ev E v S seatSet c m] [h' : Ev E v j (sized b) c' m'] :
    Ev E v (S.erase j) seatSet (.comp erase_made.code (.pair c c')) (m + m' + 1 + 2 ^ 18 + 1) :=
  (h.two h'.party).comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ erase_made.spec G E S j u w g g'
theorem sdiff_made : Made 256 fun c => ∀ (G : Setup) [Fair G] E (S T : Finset (Party G)) u w, seatSet S u → seatSet T w →
    Ev E (pair u w) (S \ T) seatSet c (2 ^ 27) :=
  ⟨_, fun G _ E S T u w h h' => by
    have : Has seatSet S u := ⟨h⟩; have : Has seatSet T w := ⟨h'⟩
    rw [sdiff_eq_filter]; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Ev E v S seatSet c m] [h' : Ev E v T seatSet c' m'] :
    Ev E v (S \ T) seatSet (.comp sdiff_made.code (.pair c c')) (m + m' + 1 + 2 ^ 27 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ sdiff_made.spec G E S T u w g g'
theorem subset_made : Made 256 fun c => ∀ (G : Setup) [Fair G] E (S T : Finset (Party G)) u w, seatSet S u → seatSet T w →
    Ev E (pair u w) (S ⊆ T) (sized 2) c (2 ^ 27) :=
  ⟨_, fun G _ E S T u w h h' => by
    have : Has seatSet S u := ⟨h⟩; have : Has seatSet T w := ⟨h'⟩
    exact (Ev.test (p := ∀ j ∈ S, j ∈ T) inferInstance subset_iff.symm).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance [h : Ev E v S seatSet c m] [h' : Ev E v T seatSet c' m'] :
    Ev E v (S ⊆ T) (sized 2) (.comp subset_made.code (.pair c c')) (m + m' + 1 + 2 ^ 27 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e, g, g'⟩ => e ▸ subset_made.spec G E S T u w g g'
theorem honest_made : Made 256 fun c => ∀ (G : Setup) [Fair G] E (S F : Finset (Party G)) u w, seatSet S u → flags F w →
    Ev E (pair u w) (S \ F) seatSet c (2 ^ 18) :=
  ⟨_, fun G _ E S F u w h h' => by
    have : Has seatSet S u := ⟨h⟩; have : Has flags F w := ⟨h'⟩
    rw [sdiff_eq_filter]; exact Ev.want.le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance (priority := 1100) {F : Finset (Party G)} [g : Ev E v F flags c' m'] [h : Ev E v S seatSet c m] :
    Ev E v (S \ F) seatSet (.comp honest_made.code (.pair c c')) (m + m' + 1 + 2 ^ 18 + 1) :=
  (h.two g).comp fun _ ⟨u, w, e, p, p'⟩ => e ▸ honest_made.spec G E S F u w p p'
instance (priority := 1100) [h : Ev E v (j ∈ l) (sized a) c m] : Ev E v (j ∈ l.toFinset) (sized 2) c m := h.test List.mem_toFinset.symm
instance (priority := 1100) {s t : α} {r} [h : Ev E v (@ite α (j ∈ S) (propDecidable _) s t) r c m] :
    Ev E v (if j ∈ S then s else t) r c m := by convert h
instance (priority := 1100) [h : Ev E v (j ∈ S) (sized a) c m] : Ev E v (decide (j ∈ S)) (sized 2) c m := h.bool (by simp)

theorem insert_made : Made 1024 fun c => ∀ (G : Setup) [Fair G] E (S : Finset (Party G)) j u w, seatSet S u → seat j w →
    #(insert j S) ≤ 256 → Ev E (pair u w) (insert j S) seatSet c (2 ^ 20) :=
  ⟨_, fun G _ E S j u w h h' e => by
    have : Has seatSet S u := ⟨h⟩; have : Has seat j w := ⟨h'⟩
    refine (Ev.rising (l := ((S.sort (· ≤ ·)).filter fun i => decide (i < j)) ++ j :: (S.sort (· ≤ ·)).filter fun i => decide (j < i))
      inferInstance (sort_eq_of ?_ fun i => ?_) e).le (by decide +kernel)
    · have := (sortedLT_sort S).pairwise
      simp only [List.pairwise_append, List.pairwise_cons, List.mem_filter, List.mem_cons, decide_eq_true_eq]
      exact ⟨this.filter _, ⟨fun _ g => g.2, this.filter _⟩, fun _ g _ g' => g'.elim (· ▸ g.2) fun g' => g.2.trans g'.2⟩
    · simp only [mem_insert, List.mem_append, List.mem_filter, List.mem_cons, mem_sort, decide_eq_true_eq]
      rcases lt_trichotomy i j with g | g | g
      · simp [g, g.ne, g.asymm]
      · simp [g]
      · simp [g, g.ne', g.asymm], Sized.out.trans (by decide +kernel)⟩
theorem _root_.Cost.Ev.insertParty (h : Ev E v S seatSet c m) (h' : Ev E v j (sized b) c' m') (e : #(insert j S) ≤ 256) :
    Ev E v (insert j S) seatSet (.comp insert_made.code (.pair c c')) (m + m' + 1 + 2 ^ 20 + 1) :=
  (h.two h'.party).comp fun _ ⟨u, w, e', g, g'⟩ => e' ▸ insert_made.spec G E S j u w g g' e
abbrev toSetCode (c : Code) : Code := walk c (.num 0) (.comp insert_made.code (.pair (.comp .snd .fst) .snd))
theorem _root_.Cost.Ev.toParties (h : Ev E v l (many (sized b) n) c m) (e : #l.toFinset ≤ 256) :
    Ev E v l.toFinset seatSet (toSetCode c) (m + 1 + n * (2 ^ 20 + 6 + n.size + 23) + 16) :=
  Ev.walk (x := (∅ : Finset (Party G))) (fun d s => seatSet d.toFinset s) h inferInstance (fun _ u => by simpa using u)
    (fun d y t e' u s g g' => (((Ev.soFar g').insertParty (ev_snd g) (le_trans (card_le_card fun x => by
      simp only [e', mem_insert, List.mem_toFinset, List.mem_append, List.mem_cons]; tauto) e)).as fun _ f => by
      simpa [List.toFinset_append, union_comm] using f).le (by omega)) fun _ u => u
instance [h : Ev E v l (many (sized b) n) c m] [e : Le n 256] :
    Ev E v l.toFinset seatSet (toSetCode c) (m + 1 + n * (2 ^ 20 + 6 + n.size + 23) + 16) :=
  h.toParties ((List.toFinset_card_le l).trans (h.long.trans e.out))
theorem union_made : Made 2048 fun c => ∀ (G : Setup) [Fair G] E (S T : Finset (Party G)) u w, seatSet S u → seatSet T w →
    #(S ∪ T) ≤ 256 → Ev E (pair u w) (S ∪ T) seatSet c (2 ^ 30) :=
  ⟨_, fun G _ E S T u w h h' e => by
    have : Has seatSet S u := ⟨h⟩; have : Has seatSet T w := ⟨h'⟩
    have g : (S.sort (· ≤ ·) ++ T.sort (· ≤ ·)).toFinset = S ∪ T := by simp
    rw [← g] at e ⊢
    exact (Ev.toParties inferInstance e).le (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
theorem _root_.Cost.Ev.union (h : Ev E v S seatSet c m) (h' : Ev E v T seatSet c' m') (e : #(S ∪ T) ≤ 256) :
    Ev E v (S ∪ T) seatSet (.comp union_made.code (.pair c c')) (m + m' + 1 + 2 ^ 30 + 1) :=
  (h.two h').comp fun _ ⟨u, w, e', g, g'⟩ => e' ▸ union_made.spec G E S T u w g g' e
omit [Fair G] in
theorem prod_sort {M : Type} [CommMonoid M] (f : Party G → M) : ∏ j ∈ S, f j = ((S.sort (· ≤ ·)).map f).prod := by
  rw [← List.prod_toFinset f (sort_nodup ..), sort_toFinset]
omit [Fair G] in
theorem sum_sort {M : Type} [AddCommMonoid M] (f : Party G → M) : ∑ j ∈ S, f j = ((S.sort (· ≤ ·)).map f).sum := by
  rw [← List.sum_toFinset f (sort_nodup ..), sort_toFinset]
end MoulinHelped.Adaptive.Code
