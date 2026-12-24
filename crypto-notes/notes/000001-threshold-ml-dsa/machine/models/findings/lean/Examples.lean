import Main
namespace Moulin.Ident
open Classical

theorem choose1_id {N} (P : Params) (s : State N) (h1 : IsEmpty s.Susp) (h2 : ¬ P.f ≤ 2 * card s.Id) :
    choose1 P s = s := by
  simp [choose1, h1, h2]

theorem leastCover_nil {N} : LeastCover (emp : PSet N) [] := ⟨by simp [Covers], by simp⟩

namespace ThreeOfFour

def wd : World 4 := ⟨single 0, single 0, fun _ h => h⟩
def P : Params := majority 3
def word : Fin 4 → Rat := fun i => if i = 0 then 1 else 0
def L : Shares 4 1 := ⟨Rat, ratCode 4 1, [word]⟩
def W1 : PSet 4 := fun x => decide (x ≠ 3)

theorem zero_cw : (ratCode 4 1).cw (fun _ => 0) := ⟨[], by simp, fun _ => rfl⟩

theorem misfit : ¬ Fit (ratCode 4 1) W1 word := by
  rintro ⟨p, hp, h⟩
  have h0 := h 0 rfl; have h1 := h 1 rfl; have h2 := h 2 rfl
  have := (ratCode 4 1).mds p (fun _ => 0) hp zero_cw (by
    have e : card (ofList ([1, 2] : List (Fin 4))) = 2 := card_ofList_nodup _ (by decide)
    refine Nat.lt_of_lt_of_le (by omega : 1 < card (ofList ([1, 2] : List (Fin 4))))
      (card_mono (fun x hx => ?_))
    simp only [ofList, List.mem_cons, List.not_mem_nil, or_false, decide_eq_true_eq] at hx
    rcases hx with e | e <;> subst e <;> simp_all [word])
  rw [this] at h0
  simp [word] at h0

def s1 : State 4 := ⟨emp, [], [], emp, true, false, true⟩
def s2 : State 4 := ⟨emp, [(0, 1)], [], emp, true, false, true⟩

theorem plan0 : Chooses P State.init State.init (some ⟨W1, W1, [], emp⟩) := by
  have e : State.init = choose1 P (State.init : State 4) := (choose1_id _ _ isEmpty_emp (by decide)).symm
  have o2 : (State.init : State 4).O2 (P.e 4) = emp := by simp [State.O2, State.init, addLate]
  have o3 : (State.init : State 4).O3 (P.e 4) 0 = emp := by rw [O3_zero, o2]
  have w : firstOf P.T (compl (union emp emp : PSet 4)) = W1 := by funext x; revert x; decide
  have := Chooses.plan (P := P) (s := State.init) State.init 0 emp [] W1 e rfl (Nat.zero_le _)
    (by rw [o3]; exact ⟨emp, by simp [Covers, State.init, restrict], by simp⟩)
    (by intro n' a b; simp [State.init, restrict, apart] at b; omega)
    (by simp only [State.init, restrict, List.filter_nil]; exact leastCover_nil) (by simp) (by simp [Matching])
    (by simp [Sub, emp])
    (by rw [o3]; simp only [State.init, Bool.false_eq_true, if_false]; rw [w]; exact fun _ h => h)
    (by rw [o3]; intro x _; simp [compl, union, emp])
  rw [o3] at this
  simp only [State.init, Bool.false_eq_true, if_false, List.take_zero, List.nil_append] at this ⊢
  rw [w] at this
  simpa using this

def fd0 : Finding 4 1 := ⟨[], [], emp, some L⟩

theorem run1 : Run P wd s1 1 := by
  have dW : diff W1 emp = W1 := by funext x; simp [diff, emp]
  have id1 : (note1 P State.init fd0).Id = emp := by funext x; revert x; decide
  refine Run.finding fd0 Run.init plan0 ⟨by simp [fd0], by simp [fd0], by simp [fd0, emp], ?_⟩
    (Or.inr (Or.inr (Or.inr rfl))) ?_
  · intro L' hL
    cases hL
    refine ⟨rfl, rfl, isEmpty_emp, ?_, word, List.mem_singleton.2 rfl, misfit⟩
    intro w hw
    have hw' : w = word := List.mem_singleton.1 hw
    subst hw'
    refine ⟨_, zero_cw, fun i hi => ?_⟩
    have : i ≠ 0 := by intro e; subst e; simp [diff, wd, single] at hi
    show (0 : Rat) = word i
    simp [word, this]
  · have := Notes.widen (P := P) (s := State.init) (pl := ⟨W1, W1, [], emp⟩) (fd := fd0) L emp word rfl
      (by rw [id1]
          refine Judge.isOpen (L := L) emp word ⟨[], [], rfl, by simp, by rw [dW]; exact misfit⟩ ?_
          rintro ⟨p, hp⟩
          exact never_passes_at_2f1 L (W := W1) (by decide) misfit hp)
      (by rintro ⟨x, hx, _⟩; simp [emp] at hx) rfl
      (by rintro ⟨p, hp, _, h3⟩
          obtain ⟨x, hx⟩ := off_nonempty hp misfit
          have a := card_pos_iff.2 ⟨x, hx⟩
          have b : card W1 = 3 := by decide
          simp only [b] at h3
          have c : P.f = 1 := rfl
          have : card (off W1 p word) ≤ 0 := h3
          omega)
    exact this

theorem plan1 : Chooses P s1 s1 (some ⟨fun _ => true, fun _ => true, [], emp⟩) := by
  have e : s1 = choose1 P s1 := (choose1_id _ _ isEmpty_emp (by decide)).symm
  have o2 : s1.O2 (P.e 4) = emp := by simp [State.O2, s1, addLate]
  have o3 : s1.O3 (P.e 4) 0 = emp := by rw [O3_zero, o2]
  have w : compl (union emp emp : PSet 4) = fun _ => true := by funext x; revert x; decide
  have := Chooses.plan (P := P) (s := s1) s1 0 emp [] (fun _ => true) e rfl (Nat.zero_le _)
    (by rw [o3]; exact ⟨emp, by simp [Covers, s1, restrict], by simp⟩)
    (by intro n' a b; simp [s1, restrict, apart] at b; omega)
    (by simp only [s1, restrict, List.filter_nil]; exact leastCover_nil) (by simp) (by simp [Matching])
    (by simp [Sub, emp]) (fun _ _ => rfl) (by rw [o3, w]; exact fun _ h => h)
  rw [o3, w] at this
  simpa [s1] using this

def fd1 : Finding 4 1 := ⟨[], [(0, 1)], emp, none⟩

theorem run2 : Run P wd s2 2 := by
  have e : note1 P s1 fd1 = s2 := by
    simp only [note1, s1, s2, fd1]
    congr 1
    funext x; revert x; decide
  exact Run.finding fd1 run1 plan1 ⟨by simp [fd1], by simp [fd1, wd, meets, single], by simp [fd1, emp],
    by simp [fd1]⟩ (Or.inr (Or.inl (by simp [fd1]))) (e ▸ Notes.noList rfl)

def W3 : PSet 4 := compl (single 1)

theorem plan2 : Chooses P s2 s2 (some ⟨W3, W3, [(0, 1)], single 1⟩) := by
  have e : s2 = choose1 P s2 := (choose1_id _ _ isEmpty_emp (by decide)).symm
  have o2 : s2.O2 (P.e 4) = emp := by simp [State.O2, s2, addLate]
  have o3 : s2.O3 (P.e 4) 0 = emp := by rw [O3_zero, o2]
  have r : restrict s2.Disp emp = [(0, 1)] := by decide
  have c : Covers (single 1) [((0 : Fin 4), (1 : Fin 4))] := by simp [Covers, meets, single]
  have := Chooses.plan (P := P) (s := s2) s2 0 (single 1) [(0, 1)] W3 e rfl (Nat.zero_le _)
    (by rw [o3]; exact ⟨single 1, by rw [r]; exact c, by decide⟩)
    (by intro n' a b
        rw [o2, r] at b
        have : n' = 1 := by have : (apart [((0 : Fin 4), (1 : Fin 4))]).length = 1 := by decide
                            omega
        subst this
        rintro ⟨c, _, hc⟩
        rw [State.O3, o2, r] at hc
        have a : card (union emp (ends (List.take 1 (apart [((0 : Fin 4), (1 : Fin 4))])))) = 2 := by decide
        have b : P.e 4 = 1 := rfl
        omega)
    (by rw [o3, r]
        refine ⟨c, fun c' hc' => ?_⟩
        have := hc' (0, 1) (by simp)
        simp only [meets, Bool.or_eq_true] at this
        rw [card_single]
        rcases this with h | h <;> exact card_pos_iff.2 ⟨_, h⟩)
    (by rw [o3, r]; simp) (by simp [Matching]) (by intro x; revert x; decide)
    (by rw [o3]; simp [s2, W3, Sub]) (by rw [o3]; simp [W3, Sub])
  rw [o3] at this
  simpa [s2, W3] using this

def fd2 : Finding 4 1 := ⟨[], [(0, 2)], emp, none⟩

theorem tight : (∃ s, Run P wd s 3) ∧ bound P 4 (card wd.B) = 3 :=
  ⟨⟨_, Run.finding fd2 run2 plan2 ⟨by simp [fd2], by simp [fd2, wd, meets, single, W3, compl],
    by simp [fd2, emp], by simp [fd2]⟩ (Or.inr (Or.inl (by simp [fd2]))) (Notes.noList rfl)⟩, by decide⟩

end ThreeOfFour


theorem open_of_many_errors {N f} (L : Shares N f) {W C : PSet N} (hf : card C ≤ f) {w q : Fin N → L.F}
    (hq : L.code.cw q) (hqw : ∀ i, diff W C i = true → q i = w i) (h : card W ≤ card (off W q w) + 2 * f) :
    ¬ ∃ p, Passes L W [] emp w p := by
  rintro ⟨p, hp⟩
  have e := passes_true L (M := []) (by simp [Matching]) (by simp) (fun x hx => by simp [emp] at hx) hf hq hqw hp
  subst e
  have eY : ySet W [] emp = W := by funext x; simp [ySet, aside, restrict, diff, emp]
  have h2 := hp.2
  have h4 := card_agree_off W p w
  rw [eY] at h2
  simp [aside, restrict] at h2
  omega

#print axioms open_of_many_errors
#print axioms ThreeOfFour.tight

end Moulin.Ident
