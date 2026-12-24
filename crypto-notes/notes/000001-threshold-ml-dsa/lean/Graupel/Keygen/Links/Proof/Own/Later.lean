import Graupel.Keygen.Links.Proof.Own.Plan
/-! # The later rounds run alike in related sessions -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Own
open Classical Finset Function Common Common.Threshold Whole
open MoulinUnaided.EngineWire (Link)
open MoulinUnaided.EngineWire.Apart (link_same)

section
variable {α β γ : Type} {P : α → β → γ → Prop} {l : List (α × β)} {l' : List (α × γ)} {s : α}
theorem pairs_lookup [BEq α] [LawfulBEq α] (h : List.Forall₂ (fun y y' => y'.1 = y.1 ∧ P y.1 y.2 y'.2) l l') (s : α) :
    l.lookup s = none ∧ l'.lookup s = none ∨ ∃ y y', l.lookup s = some y ∧ l'.lookup s = some y' ∧ P s y y' := by
  induction h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @cons a b _ _ r _ ih =>
    obtain ⟨a, y⟩ := a; obtain ⟨b, y'⟩ := b; obtain ⟨e, r⟩ := r
    obtain rfl : b = a := e
    by_cases e : s = b
    · subst e; exact .inr ⟨y, y', by simp, by simp, r⟩
    · simpa only [List.lookup_cons, beq_false_of_ne e] using ih
theorem lookup_none [BEq α] [LawfulBEq α] : l.lookup s = none ↔ s ∉ l.map (·.1) := by
  simp only [List.lookup_eq_none_iff, List.mem_map, not_exists, not_and, bne_iff_ne]
  exact forall₂_congr fun _ _ => ne_comm
theorem names_map (f : α × β → β) : (l.map fun z => if z.1 = s then (s, f z) else z).map (·.1) = l.map (·.1) := by
  rw [List.map_map]; exact List.map_congr_left fun z _ => by simp only [Function.comp]; split_ifs with e; exacts [e.symm, rfl]
end
variable {T N Q : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
section
variable {Λ : Tools} {went : Λ.Name → Prop} {done : Λ.Name × Party → Prop} {owed : Λ.Name → Party → Held → Prop} {s : Λ.Name}
  {y y' : (wire Λ T N C loads F).S}
theorem step_early {a : Seat Λ} (h : a.round = 21 ∨ a.round = 22) (p x t) : a.step T N loads (.reply p x t) = pure (none, none, a) := by
  have : a.view.take a.round ((p.cut N).reply 0 0 0 0 0) = none := by
    generalize p.cut N = p
    rcases h with h | h <;> rw [h] <;> cases p <;> rfl
  simp only [Seat.step, this]
theorem Seats.round (h : Seats T N C loads F done owed s y y') (i) : (y'.1.1 i).round = 32 ↔ (y.1.1 i).round = 32 := by
  have := h.2.2 i
  split_ifs at this
  · rw [this]
  · obtain ⟨e, x, -, e'⟩ := this
    rw [e, e']; simp [Seat.blank]
theorem Seats.answer (h : Seats T N C loads F done owed s y y') (x : Call Λ T N F)
    (hx : ∀ i b c d e, x = .inr (.inr (.inr (i, .begin b c d e))) → done (s, i)) :
    Link (fun r r' => r.1 = r'.1 ∧ Seats T N C loads F done owed s r.2 r'.2) ((wire Λ T N C loads F).answer x y) ((wire Λ T N C loads F).answer x y') := by
  have round := h.round
  obtain ⟨⟨a, g, l⟩, w⟩ := y; obtain ⟨⟨a', u⟩, w'⟩ := y'
  obtain ⟨rfl, e, h⟩ : u = (g, l) ∧ w' = w ∧ _ := h
  subst w'
  refine .map ((Link.serve (P := fun r r' => r.1 = r'.1 ∧ Seats T N C loads F done owed s (r.2, w) (r'.2, w)) ?_ _ _).mono
    fun r r' e => ⟨e.1.1, e.1.2.1, e.2.symm, e.1.2.2.2⟩)
  have same : Seats T N C loads F done owed s ((a, g, l), w) ((a', g, l), w) := ⟨rfl, rfl, h⟩
  rcases x with x | z | x | ⟨i, o⟩
  · cases x <;> simp only [front, round, if_true, if_false]
    any_goals split_ifs
    all_goals first | exact .pure ⟨rfl, same⟩ | exact link_same _ fun _ => ⟨rfl, rfl, rfl, h⟩
  · exact link_same (call _) fun _ => ⟨rfl, same⟩
  · exact link_same _ fun _ => ⟨rfl, same⟩
  simp only [front]
  split_ifs
  swap; · exact .pure ⟨rfl, same⟩
  have hi := h i
  by_cases d : done (s, i)
  · rw [if_pos d] at hi
    rw [show a' i = a i from hi]
    refine link_same _ fun r => ⟨rfl, rfl, rfl, fun j => ?_⟩
    rcases eq_or_ne j i with rfl | n
    · rw [if_pos d]; exact (update_self j _ a').trans (update_self j _ a).symm
    · simpa only [update_of_ne n] using h j
  · rw [if_neg d] at hi
    obtain ⟨e, x, -, e'⟩ := hi
    rcases o with _ | _
    · exact absurd (hx _ _ _ _ _ rfl) d
    rw [step_early (.inl (by rw [show a i = _ from e]; rfl)), step_early (.inr (by rw [show a' i = _ from e'])), map_pure, map_pure,
      update_eq_self, update_eq_self]
    exact .pure ⟨rfl, same⟩
theorem Seats.last (h : Seats T N C loads F done owed s y y') (f) : (wire Λ T N C loads F).last f y = (wire Λ T N C loads F).last f y' := by
  simp only [wire, h.round, h.1]
/-- A pass in the session s changes nothing in another session. -/
theorem Seats.other {t i} (h : Seats T N C loads F done owed t y y') (n : t ≠ s) : Seats T N C loads F (fun y => done y ∨ y = (s, i)) owed t y y' :=
  ⟨h.1, h.2.1, fun j => by simpa [n] using h.2.2 j⟩
/-- Party i takes the rows that it is owed. -/
theorem Seats.take {i x} (h : Seats T N C loads F done owed s y y') (d : ¬ done (s, i)) (o : y'.1.1 i = { Seat.blank i with held := x, round := 22 }) :
    Seats T N C loads F (fun y => done y ∨ y = (s, i)) owed s ((update y.1.1 i { y.1.1 i with held := x, round := 22 }, y.1.2), y.2) y' := by
  refine ⟨h.1, h.2.1, fun j => ?_⟩
  rcases eq_or_ne j i with rfl | n
  · have := h.2.2 j
    rw [if_neg d] at this
    rw [if_pos (.inr rfl), o]; dsimp only; rw [update_self, this.1]
  · simpa [n] using h.2.2 j
variable {l l' : List (Λ.Name × (wire Λ T N C loads F).S)} (h : Sessions T N C loads F Q went done owed l l')
/-- Party i takes the rows x in each entry of the session s. -/
def taken (s : Λ.Name) (i : Party) (x : Held) (l : List (Λ.Name × (wire Λ T N C loads F).S)) : List (Λ.Name × (wire Λ T N C loads F).S) :=
  l.map fun y => if y.1 = s then (s, (update y.2.1.1 i { y.2.1.1 i with held := x, round := 22 }, y.2.1.2), y.2.2) else y
variable (Q) in
/-- The session s begins if it is new and there is room. -/
def grown (s : Λ.Name) (new : (wire Λ T N C loads F).S) (l : List (Λ.Name × (wire Λ T N C loads F).S)) : List (Λ.Name × (wire Λ T N C loads F).S) :=
  if s ∉ l.map (·.1) ∧ l.length < Q then l ++ [(s, new)] else l
theorem names_taken (i x) : (taken s i x l).map (·.1) = l.map (·.1) := names_map _
theorem length_taken (i x) : (taken s i x l).length = l.length := List.length_map _
include h
theorem Sessions.answer (x a a') (nx : ∀ s, x ≠ .name s) (hx : ∀ s i b c d e, x = .within s (.inr (.inr (.inr (i, .begin b c d e)))) → done (s, i)) :
    Link (fun r r' => r.1 = r'.1 ∧ Sessions T N C loads F Q went done owed r.2.2 r'.2.2)
      ((many Λ T N C loads F Q).answer x (a, l)) ((many Λ T N C loads F Q).answer x (a', l')) := by
  rcases x with z | s | ⟨s, x⟩
  · exact link_same (call _) fun _ => ⟨rfl, h⟩
  · exact absurd rfl (nx s)
  rcases pairs_lookup h.pairs s with ⟨e, e'⟩ | ⟨y, y', e, e', p⟩ <;> simp only [e, e']
  · exact .pure ⟨rfl, h⟩
  split_ifs
  swap; · exact .pure ⟨rfl, h⟩
  refine .map ((p.answer x fun i b c d e q => hx s i b c d e (by rw [q])).mono fun r r' q => ⟨by rw [q.1], ?_, fun t w => ?_, fun t w => ?_⟩)
  · refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h.pairs.imp fun z z' u => ?_))
    rw [u.1]
    split_ifs
    exacts [⟨rfl, q.2⟩, u]
  · exact (h.begun t w).imp (fun m => (names_map (l := l) (s := s) fun _ => r.2).symm ▸ m) fun m => m.trans (List.length_map _).ge
  · exact h.only t ((names_map (l := l) (s := s) fun _ => r.2) ▸ w)
theorem Sessions.last (f a a') : (many Λ T N C loads F Q).last f (a, l) = (many Λ T N C loads F Q).last f (a', l') := by
  refine congrArg (_ <$> ·) ?_
  have := h.pairs
  clear h
  induction this with
  | nil => rfl
  | cons r _ ih => simp only [List.mapM_cons, r.2.last f, ih]
theorem Sessions.owing {owed'} (m : ∀ s j x, went s → owed s j x → owed' s j x) : Sessions T N C loads F Q went done owed' l l' := by
  refine ⟨((List.forall₂_and_left (p := fun y => went y.1) ..).2 ⟨fun y m => h.only _ (List.mem_map_of_mem m), h.pairs⟩).imp
    fun y y' u => ⟨u.2.1, u.2.2.1, u.2.2.2.1, fun j => ?_⟩, h.begun, h.only⟩
  have := u.2.2.2.2 j
  split_ifs at this ⊢
  exacts [this, this.imp_right (.imp fun x q => q.imp_left (m _ _ _ u.1))]
theorem Sessions.others (no : s ∉ l.map (·.1)) (i x) : List.Forall₂ (fun y y' => y'.1 = y.1 ∧
    Seats T N C loads F (fun y => done y ∨ y = (s, i)) owed y.1 y.2 y'.2) (taken s i x l) l' := by
  refine List.forall₂_map_left_iff.2 (((List.forall₂_and_left (p := fun y => y.1 ≠ s) ..).2
    ⟨fun y m e => no (e ▸ List.mem_map_of_mem m), h.pairs⟩).imp fun y y' u => ?_)
  rw [if_neg u.1]; exact ⟨u.2.1, u.2.2.other u.1⟩
theorem Sessions.first {i} {x : Party → Held} {new} (e : (wire Λ T N C loads F).init = pure ((), new)) (b : new.1.1 = Seat.blank) (w : ¬ went s)
    (d : ∀ j, ¬ done (s, j)) (o : ∀ j, owed s j (x j)) : ∃ l'', (many Λ T N C loads F Q).enter x (s, l') = pure (s, l'') ∧
    Sessions T N C loads F Q (fun y => went y ∨ y = s) (fun y => done y ∨ y = (s, i)) owed
      (taken s i (x i) (grown Q s new l)) l'' := by
  have len := h.pairs.length_eq
  have no : s ∉ l.map (·.1) := fun m => w (h.only s m)
  have no' : l'.lookup s = none := (pairs_lookup h.pairs s).elim (·.2) fun ⟨_, _, e, _⟩ => by simp [lookup_none.2 no] at e
  by_cases c : l.length < Q
  · rw [grown, if_pos ⟨no, c⟩]
    refine ⟨l' ++ [(s, show (wire Λ T N C loads F).S from ((fun j => { new.1.1 j with held := x j, round := 22 }, new.1.2), new.2))],
      (if_pos ⟨len ▸ c, no'⟩).trans (by rw [e]; rfl), ?_, fun t q => ?_, fun t q => ?_⟩
    · rw [taken, List.map_append]
      refine List.rel_append (h.others no i _) (.cons ?_ .nil)
      beta_reduce
      erw [if_pos rfl]
      exact ⟨rfl, Seats.take ⟨rfl, rfl, fun j => by rw [if_neg (d j), b]; exact ⟨rfl, _, o j, rfl⟩⟩ (d i) (by rw [b])⟩
    · rw [names_taken]
      rcases q with q | rfl
      exacts [(h.begun t q).imp (fun m => by simp only [List.map_append, List.mem_append, m, true_or]) fun m => by omega, .inl (by simp)]
    · rw [names_taken, List.map_append] at q
      exact (List.mem_append.1 q).imp (h.only t) List.mem_singleton.1
  · rw [grown, if_neg fun q => c q.2]
    exact ⟨l', if_neg fun q => c (len ▸ q.1), h.others no i _, fun t _ => .inr (by rw [length_taken]; omega),
      fun t q => .inl (h.only t (names_taken i (x i) ▸ q))⟩
theorem Sessions.next {i x new} (w : went s) (d : ¬ done (s, i)) (o : ∀ x', owed s i x' → x' = x) :
    Sessions T N C loads F Q (fun y => went y ∨ y = s) (fun y => done y ∨ y = (s, i)) owed
      (taken s i x (grown Q s new l)) l' := by
  rw [grown, if_neg fun q => (h.begun s w).elim q.1 q.2.not_ge]
  refine ⟨List.forall₂_map_left_iff.2 (h.pairs.imp fun y y' u => ?_), fun t q => ?_, fun t q => .inl (h.only t (names_taken i x ▸ q))⟩
  · split_ifs with e
    swap; · exact ⟨u.1, u.2.other e⟩
    subst e
    have := u.2.2.2 i
    rw [if_neg d] at this
    obtain ⟨-, x', q, e⟩ := this
    exact ⟨u.1, u.2.take d (o x' q ▸ e)⟩
  · rw [names_taken, length_taken]; exact h.begun t (q.elim id (· ▸ w))
end
theorem seat_eq {R} (J : Joint (Program.setup T N C R)) (s i x l) : seat J loads F Q s i x l =
    taken s i x (grown Q s ((Seat.blank, seat.firstState (C := C) F, []), ⟨fun _ _ => none, 0, fun _ => none⟩) l) := by
  simp only [seat, taken, grown, lookup_none]
theorem laters : Laters := fun _ _ _ _ J _ _ _ _ _ _ _ _ _ h =>
  ⟨h.answer, h.last, fun _ => h.owing, fun _ _ _ w d o => seat_eq J .. ▸ h.first rfl rfl w d o, fun _ _ _ w d o => seat_eq J .. ▸ h.next w d o⟩
end Graupel.Keygen.Links.Own
