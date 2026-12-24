import Graupel.Keygen.Joins.Proof.Own.Plan
import Graupel.Keygen.Links.Proof.Own.Later
/-! # The later rounds run alike in related sessions -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Links.Joins.Own
open Classical Finset Function Common Whole _root_.Graupel.Keygen.Joins
open MoulinUnaided.EngineWire (Link)
open MoulinUnaided.EngineWire.Apart (link_same)
open Links.Own (pairs_lookup lookup_none names_map step_early)

variable {T N Q : ℕ} {C : Finset Party} {loads : Table → Prop} {α : Type}
section
variable {Λ : Tools} {F : After Λ.Hist α} {went : Λ.Name → Prop} {done : Λ.Name × Party → Prop} {owed : Λ.Name → Party → Held → Prop} {s : Λ.Name}
  {y y' : Sitting Λ}
theorem Seats.round (h : Seats done owed s y y') (i) : (y'.1.1 i).round = 32 ↔ (y.1.1 i).round = 32 := by
  have := h.2.2 i
  split_ifs at this
  · rw [this]
  · obtain ⟨e, x, -, e'⟩ := this
    rw [e, e']; simp [Seat.blank]
attribute [local irreducible] stake Seat.step in
theorem Seats.answer (h : Seats done owed s y y') (x : Call Λ F) (g : F.S)
    (hx : ∀ i b c d e, x = .inr (.inr (.inr (i, .begin b c d e))) → done (s, i)) :
    Link (fun r r' => r.1 = r'.1 ∧ r'.2.2 = r.2.2 ∧ Seats done owed s r.2.1 r'.2.1) (sit Λ T N C loads F x y g) (sit Λ T N C loads F x y' g) := by
  obtain ⟨⟨a, f⟩, w⟩ := y; obtain ⟨⟨a', u⟩, w'⟩ := y'
  obtain ⟨rfl, e, h⟩ : u = f ∧ w' = w ∧ _ := h
  subst w'
  refine .map (.map ((Link.serve (P := fun r r' => r.1 = r'.1 ∧ r'.2.2.2 = r.2.2.2 ∧
    Seats done owed s ((r.2.1, r.2.2.1), w) ((r'.2.1, r'.2.2.1), w)) ?_ _ _).mono
    fun r r' e => ⟨e.1.1, e.1.2.1, e.1.2.2.1, e.2.symm, e.1.2.2.2.2⟩))
  have same : Seats done owed s ((a, u), w) ((a', u), w) := ⟨rfl, rfl, h⟩
  rcases x with x | z | x | ⟨i, o⟩
  · exact link_same _ fun _ => ⟨rfl, rfl, same⟩
  · exact link_same (call _) fun _ => ⟨rfl, rfl, same⟩
  · exact link_same _ fun _ => ⟨rfl, rfl, same⟩
  simp only [front]
  by_cases m : i ∈ honest N C
  swap; · rw [if_pos m, if_pos m]; exact .pure ⟨rfl, rfl, same⟩
  rw [if_neg (not_not_intro m), if_neg (not_not_intro m)]
  have hi := h i
  by_cases d : done (s, i)
  · rw [if_pos d] at hi
    rw [show a' i = a i from hi]
    refine link_same _ fun r => ⟨rfl, rfl, rfl, rfl, fun j => ?_⟩
    rcases eq_or_ne j i with rfl | n
    · rw [if_pos d]; exact (update_self j _ a').trans (update_self j _ a).symm
    · simpa only [update_of_ne n] using h j
  · rw [if_neg d] at hi
    obtain ⟨e, x, -, e'⟩ := hi
    rcases o with _ | _
    · exact absurd (hx _ _ _ _ _ rfl) d
    have r₁ : (a i).round = 21 := by rw [show a i = _ from e]; rfl
    have r₂ : (a' i).round = 22 := by rw [show a' i = _ from e']
    rw [step_early (.inl r₁), step_early (.inr r₂), map_pure, map_pure]
    dsimp only
    rw [update_eq_self, update_eq_self, if_neg fun c => by omega, if_neg fun c => by omega]
    exact .pure ⟨rfl, rfl, same⟩
/-- A pass in the session s changes nothing in another session. -/
theorem Seats.other {t i} (h : Seats done owed t y y') (n : t ≠ s) : Seats (fun y => done y ∨ y = (s, i)) owed t y y' :=
  ⟨h.1, h.2.1, fun j => by simpa [n] using h.2.2 j⟩
/-- Party i takes the rows that it is owed. -/
theorem Seats.take {i x} (h : Seats done owed s y y') (d : ¬ done (s, i)) (o : y'.1.1 i = { Seat.blank i with held := x, round := 22 }) :
    Seats (fun y => done y ∨ y = (s, i)) owed s ((update y.1.1 i { y.1.1 i with held := x, round := 22 }, y.1.2), y.2) y' := by
  refine ⟨h.1, h.2.1, fun j => ?_⟩
  rcases eq_or_ne j i with rfl | n
  · have := h.2.2 j
    rw [if_neg d] at this
    rw [if_pos (.inr rfl), o]; dsimp only; rw [update_self, this.1]
  · simpa [n] using h.2.2 j
variable {l l' : List (Λ.Name × Sitting Λ)} (h : Sessions Q went done owed l l')
/-- Party i takes the rows x in each entry of the session s. -/
def taken (s : Λ.Name) (i : Party) (x : Held) (l : List (Λ.Name × Sitting Λ)) : List (Λ.Name × Sitting Λ) :=
  l.map fun y => if y.1 = s then (s, (update y.2.1.1 i { y.2.1.1 i with held := x, round := 22 }, y.2.1.2), y.2.2) else y
variable (Q) in
/-- The session s begins if it is new and there is room. -/
def grown (s : Λ.Name) (new : Sitting Λ) (l : List (Λ.Name × Sitting Λ)) : List (Λ.Name × Sitting Λ) :=
  if s ∉ l.map (·.1) ∧ l.length < Q then l ++ [(s, new)] else l
theorem names_taken (i x) : (taken s i x l).map (·.1) = l.map (·.1) := names_map _
theorem length_taken (i x) : (taken s i x l).length = l.length := List.length_map _
include h
theorem Sessions.answer (x a a' z) (nx : ∀ s, x ≠ .name s)
    (hx : ∀ s i b c d e, x = .within s (.inr (.inr (.inr (i, .begin b c d e)))) → done (s, i)) :
    Link (fun r r' => r.1 = r'.1 ∧ r'.2.1.2 = r.2.1.2 ∧ Sessions Q went done owed r.2.2 r'.2.2)
      ((many Λ T N C loads F Q).answer x ((a, z), l)) ((many Λ T N C loads F Q).answer x ((a', z), l')) := by
  rcases x with z | s | ⟨s, x⟩ | x
  · exact link_same (call _) fun _ => ⟨rfl, rfl, h⟩
  · exact absurd rfl (nx s)
  swap; · exact link_same _ fun _ => ⟨rfl, rfl, h⟩
  rcases pairs_lookup h.pairs s with ⟨e, e'⟩ | ⟨y, y', e, e', p⟩ <;> simp only [e, e']
  · exact .pure ⟨rfl, rfl, h⟩
  by_cases f : x.Fits s
  swap; · rw [if_neg f, if_neg f]; exact .pure ⟨rfl, rfl, h⟩
  rw [if_pos f, if_pos f]
  refine .map ((p.answer x z.2 fun i b c d e q => hx s i b c d e (by rw [q])).mono fun r r' q =>
    ⟨by rw [q.1], ?_, ?_, fun t w => ?_, fun t w => ?_⟩)
  · simp only [q.2.2.round, q.2.1]
  · refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (h.pairs.imp fun z z' u => ?_))
    rw [u.1]
    split_ifs
    exacts [⟨rfl, q.2.2⟩, u]
  · exact (h.begun t w).imp (fun m => (names_map (l := l) (s := s) fun _ => r.2.1).symm ▸ m) fun m => m.trans (List.length_map _).ge
  · exact h.only t ((names_map (l := l) (s := s) fun _ => r.2.1) ▸ w)
theorem Sessions.owing {owed'} (m : ∀ s j x, went s → owed s j x → owed' s j x) : Sessions Q went done owed' l l' := by
  refine ⟨((List.forall₂_and_left (p := fun y => went y.1) ..).2 ⟨fun y m => h.only _ (List.mem_map_of_mem m), h.pairs⟩).imp
    fun y y' u => ⟨u.2.1, u.2.2.1, u.2.2.2.1, fun j => ?_⟩, h.begun, h.only⟩
  have := u.2.2.2.2 j
  split_ifs at this ⊢
  exacts [this, this.imp_right (.imp fun x q => q.imp_left (m _ _ _ u.1))]
theorem Sessions.others (no : s ∉ l.map (·.1)) (i x) : List.Forall₂ (fun y y' => y'.1 = y.1 ∧
    Seats (fun y => done y ∨ y = (s, i)) owed y.1 y.2 y'.2) (taken s i x l) l' := by
  refine List.forall₂_map_left_iff.2 (((List.forall₂_and_left (p := fun y => y.1 ≠ s) ..).2
    ⟨fun y m e => no (e ▸ List.mem_map_of_mem m), h.pairs⟩).imp fun y y' u => ?_)
  rw [if_neg u.1]; exact ⟨u.2.1, u.2.2.other u.1⟩
theorem Sessions.first {i} {x : Party → Held} (z) (w : ¬ went s)
    (d : ∀ j, ¬ done (s, j)) (o : ∀ j, owed s j (x j)) : ∃ l'', (many Λ T N C loads F Q).enter x ((s, z), l') = pure ((s, z), l'') ∧
    Sessions Q (fun y => went y ∨ y = s) (fun y => done y ∨ y = (s, i)) owed (taken s i (x i) (grown Q s (.first Λ) l)) l'' := by
  have len := h.pairs.length_eq
  have no : s ∉ l.map (·.1) := fun m => w (h.only s m)
  have no' : l'.lookup s = none := (pairs_lookup h.pairs s).elim (·.2) fun ⟨_, _, e, _⟩ => by simp [lookup_none.2 no] at e
  by_cases c : l.length < Q
  · rw [grown, if_pos ⟨no, c⟩]
    refine ⟨l' ++ [(s, (Sitting.first Λ).enter x)], congrArg pure (if_pos ⟨len ▸ c, no'⟩), ?_, fun t q => ?_, fun t q => ?_⟩
    · rw [taken, List.map_append]
      refine List.rel_append (h.others no i _) (.cons ?_ .nil)
      beta_reduce
      erw [if_pos rfl]
      exact ⟨rfl, Seats.take ⟨rfl, rfl, fun j => by rw [if_neg (d j)]; exact ⟨rfl, _, o j, rfl⟩⟩ (d i) rfl⟩
    · rw [names_taken]
      rcases q with q | rfl
      exacts [(h.begun t q).imp (fun m => by simp only [List.map_append, List.mem_append, m, true_or]) fun m => by omega, .inl (by simp)]
    · rw [names_taken, List.map_append] at q
      exact (List.mem_append.1 q).imp (h.only t) List.mem_singleton.1
  · rw [grown, if_neg fun q => c q.2]
    exact ⟨l', congrArg pure (if_neg fun q => c (len ▸ q.1)), h.others no i _, fun t _ => .inr (by rw [length_taken]; omega),
      fun t q => .inl (h.only t (names_taken i (x i) ▸ q))⟩
theorem Sessions.next {i x new} (w : went s) (d : ¬ done (s, i)) (o : ∀ x', owed s i x' → x' = x) :
    Sessions Q (fun y => went y ∨ y = s) (fun y => done y ∨ y = (s, i)) owed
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
theorem seat_eq {R} (J : Joint (Program.setup T N C R)) (s i x l) : seat J Q s i x l = taken s i x (grown Q s (.first _) l) := by
  simp only [seat, taken, grown, lookup_none]
theorem laters : Laters := fun _ _ _ _ J _ _ _ _ _ _ _ _ _ h =>
  ⟨h.answer, fun _ => h.owing, fun _ _ _ z w d o => seat_eq J .. ▸ h.first z w d o, fun _ _ _ w d o => seat_eq J .. ▸ h.next w d o⟩
end Graupel.Keygen.Links.Joins.Own
