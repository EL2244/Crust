import Graupel.Adaptive.Keygen.Witness.KeysTrial
/-! # The coordinator under falls: single answers and the falls of one round, for fixed answers of the oracles -/
noncomputable section
namespace Graupel.Adaptive.Keygen.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (Sure sure_bind sure_map sure_serve_bind sure_pure)
open Graupel.Keygen.Whole (Held Names View Reply Stream Message honest)
open Graupel.Keygen.Whole.Relay (sure_each sure_pos sure_neg)
open Graupel.Release (Entry)
variable {T N : ℕ} {D : Tape} {E : Evaluator} {F : Primitives E} {tests : Tests} {M : Model (scheme F T N)}
  {d : Keygen.Whole.Drawn} {u : Party → Held} {g : (z : Ask) → z.Ans} {α : Type}

theorem sure_views {p : Keygen.Whole.Code α} {P} (h : Sure (still g) p P) : Sure g (onViews p) P :=
  Sure.via (g := still g) (by rintro (_ | _) <;> rfl) h
theorem sure_ask {x : Call T N F} {s P} (h : Sure g (answers T N D F tests M d u (.inl x) s) P) :
    Sure g ((ask T N D F x).serve (answers T N D F tests M d u) s) P := sure_bind.2 (h.mono fun _ => id)
variable {β : Bool} {ω : Party → D.Ω} {s : Run} {c : Config (scheme F T N)} {l : List Entry} {i : Party} {x : Reply} {O : Finset Party}
  {ι : ℕ} {v v' : View}
theorem mem_fallen : i ∈ fallen T N F c ↔ c.log.Corrupt i := by simp [fallen]
theorem sure_other {P} (hi : i ∉ honest N (fallen T N F c)) (h : P (none, β, ω, s, c, l)) :
    Sure g (answers T N D F tests M d u (.inl (.reply i x O 0)) (β, ω, s, c, l)) P := sure_map.2 (sure_pos hi h)
theorem sure_step {P} (hi : i ∈ honest N (fallen T N F c)) (hr : s.round i = ι) (hv : s.view i = v) (hx : Keygen.Whole.Relay.Moves (still g) v ι x v')
    (ht : tests (fallen T N F c) s i O v v' ι)
    (sends : ι ≠ 31 → let y := (s.note T N (fallen T N F c) i O x).send T N (fallen T N F c) 0 i (ι + 1) v'; P (some y.1, β, ω, y.2, c, l))
    (stores : ι = 31 → let s' := s.note T N (fallen T N F c) i O x; let p := s'.secrets T N i v'
      P (none, β, ω, { s' with round := update s'.round i 32 }, ⟨{ c.log with pub := p.table }, update c.state i (holding p), ()⟩, l)) :
    Sure g (answers T N D F tests M d u (.inl (.reply i x O 0)) (β, ω, s, c, l)) P := by
  obtain ⟨p, e, hp⟩ := hx
  refine sure_map.2 (sure_neg (not_not.2 hi) (sure_map.2 ?_))
  unfold step
  simp only [hr, hv, e, Option.elim_some]
  refine sure_map.2 ((sure_views hp).mono ?_)
  rintro _ rfl
  rw [if_neg (not_not.2 ht)]
  by_cases h : ι = 31
  · rw [if_pos h]; exact stores h
  · rw [if_neg h]; exact sends h

/-! ## Falls -/
/-- The state c' comes from c by the falls of the parties in S. -/
structure Fell (S : Finset Party) (c c' : Config (scheme F T N)) : Prop where
  (fallen : fallen T N F c' = fallen T N F c ∪ S) (state : c'.state = c.state) (pub : c'.log.pub = c.log.pub) (quiet : Quiet c.log → Quiet c'.log)
variable {when : Party → ℕ} {bound : ℕ}
variable (N when ι) in
/-- The parties that fall in round ι. -/
def due : Finset Party := {j | j.val < N ∧ when j = ι}
variable (T N F when ι ω s c) in
/-- What these falls show. -/
def shownBy (j : Party) : Option (Inside D × Adaptive.Control.History E) :=
  if j.val < N ∧ when j = ι then some (s.inside T ω j, c.state j) else none
theorem sure_fall (can : ∀ (w : Log (scheme F T N)) j, #{i | w.Corrupt i} + 1 ≤ bound → M.corruptible w j) (b : Board D E)
    (new : ∀ j, when j = ι → j ∉ fallen T N F c) (few : #(fallen T N F c ∪ due N ι when) ≤ bound) :
    Sure g ((fall T N D F when ι b).serve (answers T N D F tests M d u) (β, ω, s, c, l)) fun r => ∃ c', r.2 = (β, ω, s, c', l) ∧
      Fell (due N ι when) c c' ∧ r.1 = { b with seen := fun j => shownBy T N F ω s c ι when j <|> b.seen j } := by
  let I (k : ℕ) (y : Bool × Stand T N D F) : Prop := ∃ c', y = (β, ω, s, c', l) ∧ Fell {j : Party | (j.val < N ∧ when j = ι) ∧ j.val < k} c c'
  refine sure_serve_bind.2 ((sure_each (I := I)
    (P := fun j a _ => a = shownBy T N F ω s c ι when j) ?_
    ⟨c, rfl, by simp, rfl, rfl, id⟩).mono ?_)
  · rintro j _ ⟨c', rfl, f⟩
    have same (n : ¬ (j.val < N ∧ when j = ι)) : Fell {k : Party | (k.val < N ∧ when k = ι) ∧ k.val < j.val + 1} c c' := by
      convert f using 1
      ext k
      simp only [mem_filter, mem_univ, true_and]
      refine and_congr_right fun a => ?_
      have : k.val ≠ j.val := fun e => n (Fin.ext e ▸ a)
      omega
    by_cases w : when j = ι
    swap
    · rw [if_neg w]
      exact ⟨⟨c', rfl, same fun a => w a.2⟩, (if_neg fun a => w a.2).symm, fun _ _ _ => id⟩
    rw [if_pos w]
    refine sure_ask ?_
    by_cases lt : j.val < N
    swap
    · exact sure_map.2 (sure_pos (not_lt.1 lt) ⟨⟨c', rfl, same fun a => lt a.1⟩, (if_neg fun a => lt a.1).symm, fun _ _ _ => id⟩)
    have clean : j ∉ fallen T N F c' := by
      rw [f.fallen, mem_union]
      exact fun a => a.elim (new j w) fun a => lt_irrefl _ (mem_filter.1 a).2.2
    have more : fallen T N F ({ c' with log := c'.log.add (.corrupt j) } : Config (scheme F T N)) = insert j (fallen T N F c') := by
      ext k; rw [mem_insert, mem_fallen, mem_fallen]; exact Adaptive.Control.corrupt_fall
    have room : #(fallen T N F c') + 1 ≤ bound := by
      rw [← card_insert_of_notMem clean, f.fallen]
      refine (card_le_card fun k m => ?_).trans few
      simp only [due, mem_insert, mem_union, mem_filter, mem_univ, true_and] at m ⊢
      rcases m with rfl | m | m
      exacts [.inr ⟨lt, w⟩, .inl m, .inr m.1]
    refine sure_map.2 (sure_neg (not_le.2 lt) (sure_map.2 ?_))
    show Sure g (pure _) _
    rw [if_pos ⟨can _ _ room, fun a => clean (mem_fallen.2 a)⟩]
    refine ⟨⟨_, rfl, ?_, f.state, f.pub, fun q e m => ?_⟩, ?_, fun _ _ _ => id⟩
    · rw [more, f.fallen]
      ext k
      simp only [mem_insert, mem_union, mem_filter, mem_univ, true_and, Nat.lt_succ_iff_lt_or_eq, Fin.val_inj]
      constructor
      · rintro (rfl | a | a)
        exacts [.inr ⟨⟨lt, w⟩, .inr rfl⟩, .inl a, .inr ⟨a.1, .inl a.2⟩]
      · rintro (a | ⟨a, b | b⟩)
        exacts [.inr (.inl a), .inr (.inr ⟨a, b⟩), .inl b]
    · rcases List.mem_cons.1 m with rfl | m
      exacts [⟨j, rfl⟩, f.quiet q e m]
    · rw [shownBy, if_pos ⟨lt, w⟩, ← f.state]; rfl
  rintro ⟨m, _⟩ ⟨⟨c', rfl, f⟩, got⟩
  refine ⟨c', rfl, ?_, ?_⟩
  · convert f using 1
    ext k; simp [due]
  · exact congrArg (fun m : Party → _ => ({ b with seen := fun j => m j <|> b.seen j } : Board D E)) (funext got)
end Graupel.Adaptive.Keygen.Control
