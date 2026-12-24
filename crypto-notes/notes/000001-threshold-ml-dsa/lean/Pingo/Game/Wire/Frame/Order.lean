import Pingo.Game.Wire.Frame.Change
import Pingo.Game.Inner.Ledger.Unique
import Pingo.Game.Inner.Ledger.Seats

/-! # Pingo: the ledger of the mirror is legal, and what a call names stays -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold Coin Relation Pingo.Ledger
variable {Γ : Family} {C : Finset (Party Γ)} {T : Tapes Γ} {l l' : Ledger Γ}

namespace Lawful
theorem tail (w : Lawful C T l') (e : l <:+ l') : Lawful C T l := fun a l₀ m => w a l₀ (m.trans e)
theorem nil : Lawful C T ([] : Ledger Γ) := fun _ _ m => by simp at m
theorem cons (w : Lawful C T l) {x pick} (a) (ok : l.Allows C T pick x) : Lawful C T (⟨x, a⟩ :: l) := fun e l₀ m => by
  rcases List.suffix_cons_iff.1 m with m | m
  · obtain ⟨rfl, rfl⟩ := List.cons.inj m; exact ⟨pick, ok⟩
  · exact w e l₀ m
theorem legal (w : Lawful C T l) : Legal C l := by
  induction l with
  | nil => exact .nil
  | cons e l ih => obtain ⟨pick, ok⟩ := w e l List.suffix_rfl; exact .cons e.2 (ih (w.tail (List.suffix_cons ..))) ok
/-- Guesses and allowed reads in front. -/
theorem tried (w : Lawful C T l) {p : Ledger Γ} (t : ∀ e ∈ p, tries e.1)
    (r : ∀ G c, Ledger.Has (p ++ l) (.read G c) → l.Has (.read G c) ∨ ¬ Disjoint G C) : Lawful C T (p ++ l) := by
  induction p with
  | nil => exact w
  | cons e p ih =>
    obtain ⟨x, a⟩ := e
    have i := ih (fun e m => t e (List.mem_cons_of_mem _ m)) fun G c m => r G c m.cons
    have u := t _ List.mem_cons_self
    refine i.cons (pick := fun _ _ _ => none) a ?_
    cases x <;> first | exact u.elim | trivial | skip
    exact (r _ _ ⟨a, List.mem_cons_self⟩).elim w.legal.backed id
end Lawful
theorem Names.legal {g key s L h} (N : Names g C key s L h) : Legal C s.ledger := Lawful.legal N.lawful

/-- A call that is new in the longer ledger was allowed on a ledger between the two. -/
theorem legal_between (w : Legal C l') (e : l <:+ l') {x} (h : l'.Has x) (n : ¬ l.Has x) :
    ∃ l₀ T pick, l <:+ l₀ ∧ l₀ <:+ l' ∧ Ledger.Allows C T l₀ pick x := by
  obtain ⟨a, m⟩ := h
  obtain ⟨p, rfl⟩ := e
  rcases List.mem_append.1 m with m | m
  · obtain ⟨p, q, rfl⟩ := List.append_of_mem m
    have e : ⟨x, a⟩ :: (q ++ l) <:+ p ++ ⟨x, a⟩ :: q ++ l := by simp [List.suffix_append]
    obtain ⟨T, pick, ok⟩ := (w.of_suffix e).head
    exact ⟨q ++ l, T, pick, List.suffix_append _ _, (List.suffix_cons _ _).trans e, ok⟩
  · exact absurd ⟨a, m⟩ n

section Later
variable (w : Legal C l') (e : l <:+ l')
include w e
theorem place_now {ct} (n : l.place ct ≠ none) : l'.place ct = l.place ct := by
  obtain ⟨y, h⟩ := Option.ne_none_iff_exists'.1 n; rw [h, w.place_later e h]
theorem layout_now {pid} (n : l.layout pid ≠ none) : l'.layout pid = l.layout pid := by
  obtain ⟨y, h⟩ := Option.ne_none_iff_exists'.1 n; rw [h, w.layout_later e h]
theorem listed_now {lst} (n : l.listed lst ≠ none) : l'.listed lst = l.listed lst := by
  obtain ⟨y, h⟩ := Option.ne_none_iff_exists'.1 n; rw [h, w.listed_later e h]
theorem scene_now {vw} (n : l.scene vw ≠ none) : l'.scene vw = l.scene vw := by
  obtain ⟨y, h⟩ := Option.ne_none_iff_exists'.1 n; rw [h, w.scene_later e h]
end Later
theorem bind_place (w : Legal C l) {ct j} (m : l.Has (.bind ct j)) : l.place ct ≠ none :=
  let ⟨_, f, _⟩ := w.backed m; Option.ne_none_iff_exists'.2 ⟨_, f⟩
theorem proved_bind (w : Legal C l) {ct j} (m : l.proved ct j ≠ none) : l.Has (.bind ct j) := by
  obtain ⟨⟨k, y⟩, h⟩ := Option.ne_none_iff_exists'.1 m
  exact (w.backed ⟨_, proved_mem h⟩).1
/-- The pool, block and place that a call in the ledger names stay. -/
theorem spot_later (w : Legal C l') (e : l <:+ l') {x} (m : l.Has x) : Ledger.spot l' x = Ledger.spot l x := by
  have v := w.of_suffix e
  have k := v.backed m
  cases x <;> try rfl
  case bind => simp only [Ledger.spot, place_now w e (bind_place v m)]
  case gate => simp only [Ledger.spot, place_now w e (bind_place v k.1)]
  case reply => simp only [Ledger.spot, place_now w e (bind_place v k.1)]
  case prove => simp only [Ledger.spot, place_now w e (bind_place v k.1)]
  case weights => simp only [Ledger.spot, place_now w e (bind_place v (proved_bind v k))]
  case coin =>
    simp only [Ledger.spot, place_now w e (bind_place v (proved_bind v fun n => k.1 (v.weighed_proved n)))]
  case part =>
    obtain ⟨-, z, f, -, y, f', -⟩ := k
    simp only [Ledger.spot, w.scene_later e f, Option.mem_def.1 f, Option.bind_some, w.place_later e f', Option.mem_def.1 f']
  case respond =>
    obtain ⟨z, f, y, f', -⟩ := k
    simp only [Ledger.spot, w.scene_later e f, Option.mem_def.1 f, Option.bind_some, w.place_later e f', Option.mem_def.1 f']
theorem about_of_spot {x y} (h : Ledger.spot l x = some y) : Ledger.about l x = some (y.1, y.2.2) := by
  cases x <;> simp only [Ledger.spot, Ledger.about, reduceCtorEq, Option.some.injEq, Option.map_eq_some_iff] at h ⊢
  all_goals first | (subst h; rfl) | (obtain ⟨a, h, rfl⟩ := h; exact ⟨a, h, rfl⟩)
theorem about_later (w : Legal C l') (e : l <:+ l') {x} (m : l.Has x) : Ledger.about l' x = Ledger.about l x := by
  have v := w.of_suffix e
  have k := v.backed m
  cases x <;> try rfl
  case point => obtain ⟨p, f, -⟩ := k; simp only [Ledger.about, w.listed_later e f, Option.mem_def.1 f]
  case bind => simp only [Ledger.about, place_now w e (bind_place v m)]
  case gate => simp only [Ledger.about, place_now w e (bind_place v k.1)]
  case reply => simp only [Ledger.about, place_now w e (bind_place v k.1)]
  case prove => simp only [Ledger.about, place_now w e (bind_place v k.1)]
  case weights => simp only [Ledger.about, place_now w e (bind_place v (proved_bind v k))]
  case coin =>
    simp only [Ledger.about, place_now w e (bind_place v (proved_bind v fun n => k.1 (v.weighed_proved n)))]
  case part =>
    obtain ⟨-, z, f, -, y, f', -⟩ := k
    simp only [Ledger.about, w.scene_later e f, Option.mem_def.1 f, Option.bind_some, w.place_later e f', Option.mem_def.1 f']
  case respond =>
    obtain ⟨z, f, y, f', -⟩ := k
    simp only [Ledger.about, w.scene_later e f, Option.mem_def.1 f, Option.bind_some, w.place_later e f', Option.mem_def.1 f']
theorem about_tries {x} (t : tries x) : Ledger.about l x = none := by cases x <;> first | rfl | exact t.elim
theorem spot_tries {x} (t : tries x) : Ledger.spot l x = none := by cases x <;> first | rfl | exact t.elim
end Pingo.Game
