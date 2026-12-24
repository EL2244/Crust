import Ogive.Proof.Terms.Values
/-! # Terms: the books after each call, and written values -/
noncomputable section
namespace Ogive.Terms
open Classical Common Common.Hop
open Function hiding eval
open scoped ENNReal
variable {𝒯 : Terms} {late : Bool} (a : 𝒯.Vals) (s : 𝒯.State) (g : (z : 𝒯.Z) → 𝒯.W z) (T : Tab 𝒯.W)

/-! ## Answers -/
@[simp] theorem answer_ask (z : 𝒯.Z) : answer g a T (.ask z) = (T z).getD (g z) := rfl
@[simp] theorem answer_get (h : 𝒯.H) : answer g a T (.get h) = a h := rfl
@[simp] theorem answer_look (b : 𝒯.L) : answer g a T (.look b) = 𝒯.view b a := rfl
@[simp] theorem answer_test (t : 𝒯.T) : answer g a T (.test t) = decide (𝒯.holds t a) := rfl
@[simp] theorem step_fst (G : 𝒯.Table) (x : 𝒯.Call) : (step late G x s).1 = answer G.pub (val late G) (s.shown late) x := rfl
@[simp] theorem step_snd (G : 𝒯.Table) (x : 𝒯.Call) : (step late G x s).2 = s.next (val late G) x (answer G.pub (val late G) (s.shown late) x) := rfl

/-! ## The fields of the next state -/
namespace State
variable (z : 𝒯.Z) (y : 𝒯.W z) (h : 𝒯.H) (P : 𝒯.H → Prop) (b : 𝒯.L) (t : 𝒯.T) (d : 𝒯.D) (u : Unit) (v : 𝒯.V h) (w : 𝒯.Y b) (c : Bool)
@[simp] theorem made_ask : (s.next a (.ask z) y).made = s.made := rfl
@[simp] theorem shut_ask : (s.next a (.ask z) y).shut = s.shut := rfl
@[simp] theorem written_ask : (s.next a (.ask z) y).written = s.written := rfl
@[simp] theorem asked_ask : (s.next a (.ask z) y).asked = z :: s.asked := rfl
@[simp] theorem tried_ask : (s.next a (.ask z) y).tried = s.tried := rfl
@[simp] theorem heard_ask : (s.next a (.ask z) y).heard = (𝒯.mark z y).toList ++ s.heard := rfl
@[simp] theorem noted_ask : (s.next a (.ask z) y).noted = s.noted := rfl
@[simp] theorem facts_ask : (s.next a (.ask z) y).facts = s.facts := rfl
@[simp] theorem made_make : (s.next a (.make h) u).made = if h ∈ s.made then s.made else h :: s.made := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem shut_make : (s.next a (.make h) u).shut = if h ∈ s.made then s.shut else h :: s.shut := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem written_make : (s.next a (.make h) u).written = s.written := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem asked_make : (s.next a (.make h) u).asked = s.asked := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem tried_make : (s.next a (.make h) u).tried = s.tried := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem heard_make : (s.next a (.make h) u).heard = s.heard := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem noted_make : (s.next a (.make h) u).noted = s.noted := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem facts_make : (s.next a (.make h) u).facts = s.facts := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem made_bind : (s.next a (.bind h) u).made = if h ∈ s.made then s.made else h :: s.made := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem shut_bind : (s.next a (.bind h) u).shut = s.shut := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem written_bind : (s.next a (.bind h) u).written = s.written := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem asked_bind : (s.next a (.bind h) u).asked = s.asked := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem tried_bind : (s.next a (.bind h) u).tried = s.tried := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem heard_bind : (s.next a (.bind h) u).heard = s.heard := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem noted_bind : (s.next a (.bind h) u).noted = s.noted := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem facts_bind : (s.next a (.bind h) u).facts =
    if h ∈ s.made then s.facts else .has h (a h) :: .at h (𝒯.point h a) :: s.facts := by simp only [next, note]; split_ifs <;> rfl
@[simp] theorem made_unlock : (s.next a (.unlock P) u).made = s.made := rfl
@[simp] theorem shut_unlock : (s.next a (.unlock P) u).shut = s.shut.filter (¬ P ·) := rfl
@[simp] theorem written_unlock : (s.next a (.unlock P) u).written = write a s.written (s.shut.filter fun h => P h ∧ 𝒯.own h) := rfl
@[simp] theorem asked_unlock : (s.next a (.unlock P) u).asked = s.asked := rfl
@[simp] theorem tried_unlock : (s.next a (.unlock P) u).tried = s.tried := rfl
@[simp] theorem heard_unlock : (s.next a (.unlock P) u).heard = s.heard := rfl
@[simp] theorem noted_unlock : (s.next a (.unlock P) u).noted = s.noted := rfl
@[simp] theorem facts_unlock : (s.next a (.unlock P) u).facts =
    (s.shut.filter P).map (fun h => .has h (a h)) ++ (s.shut.filter P).map (fun h => .at h (𝒯.point h a)) ++ s.facts := rfl
@[simp] theorem made_get : (s.next a (.get h) v).made = s.made := rfl
@[simp] theorem shut_get : (s.next a (.get h) v).shut = s.shut := rfl
@[simp] theorem written_get : (s.next a (.get h) v).written = s.written := rfl
@[simp] theorem asked_get : (s.next a (.get h) v).asked = s.asked := rfl
@[simp] theorem tried_get : (s.next a (.get h) v).tried = s.tried := rfl
@[simp] theorem heard_get : (s.next a (.get h) v).heard = s.heard := rfl
@[simp] theorem noted_get : (s.next a (.get h) v).noted = s.noted := rfl
@[simp] theorem facts_get : (s.next a (.get h) v).facts = .has h (a h) :: s.facts := rfl
@[simp] theorem made_look : (s.next a (.look b) w).made = s.made := rfl
@[simp] theorem shut_look : (s.next a (.look b) w).shut = s.shut := rfl
@[simp] theorem written_look : (s.next a (.look b) w).written = s.written := rfl
@[simp] theorem asked_look : (s.next a (.look b) w).asked = s.asked := rfl
@[simp] theorem tried_look : (s.next a (.look b) w).tried = s.tried := rfl
@[simp] theorem heard_look : (s.next a (.look b) w).heard = s.heard := rfl
@[simp] theorem noted_look : (s.next a (.look b) w).noted = s.noted := rfl
@[simp] theorem facts_look : (s.next a (.look b) w).facts = .seen b (𝒯.view b a) :: s.facts := rfl
@[simp] theorem made_test : (s.next a (.test t) c).made = s.made := rfl
@[simp] theorem shut_test : (s.next a (.test t) c).shut = s.shut := rfl
@[simp] theorem written_test : (s.next a (.test t) c).written = s.written := rfl
@[simp] theorem asked_test : (s.next a (.test t) c).asked = s.asked := rfl
@[simp] theorem tried_test : (s.next a (.test t) c).tried = t :: s.tried := rfl
@[simp] theorem heard_test : (s.next a (.test t) c).heard = s.heard := rfl
@[simp] theorem noted_test : (s.next a (.test t) c).noted = s.noted := rfl
@[simp] theorem facts_test : (s.next a (.test t) c).facts = s.facts := rfl
@[simp] theorem made_note : (s.next a (.note d) u).made = s.made := rfl
@[simp] theorem shut_note : (s.next a (.note d) u).shut = s.shut := rfl
@[simp] theorem written_note : (s.next a (.note d) u).written = s.written := rfl
@[simp] theorem asked_note : (s.next a (.note d) u).asked = s.asked := rfl
@[simp] theorem tried_note : (s.next a (.note d) u).tried = s.tried := rfl
@[simp] theorem heard_note : (s.next a (.note d) u).heard = s.heard := rfl
@[simp] theorem noted_note : (s.next a (.note d) u).noted = d :: s.noted := rfl
@[simp] theorem facts_note : (s.next a (.note d) u).facts = s.facts := rfl
theorem hit_ask : (s.next a (.ask z) y).hit ↔ s.hit ∨ (∃ h ∈ s.shut, 𝒯.point h a = z) ∨ s.Fresh a z ∧ ∃ d ∈ 𝒯.mark z y, d ∈ s.marks a := Iff.rfl
theorem hit_make : (s.next a (.make h) u).hit ↔ s.hit ∨ h ∉ s.made ∧ (𝒯.point h a ∈ s.asked ∨ ∃ h' ∈ s.made, 𝒯.point h a = 𝒯.point h' a) ∨
    h ∉ s.made ∧ s.Fresh a (𝒯.point h a) ∧ ∃ d ∈ 𝒯.stamp h (a h), d ∈ s.marks a := Iff.rfl
theorem hit_bind : (s.next a (.bind h) u).hit ↔ s.hit ∨ (h ∉ s.made ∧ ∃ h' ∈ s.guarded, 𝒯.point h a = 𝒯.point h' a) ∨
    h ∉ s.made ∧ s.Fresh a (𝒯.point h a) ∧ ∃ d ∈ 𝒯.stamp h (a h), d ∈ s.marks a := Iff.rfl
@[simp] theorem hit_unlock : (s.next a (.unlock P) u).hit ↔ s.hit := or_iff_left fun k => k.elim id id
@[simp] theorem hit_get : (s.next a (.get h) v).hit ↔ s.hit := or_iff_left fun k => k.elim id id
@[simp] theorem hit_look : (s.next a (.look b) w).hit ↔ s.hit := or_iff_left fun k => k.elim id id
@[simp] theorem hit_test : (s.next a (.test t) c).hit ↔ s.hit ∨ 𝒯.holds t a := or_congr_right (or_iff_left id)
@[simp] theorem hit_note : (s.next a (.note d) u).hit ↔ s.hit := or_iff_left fun k => k.elim id id
@[simp] theorem charge_unlock : (s.next a (.unlock P) u).charge = s.charge := by simp only [next, cost, prices, risk, add_zero, ite_self]
@[simp] theorem charge_note : (s.next a (.note d) u).charge = s.charge := by simp only [next, cost, prices, risk, add_zero, ite_self]
variable {s h} in
/-- A handle that is made already changes nothing. -/
theorem next_make_old (m : h ∈ s.made) : s.next a (.make h) u = s := by
  cases s; simp only [next, note, cost, prices, risk, Meets, Clash] at m ⊢; simp [m]
variable {s h} in
theorem next_bind_old (m : h ∈ s.made) : s.next a (.bind h) u = s := by
  cases s; simp only [next, note, cost, prices, risk, Meets, Clash] at m ⊢; simp [m]
variable (x : 𝒯.Call) (r : x.Reply)
variable {s} in
theorem hit_next (m : s.hit) : (s.next a x r).hit := .inl m
variable {a s x r} in
theorem not_hit_of_next (m : ¬ (s.next a x r).hit) : ¬ s.hit ∧ ¬ s.Meets a x ∧ ¬ s.Clash a x r :=
  ⟨fun k => m (.inl k), fun k => m (.inr (.inl k)), fun k => m (.inr (.inr k))⟩
theorem made_subset : ∀ h ∈ s.made, h ∈ (s.next a x r).made := fun h m => by
  cases x <;> simp only [made_ask, made_make, made_bind, made_unlock, made_get, made_look, made_test, made_note, m] <;> split_ifs <;> simp [m]
theorem asked_subset : ∀ z ∈ s.asked, z ∈ (s.next a x r).asked := fun z m => by cases x <;> simp [m]
theorem noted_subset : ∀ d ∈ s.noted, d ∈ (s.next a x r).noted := fun z m => by cases x <;> simp [m]
theorem heard_subset : ∀ d ∈ s.heard, d ∈ (s.next a x r).heard := fun z m => by cases x <;> simp [m]
theorem facts_subset : ∀ φ ∈ s.facts, φ ∈ (s.next a x r).facts := fun φ m => by
  cases x <;> simp only [facts_ask, facts_make, facts_bind, facts_unlock, facts_get, facts_look, facts_test, facts_note, m] <;> (try split_ifs) <;> simp [m]
theorem charge_le_next : s.charge ≤ (s.next a x r).charge := by
  show _ ≤ ite _ _ _
  split_ifs; exacts [le_rfl, le_self_add]
/-- The facts hold of the values. -/
theorem facts_hold {s : 𝒯.State} (H : ∀ φ ∈ s.facts, φ.Holds a) : ∀ φ ∈ (s.next a x r).facts, φ.Holds a := by
  cases x with
  | ask z => exact H
  | test t => exact H
  | note d => exact H
  | make h => rwa [facts_make]
  | bind h =>
    rw [facts_bind]; split_ifs
    exacts [H, List.forall_mem_cons.2 ⟨rfl, List.forall_mem_cons.2 ⟨rfl, H⟩⟩]
  | get h => exact List.forall_mem_cons.2 ⟨rfl, H⟩
  | look b => exact List.forall_mem_cons.2 ⟨rfl, H⟩
  | unlock P =>
    simp only [facts_unlock, List.mem_append, List.mem_map]
    rintro φ ((⟨h, -, rfl⟩ | ⟨h, -, rfl⟩) | m)
    exacts [rfl, rfl, H φ m]
end State

/-! ## Written values -/
/-- The value of a handle, as a value at its point. -/
def shows (h : 𝒯.H) : 𝒯.W (𝒯.point h a) := cast (𝒯.same h a).symm (a h)
@[simp] theorem write_nil : write a T [] = T := rfl
theorem write_cons (h : 𝒯.H) (l : List 𝒯.H) : write a T (h :: l) = update (write a T l) (𝒯.point h a) (some (shows a h)) := rfl
variable {a}
theorem write_off {l : List 𝒯.H} {z : 𝒯.Z} (m : ∀ h ∈ l, 𝒯.point h a ≠ z) : write a T l z = T z := by
  induction l with
  | nil => rfl
  | cons h l ih => rw [write_cons, update_of_ne (m h (List.mem_cons_self ..)).symm, ih fun x hx => m x (List.mem_cons_of_mem _ hx)]
theorem write_at {l : List 𝒯.H} {h : 𝒯.H} (m : h ∈ l) (apart : ∀ h' ∈ l, 𝒯.point h' a = 𝒯.point h a → h' = h) :
    write a T l (𝒯.point h a) = some (shows a h) := by
  induction l with
  | nil => cases m
  | cons x l ih =>
    rw [write_cons]
    by_cases e : 𝒯.point x a = 𝒯.point h a
    · obtain rfl := apart x (List.mem_cons_self ..) e
      exact update_self ..
    · rw [update_of_ne (Ne.symm e)]
      exact ih ((List.mem_cons.1 m).resolve_left fun k => e (k ▸ rfl)) fun y hy => apart y (List.mem_cons_of_mem _ hy)
/-- A written value is old, or the value of a listed handle at its point. -/
theorem write_cases (l : List 𝒯.H) (z : 𝒯.Z) : write a T l z = T z ∧ (∀ h ∈ l, 𝒯.point h a ≠ z) ∨
    ∃ h ∈ l, ∃ e : 𝒯.point h a = z, write a T l z = some (e ▸ shows a h) := by
  induction l with
  | nil => exact .inl ⟨rfl, nofun⟩
  | cons x l ih =>
    rw [write_cons]
    by_cases e : 𝒯.point x a = z
    · subst e; exact .inr ⟨x, List.mem_cons_self .., rfl, update_self ..⟩
    · rw [update_of_ne (Ne.symm e)]
      rcases ih with ⟨k, k'⟩ | ⟨h, m, k⟩
      exacts [.inl ⟨k, List.forall_mem_cons.2 ⟨e, k'⟩⟩, .inr ⟨h, List.mem_cons_of_mem _ m, k⟩]
theorem write_isSome {l : List 𝒯.H} {z : 𝒯.Z} : (write a T l z).isSome ↔ (T z).isSome ∨ ∃ h ∈ l, 𝒯.point h a = z := by
  rcases write_cases (a := a) T l z with ⟨k, k'⟩ | ⟨h, m, e, k⟩
  · rw [k]; exact (or_iff_left fun ⟨h, m, e⟩ => k' h m e).symm
  · rw [k]; exact iff_of_true rfl (.inr ⟨h, m, e⟩)
/-- Copies of one handle write once. -/
theorem write_same {l : List 𝒯.H} {h : 𝒯.H} (m : h ∈ l) (all : ∀ x ∈ l, x = h) : write a T l = update T (𝒯.point h a) (some (shows a h)) := by
  funext z
  by_cases e : z = 𝒯.point h a
  · subst e; rw [write_at T m fun x hx _ => all x hx, update_self]
  · rw [update_of_ne e, write_off T fun x hx => by rw [all x hx]; exact Ne.symm e]
variable (a) {s}
/-- To unlock one own handle is one update. -/
theorem State.written_unlock_one {h : 𝒯.H} (m : h ∈ s.shut) (o : 𝒯.own h) :
    (s.next a (.unlock (· = h)) ()).written = update s.written (𝒯.point h a) (some (shows a h)) :=
  write_same _ (List.mem_filter.2 ⟨m, by simp [o]⟩) fun x hx => by simpa using (of_decide_eq_true (List.mem_filter.1 hx).2).1
theorem State.written_unlock_none {P : 𝒯.H → Prop} (m : ∀ h ∈ s.shut, P h → ¬ 𝒯.own h) : (s.next a (.unlock P) ()).written = s.written := by
  rw [State.written_unlock, List.filter_eq_nil_iff.2 fun h hh k => m h hh (of_decide_eq_true k).1 (of_decide_eq_true k).2, write_nil]
end Ogive.Terms
