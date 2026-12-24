import MoulinBinary.Settle
import Lang.Arrays
/-! Arrays keep their sizes, so commits keep the lengths of the store. -/
namespace Small
open Threshold Threshold.Processor
open Lang

variable {n m : Nat} {α β : Type}
/-- x adds commits of these lengths only, and its result meets Q. -/
def Sure (n m : Nat) (x : OptionT (StateM Events) α) (Q : α → Prop) : Prop :=
  ∀ tr, Lengths n m tr → Lengths n m (x.run.run tr).2 ∧ ∀ a, (x.run.run tr).1 = some a → Q a
theorem Sure.pure {a : α} {Q : α → Prop} (h : Q a) : Sure n m (pure a) Q := fun _ k => ⟨k, fun _ e => Option.some.inj e ▸ h⟩
theorem Sure.fail {Q : α → Prop} : Sure n m failure Q := fun _ k => ⟨k, nofun⟩
theorem Sure.bind {x : OptionT (StateM Events) α} {f : α → OptionT (StateM Events) β} {P : α → Prop} {Q : β → Prop}
    (hx : Sure n m x P) (hf : ∀ a, P a → Sure n m (f a) Q) : Sure n m (x >>= f) Q := fun tr k => by
  obtain ⟨a, b⟩ := hx tr k
  have e : (x >>= f).run.run tr = (match (x.run.run tr).1 with
    | some a => (f a).run | none => (Pure.pure none : StateM Events _)).run (x.run.run tr).2 := rfl
  rw [e]
  cases h : (x.run.run tr).1 with
  | none => exact ⟨a, nofun⟩
  | some y => exact hf y (b y h) _ a
theorem Sure.emit {e : Ev Store} (h : ∀ x, e = .commit x → x.1.length = n ∧ x.2.length = m) :
    Sure n m (OptionT.lift (keepAll e)) fun _ => True := fun _ k =>
  ⟨fun x y => (List.mem_append.1 y).elim (k x) fun y => h x (List.mem_singleton.1 y).symm, fun _ _ => trivial⟩
theorem Sure.check (b : Bool) : Sure n m (check keepAll b) fun _ => True := by
  cases b
  · exact (Sure.emit fun _ h => by cases h).bind fun _ _ => .fail
  · exact .pure trivial
theorem Sure.value (s : Lang.St) (e : Expr) : Sure n m (value keepAll s e) fun _ => True := by
  refine (Sure.emit fun _ h => by cases h).bind fun _ _ => ?_
  cases e.eval s
  · exact (Sure.emit fun _ h => by cases h).bind fun _ _ => .fail
  · exact .pure trivial
theorem Sure.shown (s : Lang.St) (e : Expr) : Sure n m (shown keepAll s e) fun _ => True :=
  (Sure.value s e).bind fun _ _ => (Sure.emit fun _ h => by cases h).bind fun _ _ => .pure trivial
theorem Sure.region (s : Lang.St) (x : Slice) : Sure n m (region keepAll s x) fun r => r.a = x.a :=
  (Sure.shown _ _).bind fun _ _ => (Sure.shown _ _).bind fun _ _ => (Sure.check _).bind fun _ _ => .pure rfl
theorem Sure.mapM {f : α → OptionT (StateM Events) β} {P : α → β → Prop} (h : ∀ a, Sure n m (f a) (P a)) (l : List α) :
    Sure n m (l.mapM f) fun _ => True := by
  induction l with
  | nil => exact .pure trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ _ => ih.bind fun _ _ => .pure trivial

def SameSizes (s t : Lang.St) : Prop := ∀ a, (t.arr a).size = (s.arr a).size
theorem SameSizes.change (s : Lang.St) (a : Nat) {f : Array Nat → Array Nat} (h : ∀ x, (f x).size = x.size) : SameSizes s (s.change a f) := fun b => by
  simp only [St.arr, St.change, Array.getD_eq_getD_getElem?, Array.getElem?_modify]
  split
  · cases s.arrs[b]? <;> simp [h]
  · rfl
theorem SameSizes.write (s : Lang.St) (r : Region) (b : Array Nat) : SameSizes s (s.write r b) := .change s _ fun _ => size_splice
theorem SameSizes.back (t : Lang.St) (ps : List Arr) : ∀ (j : Nat) (rs : List Region) (s : Lang.St), SameSizes s (Lang.back t j ps rs s) := by
  induction ps with
  | nil => exact fun _ _ _ _ => rfl
  | cons p ps ih =>
    intro j rs s a
    cases rs with
    | nil => rfl
    | cons r rs =>
      rw [Lang.back, ih]
      split
      · exact SameSizes.write s r _ a
      · rfl
theorem Sure.loop {f : Nat → Lang.St → OptionT (StateM Events) Lang.St} {s : Lang.St}
    (h : ∀ k t, SameSizes s t → Sure n m (f k t) (SameSizes t)) (c : Nat) : ∀ k t, SameSizes s t → Sure n m (loop f c k t) (SameSizes s) := by
  induction c with
  | zero => exact fun _ _ e => .pure e
  | succ c ih => exact fun k t e => (h k t e).bind fun u e' => ih _ u fun a => (e' a).trans (e a)
theorem Sure.exec (O : Oracle) (c : Stmt) : ∀ (top : Bool) (s : Lang.St), onStore top c = true →
    (top = true → (s.arr 0).size = n ∧ (s.arr 1).size = m) → Sure n m (exec (askO O) keepAll c s) (SameSizes s) := by
  induction c with
  | skip => exact fun _ _ _ _ => .pure fun _ => rfl
  | seq a b iha ihb =>
    intro top s h k
    simp only [onStore, Bool.and_eq_true] at h
    exact (iha top s h.1 k).bind fun t e tr f => (ihb top t h.2 (fun z => by rw [e 0, e 1]; exact k z) tr f).imp_right
      fun g u y a => (g u y a).trans (e a)
  | set x e => exact fun _ _ _ _ => (Sure.value _ _).bind fun _ _ => .pure fun _ => rfl
  | put a i e =>
    exact fun _ s _ _ => (Sure.shown _ _).bind fun _ _ => (Sure.value _ _).bind fun _ _ => (Sure.check _).bind fun _ _ =>
      .pure (.change s a fun _ => size_wr)
  | ite c a b iha ihb =>
    intro top s h k
    simp only [onStore, Bool.and_eq_true] at h
    refine (Sure.shown _ _).bind fun v _ => ?_
    split
    · exact ihb top s h.2 k
    · exact iha top s h.1 k
  | «for» i lo hi body ih =>
    exact fun top s h k => (Sure.shown _ _).bind fun _ _ => (Sure.shown _ _).bind fun _ _ =>
      Sure.loop (fun j t e => ih top (t.set i j) h fun z => ⟨(e 0).trans (k z).1, (e 1).trans (k z).2⟩) _ _ s fun _ => rfl
  | call g body res x args arrs ih =>
    exact fun _ s h _ => (Sure.mapM (Sure.value s) _).bind fun _ _ => (Sure.mapM (Sure.region s) _).bind fun _ _ =>
      (Sure.check _).bind fun _ _ => (ih false _ h nofun).bind fun _ _ => (Sure.value _ _).bind fun _ _ =>
        .pure (by cases x <;> exact SameSizes.back _ _ _ _ _)
  | xof d dst parts =>
    refine fun _ s _ _ => (Sure.mapM (Sure.region s) _).bind fun _ _ => (Sure.region _ _).bind fun _ _ => (Sure.emit fun _ h => by cases h).bind fun _ _ =>
      Sure.bind (P := fun _ => True) (fun tr k => ⟨?_, fun _ _ => trivial⟩) fun _ _ => .pure (.write _ _ _)
    show Lengths n m ((xof (askO O) d _ _).run tr).2
    rw [xof_askO]; exact k
  | reveal x e => exact fun _ _ _ _ => (Sure.value _ _).bind fun _ _ => (Sure.emit fun _ h => by cases h).bind fun _ _ => .pure fun _ => rfl
  | reveals dst src =>
    exact fun _ _ _ _ => (Sure.region _ _).bind fun _ _ => (Sure.region _ _).bind fun _ _ => (Sure.check _).bind fun _ _ =>
      (Sure.emit fun _ h => by cases h).bind fun _ _ => .pure (.write _ _ _)
  | commit y z b =>
    intro top s h k
    simp only [onStore, Bool.and_eq_true, beq_iff_eq] at h
    refine (Sure.region _ _).bind fun r e => (Sure.region _ _).bind fun r' _ => (Sure.check _).bind fun _ _ =>
      (Sure.emit fun x j => ?_).bind fun _ _ => .pure (.write _ _ _)
    cases j
    simp only [Array.length_toList, SameSizes.write s r _ _, e, h.1.2, h.2]
    exact k h.1.1
  | reply a b =>
    exact fun _ _ _ _ => (Sure.region _ _).bind fun _ _ => (Sure.region _ _).bind fun _ _ => (Sure.emit fun _ h => by cases h).bind fun _ _ =>
      .pure fun _ => rfl
  | stop => exact fun _ _ _ _ => .fail
theorem trace_fit (O : Oracle) {p : Proc} (h : onStore true p.body = true) (pub sec : Bytes) (l : List Bytes) :
    Lengths pub.length sec.length (trace O p (pub :: sec :: l)) := by
  cases e : p.head.fits 0 ((pub :: sec :: l).map (·.length))
  · rw [trace_of_not_fits _ _ _ e]; exact fun _ k => by simp at k
  · rw [trace_of_fits _ _ _ e]
    exact (Sure.exec O p.body true _ h (fun _ => by simp [St.arr, Head.frame]) [] nofun).1

end Small
