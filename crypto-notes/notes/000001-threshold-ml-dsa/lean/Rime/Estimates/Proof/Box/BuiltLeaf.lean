import Common.Hops.Proof.Basic
import Rime.Estimates.Proof.Box.Base
open Common.Hop
noncomputable section
namespace Rime.Estimates.Rest.Core
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {α : Type}
theorem leaves_mono {Q : Type} {R : Q → Type} {P P' : α → Prop} {p : Prog Q R α} (h : Leaves P p) (i : ∀ a, P a → P' a) :
    Leaves P' p := by
  induction p with
  | ret a => exact i a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_any {Q β : Type} {R : Q → Type} {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β}
    (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := leaves_bind (leaves_true p) fun a _ => h a
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α}
    (r : (x : Q) → Prog Q' R' (R x)) (h : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_any (r x) fun b => ih b (h b)
theorem leaves_ite {Q : Type} {R : Q → Type} {P : α → Prop} {p p' : Prog Q R α} {b : Prop} {i : Decidable b} (h : b → Leaves P p)
    (h' : ¬ b → Leaves P p') : Leaves P (@ite _ b i p p') := by
  cases i with
  | isTrue e => exact h e
  | isFalse e => exact h' e
theorem calls_if {Q : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ} {p p' : Prog Q R α} {b : Prop} {i : Decidable b}
    (h : Law.Calls c p n) (h' : Law.Calls c p' n) : Law.Calls c (@ite _ b i p p') n := by cases i <;> assumption
theorem put_ne {s : Cover} {y : Fin 8 → Bytes} {v : Fin 8 → Option Out} {keep : Fin 8 → Prop} {x : Bytes}
    (h : s.put y v keep x ≠ none) : s x ≠ none ∨ ∃ j, keep j ∧ y j = x ∧ v j ≠ none := by
  by_cases e : ∃ j, keep j ∧ y j = x
  · rw [Cover.put, dif_pos e] at h; exact .inr ⟨_, e.choose_spec.1, e.choose_spec.2, h⟩
  · rw [Cover.put, dif_neg e] at h; exact .inl h
theorem leaves_values (g how y J) (s : Cover) : Leaves (fun r : (Fin 8 → Out) × Cover =>
    (how = .kept → r.2 = s) ∧ (how = .called → ∀ x, r.2 x ≠ none → s x ≠ none)) (values g how y J s) := by
  cases how
  · exact leaves_map _ fun _ => ⟨fun _ => rfl, nofun⟩
  · exact leaves_map _ fun _ => ⟨nofun, nofun⟩
  · exact leaves_map _ fun _ => ⟨nofun, fun _ x h => (put_ne h).elim id fun ⟨_, _, _, e⟩ => (e rfl).elim⟩
def Adds (s : Cover) (ok : Prop) (k : Kept) : Prop :=
  ∀ x, k.set x ≠ none → s x ≠ none ∨ ok ∧ ∃ p ∈ k.pick, p.point = x ∧ x.length = 832
def Eight (s : Cover) (k : Kept) : Prop := ∃ y : Fin 8 → Bytes, ∀ x, k.set x ≠ none → s x ≠ none ∨ ∃ j, y j = x
variable (F : Frame) (A : Mat) (g : Option Constants.Table) (star key : Vec 6 Fq) (a : Try F.t)
theorem again_called (n : ℕ) (s : Cover) : Leaves (fun r => ∀ k ∈ r, Adds s True k) (again F A g star key a .called n s) := by
  induction n generalizing s with
  | zero => exact nofun
  | succ n ih =>
    rw [again]
    refine leaves_any _ fun ⟨J, out⟩ => leaves_any _ fun c => leaves_any _ fun Z => leaves_bind (leaves_values ..) fun ⟨o, s'⟩ h =>
      leaves_any _ fun cs => ?_
    generalize Try.cells F A a _ = C
    generalize choose F.hidden key C cs = ch
    refine leaves_ite (fun _ => ?_) fun _ => ?_
    · rintro _ ⟨⟩ x hx
      dsimp only at hx
      rcases put_ne hx with e | ⟨j, e, rfl, -⟩
      · exact .inl (h.2 rfl x e)
      · obtain rfl : j = J := e.resolve_left nofun
        exact .inr ⟨trivial, _, rfl, rfl, length_points ..⟩
    · exact leaves_mono (ih s') fun r u k hk x hx => (u k hk x hx).imp_left (h.2 rfl x)
theorem again_kept (n : ℕ) (s : Cover) : Leaves (fun r => ∀ k ∈ r, Eight s k) (again F A g star key a .kept n s) := by
  induction n generalizing s with
  | zero => exact nofun
  | succ n ih =>
    rw [again]
    refine leaves_any _ fun ⟨J, out⟩ => leaves_any _ fun c => leaves_any _ fun Z => leaves_bind (leaves_values ..) fun ⟨o, s'⟩ h =>
      leaves_any _ fun cs => ?_
    obtain rfl : s' = s := h.1 rfl
    generalize Try.cells F A a _ = C
    generalize choose F.hidden key C cs = ch
    refine leaves_ite (fun _ => ?_) fun _ => ?_
    · rintro _ ⟨⟩
      refine ⟨points a.mu C, fun x hx => ?_⟩
      dsimp only at hx
      exact (put_ne hx).imp_right fun ⟨j, _, e, _⟩ => ⟨j, e⟩
    · exact ih _
theorem attempt_called (ok : Bool) (s : Cover) :
    Leaves (fun r => ∀ k ∈ r, Adds s ok k) (attempt F A g star key a (.loop .called) ok s) := by
  refine leaves_any _ fun w => leaves_bind (leaves_values ..) fun ⟨o, s'⟩ h => leaves_any _ fun cs => ?_
  dsimp only
  generalize Option.map _ (choose F.hidden key _ cs) = p
  have here (p : Option Pick) (y) : Adds s ok ⟨w, o, p, none, s'.put y (some <| o ·) fun _ => Write.called = .kept⟩ :=
    fun x hx => .inl ((put_ne (s := s') (y := y) (v := (some <| o ·)) (keep := fun _ => Write.called = .kept) hx).elim
      (h.2 rfl x) fun ⟨_, e, _⟩ => nomatch e)
  cases p <;> cases ok
  · rintro _ ⟨⟩; exact here _ _
  · rintro _ ⟨⟩; exact here _ _
  · rintro _ ⟨⟩; exact here _ _
  · exact leaves_mono (again_called F A g star key a F.tries s') fun r u k hk x hx =>
      (u k hk x hx).imp (h.2 rfl x) fun e => ⟨rfl, e.2⟩
theorem attempt_kept (ok : Bool) (s : Cover) :
    Leaves (fun r => ∀ k ∈ r, Eight s k) (attempt F A g star key a (.loop .kept) ok s) := by
  refine leaves_any _ fun w => leaves_bind (leaves_values ..) fun ⟨o, s'⟩ h => leaves_any _ fun cs => ?_
  obtain rfl : s' = s := h.1 rfl
  dsimp only
  generalize Option.map _ (choose F.hidden key _ cs) = p
  have here (p : Option Pick) (y) : Eight s' ⟨w, o, p, none, s'.put y (some <| o ·) fun _ => Write.kept = .kept⟩ :=
    ⟨y, fun x hx => (put_ne (s := s') (y := y) (v := (some <| o ·)) (keep := fun _ => Write.kept = .kept) hx).imp_right
      fun ⟨j, _, e, _⟩ => ⟨j, e⟩⟩
  cases p <;> cases ok
  · rintro _ ⟨⟩; exact here _ _
  · rintro _ ⟨⟩; exact here _ _
  · rintro _ ⟨⟩; exact here _ _
  · exact again_kept F A g star key a F.tries s'

variable {c : Bytes → Bool}
theorem calls_base (y : Bytes) : Law.Calls c (base g y) 1 := by
  unfold base; split
  · exact calls_ite (calls_pure _) (calls_one _)
  · exact calls_one _
theorem calls_map {Q β : Type} {R : Q → Type} {c : Q → Bool} {p : Prog Q R α} {n : ℕ} (f : α → β) (h : Law.Calls c p n) :
    Law.Calls c (f <$> p) n := calls_add (m := 0) h fun _ => trivial
theorem calls_read (s : Cover) (y : Bytes) : Law.Calls c (read g s y) 1 := by
  unfold read; cases s y
  · exact calls_base g y
  · trivial
theorem calls_chals (o : Fin 8 → Out) : Law.Calls c (chals g o) 8 :=
  calls_each (k := 8) (n := 1) fun _ => calls_map _ (calls_base g _)
theorem calls_skip {Q β : Type} {R : Q → Type} {c : Q → Bool} {n : ℕ} {f : Fin (n + 1) → Prog Q R β} (J : Fin (n + 1))
    (h : ∀ j, Law.Calls c (f j) 1) (hJ : Law.Calls c (f J) 0) : Law.Calls c (each (n + 1) f) n := by
  induction n with
  | zero => obtain rfl : J = 0 := Fin.fin_one_eq_zero J; exact calls_add (m := 0) hJ fun _ => trivial
  | succ n ih =>
    cases J using Fin.cases with
    | zero => exact calls_le (m := n + 1) hJ (fun _ => calls_le (m := 0) (calls_each fun i => h i.succ) (fun _ => trivial) (by omega)) (by omega)
    | succ J => exact calls_le (m := n) (h 0) (fun _ => calls_le (m := 0) (ih J (fun i => h i.succ) hJ) (fun _ => trivial) (by omega)) (by omega)
def Write.cost : Write → Bool → ℕ | .called, true => 7 | .called, false => 8 | _, _ => 0
theorem calls_values (how y J) (s : Cover) : Law.Calls c (values g how y J s) (how.cost J.isSome) := by
  cases how
  · exact calls_map _ (calls_sample _)
  · exact calls_map _ (calls_sample _)
  · refine calls_map _ ?_
    have one (j : Fin 8) : Law.Calls c (if J.map (·.1) ≠ some j then base g (y j) else pure 0) 1 :=
      calls_ite (calls_base g _) (calls_pure _)
    rcases J with _ | ⟨J, out⟩
    · exact calls_each (k := 8) (n := 1) one
    · exact calls_skip (n := 7) J one (by rw [if_neg (by simp)]; trivial)
theorem calls_again (how n) (s : Cover) : Law.Calls c (again F A g star key a how n s) ((9 + how.cost true) * n) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    rw [again]
    refine calls_le (n := 0) (m := 1 + (0 + (how.cost true + (8 + (9 + how.cost true) * n)))) (calls_sample _) (fun ⟨J, out⟩ => calls_add (calls_base g _) fun _ =>
      calls_add (n := 0) (calls_sample _) fun Z => calls_add (n := how.cost true) (calls_values g how _ (some (J, out)) _) fun ⟨o, s'⟩ =>
      calls_add (calls_chals g o) fun cs => ?_) (by ring_nf; omega)
    generalize Try.cells F A a _ = C
    generalize choose F.hidden key C cs = ch
    exact calls_if (calls_pure _) (ih s')
theorem calls_attempt (how ok) (s : Cover) : Law.Calls c (attempt F A g star key a (.loop how) ok s)
    (how.cost false + 8 + (9 + how.cost true) * F.tries) := by
  refine calls_le (n := 0) (m := _) (calls_sample _) (fun w => calls_add (n := how.cost false) (calls_values g how _ none _) fun ⟨o, s'⟩ =>
    calls_add (calls_chals g o) (m := (9 + how.cost true) * F.tries) fun cs => ?_) (by omega)
  dsimp only
  generalize Option.map _ (choose F.hidden key _ cs) = p
  cases p <;> cases ok <;> first | exact calls_again .. | trivial
end Rime.Estimates.Rest.Core
