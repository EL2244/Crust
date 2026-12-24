import Sylvanite.Proof.Math.Passwords.InstAll
import Sylvanite.Proof.Math.Passwords.LimitRaid
import Sylvanite.Spec.Passwords.Live
/-!
Hardening: properties that every result of a computation (`Surely`) or every error of a party (`Errs`) has, the
answers of the service that are refused (`snubbed`), and the steps of the failing and heeded games.
-/
open ENNReal
namespace Sylvanite.Pw
open Final Final.Uc Final.Model Sylvanite.Comp Limit

section
variable {K St SK α β : Type}
/-- Every result has `P`, whatever the answers and coins. -/
structure Surely {Q} {R : Q → Type} (P : α → Prop) (c : Comp Q R α) : Prop where
  out : ∀ m, c.Spends (fun _ _ => 0) (fun a _ => P a) m

namespace Surely
variable {Q : Type} {R : Q → Type} {P : α → Prop} {T : β → Prop} {c : Comp Q R α}
theorem bind {f : α → Comp Q R β} (h : Surely P c) (hf : ∀ a, P a → Surely T (f a)) : Surely T (c >>= f) :=
  ⟨fun m => (h.out m).bind fun a m x => (hf a x).out m⟩
theorem pure {a} (h : P a) : Surely P (Pure.pure a : Comp Q R α) := ⟨fun _ => h⟩
theorem map {f : α → β} (h : Surely P c) (hf : ∀ a, P a → T (f a)) : Surely T (f <$> c) := h.bind fun a x => pure (hf a x)
theorem of_forall (c : Comp Q R α) (h : ∀ a, P a) : Surely P c := ⟨fun m => by
  induction c generalizing m with
  | pure a => exact h a
  | query q k ih => exact fun r => ⟨Nat.zero_le _, ih r _⟩
  | sample p k ih => exact fun b => ih b m⟩
theorem along {σ} {T : ∀ q, σ → R q → σ → Prop} (h : Surely P c) (s) : Along T (fun a _ => P a) c s := by
  induction c generalizing s with
  | pure a => exact h.out 0
  | query q k ih => exact fun r t _ => ih r ⟨fun m => (h.out m r).2⟩ t
  | sample p k ih => exact fun b _ => ih b ⟨fun m => h.out m b⟩ s
end Surely

/-- Every error of the party has `P`. -/
structure Errs (P : Err → Prop) (p : Party K St SK α) : Prop where
  run : Surely (fun r => ∀ e, r = .error e → P e) p.run

namespace Errs
variable {P : Err → Prop}
theorem pure (a : α) : Errs P (Pure.pure a : Party K St SK α) := ⟨.pure nofun⟩
theorem throw {e} (h : P e) : Errs P (throw e : Party K St SK α) := ⟨.pure (by rintro _ ⟨⟩; exact h)⟩
theorem bind {p : Party K St SK α} {f : α → Party K St SK β} (h : Errs P p) (hf : ∀ a, Errs P (f a)) : Errs P (p >>= f) :=
  ⟨Surely.bind h.run (by
    rintro (e | a) x
    exacts [(throw (x _ rfl)).run, (hf a).run])⟩
theorem map {p : Party K St SK α} {f : α → β} (h : Errs P p) : Errs P (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ => pure _
theorem call (q : Call K St SK) : Errs P (call q) :=
  ⟨(Surely.of_forall (P := fun _ => True) _ fun _ => trivial).map fun _ _ => nofun⟩
theorem check {e} (h : P e) (p) : Errs P (check e p : Party K St SK _) := by
  cases p; exacts [throw h, pure _]
theorem need {e} (h : P e) (o : Option α) : Errs P (need e o : Party K St SK _) := by
  cases o; exacts [throw h, pure _]
theorem mapM {ι} {f : ι → Party K St SK α} (h : ∀ i, Errs P (f i)) (l : List ι) : Errs P (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => pure _
theorem hash (n l fs) : Errs P (hash n l fs : Party K St SK _) := (call _).map
theorem mask (l fs d) : Errs P (mask l fs d : Party K St SK _) := (mapM (fun _ => hash ..) _).bind fun _ => pure _
theorem rw (c k t x y) : Errs P (rw c k t x y : Party K St SK _) :=
  (hash ..).bind fun _ => (call _).bind fun _ => hash ..
theorem enclose (k c x) : Errs P (enclose k c x : Party K St SK _) :=
  (call _).bind fun _ => (mask ..).bind fun _ => (hash ..).bind fun _ => pure _
theorem disclose (h : P .denied) (k c x) : Errs P (disclose k c x : Party K St SK _) :=
  (check h _).bind fun _ => (hash ..).bind fun _ => (check h _).bind fun _ => mask ..
theorem finalize (h : P .badServer) (ps : List (Pending St)) (b) : Errs P (finalize ps b : Party K St SK _) := by
  induction ps generalizing b with
  | nil => exact pure _
  | cons p ps ih => exact (check h _).bind fun _ => (call _).bind fun _ => (need h _).bind fun _ => (ih _).bind fun _ => pure _
theorem agree (h : P .badServer) (h' : P .malformed) (ps : List (Pending St)) (b) : Errs P (agree ps b : Party K St SK _) :=
  (finalize h ..).bind fun _ => (need h' _).bind fun _ => (check h _).bind fun _ => pure _
theorem bytes (h : P .malformed) (r : Harden.Record) : Errs P (lift r.bytes : Party K St SK _) := by
  refine ⟨.pure fun e x => ?_⟩
  unfold Harden.Record.bytes put8 at x
  split_ifs at x <;> cases x; exact h
end Errs
end

namespace Raid
open Harden (Par Setting Bounded Waiting)
open Harden.Stray (Tri)
open Clash
variable [Channel]

/-- The call delivered an answer of the service, and it was refused. -/
def snubbed : ∀ q : Op, q.Ans → Bool
  | .deliver .., .ok (_, a) => bad a
  | _, _ => false

theorem snub_iff {shape rates K St SK} (q a) (s s' : Site K St SK) : (eye shape rates).snub q a s s' ↔ snubbed q a := by
  cases q <;> first | exact ⟨False.elim, nofun⟩ | (cases a; exacts [⟨False.elim, nofun⟩, .rfl])

section

theorem failing_step {shape rates K St SK} (q) (s : Site K St SK) :
    (failing shape rates).step q s = Site.step shape rates false q s := by
  unfold failing
  dsimp only
  rw [map_eq_pure_bind]
  exact ((steady shape rates false q s).out _ Pure.pure fun o h => by simp [h]; rfl).trans (bind_pure _)

theorem heeded_step {shape rates K St SK} (q) (s : Site K St SK × Bool) : (eye shape rates).heeded.step q s =
    (fun o => (o.1, o.2, s.2 || snubbed q o.1)) <$> Site.step shape rates false q s.1 := by
  simp only [Eye.heeded, Game.watch, failing_step]
  congr 1; funext o; congr 3
  exact Bool.eq_iff_iff.2 ((@decide_eq_true_iff _ (_)).trans (snub_iff ..))

end

end Raid
end Sylvanite.Pw
