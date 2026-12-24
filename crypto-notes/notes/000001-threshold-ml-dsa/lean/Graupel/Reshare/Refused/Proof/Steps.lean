import Graupel.Reshare.Refused.Statement.Forecast
import Common.Hops.Proof.Basic
import Common.Threshold.Proof.Serve
/-! # The forecast across resharing is right -/
noncomputable section
namespace Graupel.Reshare.Refused
open Classical Finset Function Common Common.Threshold
open Common.Hop (leaves_bind leaves_true leaves_map)
open Common.Threshold.Witness (leaves_mono)
section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_served {P : α → Prop} {p : Prog Q R α} (u : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (P ·.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact u
  | draw q k ih => exact fun b => ih b (u b) s
  | ask x k ih => exact leaves_bind (p := h x s) (leaves_true _) fun r _ => ih r.1 (u r.1) r.2
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (u : Leaves P p) (h : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact u
  | draw q k ih => exact fun b => ih b (u b)
  | ask x k ih => exact leaves_bind (p := h x) (leaves_true _) fun r _ => ih r (u r)
end
variable {E : Evaluator} {L : Line} {kem : Kem} {F : Prims E L kem.CT} {α β : Type}

/-! ## Code whose hash calls are answered by the hash -/
variable (F) in
def Ends (P : α → Prop) (p : Steps E L kem.CT α) : Prop := ∀ ek i g, Leaves (P ·.1) (p.serve (answer F ek i) g)
theorem Ends.of {P : α → Prop} {p : Steps E L kem.CT α} (u : Leaves P p) : Ends F P p := fun _ _ _ => leaves_served u _ _
theorem Ends.bind {P : α → Prop} {P' : β → Prop} {p : Steps E L kem.CT α} {k : α → Steps E L kem.CT β} (u : Ends F P p)
    (v : ∀ a, P a → Ends F P' (k a)) : Ends F P' (p >>= k) := fun ek i g => by
  rw [Witness.Pg.serve_bind]
  exact leaves_bind (u ek i g) fun r a => v r.1 a ek i r.2
theorem Ends.next {P' : β → Prop} {p : Steps E L kem.CT α} {k : α → Steps E L kem.CT β} (v : ∀ a, Ends F P' (k a)) :
    Ends F P' (p >>= k) := Ends.bind (.of (leaves_true _)) fun a _ => v a
theorem Ends.digest {P' : β → Prop} {x} {k : Digest → Steps E L kem.CT β} (v : Ends F P' (k (F.hash (.inr x)))) :
    Ends F P' (digestOf x >>= k) := fun ek i g => v ek i g
theorem Ends.pure {P : α → Prop} {a : α} (v : P a) : Ends F P (Pure.pure a) := fun _ _ _ => v
theorem Ends.map {P : β → Prop} {p : Steps E L kem.CT α} {f : α → β} (v : ∀ a, P (f a)) : Ends F P (f <$> p) :=
  .of (leaves_map _ v)
theorem Ends.fmap {P : β → Prop} {p : Steps E L kem.CT α} {f : α → β} (v : Ends F (fun a => P (f a)) p) : Ends F P (f <$> p) :=
  Ends.bind v fun _ a => .pure a
theorem Ends.cond {P : α → Prop} {c : Prop} {_ : Decidable c} {a b : Steps E L kem.CT α} (u : c → Ends F P a)
    (v : ¬ c → Ends F P b) : Ends F P (ite c a b) := by split_ifs with h; exacts [u h, v h]
theorem secrets (s : State E) (r x) : Leaves (fun y => y.2.secrets = s.secrets) (Graupel.step s r x) := by
  have cond {c : Prop} {_ : Decidable c} {a b : Code E (Output × State E)} {P} (h : Leaves P a) (h' : Leaves P b) : Leaves P (ite c a b) := by
    split_ifs <;> assumption
  have next {α : Type} {a : Code E α} {f : α → Code E (Output × State E)} {P} (h : ∀ v, Leaves P (f v)) : Leaves P (a >>= f) :=
    leaves_bind (leaves_true _) fun v _ => h v
  unfold Graupel.step
  dsimp only
  split
  all_goals repeat' first
    | with_reducible refine cond ?_ ?_
    | with_reducible refine next fun _ => ?_
    | exact rfl
    | exact leaves_map _ fun _ => rfl
    | split

/-! ## A machine agrees with what its messages show -/
/-- The public part of a stage. -/
def Stage.Shows : Stage L → L.Place × Digest → Prop
  | .idle, _ => True
  | .greeted o d _, v | .joined o d, v | .added o d .., v | .weighed o _ d .., v | .listed o _ d .., v => v = (o.q.new, d)
variable (F) in
structure Agrees (pub : Table × (Seat L → kem.EK)) (i : Seat L) (c : Core E L) (k : Shown L) : Prop where
  seat : c.seat = i
  table : c.table = pub.1
  names : c.names = fun r => F.hash (.inr (roster pub.2 r))
  name : c.held.map (·.secrets.handle) = k.name
  run : ∀ r, Stage.Shows (c.runs r) (k.run r)
variable {pub : Table × (Seat L → kem.EK)} {i : Seat L} {c : Core E L} {k : Shown L}
theorem Agrees.put (a : Agrees F pub i c k) (r) {x : Stage L} {v} (u : Stage.Shows x v) :
    Agrees F pub i (c.put r x) ⟨k.name, update k.run r v⟩ := by
  refine ⟨a.seat, a.table, a.names, a.name, fun r' => ?_⟩
  by_cases e : r' = r
  · subst e; simpa [Core.put] using u
  · simpa [Core.put, update_of_ne e] using a.run r'
theorem Agrees.keep (a : Agrees F pub i c k) (r) {x : Stage L} (u : Stage.Shows x (k.run r)) :
    Agrees F pub i (c.put r x) k := by simpa using a.put r u
theorem Agrees.advance (a : Agrees F pub i c k) (r x) :
    Ends F (fun y => Agrees F pub i y.2 (follow F pub r k (.inr (.inr x)) (.inr y.1))) (advance c r x) := by
  have stop : Ends F (fun y => Agrees F pub i y.2 (follow F pub r k (.inr (.inr x)) (.inr y.1)))
      (Pure.pure (.dropped, c.put r .idle)) := .pure (by cases x <;> exact a.keep r trivial)
  have now := a.run r
  unfold Reshare.advance
  dsimp only
  split
  next o tid nonce u caps e =>
    rw [e, Stage.Shows] at now
    refine .cond (fun _ => .digest (.next fun _ => .map fun t => ?_)) fun _ => stop
    simp only [follow, now]
    exact a.put r rfl
  next o rid t e =>
    refine .cond (fun _ => stop) fun _ => .next fun _ => .cond (fun _ => .next fun _ => .next fun _ => .map fun _ => ?_) fun _ => stop
    exact a.keep r trivial
  next o rid x t e =>
    rw [e, Stage.Shows] at now
    exact .cond (fun _ => .next fun _ => .cond (fun _ => .next fun _ => .next fun _ => .pure (a.keep r now)) fun _ => stop) fun _ => stop
  next o rid p b x e =>
    rw [e, Stage.Shows] at now
    refine .cond (fun _ => .digest (.next fun _ => .map fun t => ?_)) fun _ => stop
    simp only [follow, now]
    exact a.put r rfl
  next o rid view p w t e =>
    rw [e, Stage.Shows] at now
    exact .next fun _ => .cond (fun _ => .pure (a.keep r now)) fun _ => stop
  next o rid view share v l e =>
    rw [e, Stage.Shows] at now
    refine .cond (fun _ => .digest (.next fun _ => .digest (.map fun t => ?_))) fun _ => stop
    have b := a.keep r (x := .idle) trivial
    simp only [follow, now]
    exact ⟨b.seat, b.table, b.names, by rw [← a.table]; rfl, b.run⟩
  next x _ _ _ _ _ _ _ _ => exact .pure (by cases x <;> exact a)
theorem role_iff (a : Agrees F pub i c k) (q : Request L) : (c.role q).isSome ↔
    (i.1 = q.old ∧ i.2 ∈ q.signers ∧ k.name = some q.handle ∨ i.1 = q.new ∧ i.2.val < L.n q.new ∧ k.name = none) := by
  have none' : c.held.isNone ↔ k.name = none := by rw [← a.name]; cases c.held <;> simp
  unfold Core.role
  rw [a.seat, a.name, ← none']
  split_ifs with u v
  exacts [iff_of_true rfl (.inl u), iff_of_true rfl (.inr v), iff_of_false nofun fun a => a.elim u v]
theorem Agrees.step (a : Agrees F pub i c k) (r x) :
    Ends F (fun y => Agrees F pub i y.2 (follow F pub r k x y.1)) (c.step (EK := kem.EK) r x) := by
  have same (y) : follow F pub r k x (.inl y) = k := by rcases x with (_ | ⟨_, _, _ | _⟩ | _ | _ | _) | _ | (_ | _ | _ | _ | _) <;> rfl
  have refuse : Ends F (fun y => Agrees F pub i y.2 (follow F pub r k x y.1)) (Pure.pure (.inr .refused, c)) := .pure <| by
    rcases x with (_ | ⟨_, _, _ | _⟩ | _ | _ | _) | _ | (_ | _ | _ | _ | _) <;> exact a
  unfold Core.step
  dsimp only
  split
  next => exact refuse
  next z _ =>
    cases e : c.held with
    | none => exact refuse
    | some s =>
      refine .fmap (.of (leaves_mono _ (leaves_via (secrets s r z) _) fun y u => ?_))
      rw [same]
      exact ⟨a.seat, a.table, a.names, by rw [← a.name, e]; exact congrArg (fun p : Secrets => some p.handle) u, a.run⟩
  next q e =>
    refine .cond (fun _ => ?_) fun _ => refuse
    cases c.role q with
    | none => exact refuse
    | some me =>
      obtain ⟨h, new, S, d, rfl, rfl⟩ : ∃ h new S d, x = .inl (.reshare h new (.inr (S, d))) ∧ q = request h new S d := by
        unfold action at e
        split at e <;> (try dsimp only at e) <;> first | (split_ifs at e; cases e; exact ⟨_, _, _, _, rfl, rfl⟩) | (split_ifs at e; cases e) | cases e
      refine .fmap ?_
      unfold greet
      refine .next fun _ => .digest (.next fun _ => .next fun _ => .pure ?_)
      rw [a.names]
      exact a.put r rfl
  next z e =>
    obtain rfl : x = .inr (.inr z) := by
      unfold action at e
      split at e <;> (try dsimp only at e) <;> first | (cases e; rfl) | (split_ifs at e; cases e) | cases e
    exact .fmap (a.advance r z)
end Graupel.Reshare.Refused
