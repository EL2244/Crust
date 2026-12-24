import RangeKeys.Proof.FewRankBase
import RangeKeys.Proof.FewPlan
import RangeKeys.Proof.ListsTable
/-! # The reduction for a target: where the target matters, and what it leaves alone -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {α β : Type} (E : Fin G.f ↪ Party G) (A : Mat)

/-- The session whose target a need touches. -/
def sess : Need G → Option (Fin G.U) | .openings κ .. | .response κ .. => some κ | _ => none
def touchQ : Need G ⊕ Party G × Bytes → Option (Fin G.U) | .inl y => sess y | .inr _ => none
theorem grow_ranked (o : List (Fin G.U)) (y : Need G) : grow touchQ o (.inl y) = ranked o y := by
  cases y <;> first | rfl | (simp only [grow, touchQ, sess, ranked]; congr)
theorem grow_sign (o : List (Fin G.U)) (y : Party G × Bytes) : grow touchQ o (.inr y) = o := rfl
/-- A target other than the session of the need acts as none. -/
theorem sim_off (τ : Option (Fin G.U)) (y : Need G) (h : ∀ κ, sess y = some κ → τ ≠ some κ) :
    simulated E A τ y = simulated E A none y := by
  cases y with
  | openings κ π w l =>
    have n := h κ rfl
    simp only [simulated, n, if_false, reduceCtorEq]
  | response κ π v l c =>
    have n := h κ rfl
    simp only [simulated, n, if_false, reduceCtorEq]
  | _ => rfl

/-! ## With no target, the signer is asked for hashes alone -/
def hashOnly (y : ToSigner G ⊕ Own G) : Prop := ∀ m, y = .inl m → m.isHash
structure Plain (p : Sim G α) : Prop where run : ∀ u, Only hashOnly (p u)
namespace Plain
theorem pure (a : α) : Plain (Pure.pure a : Sim G α) := ⟨fun _ => trivial⟩
theorem bind {p : Sim G α} {f : α → Sim G β} (h : Plain p) (h' : ∀ a, Plain (f a)) : Plain (p >>= f) :=
  ⟨fun u => only_seq (h.run u) fun r => (h' r.1).run r.2⟩
theorem map {p : Sim G α} (f : α → β) (h : Plain p) : Plain (f <$> p) := bind h fun _ => pure _
theorem get : Plain (get : Sim G (Shown G)) := ⟨fun _ => trivial⟩
theorem modify (f : Shown G → Shown G) : Plain (modify f : Sim G Unit) := ⟨fun _ => trivial⟩
theorem draw (p : PMF α) : Plain (StateT.lift (sample p) : Sim G α) := ⟨fun _ _ => trivial⟩
theorem own (z : Own G) : Plain (own z) := ⟨fun _ => only_seq (only_call fun _ e => by cases e) fun _ => trivial⟩
theorem hash (x : Bytes) : Plain (signer (.hash x : ToSigner G)) := ⟨fun _ => only_seq (only_call fun _ e => by cases e; rfl) fun _ => trivial⟩
theorem ite {c : Prop} [Decidable c] {p p' : Sim G α} (h : Plain p) (h' : Plain p') : Plain (if c then p else p') := by
  split <;> assumption
theorem each {n : ℕ} {f : Fin n → Sim G α} (h : ∀ i, Plain (f i)) : Plain (each n f) := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact bind (h 0) fun _ => bind (ih fun i => h i.succ) fun _ => pure _
theorem display (e : Label G) {c : Sim G (Cover G)} (h : Plain c) : Plain (display e c) :=
  bind get fun _ => ite (bind h fun _ => bind (own _) fun _ => bind (draw _) fun _ => modify _) (pure _)
theorem reveal (e : Label G) : Plain (reveal A e) := display e (map _ (own _))
theorem opShare (e : Label G) (l) : Plain (opShare E e l) := bind (own _) fun _ => bind get fun _ => pure _
theorem vecShare (e : Label G) (l) : Plain (vecShare E e l) := bind (own _) fun _ => bind (own _) fun _ => pure _
theorem side (κ) (π : Plan G) (v l) : Plain (side E κ π v l) :=
  bind (each fun _ => ite (pure _) (vecShare ..)) fun _ => pure _
theorem answerG (e : Label G) (op) : Plain (answerG e op) := bind get fun _ => by
  split
  exacts [map _ (own _), bind (own _) fun _ => bind (own _) fun _ => pure _]
end Plain
theorem plain_none (y : Need G) : Plain (simulated E A none y) := by
  cases y with
  | hash x => exact .hash x
  | commit e op => exact .answerG ..
  | test e op => exact .bind .get fun _ => .ite (.map _ (.answerG ..)) (.pure _)
  | sealed e => exact .own _
  | points e => exact .map _ (.own _)
  | spare e l =>
    exact .bind (.reveal ..) fun _ => .bind (.opShare ..) fun _ => .bind (.vecShare ..) fun _ => .bind (.own _) fun _ =>
      .bind .get fun _ => .pure _
  | openings κ π w l =>
    simp only [simulated, reduceCtorEq, if_false]
    exact .bind (.map _ (.each fun _ => .ite (.pure _) (.reveal ..))) fun _ => .bind (.reveal ..) fun _ =>
      .each fun _ => .ite (.pure _) (.opShare ..)
  | response κ π v l c =>
    simp only [simulated, reduceCtorEq, if_false]
    repeat' first | exact Plain.pure _ | exact Plain.vecShare .. | exact Plain.side .. | exact Plain.own _ | exact Plain.get |
      refine Plain.bind ?_ fun _ => ?_
/-- The signer's state does not change under code that asks it for hashes alone. -/
theorem keeps_signer (a : Rho × Mat) {p : RangeKeys.Lower G α} (hp : Only hashOnly p) (st : Signs G) :
    Leaves (fun r => r.2 = st) (p.serve (signing a) st) := by
  induction p with
  | ret x => rfl
  | draw l k ih => exact fun b => ih b (hp b)
  | ask y k ih =>
    rcases y with m | z
    · have hm := hp.1 m rfl
      cases m with
      | hash x =>
        refine RangeKeys.leaves_bind (P := fun r => r.2 = st) ?_ fun r hr => by rw [hr]; exact ih _ (hp.2 _)
        show Leaves _ (RangeKeys.onH ((·, st) <$> call x))
        exact leaves_via (RangeKeys.leaves_map (P' := fun r : Out × Signs G => r.2 = st) (call x) fun _ => rfl) _
      | _ => cases hm
    · exact RangeKeys.leaves_bind (P := fun r => r.2 = st) (RangeKeys.leaves_map _ fun _ => rfl) fun r hr => by
        rw [hr]; exact ih _ (hp.2 _)
end RangeKeys.Lists
