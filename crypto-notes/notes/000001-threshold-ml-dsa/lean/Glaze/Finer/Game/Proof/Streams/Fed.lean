import Glaze.Finer.Game.Proof.Streams.Steps
import Glaze.Finer.Game.Proof.Streams.Score
-- A copy of `Glaze.Game.Proof.Streams.Fed` for cells of 11 bits and more signers.
/-! # No draw is left in a step on streams -/
noncomputable section
namespace Glaze.Game.Streams
open Common hiding Vec
open Common.KeyOnly hiding Only
open Common.Threshold Common.Hop Function Classical JointTest Argument Argument.Honest
open Argument.Host (Only only_members only_digest only_steer)

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {T : Type → Prop} {A : Q → Prop} {A' : Q' → Prop} {p : Prog Q R α}
/-- Each draw has a type in `T`, and each call meets `A`. -/
def Kinds (T : Type → Prop) (A : Q → Prop) : Prog Q R α → Prop
  | .ret _ => True
  | .draw (β := γ) _ k => T γ ∧ ∀ b, Kinds T A (k b)
  | .ask x k => A x ∧ ∀ r, Kinds T A (k r)
namespace Kinds
theorem pure (a : α) : Kinds T A (pure a : Prog Q R α) := trivial
theorem call {x : Q} (h : A x) : Kinds T A (call x : Prog Q R (R x)) := ⟨h, fun _ => trivial⟩
theorem sample (l : PMF β) (h : T β) : Kinds T A (sample l : Prog Q R β) := ⟨h, fun _ => trivial⟩
theorem bind {f : α → Prog Q R β} (h : Kinds T A p) (hf : ∀ a, Kinds T A (f a)) : Kinds T A (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw l k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem map {f : α → β} (h : Kinds T A p) : Kinds T A (f <$> p) := h.bind fun _ => trivial
theorem each {n : ℕ} {f : Fin n → Prog Q R α} (h : ∀ j, Kinds T A (f j)) : Kinds T A (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun j => h j.succ).bind fun _ => trivial
theorem via {g : (x : Q) → Prog Q' R' (R x)} (h : Kinds T A p) (hg : ∀ x, A x → Kinds T A' (g x)) : Kinds T A' (p.via g) := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ⟨h.1, fun b => ih b (h.2 b)⟩
  | ask x k ih => exact (hg x h.1).bind fun r => ih r (h.2 r)
theorem serve {H : (x : Q) → σ → Prog Q' R' (R x × σ)} (h : Kinds T A p) (hH : ∀ x, A x → ∀ s, Kinds T A' (H x s)) (s : σ) :
    Kinds T A' (p.serve H s) := by
  induction p generalizing s with
  | ret a => trivial
  | draw l k ih => exact ⟨h.1, fun b => ih b (h.2 b) s⟩
  | ask x k ih => exact (hH x h.1 s).bind fun r => ih r.1 (h.2 r.1) r.2
theorem feed (h : Kinds (fun γ => β = γ ∨ T γ) A p) (v : ℕ → β) (m : ℕ) : Kinds T A (feed v p m) := by
  induction p generalizing m with
  | ret a => trivial
  | @draw δ l k ih =>
    by_cases e : β = δ
    · subst e; rw [feed_self]; exact ih _ (h.2 _) _
    · rw [feed_other _ _ e]; exact ⟨h.1.resolve_left e, fun b => ih b (h.2 b) m⟩
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r) m⟩
theorem of_only {B : Q → Prop} (h : Only B p) (e : ∀ x, B x → A x) : Kinds T A p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact h.elim
  | ask x k ih => exact ⟨e x h.1, fun r => ih r (h.2 r)⟩
theorem of_noDraw (h : NoDraw p) : Kinds T (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact h.elim
  | ask x k ih => exact ⟨trivial, fun r => ih r (h r)⟩
theorem noDraw (h : Kinds (fun _ => False) A p) : NoDraw p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact h.1
  | ask x k ih => exact fun r => ih r (h.2 r)
end Kinds
end

variable {Γ : Setting} {P : Routine Γ.ρ Γ.R} {N : Tapes P.draws} {i : Party Γ.ρ} {u : Supply N} {T : Type → Prop}
attribute [local irreducible] HashTree.grow each Kinds NoDraw work

theorem kinds_argue {os} (y s) : Kinds (fun _ => False) (fun _ => True) (argue u i os y s) := by
  have up {α : Type} {p : Calls₃ Γ α} (h : Kinds (fun _ => False) (fun _ => True) p) : Kinds (fun _ => False) (fun _ => True) (raised N p) :=
    h.via fun x _ => by cases x <;> exact .call trivial
  have proving {T α} {p : Code₃ Γ α} (h : Kinds T (fun _ => True) p) : Kinds T (fun _ => True) (proving p) := h.via fun _ _ => .call trivial
  by_cases d : Drawless y
  · have : argue u i os y s = raised N (feed (fun _ => u.start) (Game.argue i os y s) 0) := by
      rcases y with y | y
      · rfl
      cases y <;> first | rfl | exact d.elim
    rw [this]; exact up (.feed (.of_noDraw (noDraw_argue d)) ..)
  rcases y with y | y
  · exact absurd trivial d
  cases y with
  | commit id e =>
    refine .bind (.each fun _ => .call trivial) fun _ => up (.feed (.feed (.map (proving ?_)) ..) ..)
    rw [commitPool]
    exact .bind (.each fun _ => .bind (.sample _ (.inl rfl)) fun _ => .map (.of_noDraw (noDraw_commit ..))) fun _ =>
      .bind (.each fun _ => .bind (.sample _ (.inr (.inl rfl))) fun _ => .map (.call trivial)) fun _ =>
        .bind (.of_noDraw (noDraw_grow noDraw_tree ..)) fun _ => .pure _
  | prove r c radius =>
    refine up (.feed (.map ?_) ..)
    cases s.1.2 r.1 with
    | none => exact .pure _
    | some m =>
      refine proving ?_
      rw [Made.prove]
      split
      · cases m.block (c.n / Γ.ρ.K) with
        | none => exact .pure _
        | some z =>
          refine .bind ?_ fun _ => .pure _
          rw [Sealed.prove]
          exact .bind (.call trivial) fun _ => .bind (.call trivial) fun _ => .bind (.sample _ (.inl rfl)) fun _ =>
            .bind (.of_noDraw (noDraw_work ..)) fun _ => .pure _
      · exact .pure _
  | _ => exact absurd trivial d

theorem kinds_adapt {pair sent} (x r) : Kinds (fun γ => B32 = γ ∨ T γ) (fun _ => True) (adapt i pair sent x r) := by
  by_cases h : Idle x
  · exact .of_only (only_adapt h r) fun _ _ => trivial
  rcases x with x | x
  · exact absurd trivial h
  cases x with
  | enter id e =>
    simp only [adapt, Ask.pool]
    cases r id
    · exact .pure _
    · exact .bind (.call trivial) fun _ => .bind (.sample _ (.inl rfl)) fun _ => .bind (.sample _ (.inl rfl)) fun _ =>
        .bind (.call trivial) fun _ => .bind (.call trivial) fun _ => .pure _
  | prove id n ct c o radius =>
    simp only [adapt, Ask.pool]
    cases r id
    · exact .pure _
    · exact .bind (.call trivial) fun _ => .map (.call trivial)
  | _ => exact absurd trivial h

def Uncommitted : Op Γ → Prop | .commit .. => False | _ => True
theorem kinds_operate {k} (x) (h : Uncommitted x) (a) : Kinds (fun _ => False) (fun _ => True) (operate u k i x a) := by
  by_cases e : Easy x
  · have : operate u k i x a = (fun r => (r.1, r.2, a.2)) <$> P.draws.operate k i x a.1 := by
      cases x <;> first | exact e.elim | rfl
    rw [this]; exact .map (.of_only (only_operate e _) fun _ _ => trivial)
  obtain ⟨⟨s, t⟩, m⟩ := a
  cases x with
  | join id S B =>
    refine .map (.feed (.bind (.call trivial) fun ok => ?_) ..)
    split
    · refine .bind (.sample _ (.inl rfl)) fun _ => ?_
      dsimp only
      split
      · exact .bind (.call trivial) fun _ => .pure _
      · exact .pure _
    · exact .pure _
  | score id S n c =>
    refine .bind (.call trivial) fun _ => ?_
    split <;> exact .pure _
  | prove id n ct c o => exact .map (.map (.call trivial))
  | commit => exact h.elim
  | _ => exact absurd trivial e

theorem kinds_control {k run} (y : Command (types Γ) ⊕ In Γ) (h : ¬ (y matches .inr (.commit ..))) (l) :
    Kinds T Uncommitted (control k i run y l) := by
  have easy (x : Op Γ) (e : Easy x) : Uncommitted x := by cases x <;> first | exact e.elim | trivial
  by_cases c : Calmly y
  · exact .of_only (only_control c l) easy
  rcases y with y | y
  · exact absurd trivial c
  cases y with
  | join id S B =>
    rw [control]
    split
    · refine .bind (.call trivial) fun _ => ?_
      split <;> exact .pure _
    · exact .pure _
  | commit => exact absurd rfl h
  | score id b seeds =>
    rw [control]
    split
    · split
      · refine .bind (.of_only (only_members fun _ => .call trivial) fun _ h => h) fun _ => ?_
        split
        · refine .bind (.of_only (only_digest (fun _ => .call trivial) ..) fun _ h => h) fun _ => .bind (.each fun _ =>
            .bind (.of_only (only_members fun _ => .call trivial) fun _ h => h) fun _ =>
            .bind (.of_only (only_steer (fun _ => trivial) ..) fun _ h => h) fun c => .map ?_) fun _ => .pure _
          cases c
          · exact .pure _
          · exact .call trivial
        · exact .pure _
      · exact .pure _
    · exact .pure _
  | prove id b n os =>
    rw [control]
    split
    · split
      · split
        · split
          · refine .bind (.call trivial) fun _ => ?_
            split <;> exact .pure _
          · exact .pure _
        · exact .pure _
      · exact .pure _
    · exact .pure _
  | _ => exact absurd trivial c

def Inward : ((Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) ⊕ Inner Γ → Prop | .inr y => ¬ (y.2.1 matches .inr (.commit ..)) | _ => True
theorem kinds_next (tr pair) (p : Round Γ) (x) : Kinds (fun γ => B32 = γ ∨ T γ) (fun _ => True) (p.next tr pair i x) := by
  by_cases h : ∀ id y, x ≠ .pool5 id y
  · exact .of_only (only_next h tr p) fun _ _ => trivial
  push Not at h
  obtain ⟨id, y, rfl⟩ := h
  rw [Round.next]
  refine .bind (.of_only (only_members (A := fun _ => True) fun _ => .call trivial) fun _ h => h) fun _ => ?_
  split
  · exact .bind (.call trivial) fun _ => .bind (.each fun _ => .call trivial) fun _ => .bind (.call trivial) fun _ =>
      .bind (.of_only (only_members (A := fun _ => True) fun _ => .call trivial) fun _ h => h) fun _ => .bind (.sample _ (.inl rfl)) fun _ =>
        .bind (.call trivial) fun _ => .pure _
  · exact .pure _
theorem kinds_outer (x : Command (types Γ) ⊕ In₂ Γ) (h : ¬ (x matches .inr (.commit ..))) (s) :
    Kinds (fun γ => B32 = γ ∨ T γ) Inward (outer i x s) := by
  have pool (id : B32) (x : In₂ Γ) : Kinds (fun γ => B32 = γ ∨ T γ) Inward (Prog.via (fun y => call (R := Steps.Ans Γ) (.inl y)) <|
      (s.2 id).elim (pure (Said₂.inner .refused, s)) fun p => do
        let tr ← take 64 <$> call (R := Two (Hashes₂ Γ) Ask₂.Ans) (.inl (.inl s.1.1.pk.encode))
        (·.elim (.inner .refused, s) fun r => (r.1, s.1, update s.2 id (some r.2))) <$> p.next tr s.1.2.2.pair i x) := by
    refine Kinds.via (A := fun _ => True) ?_ fun _ _ => .call trivial
    cases s.2 id
    · exact .pure _
    · exact .bind (.map (.call trivial)) fun _ => .map (kinds_next ..)
  rcases x with x | x
  · exact .map (.call Bool.false_ne_true)
  cases x with
  | commit => exact absurd rfl h
  | pool2 | pool3 | pool4 | pool5 | pool6 => exact pool ..
  | pool7 => exact .bind (pool ..) fun _ => .map (.call Bool.false_ne_true)
  | _ => exact .map (.call Bool.false_ne_true)

theorem fed : Fed := by
  intro Γ P N i run x seed s h
  refine Kinds.noDraw (A := fun _ => True) ?_
  dsimp only
  split
  · exact .pure _
  have h' : ¬ ((x.map id (·.1) : Command (types Γ) ⊕ In₂ Γ) matches .inr (In₂.commit ..)) := by
    rcases x with x | ⟨x, os⟩
    · exact Bool.false_ne_true
    · cases x <;> first | exact Bool.false_ne_true | exact absurd rfl h
  refine .bind ?_ fun u => .map (Kinds.serve (A := fun _ => True) (Kinds.serve (.feed (kinds_outer _ h' _) ..) (fun y a t => ?_) _)
    (fun y _ => kinds_argue y) _)
  · generalize x.map id (·.1) = y
    rcases y with y | y
    · exact .pure _
    · cases y <;> first | exact .pure _ | exact .map (.call trivial)
  · rcases y with y | ⟨sent, y, s⟩
    · exact .map (.call trivial)
    · exact .map (Kinds.serve (Kinds.serve (kinds_control y a _) kinds_operate _) (fun z _ p => .feed (kinds_adapt z p) ..) _)

end Glaze.Game.Streams
