import MoulinMajority.Sealed.Identify.Proof.FindHitBase
import MoulinMajority.Sealed.Identify.Proof.SureStep
import MoulinMajority.Sealed.Identify.Proof.FindSplitCode
/-! # What a step does to a process that has dealt -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Hit
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Batch Memory pairOf)
open MoulinMajority.Sealed.Seen (wants stepAt needsAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Sure (Wp does noted proc took aged ShotOk)
variable {G : Setup} {V α β : Type} {D : Form G V}
theorem eval_leaves {Z : Type} {W : Z → Type} {P : α → Prop} (g : (z : Z) → W z) {p : Prog Z W α} (h : Leaves P p) : P (eval g p) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact ih _ (h _)
  | ask x k ih => exact ih _ (h _)
theorem any_bind {Z : Type} {W : Z → Type} {P : β → Prop} (p : Prog Z W α) {f : α → Prog Z W β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) :=
  Hop.Rule.leaves_bind (Hop.Rule.leaves_true p) fun a _ => h a
theorem either {Z : Type} {W : Z → Type} {P : α → Prop} {c : Prop} [Decidable c] {p q : Prog Z W α} (h : c → Leaves P p) (h' : ¬ c → Leaves P q) :
    Leaves P (if c then p else q) := by split_ifs with e; exacts [h e, h' e]
theorem via_leaves {Z Z' : Type} {W : Z → Type} {W' : Z' → Type} {P : α → Prop} {p : Prog Z W α} (h : Leaves P p) (r : (z : Z) → Prog Z' W' (W z)) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact any_bind _ fun b => ih b (h b)
theorem batch_stays (level) (i : Party G) (l c) {m : Memory G} (h : m.batch.isSome) (k) (x : Command (types G V) ⊕ Sessions.In G) :
    Leaves (fun y => y.2.batch.isSome) (Sessions.step level i l c m k x) := by
  have idle' : Leaves (fun y => y.2.batch.isSome) (Sessions.idle m) := h
  unfold Sessions.step; split
  · exact either (fun _ => any_bind _ fun _ => any_bind _ fun _ => rfl) fun _ => idle'
  · cases m.phases 0
    · exact idle'
    show Leaves _ (Sessions.sign ..); unfold Sessions.sign; split
    · exact either (fun _ => any_bind _ fun _ => h) fun _ => idle'
    · exact idle'
  · refine either (fun _ => idle') fun _ => ?_
    split
    · unfold Sessions.replyAfter
      refine any_bind _ fun y => ?_
      split
      · exact any_bind _ fun _ => h
      · exact idle'
    · refine either (fun _ => ?_) fun _ => idle'
      unfold Sessions.replyBefore
      refine any_bind _ fun y => ?_
      split
      · exact idle'
      · exact rfl
      · dsimp only; split
        · unfold Sessions.commit; dsimp only; split
          · exact any_bind _ fun _ => rfl
          · exact idle'
        · exact any_bind _ fun _ => rfl
  · exact rfl
  · exact idle'
/-- The process keeps its task, its identifier and its batch. -/
theorem take_stays {a : Proc G} (h : a.memory.batch.isSome) (i l armed) (x : Input G V) :
    Leaves (fun y => ∀ u ∈ y, u.2.t = a.t ∧ u.2.rid = a.rid ∧ u.2.memory.batch.isSome) (a.take i D l armed x) := by
  have no : Leaves (fun y : Option (Word G × Proc G) => ∀ u ∈ y, u.2.t = a.t ∧ u.2.rid = a.rid ∧ u.2.memory.batch.isSome) (pure none : Steps G _) := nofun
  have out {b : Proc G} (w) (e : b.t = a.t ∧ b.rid = a.rid ∧ b.memory.batch.isSome) :
      Leaves (fun y : Option (Word G × Proc G) => ∀ u ∈ y, u.2.t = a.t ∧ u.2.rid = a.rid ∧ u.2.memory.batch.isSome) (pure (some (w, b)) : Steps G _) :=
    fun u v => by cases v; exact e
  have inner (c old new k y) : Leaves (fun y => y.2.batch.isSome) (a.inner i D l c old new k y) := via_leaves (batch_stays _ _ _ _ h _ _) _
  unfold Proc.take
  refine either (fun _ => no) fun _ => ?_
  cases x with
  | first => exact either (fun e => absurd e (by simp [Proc.depth, h])) fun _ => no
  | reply r handed tags sum list =>
    refine either (fun _ => ?_) fun _ => no
    unfold Proc.reply
    refine any_bind _ fun _ => either (fun _ => out _ ⟨rfl, rfl, h⟩) fun _ => ?_
    extract_lets jp
    have tail (y) : Leaves (fun y : Option (Word G × Proc G) => ∀ u ∈ y, u.2.t = a.t ∧ u.2.rid = a.rid ∧ u.2.memory.batch.isSome) (jp y) := by
      refine either (fun _ => out _ ⟨rfl, rfl, h⟩) fun _ => any_bind _ fun _ => any_bind _ fun _ => Hop.Rule.leaves_bind (inner ..) fun y u => ?_
      dsimp only; split
      · exact any_bind _ fun _ => any_bind _ fun _ => out _ ⟨rfl, rfl, u⟩
      · exact out _ ⟨rfl, rfl, u⟩
      · exact either (fun _ => out _ ⟨rfl, rfl, u⟩) fun _ => out _ ⟨rfl, rfl, u⟩
    exact either (fun _ => any_bind _ tail) fun _ => any_bind _ tail
  | handed marks => exact either (fun _ => any_bind _ fun _ => out _ ⟨rfl, rfl, h⟩) fun _ => no
  | stop => exact either (fun _ => either (fun _ => no) fun _ => any_bind _ fun _ => any_bind _ fun _ => any_bind _ fun _ => out _ ⟨rfl, rfl, h⟩) fun _ => no
  | sign k r =>
    refine either (fun _ => ?_) fun _ => no
    unfold Proc.sign; split
    · refine any_bind _ fun _ => Hop.Rule.leaves_bind (inner ..) fun y u => ?_
      show ∀ v ∈ _, _
      split_ifs
      · intro v e; cases e; exact ⟨rfl, rfl, u⟩
      · nofun
    · exact no
  | online k x tags =>
    show Leaves _ (Proc.online ..)
    unfold Proc.online; dsimp only; split
    swap; · exact no
    split
    swap; · exact no
    exact any_bind _ fun _ => Hop.Rule.leaves_bind (inner ..) fun y u => out _ ⟨rfl, rfl, u⟩
variable {w : Sure.World D} {z : Sure.St D}
/-- A step of a process gives a word only if the process takes the input, and then it carries the task, the identifier and the age. -/
theorem step_mark (b : Sure.Base w z) {j p a} (ha : proc z j p = some a) (h : a.memory.batch.isSome) (x : Input G V) :
    (stepAt w.o z.1 j (.inr (.give p x))).1.1 = .nothing ∧ (stepAt w.o z.1 j (.inr (.give p x))).2.procs p = some a ∨
      (stepAt w.o z.1 j (.inr (.give p x))).1.2 = some (a.t, a.rid, a.age) := by
  unfold proc at ha
  have k := eval_leaves (wants w.o j (w.st j)) (take_stays (D := D) h j (w.st j).1 (z.1.state j).2.armed x)
  simp only [stepAt, Desk.step, ha, eval_bind, b.st]
  revert k
  cases eval (wants w.o j (w.st j)) (a.take j D (w.st j).1 (z.1.state j).2.armed x) with
  | none => exact fun _ => .inl ⟨rfl, ha⟩
  | some u =>
    intro k
    obtain ⟨e₁, e₂, e₃⟩ := k u rfl
    refine .inr ?_
    show (if u.2.depth = 0 then none else some (u.2.t, u.2.rid, a.age)) = _
    rw [if_neg (by simp [Proc.depth, e₃]), e₁, e₂]
end MoulinMajority.Sealed.Identify.Hit
