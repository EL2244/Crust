import MoulinMajority.Sealed.Identify.Proof.SureGive
/-! # Code that leaves held processes alone: the rules -/
noncomputable section
namespace MoulinMajority.Sealed.Identify.Sure
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_each eval_via)
open MoulinMajority.Sessions (types Mac pairOf mine Shares Batch Phase answered holding)
open MoulinMajority.Sealed.Seen (wants stepAt markAt echoAt dueAt)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
variable {w : World D} {m : Held G} {z z' : St D} {t : Task G} {h : Record G} {e : Seat G} {dec : Reader G} {c : Party G → ℕ}
section
/-- Spares, with one flag for the trace of salts and one for the disclosures. -/
def Keeps (w : World D) (s : Finset (Party G)) (c : Party G → ℕ) (q q' : Bool) (p : Coordinator D α) : Prop := ∀ m z, Base w z →
  Gives w.o p m z fun _ m' z' => Base w z' ∧ Le m m' ∧ Spared s c m z z' ∧ (q → z'.2 = z.2) ∧ (q' → m'.shown = m.shown)
variable {s : Finset (Party G)} {q q' : Bool}
theorem Keeps.spares {p : Coordinator D α} (u : Keeps w s c q q p) : Spares w s c q p :=
  fun m z b => (u m z b).mono fun _ _ _ ⟨b, l, s, v, v'⟩ => ⟨b, l, s, fun e => ⟨v e, v' e⟩⟩
theorem Spared.refl : Spared s c m z z := fun _ _ _ _ _ _ u => u
theorem Spared.trans {m' : Held G} {z'' : St D} (u : Spared s c m z z') (le : Le m m') (u' : Spared s c m' z' z'') : Spared s c m z z'' :=
  fun j p a hp hj n ha => u' j p a (le.1 hp) hj n (u j p a hp hj n ha)
theorem Keeps.pure (a : α) : Keeps w s c q q' (Pure.pure a : Coordinator D α) := fun m _ b => Gives.pure ⟨b, .refl m, .refl, fun _ => rfl, fun _ => rfl⟩
theorem Keeps.bind {p : Coordinator D α} {f : α → Coordinator D β} (u : Keeps w s c q q' p) (u' : ∀ a, Keeps w s c q q' (f a)) : Keeps w s c q q' (p >>= f) :=
  fun m z b => Gives.bind ((u m z b).mono fun a m₁ z₁ ⟨b₁, l₁, s₁, q₁, r₁⟩ => (u' a m₁ z₁ b₁).mono fun _ _ _ ⟨b₂, l₂, s₂, q₂, r₂⟩ =>
    ⟨b₂, l₁.trans l₂, s₁.trans l₁ s₂, fun v => (q₂ v).trans (q₁ v), fun v => (r₂ v).trans (r₁ v)⟩)
theorem Keeps.map {p : Coordinator D α} (f : α → β) (u : Keeps w s c q q' p) : Keeps w s c q q' (f <$> p) := fun m z b => Gives.map (u m z b)
theorem Keeps.point (x : Point G) : Keeps w s c q q' (point x : Coordinator D _) := fun m _ b => Gives.point ⟨b, .refl m, .refl, fun _ => rfl, fun _ => rfl⟩
theorem Keeps.expand (u rid salt j k) : Keeps w s c q q' (expand u rid salt j k : Coordinator D _) := fun m z b =>
  reading_expand w u rid salt j k m z _ ⟨b, .refl m, .refl, fun _ => rfl, fun _ => rfl⟩
theorem Keeps.drawn (p : PMF α) : Keeps w s c q q' (drawn p : Coordinator D _) := fun m _ b => Gives.drawn fun _ _ => ⟨b, .refl m, .refl, fun _ => rfl, fun _ => rfl⟩
theorem Keeps.oracles (p : X α) : Keeps w s c q q' (oracles p : Coordinator D _) := fun m z b => by
  refine Wp.bind (p := p.via _) ?_
  induction p with
  | ret a => exact ⟨b, .refl m, .refl, fun _ => rfl, fun _ => rfl⟩
  | draw p k ih => exact fun a _ => ih a
  | ask x k ih => exact ih _
theorem Keeps.each {n : ℕ} {f : Fin n → Coordinator D α} (u : ∀ k, Keeps w s c q q' (f k)) : Keeps w s c q q' (Common.each n f) := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (u 0).bind fun _ => (ih fun k => u k.succ).bind fun _ => .pure _
theorem Keeps.mapM {γ : Type} {f : γ → Coordinator D α} (u : ∀ k, Keeps w s c q q' (f k)) (l : List γ) : Keeps w s c q q' (l.mapM f) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih => rw [List.mapM_cons]; exact (u a).bind fun _ => ih.bind fun _ => .pure _
theorem Keeps.filterMapM {γ : Type} {f : γ → Coordinator D (Option α)} (u : ∀ k, Keeps w s c q q' (f k)) (l : List γ) : Keeps w s c q q' (l.filterMapM f) := by
  induction l with
  | nil => exact .pure _
  | cons a l ih =>
    rw [List.filterMapM_cons]
    refine (u a).bind fun y => ?_
    cases y
    exacts [ih, ih.bind fun _ => .pure _]
theorem Keeps.ite {P : Prop} {_ : Decidable P} {p p' : Coordinator D α} (u : Keeps w s c q q' p) (u' : Keeps w s c q q' p') :
    Keeps w s c q q' (if P then p else p') := by split <;> assumption
theorem Keeps.elim {γ : Type} (y : Option γ) {p : Coordinator D α} {f : γ → Coordinator D α} (u : Keeps w s c q q' p) (u' : ∀ a, Keeps w s c q q' (f a)) :
    Keeps w s c q q' (y.elim p f) := by cases y; exacts [u, u' _]
theorem Keeps.modify {f : Held G → Held G} (u : ∀ m, Le m (f m) ∧ (q' → (f m).shown = m.shown)) : Keeps w s c q q' (modify f : Coordinator D _) :=
  fun m _ b => Gives.modify ⟨b, (u m).1, .refl, fun _ => rfl, (u m).2⟩
theorem Keeps.hear {v : Seen G V} (u : q → v.salt = none) : Keeps w s c q q' (askCorrupt v : Coordinator D _) := fun m z b => Gives.hear fun _ z' f =>
  ⟨base_steady.2 _ _ (base_steady.free f b), .refl m, fun _ _ _ hp hj _ ha => free_proc (z' := z') b f hp hj ha,
    fun e => (show (noted _ z').2 = z'.2 by simp only [noted, u e, Option.elim]).trans f.trace, fun _ => rfl⟩
theorem Keeps.give {T : Finset (Party G)} (hs : T ⊆ s) (opens x) : Keeps w s c q q' (give (D := D) T opens c x) := fun m z b =>
  (gather_rule rfl b).mono fun _ m' z' ⟨z₀, lost, b₀, f, h₁, h₂, h₃, h₄, _, _, h₇⟩ => ⟨h₁, h₂, fun j p a hp hj n ha => h₇ j p a hp hj (by
    have k := free_proc b f hp hj ha
    split_ifs with u
    exacts [step_keeps _ k fun y e => n ⟨hs (mem_sdiff.1 u).1, by injection e with e; injection e with e; exact e.symm⟩, k]), fun _ => h₄, fun _ => by rw [h₃]⟩
theorem keeps_unwrapped {l v T S last x} (hs : T ⊆ s) : Keeps w s c q q' (unwrapped (D := D) l v T S last c x) := by
  unfold unwrapped
  refine .ite (.pure _) (.bind (.modify fun m => ⟨⟨List.Subset.refl _, Subset.refl _, List.subset_append_right ..⟩, fun _ => rfl⟩) fun _ => ?_)
  refine .bind (.each fun _ => .ite (.map _ (.point _)) (.pure _)) fun y => ?_
  refine .bind (.each fun _ => .ite (.filterMapM (fun _ => .map _ (.point _)) _) (.pure _)) fun _ => .ite (.pure _) (.ite (.pure _) ?_)
  exact .bind (.give ((filter_subset _ _).trans hs) _ _) fun _ => .pure _
theorem keeps_opened {T last x} (hs : T ⊆ s) : Keeps w s c q q' (h.opened (D := D) dec t T last c x) := by
  unfold Record.opened
  refine .bind (keeps_unwrapped hs) fun y => ?_
  split
  · exact .ite (.pure _) (.map _ (.each fun _ => .bind (.each fun _ => .elim _ (.pure _) fun _ => .map _ (.expand _ _ _ _ _)) fun _ => .pure _))
  · exact .pure _
theorem keeps_disclose : Keeps w t.parties c q false (h.disclose (D := D) t c) := by
  unfold Record.disclose
  refine .bind (.give (Subset.refl _) _ _) fun _ => .bind (keeps_unwrapped (Subset.refl _)) fun y => ?_
  split
  · refine .ite (.pure _) (.bind (.each fun _ => .ite (.bind (.mapM (fun _ => by exact .point _) _) fun _ =>
      .bind (.mapM (fun _ => by exact .point _) _) fun _ => .pure _) (.pure _)) fun _ => ?_)
    refine .ite (.pure _) (.bind (.modify fun m => ⟨.refl m, fun e => by cases e⟩) fun _ => .bind (.each fun _ => .ite ?_ (.pure _)) fun _ => .pure _)
    exact .bind (.each fun _ => .ite (.bind (by exact .point _) fun _ => .bind (by exact .point _) fun _ => .pure _) (.pure _)) fun _ =>
      .bind (.each fun _ => .ite (.expand _ _ _ _ _) (.pure _)) fun _ => .pure _
  · exact .pure _
theorem keeps_wrap {T x v} : Keeps w s c q q' (h.wrap (D := D) T x v) :=
  .bind (.each fun _ => .ite (.point _) (.pure _)) fun _ => .bind (.point _) fun _ => .pure _
theorem keeps_unbound {a x} : Keeps w s c q q' (h.unbound (D := D) t a x) :=
  .bind (.each fun _ => .ite (.each fun _ => .ite (.elim _ (.pure _) fun _ => .map _ (by exact .point _)) (.pure _)) (.pure _)) fun _ => .pure _
theorem keeps_salted {x} : Keeps w s c false q' (salted (D := D) x) := fun m z b =>
  (Keeps.bind (p := askCorrupt { salt := some { x with h.no := m.salts } }) (.hear fun e => by cases e) fun a =>
    .bind (.modify (f := fun s => { s with salts := m.salts + 1 }) fun m => ⟨.refl m, fun _ => rfl⟩) fun _ => .pure { x.h with no := m.salts, salt := a.salt }) m z b
theorem taggers_sub (n) : taggers t n ⊆ t.parties := by unfold taggers; split; exacts [signers_sub, Subset.refl _]
/-- The wrapped record has one round more. -/
theorem wrap_length {T x v} : ∀ m (z : St D), Gives w.o (h.wrap (D := D) T x v) m z fun y _ _ => y.1.log.rounds.length = h.log.rounds.length + 1 := fun m z =>
  Gives.bind ((show Gives w.o _ m z fun _ _ _ => True from Wp.trivial).mono fun _ _ _ _ => Gives.bind (Gives.point (Gives.pure (by simp))))
theorem Keeps.then {p : Coordinator D α} {f : α → Coordinator D β} {P : α → Prop} (u : Keeps w s c q q' p) (hP : ∀ m z, Gives w.o p m z fun a _ _ => P a)
    (u' : ∀ a, P a → Keeps w s c q q' (f a)) : Keeps w s c q q' (p >>= f) :=
  fun m z b => Gives.bind (((u m z b).and (hP m z)).mono fun a m₁ z₁ ⟨⟨b₁, l₁, s₁, q₁, r₁⟩, k⟩ => (u' a k m₁ z₁ b₁).mono fun _ _ _ ⟨b₂, l₂, s₂, q₂, r₂⟩ =>
    ⟨b₂, l₁.trans l₂, s₁.trans l₁ s₂, fun v => (q₂ v).trans (q₁ v), fun v => (r₂ v).trans (r₁ v)⟩)
/-- With two or more rounds in the record, no salt is due. -/
theorem keeps_early {key} (p : PreCommit G (PrepResult G)) : ∀ (h : Record G) x, (q → 2 ≤ h.log.rounds.length) →
    Keeps w t.parties c q false (early (D := D) dec t key c p h x) := by
  induction p with
  | done κ => exact fun _ _ _ => .pure _
  | fail => exact fun _ _ _ => .map _ keeps_disclose
  | ask z => exact z.elim
  | send s k ih =>
    intro h x two
    rw [early]
    refine .bind (.give (taggers_sub _) _ _) fun y => ?_
    extract_lets jp
    have u (r) (hr : q → ∀ y ∈ r.getRight?, y.1 = h) : Keeps w t.parties c q false (jp r) := by
      unfold jp
      split
      · rename_i h₁ m₁
        extract_lets b jp₁
        have u₁ (r) : Keeps w t.parties c q false (jp₁ r) := by
          unfold jp₁
          extract_lets v v' jp₂
          have u₂ (r) : Keeps w t.parties c q false (jp₂ r) := .ite (.pure _) (Keeps.then keeps_wrap wrap_length fun u e =>
            .ite (.map _ keeps_disclose) (ih _ _ _ _ fun v => by have := two v; have := hr v _ rfl; dsimp only at this; rw [e, this]; omega))
          exact .ite (.bind keeps_unbound u₂) (.bind (.pure _) u₂)
        refine .ite (.bind (.map _ (.oracles _)) u₁) (.ite (.bind (.pure _) u₁) ?_)
        split
        exacts [.bind (.pure _) u₁, .bind (.drawn _) u₁, .bind (.map _ (.oracles _)) u₁, .bind (.pure _) u₁]
      · exact .pure _
    split
    · rename_i e
      cases q
      · refine .bind ?_ fun r => u r fun v => by cases v
        cases Record.dealt t h y; exacts [.pure _, .map _ keeps_salted]
      · have := two rfl; omega
    · exact Keeps.then (.map _ (keeps_opened (taggers_sub _))) (fun m z => Gives.map ((show Gives w.o _ m z fun _ _ _ => True from Wp.trivial).mono
        fun a _ _ _ _ y e => by cases a <;> cases e; rfl)) u
theorem keeps_late {i phase} (p : PostCommit G β) : ∀ (h : Record G) x opens due, Keeps w t.parties c q q' (late (D := D) dec t i c phase p h x opens due) := by
  induction p with
  | done b => exact fun _ _ _ _ => .bind (.give signers_sub _ _) fun _ => .pure _
  | fail => exact fun _ _ _ _ => .bind (.give signers_sub _ _) fun _ => .pure _
  | ask z k ih => exact fun _ _ _ _ => .bind (.oracles _) fun _ => ih _ _ _ _ _
  | send s k ih =>
    intro h x opens due
    rw [late]
    refine .bind (.give signers_sub _ _) fun y => ?_
    extract_lets jp _
    suffices u : ∀ r, Keeps w t.parties c q q' (jp r) from .ite (.bind (keeps_opened signers_sub) u) (.bind (.pure _) u)
    intro r
    unfold jp
    split
    · refine .ite (.pure _) ?_
      split
      · exact .ite (.pure _) (.bind (.elim _ keeps_wrap fun _ => .pure _) fun _ => ih _ _ _ _ _ _)
      · exact .pure _
    · exact .pure _
theorem keeps_phases {pub i} (n) : ∀ p signed, Keeps w t.parties c q q' (phases (D := D) dec t pub i c h n p signed) := by
  induction n with
  | zero => exact fun _ _ => .pure _
  | succ n ih =>
    intro p signed
    rw [phases]
    refine .bind (.hear fun _ => rfl) fun a => ?_
    split
    · refine .bind (keeps_late _ _ _ _ _) fun y => ?_
      split
      exacts [.pure _, .bind (.hear fun _ => rfl) fun _ => ih _ _]
    · exact .pure _
theorem keeps_rest {pub i key n κ x} : Keeps w t.parties c q q' (rest (D := D) t h dec pub i key c n κ x) := by
  unfold rest
  refine .bind (keeps_late _ _ _ _ _) fun y => ?_
  split
  exacts [keeps_phases _ _ _, .pure _]
end
end MoulinMajority.Sealed.Identify.Sure
