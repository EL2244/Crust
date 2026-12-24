import MoulinHelped.Fallback.Coordinator
import MoulinHelped.Proof.Blame.Wp
/-! The coordinator that keeps the rounds makes the moves of Model/Coordinator. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Fallback
open Classical Finset Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} (t : Task G)

theorem map_ite' {c : Prop} [Decidable c] (f : α → β) (p q : Coordinator G α) :
    f <$> (if c then p else q) = if c then f <$> p else f <$> q := by split_ifs <;> rfl
def forget (r : Finding G ⊕ Option β × (Party G → ℕ) × List (RoundSeen G)) : Finding G ⊕ Option β × (Party G → ℕ) := r.map id fun q => (q.1, q.2.1)
theorem same_late (i : Party G) (S : Finset (Party G)) (p : PostCommit G β) : ∀ v x new opens c due,
    forget <$> seenAfterCommit t i S p v x new opens c due = coordAfterCommit t i S p v x new opens c due := by
  induction p with
  | done b =>
    intro v x new opens c due
    simp only [seenAfterCommit, coordAfterCommit, _root_.map_bind, map_pure]
    congr 1; funext a; congr 1; exact (apply_ite forget _ _ _).trans (if_congr Iff.rfl rfl rfl)
  | fail =>
    intro v x new opens c due
    simp only [seenAfterCommit, coordAfterCommit, _root_.map_bind, map_pure]
    congr 1; funext a; congr 1; exact (apply_ite forget _ _ _).trans (if_congr Iff.rfl rfl rfl)
  | ask z k ih =>
    intro v x new opens c due
    simp only [seenAfterCommit, coordAfterCommit, _root_.map_bind]
    congr 1; funext y; exact ih ..
  | send s k ih =>
    intro v x new opens c due
    simp only [seenAfterCommit, coordAfterCommit, _root_.map_bind]
    congr 1; funext a
    rw [map_ite']; refine if_congr Iff.rfl rfl ?_
    rw [map_ite']; refine if_congr Iff.rfl rfl ?_
    generalize (if s.lists = true ∨ s.echo = ∅ then _ else some 0 : Option (ℕ → Vals)) = o
    rcases o with _ | f
    · rfl
    dsimp only
    rw [map_ite']; refine if_congr Iff.rfl rfl ?_
    rw [← ih, _root_.map_bind, map_eq_pure_bind]
    congr 1; funext r; cases r <;> rfl
/-- The first program is the second with narrower answers of the cheaters. -/
inductive Refines : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α →
    Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α → Prop
  | ret (a) : Refines (.ret a) (.ret a)
  | draw {β : Type} (p : PMF β) {k k'} : (∀ b, Refines (k b) (k' b)) → Refines (.draw p k) (.draw p k')
  | move (x) {k k'} : (∀ r, Refines (k r) (k' r)) → Refines (.ask (.inl x) k) (.ask (.inl x) k')
  | hear (x) {k k'} (φ : CorruptReply G → CorruptReply G) : (∀ a, Refines (k a) (k' (φ a))) → Refines (.ask (.inr x) k) (.ask (.inr x) k')
theorem Refines.after (p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) β) {f f' : β → Prog _ _ α}
    (h : ∀ b, Refines (f b) (f' b)) : Refines (p.bind f) (p.bind f') := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact .draw q ih
  | ask x k ih => rcases x with x | x; exacts [.move x ih, .hear x id ih]
def Narrows (p q : Coordinator G α) : Prop := ∀ m, Refines (p m) (q m)
theorem Narrows.after (p : Coordinator G β) {f f' : β → Coordinator G α} (h : ∀ b, Narrows (f b) (f' b)) : Narrows (p >>= f) (p >>= f') :=
  fun m => Refines.after (p m) fun r => h r.1 r.2
theorem Narrows.refl (p : Coordinator G α) : Narrows p p := fun m => by
  generalize p m = p
  induction p with
  | ret a => exact .ret a
  | draw q k ih => exact .draw q ih
  | ask x k ih => rcases x with x | x; exacts [.move x ih, .hear x id ih]
theorem Narrows.ite {c : Prop} {d d' : Decidable c} {p p' q q' : Coordinator G α} (h : Narrows p q) (h' : Narrows p' q') :
    Narrows (@ite _ c d p p') (@ite _ c d' q q') := by by_cases e : c <;> simp only [e, if_true, if_false] <;> assumption
theorem Narrows.gather (v opens x) {f f' : _ → Coordinator G α} (s : (Party G → Response G) → Vals) (pad : CorruptReply G → Party G → Vals)
    (h : ∀ a w c, Narrows (f (a, w, c)) (f' ({ a with sum := s w, plus := pad a }, w, c))) : Narrows (gather t v opens x >>= f) (gather t v opens x >>= f') := by
  simp only [MoulinHelped.gather, LawfulMonad.bind_assoc, pure_bind]
  exact Narrows.after _ fun y m => .hear _ (fun a => { a with sum := s _, plus := pad a }) fun a => h a _ _ _
theorem same_four (i : Party G) (S : Finset (Party G)) {held} (p : PostCommit G β) : ∀ v x new c,
    Narrows (Prod.fst <$> seenFourRounds t i S held p v x new c) (fastSession t i S p v x new c) := by
  induction p with
  | done b => intro v x new c; simp only [seenFourRounds, fastSession, _root_.map_bind, map_pure]; exact .refl _
  | fail => intro v x new c; simp only [seenFourRounds, fastSession, _root_.map_bind, map_pure]; exact .refl _
  | ask z k ih =>
    intro v x new c
    simp only [seenFourRounds, fastSession, _root_.map_bind]
    exact .after _ fun y => ih _ _ _ _ _
  | send s k ih =>
    intro v x new c
    simp only [seenFourRounds, fastSession, _root_.map_bind]
    refine .gather _ _ _ _ (fun w => ∑ j ∈ t.signers, (w j).body.sum + (s.body held).sum) (sharedPad t) fun a w c => ?_
    rw [map_ite']; refine .ite (.refl _) ?_
    rw [map_ite']; refine .ite (.refl _) ?_
    rw [_root_.map_bind]
    simp only [map_pure, bind_pure_comp]
    exact ih _ _ _ _ _ _

variable {U : Above G} {μ : Mode G (Laws U)} {m : CoordRuns G} {z : St U}
theorem wp_of_bind {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α} {f : α → Prog _ _ β} {Q : β → St U → Prop}
    (h : Wp μ (p.bind f) z Q) : Wp μ p z fun a z' => Wp μ (f a) z' Q := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r hr => ih _ (h r hr)
    · exact fun a z' hf => ih _ (h a z' hf)
theorem gives_of_map {p : Coordinator G α} {f : α → β} {Q : β → CoordRuns G → St U → Prop} (h : Gives μ (f <$> p) m z Q) :
    Gives μ p m z fun a => Q (f a) := wp_of_bind h
theorem Refines.wp {p q : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α} (r : Refines p q) {Q : α → St U → Prop}
    (h : Wp μ q z Q) : Wp μ p z Q := by
  induction r generalizing z with
  | ret a => exact h
  | draw p _ ih => exact fun b hb => ih b (h b hb)
  | move x _ ih => exact fun r hr => ih _ (h r hr)
  | hear x φ _ ih => exact fun a z' hf => ih _ (h _ z' hf)
theorem Narrows.gives {p : Coordinator G α} {q : Coordinator G β} {f : α → β} (r : Narrows (f <$> p) q) {Q : β → CoordRuns G → St U → Prop} (h : Gives μ q m z Q) :
    Gives μ p m z fun a => Q (f a) := gives_of_map ((r m).wp h)
/-- Calls of oracles move no run of the coordinator. -/
theorem gives_oracles (p : X α) : Gives μ (oracles p) m z fun _ m' z' => m' = m ∧ Free μ m z z' := by
  suffices h : ∀ z₀, Free μ m z₀ z → Gives μ (oracles p) m z fun _ m' z' => m' = m ∧ Free μ m z₀ z' from h z .refl
  induction p generalizing z with
  | ret a => exact fun _ h => ⟨rfl, h⟩
  | draw q k ih => exact fun z₀ h b _ => ih b z₀ h
  | ask y k ih => exact fun z₀ h r hr => ih r.1 z₀ (h.tail ⟨_, id, r.1, hr⟩)
end MoulinHelped.Fallback
