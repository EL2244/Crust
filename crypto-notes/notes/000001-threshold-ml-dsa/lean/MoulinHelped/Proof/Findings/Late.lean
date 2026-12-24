import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinHelped.Proof.Blame.Wp
noncomputable section
namespace MoulinHelped.Find
open Classical Finset Shared.Games Moulin.Proof Common
variable {G : Setup} {β : Type} {U : Above G} {μ : Mode G (Laws U)}

def NoEmpty {γ : Type} (r : Finding G ⊕ γ) : Prop := ∀ f, r = .inl f → f.Nonempty

theorem gives_all {α : Type} (p : Coordinator G α) (m : CoordRuns G) (z : St U) {Q : α → CoordRuns G → St U → Prop}
    (h : ∀ a m' z', Q a m' z') : Gives μ p m z Q :=
  Gives.steady (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun a m' z' _ => h a m' z'

theorem late_some (t : Task G) (i : Party G) (S : Finset (Party G)) : ∀ (p : PostCommit G β) (v : View G) (x : Party G → Coordinator G (Response G)) (new opens : Bool)
    (c : Party G → ℕ) (due : Option MoulinMajority.Vals) (m : CoordRuns G) (z : St U),
    Gives μ (coordAfterCommit t i S p v x new opens c due) m z fun r _ _ => NoEmpty r := by
  intro p
  induction p with
  | done b =>
    intro v x new opens c due m z
    simp only [coordAfterCommit]
    refine Gives.bind (gives_all _ _ _ fun y m' z' => ?_)
    refine Gives.pure ?_
    intro f hf
    split_ifs at hf <;> first | (cases hf; assumption) | cases hf
  | fail =>
    intro v x new opens c due m z
    simp only [coordAfterCommit]
    refine Gives.bind (gives_all _ _ _ fun y m' z' => ?_)
    refine Gives.pure ?_
    intro f hf
    split_ifs at hf <;> first | (cases hf; assumption) | cases hf
  | send s k ih =>
    intro v x new opens c due m z
    simp only [coordAfterCommit]
    refine Gives.bind (gives_all _ _ _ fun y m' z' => ?_)
    obtain ⟨a, w, at'⟩ := y
    dsimp only
    split_ifs <;> (try split) <;>
      first
      | exact ih _ _ _ _ _ _ _ _ _ _
      | (refine Gives.pure fun f hf => ?_; cases hf; done)
      | (refine Gives.pure fun f hf => ?_; cases hf; assumption)
      | (refine Gives.pure fun f hf => ?_; cases hf; exact Or.inl ‹_›)
      | (refine Gives.pure fun f hf => ?_; cases hf; simp [Finding.Nonempty])
  | ask q k ih =>
    intro v x new opens c due m z
    simp only [coordAfterCommit]
    exact Gives.bind (gives_all _ _ _ fun y m' z' => ih _ _ _ _ _ _ _ _ _)

theorem brief_some (t : Task G) (i : Party G) (S : Finset (Party G)) : ∀ (p : PostCommit G β) (v : View G) (x : Party G → Coordinator G (Response G))
    (new : Bool) (c : Party G → ℕ) (m : CoordRuns G) (z : St U),
    Gives μ (fastSession t i S p v x new c) m z fun r _ _ => ∀ f ∈ r, f.Nonempty := by
  intro p
  induction p with
  | done b =>
    intro v x new c m z
    simp only [fastSession]
    refine Gives.bind (gives_all _ _ _ fun y m' z' => Gives.pure fun f hf => ?_)
    split_ifs at hf with h
    · cases hf; exact Or.inr (Or.inl h)
    · cases hf
  | fail =>
    intro v x new c m z
    simp only [fastSession]
    refine Gives.bind (gives_all _ _ _ fun y m' z' => Gives.pure fun f hf => ?_)
    split_ifs at hf with h
    · cases hf; exact Or.inr (Or.inl h)
    · cases hf
  | send s k ih =>
    intro v x new c m z
    simp only [fastSession]
    refine Gives.bind (gives_all _ _ _ fun y m' z' => ?_)
    obtain ⟨a, w, at'⟩ := y
    dsimp only
    split_ifs <;> (try split) <;>
      first
      | exact ih _ _ _ _ _ _ _ _
      | (refine Gives.pure fun f hf => ?_; cases hf; done)
      | (refine Gives.pure fun f hf => ?_; cases hf; assumption)
  | ask q k ih =>
    intro v x new c m z
    simp only [fastSession]
    exact Gives.bind (gives_all _ _ _ fun y m' z' => ih _ _ _ _ _ _ _)

theorem waves_some (t : Task G) (i : Party G) (S : Finset (Party G)) (c : Party G → ℕ) : ∀ (n : ℕ) (p : ReadyBatch) (signed : Bool) (m : CoordRuns G) (z : St U),
    Gives μ (signingSessions t i S c n p signed) m z fun r _ _ => ∀ f ∈ r.1, f.Nonempty := by
  intro n
  induction n with
  | zero => intro p signed m z; exact Gives.pure fun f hf => by cases hf
  | succ n ih =>
    intro p signed m z
    simp only [signingSessions]
    refine Gives.bind (gives_all _ _ _ fun a m' z' => ?_)
    split
    · refine Gives.bind (Gives.mono (Q := fun r _ _ => NoEmpty r) ?_ fun r m'' z'' hr => ?_)
      · split_ifs
        · rw [map_eq_pure_bind]
          refine Gives.bind ((brief_some t i S _ _ _ _ _ m' z').mono fun r _ _ hr => Gives.pure fun f hf => ?_)
          cases r <;> cases hf
          exact hr _ rfl
        · exact late_some t i S _ _ _ _ _ _ _ m' z'
      split
      · exact Gives.pure fun f hf => by cases hf; exact hr _ rfl
      · exact Gives.bind (gives_all _ _ _ fun _ _ _ => ih _ _ _ _)
    · exact Gives.pure fun f hf => by cases hf

def batchTail (t : Task G) (i : Party G) (key : KeyInfo) (n : ℕ) : Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ) →
    Coordinator G (Option (Finding G) × Bool)
  | .inl y => pure (some y, false)
  | .inr (κ, h, c) => do
    let v := h.rounds.getLast?.elim {} (·.2); let word := h.rounds[if t.slots = 0 then 3 else 6]?.elim 0 (·.2.broadcast.word)
    match ← coordAfterCommit t.afterCommit i t.parties (openMaskedKey t.afterCommit i key word κ.revealed) v (fun j => move (.reply (c j) v.broadcast (v.priv j))) true false c none with
    | .inr (some p, c) => signingSessions t.afterCommit i t.parties c n p false
    | y => pure (y.getLeft?, false)

theorem batch_eq (S : List (Party G)) (i : Party G) (key : KeyInfo) (K : Size) (n : ℕ) :
    batch S i key K n = coordBeforeCommit (.batch S.toFinset key K) key ((Task.batch S.toFinset key K).plan.party (.batch S.toFinset key K) i)
      {} {} 0 >>= batchTail (.batch S.toFinset key K) i key n := by
  unfold batch
  refine congrArg (_ >>= ·) (funext fun y => ?_)
  rcases y with y | ⟨κ, h, c⟩ <;> rfl

theorem batchTail_some (t : Task G) (i : Party G) (key : KeyInfo) (n : ℕ) (a : Finding G ⊕ PrepResult G × RoundLog G × (Party G → ℕ))
    (m : CoordRuns G) (z : St U) : Gives μ (batchTail t i key n a) m z fun r _ _ => ∀ f ∈ r.1, f.Nonempty ∨ a = .inl f := by
  rcases a with y | ⟨κ, h, c⟩
  · exact Gives.pure fun f hf => by cases hf; exact Or.inr rfl
  · simp only [batchTail]
    refine Gives.bind ((late_some _ i _ _ _ _ _ _ _ _ m z).mono fun r m' z' hr => ?_)
    split
    · exact ((waves_some _ i _ _ n _ false m' z').mono fun r' _ _ h f hf => Or.inl (h f hf))
    · exact Gives.pure fun f hf => Or.inl (hr f (by cases r <;> simp_all [Sum.getLeft?]))

end MoulinHelped.Find
