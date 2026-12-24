import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.GuardChain
import MoulinMajority.Sealed.OnBytes.Proof.GuardInner
/-! # A party of a batch that holds no output sends nothing past the commit point -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves.Guard
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup
  Cells eager ideal named Room moves
open Shared.Games Moulin.Proof
variable {G : Setup} {V : Type} {t : Task G} {i : Party G} {m : Memory G} {d : ℕ}

variable (t i) in
/-- The batch has taken d replies and has no phase. -/
def Ahead (d : ℕ) (m : Memory G) : Prop := (∀ k, m.phases k = none) ∧ ∀ b ∈ m.batch, ∀ k ∈ b.wait, ∀ r l, Along (Early t) (Passes t i) (d + 1) (k r l)
theorem send_ahead {u late} (a : Batch G) (w : a.wait = none) {p} (h : Along (Early t) (Passes t i) d p) :
    Leaves (fun y => (∀ k ∈ y.2.wait, ∀ r l, Along (Early t) (Passes t i) (d + 1) (k r l)) ∧ (isSent y.1 → t.slots ≠ 0 → d ≤ 17)) (send u late a p) := by
  cases p with
  | send s k =>
    unfold send; dsimp only; split_ifs
    · exact Rule.leaves_bind (Rule.leaves_true _) fun _ _ => ⟨fun _ e => by cases e; exact h.2, fun _ c => (h.1.2.2.2 c).1⟩
    · exact ⟨fun _ e => by cases e; exact h.2, fun _ c => (h.1.2.2.2 c).1⟩
  | _ => exact ⟨fun _ e => by simp [w] at e, nofun⟩
theorem hear_ahead {u late} (a : Batch G) (r handed tags) : Leaves (fun y => (∀ p, y = some (.inr p) → ∃ k ∈ a.wait, ∃ l, p = k r l) ∧
    ∀ b, y ≠ some (.inl (.sent b))) (hear u late a r handed tags) := by
  unfold hear; split
  · rename_i k s b e _
    refine Rule.leaves_bind (Rule.leaves_true _) fun ok _ => ?_
    show (∀ p, some _ = _ → _) ∧ ∀ b, some _ ≠ _
    generalize (if s.spread then handed false else r.list) = x
    split_ifs
    · exact ⟨nofun, nofun⟩
    generalize Finset.min (_ : Finset (Party G)) = z
    cases z
    exacts [⟨fun p c => ⟨k, e, x, by cases c; rfl⟩, nofun⟩, ⟨nofun, nofun⟩]
  · exact ⟨nofun, nofun⟩
variable (level) (l : Shares G) (c : Sessions.Coins G)
theorem begin_ahead (h : Ahead t i 1 m) : Leaves (fun y => Ahead t i 1 y.2) (Sessions.step (V := V) level i l c m 0 (.inl (.other (.task t)))) := by
  show Leaves _ (begin t i l m)
  unfold begin; split_ifs with b
  swap; · exact h
  have a := along_party (t := t) (i := i) b.2.2.1 b.2.2.2.1
  refine Rule.leaves_bind (Rule.leaves_true _) fun _ _ => Rule.leaves_bind (send_ahead (t := t) (i := i) (d := 1) _ rfl ?_) fun _ u => ⟨h.1, fun _ e => by cases e; exact u.1⟩
  split
  · rename_i e; rw [e] at a; exact a.2 _ _
  · rename_i n
    generalize t.plan.party t i = p at a n
    cases p with
    | done => exact absurd a.1 (by omega)
    | fail => trivial
    | send => exact (n _ _ rfl).elim
    | ask x => exact x.elim
theorem reply_ahead (h : Ahead t i d m) (out : i ∉ t.signers) (r handed tags) :
    Leaves (fun y => (∀ k, y.2.phases k = none) ∧ (isSent y.1 → Ahead t i (d + 1) y.2 ∧ (t.slots ≠ 0 → d + 1 ≤ 17)))
      (Sessions.step (V := V) level i l c m 0 (.inr (.reply r handed tags))) := by
  have idle' : Leaves (fun y => (∀ k, y.2.phases k = none) ∧ (isSent y.1 → Ahead t i (d + 1) y.2 ∧ (t.slots ≠ 0 → d + 1 ≤ 17))) (idle m) := ⟨h.1, nofun⟩
  rcases e : m.batch with _ | a
  · simp only [Sessions.step, e]; exact idle'
  simp only [Sessions.step, e, h.1 0, if_true]
  split_ifs
  · exact idle'
  refine Rule.leaves_bind (hear_ahead ..) fun y u => ?_
  rcases y with _ | y | p
  · exact idle'
  · exact ⟨h.1, fun s => by cases y <;> first | exact (u.2 _ rfl).elim | cases s⟩
  obtain ⟨k, w, x, rfl⟩ := u.1 p rfl
  have n := h.2 a e k w r x
  generalize k r x = p at n
  cases p with
  | done κ => exact (out n.2.1).elim
  | _ => exact Rule.leaves_bind (send_ahead _ rfl n) fun y u => ⟨h.1, fun s => ⟨⟨h.1, fun _ e => by cases e; exact u.1⟩, u.2 s⟩⟩
end MoulinMajority.Sealed.OnBytes.ChosenMoves.Guard
