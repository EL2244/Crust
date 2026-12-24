import ExactSeeds.Joined.Witness.KeySignsAfter
import ExactSeeds.Joined.Witness.RunsWins
import ExactSeeds.Joined.Witness.Made
import ExactSeeds.Joined.Statement.PartPlayed
/-! # Runs in turn follow the batch under a key -/
noncomputable section
namespace ExactSeeds.Joined.Witness.Signing
open Classical Finset Function Common Suite
open Shares (Engine)
open Proof
open Setup (Session toAll)
open Prog (Calls)

variable {Γ : Profile} {G : Engine Γ}
section One
variable {J : Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (pk : Online.Key) (x : J.Session) (lead : G.H) (na ng nt : ℕ)
theorem only_steps {ok : J.Calls → Prop} (hash : ∀ z, ok (.inl z)) (reply : ∀ j ∉ C, ∀ n e y, ok (.inr (.reply j n e y))) (book n) :
    ∀ (left : ℕ) (u : G.Sight) (m : G.Sent), Only ok (x.stepsTurn H C pk book n left u m)
  | 0, _, _ => trivial
  | left + 1, u, m => by
    unfold Session.stepsTurn
    split
    · trivial
    · trivial
    · exact (Only.toAll fun j c => reply j (mem_sdiff.1 c).2 _ _ _).bind fun _ => (Shape.only_closed (ExactSeeds.Proof.challenges_eq (H := H)
        (hH := fun _ => rfl) ..)).bind fun _ => (Only.call (hash _)).bind fun _ => only_steps hash reply book n left ..
theorem plain_turns (book d v) : ∀ left n, Only (Plain C v) (x.turns H C pk na ng book d left n)
  | 0, _ => trivial
  | left + 1, n => by
    have steps (l u m) := only_steps H C pk x (ok := Plain C v) (fun _ => trivial) (fun _ c _ _ _ => at_honest C c) book n l u m
    refine Only.bind ((plain_all C fun _ => at_honest C).bind fun _ => .ite (.pure _) ((Only.call trivial).bind fun _ => .ite
      ((plain_all C fun _ => at_honest C).bind fun _ => steps ..) ((Only.pure _).bind fun _ => steps ..))) fun
      | none => plain_turns book d v left (n + 1)
      | some _ => trivial
section Same
variable {t : J.E.Table} {u : G.Streams} {k : G.H → G.Wires} (same : ∀ j ∈ C, t = x.table ∧ u = x.streams ∧ k j = x.key j)
  {book book' : G.H → J.Book} (books : ∀ j ∈ C, book' j = book j)
include same books
theorem stepsTurn_eq (n) : ∀ left w m, Session.stepsTurn H C pk { x with table := t, streams := u, key := k } book' n left w m =
    x.stepsTurn H C pk book n left w m
  | 0, _, _ => rfl
  | left + 1, w, m => by
    unfold Session.stepsTurn
    split
    · rfl
    · rfl
    · refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
      dsimp only
      rw [gather_eq C pk x same books, stepsTurn_eq n left]
theorem runTurn_eq (d n) : Session.runTurn H C pk { x with table := t, streams := u, key := k } na ng book' d n =
    x.runTurn H C pk na ng book d n := by
  refine bind_congr fun o => if_congr .rfl rfl (bind_congr fun _ => ?_)
  have last (l w o) : Session.stepsTurn H C pk { x with table := t, streams := u, key := k } book' n l w
      (Session.gatherBeside C pk { x with table := t, streams := u, key := k } book' w o) =
      x.stepsTurn H C pk book n l w (x.gatherBeside C pk book w o) := by
    rw [gather_eq C pk x same books, stepsTurn_eq H C pk x same books]
  refine if_congr .rfl (congrArg₂ bind (congrArg _ (funext fun i => congrArg _ (sum_congr rfl fun j _ => ?_))) (funext fun _ => last ..))
    (bind_congr fun _ => last ..)
  by_cases c : j ∈ C
  · rw [(same j c).2.1]; rfl
  · simp only [if_neg c]
theorem turns_eq (d) : ∀ left n, Session.turns H C pk { x with table := t, streams := u, key := k } na ng book' d left n =
    x.turns H C pk na ng book d left n
  | 0, _ => rfl
  | left + 1, n => by rw [Session.turns, Session.turns, runTurn_eq H C pk x na ng same books, turns_eq d left]
end Same
/-- At most `nt` runs in turn follow the batch. -/
def turnsRun : Follow C where
  run pk x book d := x.turns H C pk na ng book d nt 0
  plain pk x book d v := plain_turns H C pk x na ng book d v nt 0
  same pk x _ _ _ _ _ d a b := turns_eq H C pk x na ng a b d nt 0
theorem signWith_turns (salt) : signWith C pk x lead salt (turnsRun H C na ng nt) = x.signInTurn H C pk na ng nt lead salt := rfl
end One

/-- After a first phase with no call under a key, the second phase is the written coordinator. -/
theorem in_turn {S : Suite Γ G} {H : Bytes → Out} {C : Finset G.H} {x : (A : Mat) → (S.J A).Session} {lead : G.H} {msg k na ng nt}
    {B : S.Caller (S.Kid × (G.H → G.Wires))} (apart : B.Calls (onKeys fun _ => true) 0) (tells : ∀ A, (x A).msg = msg)
    (fits : ∀ A, (x A).Turns k na ng nt) : InTurn (B >>= second C x lead (turnsRun H C na ng nt)
      (fun kid => ((x (S.K.expandA kid.2.1)).table, (x (S.K.expandA kid.2.1)).streams)) fun a => a.2) H C msg k na ng nt := by
  refine ⟨B, fun a => { x _ with key := a.2 }, lead, fun _ _ => Classical.arbitrary _, fun _ => spare, apart, fun a => ⟨tells _, rfl, ?_⟩,
    congrArg _ (funext fun a => ?_)⟩
  · have Y := fits (S.K.expandA a.1.2.1)
    exact ⟨⟨Y.parse, Y.read, Y.unpacked, Y.honest, Y.sets, Y.attempts⟩, Y.sizes⟩
  · rw [← signWith_turns, sign_eq, second, tells]
    rfl
end ExactSeeds.Joined.Witness.Signing
