import ExactSeeds.SlotBatch.Statement.PartPlayed
import ExactSeeds.SlotBatch.Witness.PlayedKeySignsAfter
import ExactSeeds.SlotBatch.Witness.PlayedSuiteWins
/-! # Runs in turn after key generation: their shape, and the message that they sign -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Witness.Signing
open Classical Finset Function Common Suite
open SlotRuns (Engine)
open Proof hiding size
open Setup (Session toAll)
open Prog (Calls)
open Keygen (Gave fails)

variable {Γ : Profile} {G : Engine Γ}
section One
variable {J : Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (pk : Online.Key) (x : J.Session) (lead : G.H) (m g : ℕ) (l : ℕ → G.Plan)
/-- The rounds of a run make replies for honest parties and calls of the chain. -/
theorem only_steps {ok : J.Calls → Prop} (reply : ∀ j, j ∉ C → ∀ n e y, ok (.inr (.reply j n e y))) (chain : ∀ z, ok (.inl z)) (book i) :
    ∀ (n : ℕ) (u : G.Sight) y, Only ok (x.stepsTurn H C pk book i n u y)
  | 0, _, _ => trivial
  | n + 1, u, y => by
    unfold Session.stepsTurn
    split
    · trivial
    · trivial
    · exact (Only.toAll fun j c => reply j (mem_sdiff.1 c).2 ..).bind fun _ => (Shape.only_closed
        (ExactSeeds.Proof.challenges_eq (H := H) (hH := fun _ => rfl) ..)).bind fun _ => (Only.call (chain _)).bind fun _ =>
          only_steps reply chain book i n ..
theorem plain_turns {v} (book d) : ∀ left n, Only (Plain C v) (x.turns H C pk m g l book d left n)
  | 0, _ => trivial
  | left + 1, _ =>
    have steps (i n u y) := only_steps H C pk x (ok := Plain C v) (fun _ c _ _ _ => at_honest C c) (fun _ => trivial) book i n u y
    Only.bind ((plain_all C fun _ => at_honest C).bind fun _ => .ite (.pure _) ((Only.call trivial).bind fun _ => .ite
      ((plain_all C fun _ => at_honest C).bind fun _ => steps ..) ((Only.pure _).bind fun _ => steps ..))) fun
      | none => plain_turns book d left _
      | some _ => trivial
section Blind
variable {t : J.E.Table} {u : G.Streams} {k : G.H → G.Wires} (same : ∀ j ∈ C, t = x.table ∧ u = x.streams ∧ k j = x.key j)
  {book book' : G.H → J.Book} (books : ∀ j ∈ C, book' j = book j)
include same books
theorem stepsTurn_eq (i) : ∀ n w y, Session.stepsTurn H C pk { x with table := t, streams := u, key := k } book' i n w y =
    x.stepsTurn H C pk book i n w y
  | 0, _, _ => rfl
  | n + 1, w, y => by
    unfold Session.stepsTurn
    split
    · rfl
    · rfl
    · refine bind_congr fun _ => bind_congr fun _ => bind_congr fun _ => ?_
      dsimp only
      rw [gather_eq C pk x same books, stepsTurn_eq i n]
theorem runTurn_eq (d i) : Session.runTurn H C pk { x with table := t, streams := u, key := k } m g l book' d i =
    x.runTurn H C pk m g l book d i := by
  refine bind_congr fun o => if_congr .rfl rfl (bind_congr fun _ => ?_)
  have last (n w o) : Session.stepsTurn H C pk { x with table := t, streams := u, key := k } book' i n w
      (Session.gatherBeside C pk { x with table := t, streams := u, key := k } book' w o) =
      x.stepsTurn H C pk book i n w (x.gatherBeside C pk book w o) := by
    rw [gather_eq C pk x same books, stepsTurn_eq H C pk x same books]
  refine if_congr .rfl (congrArg₂ bind (congrArg _ (funext fun i => congrArg _ (sum_congr rfl fun j _ => ?_))) (funext fun _ => last ..))
    (bind_congr fun _ => last ..)
  by_cases c : j ∈ C
  · rw [(same j c).2.1]; rfl
  · simp only [if_neg c]
theorem turns_eq (d) : ∀ left n, Session.turns H C pk { x with table := t, streams := u, key := k } m g l book' d left n =
    x.turns H C pk m g l book d left n
  | 0, _ => rfl
  | left + 1, n => by rw [Session.turns, Session.turns, runTurn_eq H C pk x m g l same books, turns_eq d left]
end Blind
/-- At most `t` runs in turn. -/
def Follow.turns (t : ℕ) : Follow J C where
  run pk x book d := x.turns H C pk m g l book d t 0
  plain _ _ _ _ _ := plain_turns ..
  blind pk x _ _ _ _ _ d same books := turns_eq H C pk x m g l same books d t 0
theorem turns_whole (t salt) : x.signInTurn H C pk m g l t lead salt = whole C pk x lead salt (.turns H C m g l t) := rfl
end One

variable {S : Suite Γ G} {H : Bytes → Out} {C : Finset G.H} {x : (A : Mat) → (S.J A).Session} {lead : G.H} {m g t : ℕ}
  {l : Mat → ℕ → G.Plan} {κ k} {B : S.Caller (S.Kid × (G.H → G.Wires))}
/-- After a first phase with no call under a key, the second phase is the written coordinator. -/
theorem in_turn {msg n} (none : B.Calls (onKeys fun _ => true) 0) (tells : ∀ A, (x A).msg = msg) (fits : ∀ A, (x A).Turns n m g t (l A)) :
    InTurn (B >>= second C x lead (fun A => .turns H C m g (l A) t)
      (fun kid => ((x (S.K.expandA kid.2.1)).table, (x (S.K.expandA kid.2.1)).streams)) fun a => a.2) H C msg n m g t := by
  refine ⟨B, fun a => { x _ with key := a.2 }, fun kid => l (S.K.expandA kid.2.1), lead, fun _ _ => Classical.arbitrary _, fun _ => spare,
    none, fun a => ⟨tells _, rfl, ?_⟩, congrArg _ (funext fun a => ?_)⟩
  · have Y := fits (S.K.expandA a.1.2.1)
    exact ⟨⟨Y.parse, Y.read, Y.back, Y.honest, Y.sets, Y.attempts⟩, Y.held, Y.sizes⟩
  · rw [turns_whole, sign_eq, second, tells]
    rfl
/-- After any first phase that seldom fails, the message is signed under the stored key, odd or not. -/
theorem begun_after {F : (A : Mat) → Follow (S.J A) C} (out : lead ∉ C) (first : fails H C B ≤ 1 / 2 ^ 68) {c : ℝ} (one : c ≤ 1) {msg : Bytes}
    (tells : ∀ A, (x A).msg = msg)
    (same : ∀ j ∈ C, ∀ kid, κ kid = ((x (S.K.expandA kid.2.1)).table, (x (S.K.expandA kid.2.1)).streams))
    (rate : ∀ rho (s : Pair) t u y, size s.1 ≤ 4 → size s.2 ≤ 4 → c ≤ meets H C x lead F (msg ∈ ·.2.2) rho s t u y) :
    c - 1 / 2 ^ 68 ≤ keysChance H C (B >>= second C x lead F κ k) (Begun C msg) := by
  refine le_trans (by linarith) (chance_ge H C B _ _ (by positivity) (sub_nonneg.2 one) (first.trans_eq small_eq) ?_)
  rintro ⟨⟨rid, rho, z⟩, y⟩ m _ e ⟨rfl, s, named, h₁, h₂, ez, keys, points⟩
  obtain rfl : z = image (S.K.expandA rho) s := ez
  let kid : S.Kid := (rid, rho, image (S.K.expandA rho) s)
  refine (mean_lawWith_map ..).trans_le (le_trans ?_ ((below_le H C (w := fun _ => none) (e := e) keys ⟨lead, out⟩ rfl
    (rest_plain C x lead F (kid, y)) (fun _ => (κ kid).1) (κ kid).2 (k (kid, y)) (fun _ st => st.Signed C msg) (fun _ st => st.Signed C msg)
    fun _ _ ⟨r, q⟩ _ => ⟨r, q⟩).trans (misses_le (E := (msg ∈ ·.2.2)) same (fun j c => (points j c).1) (rate rho s _ _ named h₁ h₂))))
  refine mean_ind_mono _ fun r _ n ⟨stays, signed⟩ => n ⟨tells _, ?_, signed⟩
  rw [Stored, stays]
  exact ⟨s, named, h₁, h₂, rfl, keys⟩
end ExactSeeds.SlotBatch.Joined.Witness.Signing
