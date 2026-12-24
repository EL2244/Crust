import Refine.Nilas.Statement.Leak
import Refine.Nilas.Statement.Seeded
/-!
# The games, with the identity key in a process of its own

Section 7 of specs/nilas.md asks that the identity key signs outside the memory of a run. Such a host sends the bytes of the statement to
another process, where `Statement::load` reads them before `Statement::vouch` signs. The three hosts below are those of
`Statement/Game.lean`, `Statement/Leak.lean` and `Statement/Seeded.lean` with this step in Finish. The claim says that each adversary meets the same program
as under the host that it replaces. Each game serves its adversary from this first state, so its chance and its bounds are the same. The
moves that call an oracle are those of the games word for word, which is all that the quantum reading asks of a host.

No claim models two memories. That a Leak shows no identity key is the rule of the game with leaks, and it fits a host only if no read of a run
gives the means to write on the link. Control of either process counts as a corruption of the party. The process of the key holds the group
and the place of the run. The link is ideal: it carries the bytes of the party's own statements, once each and at once, and the vouch back.
Loss, delay and a repeat of this step are not played.
-/
noncomputable section
namespace Refine.Nilas.Apart
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function
open Refine.Nilas.Code hiding finish host

/-- Finish, the reading of its statement from bytes, and the vouch on the value read. -/
def finish [nilas.Ext] (request : Slice U8) (rnd : Coins) (r : Run) : Option (Said × Run) := match r.stage with
  | .opened x => (value (party.Opened.finish x r.grp request)).bind fun
    | .Ok (y, st) => (value (party.Statement.load r.grp st.party st.bytes.deref)).bind fun
      | .Ok st' => (value (party.Statement.vouch st' r.grp r.id (arr 32#usize rnd))).map fun v =>
        (some (match v with | .Ok σ => .Ok (bytes σ.val) | .Err e => .Err e),
          { r with stage := .signer y, vouch := bytes st.bytes.val })
      | .Err e => some (some (.Err e), { r with stage := .gone })
    | .Err e => some (some (.Err e), { r with stage := .gone })
  | _ => some (none, r)
variable {Y : Setting} (X : Oracles → nilas.Ext) (O : Oracles)
def host : (x : Move Y) → State → Nilas.Code Bytes Y.row.b (x.Reply × State)
  | .finish ℓ request, s => do
    let rnd ← sample (unif Coins)
    pure (match onRun ℓ s (@finish (X O) request rnd), s.runs ℓ with
      | (some (.Ok σ), s'), some r => (some (.Ok σ), { s' with coins := (r.p, rnd) :: s'.coins })
      | y, _ => y)
  | x, s => Code.host X O x s
def leaky : (x : Leaky.Move Y) → Leaky.State → Nilas.Code Bytes Y.row.b (Leaky.Reply x × Leaky.State)
  | .inl x, s => (fun r => (r.1, r.2, s.2)) <$> host X O x s.1
  | .inr ℓ, s => Leaky.host X O (.inr ℓ) s
def seeded (seedNamed : Bool) (u : (c : Seeded.Cell) → c.Ans) :
    (x : Seeded.Move Y) → Seeded.State → Nilas.Code Bytes Y.row.b (x.Reply × Seeded.State)
  | .code (.finish ℓ request), s => (fun r => (r.1, ⟨r.2, s.offered⟩)) <$> host X O (.finish ℓ request) s.code
  | x, s => Seeded.host seedNamed X O u x s

/-- **The same games.** From the first state of each game, an adversary with any output is served by the same program. -/
def Same : Prop := ∀ (Y : Setting) (C : Outside Y) g a (ps : List Party) (α : Type),
  let s : State := ⟨ps, [], fun _ => none, 0, [], false, []⟩
  (∀ A : Prog (Move Y) Move.Reply α, A.serve (host C.X (C.O g a)) s = A.serve (Code.host C.X (C.O g a)) s) ∧
  (∀ A : Prog (Leaky.Move Y) Leaky.Reply α, A.serve (leaky C.X (C.O g a)) (s, []) = A.serve (Leaky.host C.X (C.O g a)) (s, [])) ∧
  (Seeded.Streams C → ∀ seedNamed u (A : Prog (Seeded.Move Y) Seeded.Move.Reply α),
    A.serve (seeded C.X (C.O g a) seedNamed u) ⟨s, []⟩ = A.serve (Seeded.host seedNamed C.X (C.O g a) u) ⟨s, []⟩)
end Refine.Nilas.Apart
