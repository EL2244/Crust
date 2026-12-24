import Selection.Spec.Single
import Selection.Spec.HiddenKinds
/-! # An owner with another algorithm for presignatures (the end of `sec:security`) -/
namespace Selection.Scheme
open Faest
open Faest.Prog hiding pure bind
variable (S : Scheme) {α : Type}

/-- Sample the last hash and the `g_j`. -/
def sampling (p : Prog S.All α) (c : Cache S) : Prog (S.AskSig Bool) (α × Cache S) :=
  (p.simulate S.lazy c).lift fun q => ask (S := S.AskSig Bool) (.fn q)

/-- The oracles of games 1 and 2. Each call for a presignature asks for a session of its kind. -/
def asking (sim : S.Simulator) (pk : S.PK) (q : PreQ S) (s : Programming S × Cache S) :
    Prog (S.AskSig Bool) (S.PreSig.R q × Programming S × Cache S) := do
  let session : Option S.Session ← match q with
    | .pre owner => ask (S := S.AskSig Bool) (.session owner)
    | _ => pure none
  let ((y, t), c) ← S.sampling (S.programming sim pk q { s.1 with waiting := session.toList }) s.2
  pure (y, t, c)

def asker (sim : S.Simulator) (A : S.PreForger) : S.Asker Bool := fun pk => do
  let ((μ, σ), s, c) ← (A pk).simulate (S.asking sim pk) ({ waiting := [] }, {})
  let (ok, _) ← S.sampling (S.check pk μ σ) c
  pure (ok && !s.book.signed.contains μ || s.book.bad)

end Scheme
open Faest Scheme

/-- Part (b), where one simulator serves the presignatures of both algorithms. -/
def PreFromKeyOnlyKinds : Prop :=
  ∀ (S : Scheme) (f : S.Others) (sim : S.Simulator) (p : Rat), S.Unpredictable f sim p →
  ∀ (A : S.PreForger) (q qp : Nat), S.Bounded A q qp →
    S.probROM f (S.preGame A) ≤
      S.probROM f (S.nmaGame (S.nmaForger sim A)) + S.advAsk f S.preBy sim qp (S.asker sim A) + S.guessTerm q qp p

/-- On a list of sessions `asker` is `distinguisher`, so it makes the same calls. With one algorithm it has the same
advantage. -/
def AskerOnList : Prop := ∀ (S : Scheme) (sim : S.Simulator) (A : S.PreForger),
  S.inAdvance (S.asker sim A) = S.distinguisher sim A ∧
  ∀ f qp, S.preOwner = S.pre → (∀ pk, (A pk).AtMost PreQ.isPre qp) →
    S.advAsk f S.preBy sim qp (S.asker sim A) = S.advZk f sim qp (S.distinguisher sim A)

/-- The game pre has an oracle for each algorithm, and calls of both count. -/
def OracleForEach : Prop := ∀ (S : Scheme) pk w s,
  let answer (pre : S.PK → S.Key → Prog S.O S.Presig) := do
    let p ← S.others (pre pk w)
    pure (p.1, { s with presigs := s.presigs ++ [p] })
  S.preOracles pk w (.pre false) s = answer S.pre ∧ S.preOracles pk w (.pre true) s = answer S.preOwner ∧
  ∀ owner, PreQ.isPre (S := S) (.pre owner)

end Selection
