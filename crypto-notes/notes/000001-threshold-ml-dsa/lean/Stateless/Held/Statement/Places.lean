import Stateless.Steps.Statement.Game
/-! # Solvers that draw the weights of a proof as they are read

In `Steps.Statement.Game` one call for the weights of a proof returns `2^24` elements of the field, so each solver draws `2^32` bits (in a
field of `2^256` elements) for such a call of the forger. Here the forger reads the weights one place a call, as a caller of an extendable-output function can,
and the simulator keeps them by place. A call of the forger for one place then costs one element of the field, and each other
call of an oracle, but a call for all weights at once, one value of at most 64 bytes. Honest parties still read all `2^24` places of a
proof, at most 128 times a request. The bounds are those of `Steps.Unique65`, `Steps.UniqueLabels65` and `Steps.UniqueAll65`, where each
read of one place counts as a call. The costs above are by reading: no claim counts draws or steps. -/
noncomputable section
namespace Stateless.Held
open Classical Function Common Stateless.Steps
open Nunatak.Engine (B64 relCap)
open Stateless.Sessions (Poly Tag Named)

variable (P : Setup)
/-- A place of the weights: the prover's view, the first hash of the chain and the number of the weight. -/
abbrev Spot := (B64 × B64) × Fin relCap
/-- A forger that may also read one weight. -/
abbrev Reads := Asks P ⊕ Spot
abbrev Reads.Reply : Reads P → Type := Two (Asks.Reply P) fun _ => P.F.E
structure Reader where
  (σ : Type) (first : (Rho × Mat) × Vec 6 Fq → PMF (Named × Steps.Held P × σ))
  (rest : σ → (Party → Poly → Fin 256 → Tag) → Prog (Reads P) (Reads.Reply P) (Bytes × Sig))
variable {P}
/-- A read of one weight is a call for all weights, of which one is kept. -/
def whole : (x : Reads P) → Prog (Asks P) (Asks.Reply P) (Reads.Reply P x)
  | .inl x => call x
  | .inr y => (· y.2) <$> call (R := Asks.Reply P) (.inl (.weights y.1.1 y.1.2))
/-- The forger of the real game. -/
def Reader.forger (B : Reader P) : Forger P := ⟨B.σ, B.first, fun x U => (B.rest x U).via whole⟩

/-- A program that asks the game of sessions, reads weights by place and keeps the other tables. -/
abbrev Spread (P : Setup) := Prog ((Sessions.Ask ⊕ Spot) ⊕ Own P) (Two (Two Sessions.Ask.Reply fun _ => P.F.E) (Own.Reply P))
def readAt (y : Spot) : Spread P P.F.E := call (R := Two (Two Sessions.Ask.Reply fun _ => P.F.E) (Own.Reply P)) (.inl (.inr y))
/-- The calls of the simulator, with a call for all weights answered place by place. -/
def spread : (x : Sessions.Ask ⊕ Own P) → Spread P (Two Sessions.Ask.Reply (Own.Reply P) x)
  | .inl a => call (R := Two (Two Sessions.Ask.Reply fun _ => P.F.E) (Own.Reply P)) (.inl (.inl a))
  | .inr (.inl (.weights VP h)) => each relCap fun j => readAt ((VP, h), j)
  | .inr x => call (R := Two (Two Sessions.Ask.Reply fun _ => P.F.E) (Own.Reply P)) (.inr x)
/-- The forger of the game of sessions: `Steps.toSessions`, with a table of weights by place. -/
def toSessionsAt (H : Bytes → Out) (J : Party) (B : Reader P) : Sessions.Forger where
  σ := ((Rho × Mat) × Vec 6 Fq) × Named × Steps.Held P × B.σ
  first k := (B.first k).map fun y => (y.1, (k, y))
  rest x U := aside (fun _ : Spot => unif P.F.E) (aside (Own.law P) (Prod.fst <$> (B.rest x.2.2.2 U).serve (fun
    | .inl a, z => (host H x.1.1.2 (PK.of x.1.1 x.1.2) J (Hook.sim x.1.1.2 J x.2.1 x.2.2.1) a z).via spread
    | .inr y, z => (·, z) <$> readAt y) ⟨∅, ∅, ∅⟩))

/-- **The bounds with solvers that read weights by place**, under a cap on attempts, under a cap on messages, and with no cap. -/
def ByPlace : Prop := ∀ (P : Setup) (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N m c n L : ℕ) (B : Reader P),
  B.forger.Within c n → 6 ≤ L →
  let W := World.plain H expandA
  let bound (N : ℕ) := Listed.bound65 H expandA J N (Sessions.toListed H J (toSessionsAt H J B)) L + (3 * n : ℕ) / (q : ℝ) ^ 9 + loss P c n
  W.Pr (game H expandA J N B.forger) ≤ bound N ∧
  W.Pr (gameOn (fun o => o.valid ∧ o.new ∧ o.labels ≤ m) H expandA J B.forger) ≤ bound (2 ^ 20 * m) ∧
  W.Pr (uncapped H expandA J B.forger) ≤ bound (2 ^ 20 * n)
end Stateless.Held
