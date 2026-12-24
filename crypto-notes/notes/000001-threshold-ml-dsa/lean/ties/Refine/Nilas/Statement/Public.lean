import Refine.Nilas.Statement.GameRows
/-!
# The game with the public signing call

In `Statement/Game.lean` the move `other` runs the inner call `sign_any`, and the application keeps the vouches of the game's threshold
from it. A program outside the crate cannot make that call. It has `Identity::sign`, which tests the context itself. Here the application
passes each context and message to `Identity::sign` with no test of its own. All other moves are those of the game. The claim says that
the bounds of `SecureAtRows` hold for this host, at the adversary that answers requests under the two contexts of vouches itself.
An identity key then vouches at the game's threshold and parameter set alone, and only by Finish.
-/
noncomputable section
namespace Refine.Nilas.Public
open Aeneas Aeneas.Std Result Common Rust nilas Classical Function MeasureTheory
open Refine.Nilas.Code hiding host game chance
variable {Y : Setting}

/-- The host of the game, but that `other` is the public call on whatever the adversary names. -/
def host (X : Oracles → nilas.Ext) (O : Oracles) : (x : Move Y) → State → Nilas.Code Bytes Y.row.b (x.Reply × State)
  | .other p ctx M, s => match s.parties[p]? with
    | some ⟨_, _, some id⟩ => if p ∉ s.corrupt then do
        let rnd ← sample (unif Coins)
        pure (match value (@certificate.Identity.sign (X O) id ctx M (arr 32#usize rnd)) with
          | some (.Ok σ) => (some (bytes σ.val), { s with coins := (p, rnd) :: s.coins })
          | some (.Err _) => (none, s)
          | none => (none, { s with broke := true }))
      else pure (none, s)
    | _ => pure (none, s)
  | x, s => Code.host X O x s
def game (C : Outside Y) (g : Y.Table) (n : ℕ) (A : Adversary Y) : Nilas.Code Bytes Y.row.b Prop := do
  let a ← sample (unif (Rho × Mat))
  let coins ← each n fun _ => do let seed ← sample (unif Coins); let lasting ← sample (unif Dig); pure (seed, lasting)
  match (List.ofFn coins).mapM (@enrol (C.X (C.O g a)) Y.ids) with
  | none => pure True
  | some ps => do
    let r ← (A (a, ps.map Party.key)).serve (host C.X (C.O g a)) ⟨ps, [], fun _ => none, 0, [], false, []⟩
    pure (@wins Y (C.X (C.O g a)) r.1 r.2)
def chance (C : Outside Y) (n : ℕ) (A : Adversary Y) : ENNReal :=
  letI : ∀ z : Nilas.Point Bytes Y.row.b, MeasurableSpace z.Ans := fun _ => ⊤
  ∫⁻ g, Common.fixed g (game C g n A) True ∂Measure.infinitePi fun z => (Nilas.Point.law z).toMeasure

/-- A request under a context of vouches gets no signature, and each other move is passed on. -/
def screen : (x : Move Y) → Unit → Prog (Move Y) Move.Reply (x.Reply × Unit)
  | .other p ctx M, u => if bytes ctx.val = label "nilas/vouch" ∨ bytes ctx.val = label "nilas-87/vouch" then pure (none, u)
      else (·, u) <$> call (R := Move.Reply) (.other p ctx M)
  | x, u => (·, u) <$> call x
def screened (A : Adversary Y) : Adversary Y := fun i => Prod.fst <$> (A i).serve screen ()
def screenedQ (A : Attacker Y) : Attacker Y := ⟨A.S, A.start, fun i => (A.tree i).serve screen (fun o _ => pure o) ()⟩

/-- **The public call needs no test by the application.** The chance is that of the screened adversary in the game. Counts, moves and the rules
on oracles pass unchanged, and a quantum adversary stays one with the same counts. -/
def Same : Prop := ∀ Y : Setting,
  (∀ A : Adversary Y, (∀ C n, chance C n A = Code.chance C n (screened A)) ∧
    (∀ q qS U w, Counted A q qS U w → Counted (screened A) q qS U w) ∧ (∀ qS U w, Moves A qS U w → Moves (screened A) qS U w) ∧
    ∀ v : Rules, v.Bounds Move.isOracle A → v.Bounds Move.isOracle (screened A)) ∧
  ∀ (A : Attacker Y) q d h, A.Caps Move.isOracle 1 q d h → (screenedQ A).Caps Move.isOracle 1 q d h ∧
    ∀ i, Alike (screened A.shadow i) ((screenedQ A).shadow i)
/-- **The bounds of `SecureAtRows`, for this host.** -/
def AtRows : Prop := ∀ (Y : Setting) (C : Calls Y) (n qS U w qI : ℕ), Y.Ok → Nilas.Bounded Y.I qI →
  (∀ (A : Adversary Y) q, Counted A q qS U w → Nilas.calls Y.P n q qS w qI ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
    chance C.toOutside n A ≤ ENNReal.ofReal (Nilas.outside Y.P Y.I n w (toModel C.mat (screened A)) +
      1.004 * stockTerms n U (toModel C.mat (screened A)) + 1 / 2 ^ 203) + n / 2 ^ 256) ∧
  ∀ (A : Attacker Y) (q d h N : ℕ), A.Caps Move.isOracle 1 q d h → Moves A.shadow qS U w →
    q + h + Nilas.own Y.P n qS w qI ≤ N → d ≤ q → U ≤ N → N ≤ 2 ^ 256 →
    chance C.toOutside n A.shadow ≤ ENNReal.ofReal (Nilas.outside Y.P Y.I n w (toModel C.mat (screened A.shadow)) +
      1.006 * stockTerms n U (toModel C.mat (screened A.shadow)) + N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359) + n / 2 ^ 256
end Refine.Nilas.Public
