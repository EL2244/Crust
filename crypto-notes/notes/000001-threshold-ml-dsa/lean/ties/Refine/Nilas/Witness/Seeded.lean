import Refine.Nilas.Statement.Seeded
import Refine.Nilas.Statement.Stock
import Refine.Nilas.Witness.Host
/-!
# The game on the streams of draws can be played

Outside calls that are FIPS 204 also run on the streams, and the honest coordinator of `Witness/Host.lean` passes each step in
both forms of the game.
-/
noncomputable section
namespace Refine.Nilas.Seeded
open Aeneas Aeneas.Std Common Rust nilas Fips204.Derived
open Refine.Nilas.Code

/-- **The premise on streams can be met.** For each setting, layout and function `G`, calls that are FIPS 204 run on all streams. -/
def StreamsLive : Prop := ∀ (Y : Setting) (G : Stream) (Λ : Layout), ∃ S : Stock Y G Λ, Streams S.toOutside
/-- The moves of the game on fresh bytes as moves here, where the adversary names `v` at each Offer and Commit. -/
def naming {Y : Setting} (v : Dig) : (x : Code.Move Y) → Prog (Move Y) Move.Reply x.Reply
  | .offer p l i => call (R := Move.Reply) (.offer p l i v)
  | .commit ℓ => call (R := Move.Reply) (.commit ℓ v)
  | x => call (R := Move.Reply) (.code x)
/-- **A run through the host.** As `Code.HostRuns`, in both forms, on all streams and hidden inputs, and for each named value: both
parties reply at each step, though all four draws get the same named value. -/
def SeededRuns : Prop := ∀ row, let Y : Setting := ⟨2, row, laxApart, .MlDsa87⟩
  Y.Ok → (∃ C : Calls Y, Streams C.toOutside) ∧ ∀ (C : Calls Y) seedNamed g u (a : Rho × Mat) v c₀ c₁, Streams C.toOutside → a.1 ≠ 0 →
    c₀.1 ≠ c₁.1 → ∃ ps, [c₀, c₁].mapM (@enrol (C.X (C.O g a)) Y.ids) = some ps ∧
      ∀ r ∈ (Common.fixed g (((honest Y (a, ps.map Party.key)).via (naming v)).serve (host seedNamed C.X (C.O g a) u)
        ⟨⟨ps, [], fun _ => none, 0, [], false, []⟩, []⟩)).support,
        (∀ x ∈ r.1.1, ∃ y, x = some (.Ok y)) ∧ r.2.code.broke = false ∧ r.2.code.log.length = 2 ∧
        ∃ kept coins share nonces, r.1.2 = some (kept, [coins], [(share, nonces)]) ∧ (nonces 0).isSome ∧ nonces 1 = none
/-- **The game can be won.** With identity keys that bind nothing, a forger with three calls of `H` wins for sure, in both forms.
All calls return, and the verifier passes the forgery. -/
def SeededWin : Prop := ∀ (T : ℕ) row seedNamed, let Y : Setting := ⟨T, row, lax, .MlDsa87⟩
  2 ≤ T → T ≤ 128 → ∃ (C : Calls Y) (A : Adversary Y), Streams C.toOutside ∧ Moves A 0 0 1 ∧ (∀ i, (A i).Calls Move.isOracle 3) ∧
    chance seedNamed C.toOutside 1 A = 1 ∧ ∀ g u a, (∀ c, (@enrol (C.X (C.O g a)) Y.ids c).isSome) ∧ ∀ keys s,
      ∀ r ∈ (Common.fixed g ((A (a, keys)).serve (host seedNamed C.X (C.O g a) u) s)).support,
        r.2 = s ∧ ∃ v, @verdict (C.X (C.O g a)) r.1 = some (some v)
end Refine.Nilas.Seeded
