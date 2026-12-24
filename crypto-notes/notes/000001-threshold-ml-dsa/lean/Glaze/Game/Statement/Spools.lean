import Glaze.Game.Statement.Streams

/-! # The stream of Pool1 as a tape

In `Statement/Streams` the call for Pool1 names the number of blocks, since its answer holds the values in order. The code reads one stream,
whatever this number is. Here the call names seed, pool and party alone, and its answer is a tape of any form, such as the first bytes of the
stream. A reader turns the tape into the values for B blocks and may draw more. `Spool.Fair` asks that it gives the values of
`Statement/Streams` on a fresh tape, for each B. All other steps, idealizations and limits are those of `Statement/Streams`. The typed
oracle of Pool1 stays in the game, and no signer calls it. No claim bounds how often the reader draws. On a tape of a fixed number of
bytes a fair reader must draw past some B. The tie to code lets the tape hold the values for B below 2^16. -/
noncomputable section
namespace Glaze.Game.Spools
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine Streams
variable {Γ : Setting} {P : Routine Γ.ρ Γ.R} (N : Tapes P.draws)

/-- How Pool1 reads its stream. -/
structure Spool (Γ : Setting) where
  (Tape : Type) (law : PMF Tape)
  read : (B : ℕ) → Tape → PMF ((Fin (B * Γ.ρ.K) → Fixing) × (Fin B → B32) × (Fin (B * Γ.ρ.K) → B24) × (Fin 2 → B32))
variable (W : Spool Γ)
def Spool.Fair : Prop := ∀ seed id i B, W.law.bind (W.read B) = Streams.law N (.pool seed id i B)
/-- The oracles on streams, and seed, pool and party for the tape. -/
abbrev Point (Γ : Setting) := ((Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ) ⊕ B32 × B32 × Party Γ.ρ
abbrev Hashes₆ : Point Γ → Type := Two (Hashes₅ N) fun _ => W.Tape
abbrev Calls₆ := Prog (Point Γ ⊕ Ask₃ Γ) (Two (Hashes₆ N W) fun x => x.1.Ans)
def raised₆ {α : Type} (p : Calls₅ N α) : Calls₆ N W α := p.via fun
  | .inl y => call (R := Two (Hashes₆ N W) fun x : Ask₃ Γ => x.1.Ans) (.inl (.inl y))
  | .inr y => call (R := Two (Hashes₆ N W) fun x : Ask₃ Γ => x.1.Ans) (.inr y)
/-- The call of a step on its stream. -/
def supply (i : Party Γ.ρ) (seed : B32) : Command (types Γ) ⊕ In₂ Γ → Calls₆ N W (Supply N)
  | .inr (.pool1 id _ B) => do
    let tape ← call (R := Two (Hashes₆ N W) fun x : Ask₃ Γ => x.1.Ans) (.inl (.inr (seed, id, i)))
    (fun x => { fixing := along x.1, seeds := along x.2.1, salts := along x.2.2.1, secrets := along x.2.2.2 }) <$> sample (W.read B tape)
  | x => raised₆ N W (Streams.supply N i seed x)
abbrev scheme : Scheme (types Γ) (Point Γ) (Hashes₆ N W) := { P.draws.scheme with
  Coins := B32
  coins := Common.unif B32
  setup := onOracles (Streams.scheme N).setup
  step i run x seed s := if Empty₃ x then pure (((.inner .refused, none), []), s) else do
    let u ← supply N W i seed (x.map id (·.1))
    raised₆ N W ((fun r => (((r.1.1.1, r.2.2), []), (r.1.1.2, r.2.1), r.1.2)) <$>
      (Streams.step₂ u i run (x.map id (·.1)) s.1.1 s.2).serve (Streams.argue u i (x.elim (fun _ _ => none) (·.2))) (s.1.2, none))
  ideal bad c x z := sample (ideal₂ bad c x.1 z)
  verify pub k m s := onOracles ((Streams.scheme N).verify pub k m s) }
abbrev oracles : (z : Point Γ) → PMF (Hashes₆ N W z) | .inl z => Streams.oracles N z | .inr _ => W.law
/-- The caps of `model₃`. -/
def model (n : Numbers) (Qr : ℕ) : Model (scheme N W) := { Model.static fun c => c.T - 1 with
  allows w := (P.draws.model n.Qa n.Qs Qr).allows ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩ }
variable {N W}
/-- The adversary on streams, which answers calls of tapes from a table of its own. -/
def unspooled {α : Type} (A : Adversary (scheme N W) α) : Adversary (Streams.scheme N) α := fun x =>
  let move (y : Move (Streams.scheme N)) : Prog (Move (Streams.scheme N)) Move.Reply y.Reply := call y
  Prod.fst <$> (A x).serve (fun
    | .oracle (.inl y), T => (·, T) <$> move (.oracle y)
    | .oracle (.inr z), T => (T z).elim ((fun v => (v, update T z (some v))) <$> sample W.law) fun v => pure (v, T)
    | .step i run y, T => (·, T) <$> move (.step i run y)
    | .ideal c y, T => (·, T) <$> move (.ideal c y)
    | .corrupt _, T => pure (none, T)) (fun _ => none : B32 × B32 × Party Γ.ρ → Option W.Tape)
/-- **Tapes cost only the guesses of seeds.** The proof makes two steps, and each counts all calls. -/
def Fresh : Prop := ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) (N : Tapes P.draws) (W : Spool Γ) C (n : Numbers) Qr (A : Adversary (scheme N W) _),
  N.Fair → W.Fair N → (∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM) → let M := model N W n Qr
  M.adv (.random (oracles N W)) C (M.unapproved 0) A ≤ P.draws.advantage C n Qr (unstreamed (unspooled A)) + 2 * n.q / 2 ^ 256 ∧
    P.draws.Counted n (unstreamed (unspooled A))

end Glaze.Game.Spools
