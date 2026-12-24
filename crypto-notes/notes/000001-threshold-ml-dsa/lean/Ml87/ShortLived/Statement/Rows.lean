import Ml87.ShortLived.Draw
import Ml87.ShortLived.Statement.Bound
import Ml87.ShortLived.Statement.Rounded
-- A copy of `ShortLived.Statement.Rows` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The parameter rows of the specification

A row fixes the weights of the sampler for the two parts of a share and of a nonce, the bits `b` of a nonce's commitment,
the budget `B`, the most sessions `cap = floor(B/60)` and the radius of steering. `RowsFit` says that each row meets the
premises of the one-signer bound, and gives the factors of that bound as numbers. -/
noncomputable section
namespace ShortLived
open Common

/-- The row for thresholds up to `tMax`. -/
structure Row where (tMax : ℕ) (s1 s2 y1 y2 : List ℕ) (b B cap : ℕ) (R : ℤ)
def rows : List Row := [
  ⟨3, [1, 3], [1, 2], [1, 7, 49, 246], [1, 7, 49, 154], 9, 237800, 3963, 48923⟩,
  ⟨9, [1, 3], [1, 2], [1, 7, 49, 246], [1, 7, 49, 154], 10, 237800, 3963, 49466⟩,
  ⟨17, [1, 3], [1, 2], [1, 7, 49, 246], [1, 7, 49, 154], 11, 237800, 3963, 49940⟩,
  ⟨33, [1, 3], [1, 2], [1, 7, 49, 156], [1, 7, 49, 93], 11, 100800, 1680, 50527⟩,
  ⟨67, [1, 3], [1, 1], [1, 7, 49, 113], [1, 7, 49, 64], 12, 57400, 956, 49889⟩,
  ⟨128, [1, 3], [1, 1], [1, 7, 49, 66], [1, 7, 49, 21], 12, 25400, 423, 50535⟩]
/-- The distribution of a share, and of a nonce. -/
def Row.share (w : Row) : PMF Pair := Draw.pair w.s1 w.s2
def Row.nonce (w : Row) : PMF Pair := Draw.pair w.y1 w.y2
/-- The signer of a row that opens at most `cap` sessions. -/
def Row.signer (w : Row) (cap : ℕ) : Signer := rounded w.share w.nonce w.B cap w.b w.R
/-- The deviations of the exact Gaussians that the row's distributions approach. -/
def Row.widths (w : Row) : Widths := ⟨Draw.spread w.s1, Draw.spread w.s2, Draw.spread w.y1, Draw.spread w.y2⟩
/-- Each row meets the premises of the bound with a sampler's excess of `2^-77` and a mass of `16/2^1000`. When the whole
budget is spent, the share keeps deviations of at least 6.5 and 4.2. Up to the row's cap, both factors of the bound are at
most 1.004. -/
def RowsFit : Prop := ∀ w ∈ rows, ∀ cap : ℕ,
  (w.signer cap).Fit w.widths (1 / 2 ^ 77) (16 / 2 ^ 1000) ∧
  6.5 ≤ Widths.post w.B w.widths.s1 w.widths.y1 ∧ 4.2 ≤ Widths.post w.B w.widths.s2 w.widths.y2 ∧
  (cap ≤ w.cap → keyFactor (w.signer cap) w.widths (1 / 2 ^ 77) ≤ 1.004 ∧ endFactor (w.signer cap) w.widths (1 / 2 ^ 77) ≤ 1.004)
/-- **The bound at the rows, against classical adversaries** with at most `2^256` calls of `H` and signatures: a forgery
against one honest signer costs ML-DSA-87's own MLWE and SelfTargetMSIS, times 1.004. The caps keep the last term
small, and not the lattice terms: a search among challenges forges with a chance of about 0.2 at `2^256` calls, by estimate. -/
def AtRows : Prop := ∀ w ∈ rows, ∀ cap ≤ w.cap, ∀ (𝒜 : Adversary (w.signer cap)) (q m : ℕ), q ≤ 2 ^ 256 → m ≤ 2 ^ 256 →
  (∀ a, (𝒜 a).Calls Move.isHash q) → (∀ a, Leaves (fun r => r.2.length ≤ m) (𝒜 a)) →
  chance (w.signer cap) 𝒜 ≤
    1.004 * (max 0 (World.rom.mlwe87 (toKey w.widths 𝒜)) + World.rom.stmsis87 (toSis w.widths 𝒜)) + 1 / 2 ^ 720
/-- **The same against quantum adversaries** with `q` calls of `H` in superposition, in `d` layers, and `h` classical calls.
The game and the reductions run the adversary's classical shadow, the program with its distribution of moves. That each
reduction is then a quantum program is `ShortLived.Solvers`. By estimate, a search among challenges puts the SelfTargetMSIS term
near `d q / 2^257`, so the claim says nothing once `d q` nears `2^257`. -/
def AtRowsQuantum : Prop := ∀ w ∈ rows, ∀ cap ≤ w.cap,
  ∀ (𝒜 : Quantum.Attacker (Rho × Mat) (Move (Pad w.b) (Mat × Pad w.b)) Move.Reply (Bytes × List Sig)) (q d h m : ℕ),
  q ≤ 2 ^ 256 → h ≤ 2 ^ 256 → m ≤ 2 ^ 256 → 𝒜.Caps Move.isHash 1 q d h →
  (∀ a, Leaves (fun r => r.2.length ≤ m) (𝒜.shadow a)) →
  chance (w.signer cap) 𝒜.shadow ≤ 1.004 * (max 0 (World.rom.mlwe87 (toKey (S := w.signer cap) w.widths 𝒜.shadow)) +
    World.rom.stmsis87 (toSis (S := w.signer cap) w.widths 𝒜.shadow)) + 1 / 2 ^ 360
end ShortLived
