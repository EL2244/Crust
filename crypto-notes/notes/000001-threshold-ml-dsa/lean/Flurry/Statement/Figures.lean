import Flurry.Statement.Setup
import Flurry.Statement.Rows
/-! # The bound in numbers on the rows of the specification, for classical and for quantum adversaries

SelfTargetMSIS has here the form with the standard's two calls of `H`, to which, beside MLWE, a key-only forgery of stock
ML-DSA-65 reduces (`Ladder.KeyOnlyForgery`). The step to the published form with one oracle is paid for each opened offer and outweighs the small terms below.
For classical adversaries it adds `(c + 2)²/2^384` each (`Ladder.OneOracle`): with the factor 1.63 about `2^-87.3` in all at `U = 2^40` and `2^-64.3` at
`U = 2^63`, for `c = 2^128`. For quantum ones it needs a quantum-secure permutation, passes `2^-19` at `c = 2^96` and `U = 2^40`, and is
void from `U = 2^59` on, and at `c = 2^128`. These numbers are computed. `Setup.Published` (in `Statement/Calls.lean`) joins the step to the classical bound, and no claim joins it to the quantum one. The caps are no
claim that all can be reached together: at such counts the lattice terms set the bound. -/
noncomputable section
open Common
namespace Flurry.Setup
open Classical Finset Function

/-- A solver of MLWE for the key with a given number, and one of SelfTargetMSIS. -/
abbrev KeySolver := ∀ {G : Setting}, Event G → Player G (Forgery G) → ℕ → World.rom.Distinguisher (Vec 6 Fq)
abbrev SisSolver := ∀ {G : Setting} {w : ℕ}, Player G (Strong.Many G w) → ℕ → Rho × Mat → Vec 6 Fq → World.rom.Prog World.Target
section
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} [Inhabited I.Sig] {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ}
/-- A forgery for each honest identity key (up to 128 terms), IND-CCA and a failure of the KEM for each honest pair (up to 8,128),
and MSIS if two signatures may be output, at the factor `κ`, which is 1 unless it is named. -/
def outer (S : Strings G K) (𝒜 : Adversary G I K w) (κ : ℝ := 1) : ℝ :=
  ∑ p ∈ G.Cᶜ, I.euf World.rom.env (toEuf S 𝒜 p) + ∑ x ∈ pairs G, (K.cca World.rom.env (toKem S 𝒜 x) + failure K) +
    κ * if 1 < w then World.rom.msis65 (Strong.toMsis (toIdeal S 𝒜)) else 0
/-- MLWE and SelfTargetMSIS, once for each opened offer. -/
def lattice (key : KeySolver) (sis : SisSolver) (S : Strings G K) (𝒜 : Adversary G I K w) : ℝ := ∑ τ ∈ range G.U,
  (|World.rom.mlwe65 (key Strong.Past (Strong.wrap (toIdeal S 𝒜)) τ)| + World.rom.stmsis65 (sis (toIdeal S 𝒜) τ))
end
/-- The classical bound with the named solvers and the rest `ε`. Take up to 128 parties on the rows at the larger budget, which the
specification prints, `2^128` hash calls in all (the adversary's `q` and the game's own), up to `2^64` moves, and up to `2^64` opened
offers and Reveals together. -/
def FiguresWith (key : KeySolver) (sis : SisSolver) (ε : ℝ) : Prop :=
  ∀ (N T U : ℕ) (C : Finset (Fin N)), #C < T → T ≤ N → N ≤ 128 → let G := Rows.setting true N T U C
  ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
  S.Apart → Bounded I K qI → ∀ (w q qS qD v : ℕ) (𝒜 : Adversary G I K w), Moves 𝒜 qS qD v →
  (∀ i, Law.Calls Move.isHash (𝒜 i) q) → q + mine G (2 * qS) + 7 * w + 2 * (qI + 1) * N ^ 2 * (qS + 2) ≤ 2 ^ 128 →
  qS ≤ 2 ^ 64 → qD ≤ 2 ^ 64 → U + v ≤ 2 ^ 64 → chance S 𝒜 ≤ outer S 𝒜 + 1.63 * lattice key sis S 𝒜 + ε
/-- **The bound in numbers,** for classical adversaries under static corruption. Beside the identity keys, the KEM and MSIS, a win
costs ML-DSA-65's own MLWE and SelfTargetMSIS once for each of the `U` opened offers, at a factor 1.63, which loses
`log₂ U + 0.7` bits, and `1.01 · 2^-127`, which is mostly the search for a pair key and for a secret of the KEM, each of 256 bits. The limits of the game are listed in
`Setup`, and those on the cost of the reductions in `Ideal`. -/
def Figures : Prop := FiguresWith (toKey 25 6) Strong.toSis (1.01 / 2 ^ 127)
/-- The quantum bound with the named solvers and the rest `ε`, on the same rows, for `q` hash calls in superposition in `d` layers and
`h` classical ones. Here `c` bounds all hash calls, the game's own included. -/
def QuantumFiguresWith (key : KeySolver) (sis : SisSolver) (ε : ℝ) : Prop :=
  ∀ (N T U : ℕ) (C : Finset (Fin N)), #C < T → T ≤ N → N ≤ 128 → let G := Rows.setting true N T U C
  ∀ (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey) (S : Strings G K) qI,
  S.Apart → Bounded I K qI → ∀ (w q d h qS qD v c : ℕ) (𝒜 : Quantum.Attacker _ (Move G I K) Move.Reply (Output G I w)),
  𝒜.Caps Move.isHash 1 q d h → Moves 𝒜.shadow qS qD v → q + h + (mine G (2 * qS) + 7 * w + 2 * (qI + 1) * N ^ 2 * (qS + 2)) ≤ c →
  d ≤ q → c ≤ 2 ^ 256 → qS ≤ 2 ^ 64 → qD ≤ 2 ^ 64 → U + v ≤ 2 ^ 64 →
  chance S 𝒜.shadow ≤ outer S 𝒜.shadow 1.01 + 1.64 * lattice key sis S 𝒜.shadow + c ^ 3 / 2 ^ 506 + (d + 1) * c / 2 ^ 245 + ε
/-- **The bound in numbers for quantum adversaries,** under static corruption. The factor is 1.64 on MLWE and SelfTargetMSIS and 1.01 on MSIS. The term
`c³/2^506` is for collisions of 64-byte digests and for the pads, and `(d + 1) c/2^245` for the search for a pair key or a secret of the KEM, each of 256 bits.
The last three terms come to about `2^-109` at `c = 2^96` and `2^-77` at `c = 2^128` for `d = 2^40`, and to `2^-85` and `2^-53` for
`d = 2^64`. They pass 1 from `c = 2^169` on, and from `c = 2^123` on if the depth has no bound. By estimate, a search among challenges puts each SelfTargetMSIS term near `d c / 2^225`, so the sum passes 1 once `U d c` nears `2^225`, at `c = 2^128` from about `2^57` offers for `d = 2^40` and `2^33` for `d = 2^64`. At the estimated price of MLWE with a quantum sieve (`security/margins.md`) its terms pass 1 from `2^42` offers. The game and the reductions run
the adversary's classical shadow, and `Solvers` says that the reductions are then quantum programs. Two prices of these programs
are in no bound: their private oracles need a quantum-secure pseudorandom function (or about `c²` products), and their tables of
up to `2^65` entries need quantum-accessible memory (or a scan at each call, `2^65 c` steps). -/
def QuantumFigures : Prop := QuantumFiguresWith (toKey 25 6) Strong.toSis (1 / 2 ^ 155)
end Flurry.Setup
