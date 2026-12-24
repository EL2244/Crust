import Flurry.Statement.Setup
import Common.Hops.Statement.Reduction
/-! # The reductions around a quantum adversary

`Setup.Adversaries` bounds a quantum adversary's success by the advantages of reductions that run its classical shadow.
`Solvers` says that each of them is a quantum program around the adversary, in the sense of `Common.Hop.Reduction`: it runs
the adversary once, answers a call of a hash with no draw and no change of state, and makes a counted number of calls
in all for its other steps. So the advantages are those of quantum programs: against the identity keys and the KEM with classical
calls of the signing and decapsulation oracles, and against ML-DSA-65's own MSIS, MLWE and SelfTargetMSIS. Lean counts calls
and no gates. The private oracles of a reduction are uniform random functions that it keeps, and its tables, whose size `Grows` bounds, are read
at the called point. Their price is stated in `Quantum.Statement.Built` and is not counted here. The solver `toKey` keeps a
distribution on its classical side (`Machine.toMlwe`), and `GridGame` has the form that draws integers and keeps one vector.
`Figures` gives the numbers. -/
noncomputable section
open Common
namespace Flurry.Setup
open Strong
variable {G : Setting} {I : SigScheme Bytes fun _ => Out} {K : Kem Bytes (fun _ => Out) PairKey} {w : ℕ}

/-- The types of the answers of private oracles: a commitment's digest with its pad, a pad read by its digest, a digest (of an
opening, a key or a request), a dealing or mask, a tag, and a row of rotations. -/
def kinds (G : Setting) : List Type := [Dig × Cover, Cover, Dig, Share, Tag, Fin G.N → ZMod 512]
/-- The layers that run an adversary of the game. -/
abbrev Runner (G : Setting) (I : SigScheme Bytes fun _ => Out) (K : Kem Bytes (fun _ => Out) PairKey) (w : ℕ) (I' : Type) {Q' : Type}
    (R' : Q' → Type) (α' : Type) :=
  Layer ((Rho × Mat) × (Party G → I.PK) × (Party G → K.EK)) (Move.Reply (G := G) (I := I) (K := K)) (Output G I w) I' R' α'
/-- After the first step and `N` moves that are no hash calls, the size is at most `2 N` on every path. The program `𝒜` may be any
part of an adversary's run from its start, so the bound holds at each time. -/
def Grows {I' Q' α' : Type} {R' : Q' → Type} (L : Runner G I K w I' R' α') (size : L.σ → ℕ∞) : Prop :=
  ∀ (β : Type) (𝒜 : _ → Prog (Move G I K) Move.Reply β) (N : ℕ), (∀ i, (𝒜 i).Calls (!·.isHash) N) →
    ∀ i, Leaves (fun r => size r.2 ≤ 2 * N) (L.first i >>= fun y => (𝒜 y.1).serve L.host y.2)
/-- The reduction `F` is the run of a layer whose private oracles are uniform on these types. It answers a call of a hash from
its data by at most `k` calls, and makes at most `n (N + 2)` further calls in all, of its private oracles or marked by `o'`, around an adversary with at most `N` other
moves. After `N` such moves the `size` of the data is at most `2 N`, and data that are the `same` at a called point give one
answer, so the size bounds the points of each oracle at which the data act. Around an adversary with `q` quantum calls in `d` layers it is a quantum program with `q` and `d`, and an
algorithm of the usual model with `2 k q` calls in `2 k d` layers. -/
def Solves {I' Q' α' T : Type} {R' : Q' → Type} (o' : Q' → Bool) (F : Adversary G I K w → I' → Prog Q' R' α') (size : T → ℕ∞)
    (same : Move G I K → T → T → Prop) (k n : ℕ) : Prop :=
  ∃ (L : Runner G I K w I' R' α') (data : L.σ → T) (ans : _),
    Hop.Reduction L Move.isHash o' F data (size · < ⊤) ans (kinds G) k n (2 * k) ∧ (Grows L fun s => size (data s)) ∧
    ∀ x s s', x.isHash → same x (data s) (data s') → ans (data s) x = ans (data s') x
/-- The tables of the simulator: the written cells of `G` and the set points of `H`. -/
abbrev Tables (G : Setting) := (Label G × Seed → Option (Dig × Cover)) × (Bytes → Option Out)
/-- The number of entries of the larger table. -/
def Tables.size (t : Tables G) : ℕ∞ := max {x | t.1 x ≠ none}.encard {x | t.2 x ≠ none}.encard
/-- Two pairs of tables agree at the point of a call: the cell of a commitment, or the point of `H`. Other calls read no table. -/
def Tables.Same : Move G I K → Tables G → Tables G → Prop
  | .core (.g (.commit st sd)), t, t' => t.1 (st, sd) = t'.1 (st, sd)
  | .core (.h y), t, t' => t.2 y = t'.2 y
  | _, _, _ => True
/-- **The reductions are quantum programs.** The forger of an identity key, the solver for the KEM and the solver of MSIS keep
no table. The solvers of MLWE and SelfTargetMSIS keep the simulator's two tables, each with at most `2 N` entries after `N` moves and read at the called point. -/
def Solvers : Prop := ∀ (G : Setting) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (K : Kem Bytes (fun _ => Out) PairKey)
  (S : Strings G K) (qI w : ℕ), 0 < G.N → Bounded I K qI →
  let n := 8 * (G.N + 4) * (G.N ^ 2 * (qI + 1) + 6) + 42 * w; let all := fun _ : Bytes => true; let free := fun _ : Unit => (0 : ℕ∞)
  let any := fun (_ : Move G I K) (_ _ : Unit) => True
  (∀ p, Solves Sum.isLeft (toEuf (I := I) (w := w) S · p) free any 1 n) ∧ (∀ x, Solves Sum.isLeft (toKem (I := I) (w := w) S · x) free any 1 n) ∧
  Solves all (fun 𝒜 => toMsis (toIdeal (I := I) (w := w) S 𝒜)) free any 1 n ∧ ∀ τ,
    Solves all (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toNonce Past (wrap (toIdeal (I := I) (w := w) S 𝒜)) τ i.1 i.2)
      Tables.size Tables.Same 2 n ∧
    (∀ a1 a2, Solves all (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => toKey a1 a2 Past (wrap (toIdeal (I := I) (w := w) S 𝒜)) τ i.1 i.2)
      Tables.size Tables.Same 2 n) ∧
    Solves all (fun 𝒜 (i : (Rho × Mat) × Vec 6 Fq) => Strong.toSis (toIdeal (I := I) (w := w) S 𝒜) τ i.1 i.2)
      Tables.size Tables.Same 2 n
end Flurry.Setup
