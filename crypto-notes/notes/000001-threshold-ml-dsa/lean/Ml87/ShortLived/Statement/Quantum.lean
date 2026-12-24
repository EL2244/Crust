import Ml87.ShortLived.Statement.Bound
import Common.Hops.Statement.Reduction
-- A copy of `ShortLived.Statement.Quantum` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The one-signer bound against quantum adversaries

A quantum adversary calls `H` in superposition, and its other moves are classical. Its classical shadow (`Quantum`) has its
distribution in every game that answers a call of `H` by calls below, with no draw and no change of state. The game of
one signer is such a game, and so are the two reductions: they answer a call from their table of set points, or else pass
it on. `Solvers` says so, in the sense of `Common.Hop.Reduction`: around a quantum adversary each reduction has the
distribution of a quantum program with the adversary's quantum calls and layers. So the advantages in `BoundQuantum` are
those of quantum programs against ML-DSA-87's own MLWE and SelfTargetMSIS. Lean counts calls and no gates, and the table
is read at the called point. -/
noncomputable section
namespace ShortLived
open Common
variable {S : Signer} {I' α' : Type}

/-- The adversary with its list of signatures cut to the first `w`. -/
def cut (w : ℕ) (𝒜 : Adversary S) : Adversary S := fun a => (fun r => (r.1, r.2.take w)) <$> 𝒜 a
/-- A look into a table of set points, as code of a layer: the value set at `y`, or else the call of `H` at `y`. -/
def lookBelow {Z : Type} {V : Z → Type} (t : Bytes → Option Out) (y : Bytes) : Prog (Bytes ⊕ Z) (Two (fun _ => Out) V) Out :=
  (t y).elim (call (R := Two (fun _ => Out) V) (.inl y)) pure
/-- The reduction `F` is the run of a layer with no private oracle. It answers a call of `H` by a look into its table, which
then has at most `m` points. Its first step, its last step and its answers to `N` other moves make at most `n (N + 2)` calls
of `H` together. Around an adversary with `q` quantum calls in `d` layers it is a quantum program with `q` and `d`, whose
routines make one call. It is also an algorithm of the usual model, in which each slot adds one answer of `H`, with `2 q` calls
in `2 d` layers, or with `q` and `d` if the adversary is itself of that model and its answers are coded by type. -/
def Solves (F : Adversary S → I' → Prg α') (m n : ℕ) : Prop :=
  ∃ (L : Layer (Rho × Mat) (Move.Reply (X := S.X) (Off := S.Off)) (Bytes × List Sig) I' (fun _ : Bytes => Out) α')
    (table : L.σ → Bytes → Option Out) (ans : _), (∀ y s, L.host (.hash y) s = (·, s) <$> lookBelow (table s) y) ∧
    Hop.Reduction L Move.isHash (fun _ => true) F table (fun t => {x | t x ≠ none}.encard ≤ m) ans [] 1 n 1
/-- The game answers a call of `H` by that one call. The cut changes no adversary that outputs at most `w` signatures, and
both reductions of a cut adversary are solvers. -/
def Solvers : Prop := ∀ (S : Signer) (W : Widths) (w : ℕ),
  (∀ a, Law.Pointwise Move.isHash (fun _ => true) 1 (step S a)) ∧
  (∀ 𝒜 : Adversary S, (∀ a, Leaves (fun r => r.2.length ≤ w) (𝒜 a)) → cut w 𝒜 = 𝒜) ∧
  Solves (fun (𝒜 : Adversary S) (i : (Rho × Mat) × Vec 8 Fq) => toKey W (cut w 𝒜) i.1 i.2) S.cap (S.cap + 7 * w + 2) ∧
  Solves (fun (𝒜 : Adversary S) (i : (Rho × Mat) × Vec 8 Fq) => toSis W (cut w 𝒜) i.1 i.2) S.cap (S.cap + 3 * w + 2)
/-- **The one-signer bound against a quantum adversary** with at most `q` quantum calls of `H` in `d` layers, `h` classical
calls and `w` signatures in its output. With `s = q + h + 4 cap + 8 w + 4`, the first term is at most
`√(s cap μ) + 2 s cap μ`. -/
def BoundQuantum : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ →
  ∀ (𝒜 : Quantum.Attacker (Rho × Mat) (Move S.X S.Off) Move.Reply (Bytes × List Sig)) (q d h w : ℕ),
  𝒜.Caps Move.isHash 1 q d h → (∀ a, Leaves (fun r => r.2.length ≤ w) (𝒜.shadow a)) →
  chance S 𝒜.shadow ≤ (Rules.quantum q d h).set 1 (4 * S.cap + 8 * w + 4) S.cap (S.cap * μ) +
    keyFactor S W eS * World.rom.mlwe87 (toKey W 𝒜.shadow) + endFactor S W eS * World.rom.stmsis87 (toSis W 𝒜.shadow)
end ShortLived
