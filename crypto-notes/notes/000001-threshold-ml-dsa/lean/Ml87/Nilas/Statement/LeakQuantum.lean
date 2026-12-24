import Ml87.Nilas.Statement.Leak
import Ml87.Nilas.Statement.Quantum
import Ml87.Nilas.Statement.Rows
-- A copy of `Nilas.Statement.LeakQuantum` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # The game with Leak against quantum adversaries, and at the rows

The claims of `Nilas.Statement.Quantum` and of `Nilas.Statement.Rows` for the game of
`Nilas.Statement.Leak`. The prices and limits that those files state hold here too. -/
noncomputable section
namespace Nilas.Leak
open Common ShortLived
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

variable {P I} in
/-- The adversary with its list of signatures cut to the first `w`. -/
def cut (w : ℕ) (𝒜 : Adversary P I) : Adversary P I := fun i => (fun o => { o with sigs := o.sigs.take w }) <$> 𝒜 i
/-- `Nilas.Solves` for adversaries of this game. -/
def Solves {I' Q' α' T Z : Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (o' : Q' → Bool)
    (F : Adversary P I → I' → Prog Q' R' α') (fits : T → Prop)
    (route : T → (x : Point I.PK P.b) → Prog (Q' ⊕ Z) (Two R' V) x.Ans) (k n c : ℕ) : Prop :=
  ∃ (σ : Type) (first host last : _) (data : σ → T) (ans : _), (∀ x s, host (.inl (.point x)) s = (·, s) <$> route (data s) x) ∧
    Hop.Reduction (⟨σ, Z, V, ν, first, host, last⟩ : Layer ((Rho × Mat) × List I.PK) (Reply P I) (Output I) I' R' α')
      Call.isOracle o' F data fits ans (kinds P) k n c
/-- A bound on a lattice solver's classical calls of oracles for one move. It is loose: it charges each move for `U + n + 2`
moves below, where one corruption makes at most `U` and the first step `n`, while a whole run makes at most `2 qS + n`. The certified count is this
bound times `qS + 2`, beside two calls for each classical call of the adversary. It is above `2^100` at `U = qS = 2^40` with `2^10` identity keys
of ML-DSA-87 whose signer makes up to 814 passes, where `Nilas.Solvers` certifies under `2^61`. -/
def perMoveL (n U qI k : ℕ) : ℕ := 2 * (P.T + 5 + qI) + (U + n + 2) * (perMove P n qI + 2 * k)
/-- `Nilas.Solvers` for the reductions of this game, with the same routines, tables and counts of quantum calls. -/
def Solvers : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (n U w qI : ℕ),
  Bounded I qI →
  (∀ a keys, Law.Pointwise Call.isOracle (fun _ => true) 1 fun x g => (host P I a x g).via (signing P I keys)) ∧
  (∀ 𝒜 : Adversary P I, (∀ i, Leaves (fun o => o.sigs.length ≤ w) (𝒜 i)) →
    cut w 𝒜 = 𝒜 ∧ ∀ u, ShortLived.cut w (toCore P I n U u 𝒜) = toCore P I n U u 𝒜) ∧
  (∀ p, Solves P I Point.law Sum.isLeft (toEuf P I n p) (fun _ : Unit => True) (fun _ x => byOracle P I p [] (.inl x))
    1 (perMove P n qI) 1) ∧
  Solves P I Point.law (fun _ : Bytes => true) (fun 𝒜 => toMsis P I n (cut w 𝒜)) (fun _ : Unit => True)
    (fun _ x => plainly P I [] (.inl x)) 1 (perMove P n qI + 3 * w) 1 ∧
  ∀ u, Solves P I (laws (V₀ := Nothing) (fun e => e.elim) (laws Priv.law fun e => e.elim)) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 8 Fq) => toKey W (ShortLived.cut w (toCore P I n U u 𝒜)) i.1 i.2)
      (fun t : Unit × Tables P => Small P U t.2) (fun t x => right (fromTables P I t.2 x)) 2
      (perMoveL P n U qI (P.cap + 7 * w + 2)) 3 ∧
    Solves P I (laws (V₀ := Nothing) (fun e => e.elim) (laws Priv.law fun e => e.elim)) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 8 Fq) => toSis W (ShortLived.cut w (toCore P I n U u 𝒜)) i.1 i.2)
      (fun t : Unit × Tables P => Small P U t.2) (fun t x => right (fromTables P I t.2 x)) 2
      (perMoveL P n U qI (P.cap + 3 * w + 2)) 3
/-- **Against a quantum adversary** with at most `q` quantum calls of the oracles in `d` layers and `h` classical calls. Its
other moves, Leaks among them, are classical. -/
def BoundQuantum : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
  (n qS U w qI q d h : ℕ) (𝒜 : Quantum.Attacker ((Rho × Mat) × List I.PK) (Call P I) (Reply P I) (Output I)),
  (signer P).Fit W eS μ → Bounded I qI → Moves P I 𝒜.shadow qS U w → 𝒜.Caps Call.isOracle 1 q d h →
  chance P I n 𝒜.shadow ≤ rulesSide P I W eS μ n qS U w qI 𝒜.shadow (Rules.quantum q d h)
/-- MLWE and SelfTargetMSIS, once for each Offer. -/
def lattice (w : Row) (T L n U : ℕ) (𝒜 : Adversary (rowParams w T) (stock L)) : ℝ :=
  ∑ u ∈ Finset.range U, (max 0 (World.rom.mlwe87 (toKey w.widths (toCore _ _ n U u 𝒜))) +
    World.rom.stmsis87 (toSis w.widths (toCore _ _ n U u 𝒜)))
/-- **At the rows**, with ML-DSA-87 identity keys, against classical adversaries: the figures of `Nilas.AtRows`. -/
def AtRows : Prop := ∀ w ∈ rows, ∀ (T L n q qS U m : ℕ) (𝒜 : Adversary (rowParams w T) (stock L)),
  Moves _ _ 𝒜 qS U m → (∀ i, (𝒜 i).Calls Call.isOracle q) →
  calls (rowParams w T) n (q + extra (rowParams w T) qS (2 * L + 4)) (2 * qS + n) m (2 * L + 4) ≤ 2 ^ 128 → U ≤ 2 ^ 40 →
  chance _ _ n 𝒜 ≤ outside _ _ n m 𝒜 + 1.004 * lattice w T L n U 𝒜 + 1 / 2 ^ 203
/-- **At the rows against quantum adversaries**: the figures of `Nilas.AtRowsQuantum`, where `N` also bounds the calls of `spread`. -/
def AtRowsQuantum : Prop := ∀ w ∈ rows, ∀ (T L n q d h qS U m N : ℕ)
  (𝒜 : Quantum.Attacker ((Rho × Mat) × List (stock L).PK) (Call (rowParams w T) (stock L)) (Reply _ _) (Output (stock L))),
  𝒜.Caps Call.isOracle 1 q d h → Moves _ _ 𝒜.shadow qS U m →
  q + h + (own (rowParams w T) n (2 * qS + n) m (2 * L + 4) + extra (rowParams w T) qS (2 * L + 4)) ≤ N → d ≤ q → U ≤ N →
  N ≤ 2 ^ 256 → chance _ _ n 𝒜.shadow ≤ outside _ _ n m 𝒜.shadow + 1.006 * lattice w T L n U 𝒜.shadow +
    N ^ 3 / 2 ^ 506 + U * (d + 1) * N / 2 ^ 359
end Nilas.Leak
