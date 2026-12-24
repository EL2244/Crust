import Ml87.Nilas.Statement.Bound
import Ml87.ShortLived.Statement.Quantum
-- A copy of `Nilas.Statement.Quantum` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # Nilas against quantum adversaries

A quantum adversary calls `H` and the protocol's hash in superposition, and its other moves are classical. `BoundQuantum` is
the claim of `BoundRules` at such an adversary's classical shadow. `Solvers` says that the game answers a call of an oracle
by that one call, and that each reduction of the claim is a quantum program around the adversary, in the sense of
`Common.Hop.Reduction`. So the advantages in the claim are those of quantum programs: against the identity keys with classical
calls of the signing oracle, and against ML-DSA-87's own MSIS, MLWE and SelfTargetMSIS. Lean counts calls and no gates.
The private oracles of a reduction are uniform random functions that it keeps, and its tables are read at the called point;
their price, a function that is independent on many points (or a quantum-secure pseudorandom function) and
quantum-accessible memory, is stated in `Quantum.Statement.Built` and not counted here. -/
noncomputable section
namespace Nilas
open Common ShortLived
variable (P : Params) (I : SigScheme Bytes fun _ => Out)

variable {P I} in
/-- The adversary with its list of signatures cut to the first `w`. -/
def cut (w : ℕ) (𝒜 : Adversary P I) : Adversary P I := fun i => (fun o => { o with sigs := o.sigs.take w }) <$> 𝒜 i
/-- The types of the answers of private oracles. -/
def kinds : List Type := [Out, Dig, Fin 128 → ZMod 512, Vec 8 Fq, Pad P.b, Dig × Vec 8 Fq, Dig × Pad P.b]
/-- The reduction `F` is the run of a layer with the private oracles `ν`, which are uniform on these types. It answers a call of
an oracle by `route`, from data that meet `fits`, with at most `k` calls, and makes at most `n (qS + 2)` further calls in all, of its private oracles or marked by `o'`,
if the adversary makes at most `qS` other moves. Around an adversary with `q` quantum calls in `d` layers it is a quantum program
with `q` and `d`. It is also an algorithm of the usual model, in which each slot adds one answer, with `2 k q` calls in `2 k d`
layers, or with `c q` and `c d` if the adversary is itself of that model and its answers are coded by type. -/
def Solves {I' Q' α' T Z : Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (o' : Q' → Bool)
    (F : Adversary P I → I' → Prog Q' R' α') (fits : T → Prop)
    (route : T → (x : Point I.PK P.b) → Prog (Q' ⊕ Z) (Two R' V) x.Ans) (k n c : ℕ) : Prop :=
  ∃ (σ : Type) (first host last : _) (data : σ → T) (ans : _), (∀ x s, host (.point x) s = (·, s) <$> route (data s) x) ∧
    Hop.Reduction (⟨σ, Z, V, ν, first, host, last⟩ :
      Layer ((Rho × Mat) × List I.PK) (Move.Reply (P := P) (I := I)) (Output I) I' R' α') Move.isOracle o' F data fits ans (kinds P) k n c
/-- The tables of the lattice reductions: the cells written at shown openings, and the points of `H` that were set. -/
abbrev Tables := ((Dig × ℕ × Seed → Option (Dig × Vec 8 Fq)) × (Dig × ℕ × Seed → Option (Dig × Pad P.b))) × (Bytes → Option Out)
/-- At most `U (cap + 1)` cells are written, one for each shown opening of a run, and at most `cap` points are set. -/
def Small (U : ℕ) (t : Tables P) : Prop :=
  {x | t.1.1 x ≠ none}.encard + {x | t.1.2 x ≠ none}.encard ≤ (U * (P.cap + 1) : ℕ) ∧ {x | t.2 x ≠ none}.encard ≤ P.cap
/-- How the solvers of MLWE and SelfTargetMSIS answer a call: from a set point or a written cell, else by `H` or by the private
functions of `toCore`. -/
def fromTables (t : Tables P) (x : Point I.PK P.b) :
    Prog (Bytes ⊕ Priv I.PK P.b ⊕ Empty) (Two (fun _ => Out) (Two Priv.Ans Nothing)) x.Ans :=
  let R := Two (fun _ : Bytes => Out) (Two (Priv.Ans (IK := I.PK) (b := P.b)) Nothing)
  let priv (z : Priv I.PK P.b) := call (R := R) (.inr (.inl z))
  match x with
  | .h y => (t.2 y).elim (call (R := R) (.inl y)) pure
  | .list L => priv (.list L)
  | .share h i op => (t.1.1 (h, i, op)).elim
      (do let dg ← priv (.shareDig h i op); let pd ← priv (.sharePad h i dg); pure (dg, pd)) pure
  | .key h S ds salt terms => priv (.key h S ds salt terms)
  | .turn kid => priv (.turn kid)
  | .nonce kid i op => (t.1.2 (kid, i, op)).elim
      (do let dg ← priv (.nonceDig kid i op); let pd ← priv (.noncePad kid i dg); pure (dg, pd)) pure
  | .spin kid mu salt ds => priv (.spin kid mu salt ds)
/-- A bound on a reduction's calls of oracles for one move of the adversary, before those of the one-signer reductions. The
counts of the usual model in `Solvers` (one call a slot, three for the lattice solvers) hold for an adversary of the usual
model whose answers are coded by type; for the adversaries of `BoundQuantum` the general circuit takes two and four. -/
def perMove (n qI : ℕ) : ℕ := 3 * P.T + 11 + (n + 2) * qI
/-- The game answers a call of an oracle by that one call. The cuts change nothing for an adversary that outputs at most
`w` signatures. The forger of an identity key and the solver of MSIS keep no table, and the solvers of MLWE and
SelfTargetMSIS keep the cells of the runs and the set points. -/
def Solvers : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (n U w qI : ℕ),
  Bounded I qI →
  (∀ a keys, Law.Pointwise Move.isOracle (fun _ => true) 1 fun x g => (host P I a x g).via (signing P I keys)) ∧
  (∀ 𝒜 : Adversary P I, (∀ i, Leaves (fun o => o.sigs.length ≤ w) (𝒜 i)) →
    cut w 𝒜 = 𝒜 ∧ ∀ u, ShortLived.cut w (toCore P I n U u 𝒜) = toCore P I n U u 𝒜) ∧
  (∀ p, Solves P I Point.law Sum.isLeft (toEuf P I n p) (fun _ : Unit => True) (fun _ x => byOracle P I p [] (.inl x))
    1 (perMove P n qI) 1) ∧
  Solves P I Point.law (fun _ : Bytes => true) (fun 𝒜 => toMsis P I n (cut w 𝒜)) (fun _ : Unit => True)
    (fun _ x => plainly P I [] (.inl x)) 1 (perMove P n qI + 3 * w) 1 ∧
  ∀ u, Solves P I (laws Priv.law fun e => e.elim) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 8 Fq) => toKey W (ShortLived.cut w (toCore P I n U u 𝒜)) i.1 i.2)
      (Small P U) (fromTables P I) 2 (perMove P n qI + 2 * (P.cap + 7 * w + 2)) 3 ∧
    Solves P I (laws Priv.law fun e => e.elim) (fun _ : Bytes => true)
      (fun 𝒜 (i : (Rho × Mat) × Vec 8 Fq) => toSis W (ShortLived.cut w (toCore P I n U u 𝒜)) i.1 i.2)
      (Small P U) (fromTables P I) 2 (perMove P n qI + 2 * (P.cap + 3 * w + 2)) 3
/-- **Nilas is unforgeable against a quantum adversary** with at most `q` quantum calls of the oracles in `d` layers, `h`
classical calls, `qS` other moves, `U` Offers and `w` signatures in its output. -/
def BoundQuantum : Prop := ∀ (P : Params) (I : SigScheme Bytes fun _ => Out) [Inhabited I.Sig] (W : Widths) (eS μ : ℝ)
  (n qS U w qI q d h : ℕ) (𝒜 : Quantum.Attacker ((Rho × Mat) × List I.PK) (Move P I) Move.Reply (Output I)),
  (signer P).Fit W eS μ → Bounded I qI → Moves P I 𝒜.shadow qS U w → 𝒜.Caps Move.isOracle 1 q d h →
  chance P I n 𝒜.shadow ≤ rulesSide P I W eS μ n qS U w qI 𝒜.shadow (Rules.quantum q d h)
end Nilas
