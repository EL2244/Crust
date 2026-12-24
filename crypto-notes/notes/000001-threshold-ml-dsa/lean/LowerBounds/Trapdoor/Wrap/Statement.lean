import LowerBounds.Trapdoor.Middle.Statement
/-! # A wrap with a short record of its oracle keeps its child

A *wrap* is one outer proof over one inner proof: the outer prover reads the inner statement and proof, and only it
calls the random oracle. Security proofs of wraps read the inner proof from the outer prover's oracle calls. This file
asks what a proof can gain if its reductions keep no full record of those calls: all that they remember of the calls
fits a register of bounded size. A reduction that answers from a function fixed before the attacker runs, and notes a few
bits on the side, is of this kind. Such reductions matter against quantum attackers, where a record of the calls costs
gates. All programs here are classical. A reduction that serves quantum attackers must serve the classical one below too,
so the bound binds it if what it keeps of the calls is classical and fits the register. For a reduction to a further game
that keeps quantum state the step is the same, outside this model: the attacker is classical and runs once, so a holder of the planted key plays it exactly, and
the reduction wins as an efficient quantum program does.

The answer comes from the change to the inner argument of the middle-layer bound (`Middle.Arg.changed`): its verifier
also accepts a salt with a signature on the statement and the salt. An attacker that finds the secret key by search
invents a child that names the victim, signs it with a fresh salt, and proves the outer level honestly. A reduction that
wins the inner game with its help must name the salt, which reaches it only through the outer proof and the register.

* `GamesClaim`. Beside that attacker such a reduction wins the inner game only by breaking the old argument,
  forging with one request, or guessing the salt from the outer proof and the register. Any reduction wins a further
  game exactly as an efficient program does.
* `BoundClaim`. So a black-box proof with loss `J` that holds for every inner argument needs
  `card Salt ≤ 2 J (card Out + 1) card Reg`.
* `BitsClaim`. For inner proofs of `l` bits, a register of `L₀` bits and outer proofs (with their statements) of at
  most `b` bits, that is `b ≥ l - 26,472 - L₀ - log₂ J - 2`: the wrap keeps its child, less one ML-DSA-65 signature
  and the register.

The class is that of the middle-layer bound: the outer level takes any accepted child, a child can be invented
(`Levels.Takes`), and the proof must serve every sound inner argument. Only the reduction to the inner argument's
soundness must have a short record. Proofs in which that reduction keeps a full record, and reductions that rewind,
set the attacker's coins, read its code or make the inner parameters themselves, are outside. (The remark on
rewinding in `proofs/lower-bounds/trapdoor.md`, section 7.3, is for coins that are drawn once and hidden from the reduction.) A register of
qubits that may be entangled with the rest of the reduction is not modelled. The claims hold for any signature scheme,
and `LowerBounds.Trapdoor.Mldsa.Statement` gives the instance at ML-DSA-65. `Room` takes the layout of a salt and a signature
as given, and `Signs` binds every key and message, which for a fixed SHAKE is the heuristic that a call seldom gives up.
`BitsClaim` is the arithmetic on the conclusion of `BoundClaim`. The bound is on proofs of security and breaks no
scheme. Running time is not modelled: each reduction is written out and runs the given programs once. -/
noncomputable section
namespace LowerBounds.Trapdoor.Wrap
open Classical Function Common LowerBounds.Trapdoor.Middle
open scoped ENNReal

/-! ## A wrap -/

/-- The two levels of a wrap over the inner argument `W`. The public data `P` hold the victim's public key and message, and no
signature or secret of the victim. -/
structure Levels {X P : Type} (W : Arg X) where
  /-- The outer proof's oracle, and what answers it in the real game. -/
  Q : Type
  A : Q → Type
  oracle : Env Q A
  setup : W.Par → Prog Q A P
  /-- An inner statement that names the victim, made from public data alone. -/
  invent : P → X
  /-- The outer prover reads the inner statement and proof. `Out` holds the outer proof with its statement, apart from
  the parameters and public data, which the verifier reads. -/
  Out : Type
  outer : W.Par → P → X → W.Pf → Prog Q A Out
  /-- The outer verifier, for a proof that names the victim; `none` stands for no proof. -/
  verify : W.Par → P → Option Out → Prog Q A Prop

namespace Levels
variable {X P : Type} {W : Arg X} (S : Levels (P := P) W)
/-- An attacker sees the parameters and the public data, and calls the oracle. -/
abbrev Attacker := W.Par → P → Prog S.Q S.A (Option S.Out)
/-- The chance that the attacker's outer proof is accepted, which is a forgery. -/
def forges (B : S.Attacker) : ℝ := S.oracle.Pr do
  let p ← sample W.gen
  let pp ← S.setup p
  S.verify p pp (← B p pp)
/-- Runs the outer prover on an inner proof of the invented statement, if there is one. -/
def send (p : W.Par) (pp : P) : Option W.Pf → Prog S.Q S.A (Option S.Out)
  | some π => some <$> S.outer p pp (S.invent pp) π
  | none => pure none
/-- **The outer level takes an invented child.** For all parameters of the inner argument, honest or not, and after an honest set-up, if a proof of the invented statement is
accepted, the outer proof over it is accepted but for `δ`. -/
def Takes (δ : ℝ) : Prop := ∀ p, ∀ o ∈ S.oracle.start.support, ∀ r ∈ (lawWith S.oracle.answer (S.setup p) o).support,
  ∀ π, W.accepts p (S.invent r.1) π →
    1 - δ ≤ (((lawWith S.oracle.answer (S.send p r.1 (some π) >>= S.verify p r.1) r.2).map Prod.fst) True).toReal
end Levels

/-! ## Reductions with a short record -/

/-- A straight-line, black-box reduction with a short record of the oracle's calls. It gets the honest parameters, makes
the public data and a state `Base` of any size (a table of answers or a hash function, say), and may call a challenger
(`C`, `R`). While the attacker runs, `Base` stays as it is: each answer may read it, the call and a register of type
`Reg`, may use fresh coins, and may change the register alone. The reduction then sees the attacker's output once and
returns a value of `T`. -/
structure ShortRecord {X P : Type} {W : Arg X} (S : Levels (P := P) W) (Reg C : Type) (R : C → Type) (T : Type) where
  Base : Type
  start : W.Par → Prog C R (P × Base)
  blank : Base → Reg
  answer : Base → (x : S.Q) → Reg → PMF (S.A x × Reg)
  finish : Base → Reg → Option S.Out → Prog C R T

namespace ShortRecord
variable {X P Reg C T : Type} {R : C → Type} {W : Arg X} {S : Levels (P := P) W} (D : ShortRecord S Reg C R T)
/-- The host that answers the attacker's calls. It makes no call to the challenger. -/
def host (b : D.Base) (x : S.Q) (g : Reg) : Prog C R (S.A x × Reg) := sample (D.answer b x g)
/-- The rest of a run, once the public data are made. -/
def rest (b : D.Base) (a : Prog S.Q S.A (Option S.Out)) : Prog C R T := do
  let (o, g) ← a.serve (D.host b) (D.blank b)
  D.finish b g o
/-- One run beside the attacker `B`. -/
def play (B : S.Attacker) (p : W.Par) : Prog C R T := do
  let (pp, b) ← D.start p
  D.rest b (B p pp)
end ShortRecord

/-- A reduction to a further game needs no short record: it may keep any state and call its challenger at any time. -/
structure Reduction {X P : Type} {W : Arg X} (S : Levels (P := P) W) (C : Type) (R : C → Type) (T : Type) where
  St : Type
  start : W.Par → Prog C R (P × St)
  answer : (x : S.Q) → St → Prog C R (S.A x × St)
  finish : St → Option S.Out → Prog C R T
/-- One run beside the attacker `B`. -/
def Reduction.play {X P C T : Type} {R : C → Type} {W : Arg X} {S : Levels (P := P) W} (D : Reduction S C R T)
    (B : S.Attacker) (p : W.Par) : Prog C R T := do
  let (pp, st) ← D.start p
  let (o, st) ← (B p pp).serve D.answer st
  D.finish st o

section Changed
variable {Γ : Scheme} {X P Salt Reg : Type} [Fintype Salt] [Nonempty Salt] {V : Arg X} {ρ : Room Γ X V.Pf Salt}
  (S : Levels (P := P) (V.changed ρ))
/-- With the secret key: a uniform salt, its signature, and the inner proof that they spell, or `none` if the signer
gave up. -/
def child (sk : Γ.SK) (pp : P) : PMF (Option V.Pf) :=
  (unif Salt).bind fun r => (distr (Γ.sign sk (ρ.enc (S.invent pp, r)))).map fun σ => σ.map (ρ.join r)
/-- The attacker with the secret key, which is efficient: it fakes the inner proof and proves the outer level. -/
def keyed (sk : Γ.SK) : S.Attacker := fun p pp => do
  S.send p pp (← sample (child S sk pp))
/-- The same attacker as a function of public values alone: it finds the secret key by search. A black-box reduction
must work beside it. -/
def unbounded : S.Attacker := fun p pp => do
  let sk ← sample (secretOf Γ p.2)
  keyed S sk p pp

variable {S}
/-- The reduction's chance in the inner soundness game for the language `L`, beside the attacker `B`. -/
def innerWin (D : ShortRecord S Reg Empty (fun _ => Unit) (X × V.Pf)) (L : X → Prop) (B : S.Attacker) : ℝ :=
  (V.changed ρ).snd L fun p => distr (D.play B p)
/-- The value of a reduction in a further game. -/
def gameWin (G : Game) (D : Wrap.Reduction S G.C G.R G.T) (B : S.Attacker) : ℝ := G.of do
  let p ← sample (V.changed ρ).gen
  D.play B p

/-- Against the old inner argument: make the key and play the keyed attacker. -/
def B₁ (D : ShortRecord S Reg Empty (fun _ => Unit) (X × V.Pf)) (p : V.Par) : PMF (X × V.Pf) :=
  (distr Γ.keygen).bind fun k => distr (D.play (keyed S k.2) (p, k.1))
/-- Against the key: ask for the one signature on the invented statement and a salt. -/
def B₂ (D : ShortRecord S Reg Empty (fun _ => Unit) (X × V.Pf)) : Γ.Forger (Bytes × Γ.Sig) := oneRequest
  (fun pk => V.gen.bind fun p => (distr (D.start (p, pk))).bind fun a => (unif Salt).map fun r => (p, a, r))
  (fun (_, a, r) => some (ρ.enc (S.invent a.1, r)))
  (fun pk (p, a, r) σ => (distr (D.rest a.2 (S.send (p, pk) a.1 (σ.map (ρ.join r))))).map ρ.spell)
/-- In a further game: make the parameters and the key, and play the keyed attacker. -/
def B₅ (G : Game) (D : Wrap.Reduction S G.C G.R G.T) : Prog G.C G.R G.T := do
  let p ← sample V.gen
  let k ← sample (distr Γ.keygen)
  D.play (keyed S k.2) (p, k.1)
end Changed

/-! ## The claims -/

/-- **The games.** The unbounded attacker forges but for one refusal of the signer and the outer proof's error. Beside
it, a reduction with a short record wins the inner game only by breaking the old argument, forging with one request, or guessing
the salt from the outer proof and the register. Any reduction wins a further game exactly as an efficient program does. -/
def GamesClaim : Prop :=
  ∀ {Γ : Scheme} {X P Salt Reg : Type} [Fintype Salt] [Nonempty Salt] [Fintype Reg] (V : Arg X) (ρ : Room Γ X V.Pf Salt)
    (S : Levels (P := P) (V.changed ρ)) [Fintype S.Out] (η δ : ℝ), Signs Γ η →
    (S.Takes δ → 0 ≤ δ → 1 - δ - η ≤ S.forges (unbounded S)) ∧
    (∀ (D : ShortRecord S Reg Empty (fun _ => Unit) (X × V.Pf)) L, innerWin D L (unbounded S) ≤
      V.snd L (B₁ D) + Γ.euf Env.closed (B₂ D) +
        (Fintype.card S.Out + 1) * Fintype.card Reg / Fintype.card Salt) ∧
    ∀ (G : Game) (D : Wrap.Reduction S G.C G.R G.T), gameWin G D (unbounded S) = G.of (B₅ G D)

/-- A proof of security with loss `J` whose reduction to the inner game has a short record: beside every attacker that makes at most `q` oracle
calls and forges with chance one half, efficient or not, the inner reduction or one of the others wins its game with
chance or advantage `1 / J`. A proof that holds for every inner argument gives such reductions for the changed one. -/
def Proves {Γ : Scheme} {X P Salt Reg ι : Type} [Fintype Salt] [Nonempty Salt] {V : Arg X} {ρ : Room Γ X V.Pf Salt}
    {S : Levels (P := P) (V.changed ρ)} (L : X → Prop) (D₁ : ShortRecord S Reg Empty (fun _ => Unit) (X × V.Pf))
    (G : ι → Game) (D : (i : ι) → Wrap.Reduction S (G i).C (G i).R (G i).T) (q : ℕ) (J : ℝ) : Prop :=
  ∀ B : S.Attacker, (∀ p pp, (B p pp).Calls (fun _ => true) q) → 1 / 2 ≤ S.forges B →
    1 / J ≤ innerWin D₁ L B ∨ ∃ i, 1 / J ≤ gameWin (G i) (D i) B
/-- The assumptions hold for the efficient programs above: the old inner argument is sound, the signature scheme is
unforgeable, and the further games are hard. -/
def Hard {Γ : Scheme} {X P Salt Reg ι : Type} [Fintype Salt] [Nonempty Salt] {V : Arg X} {ρ : Room Γ X V.Pf Salt}
    {S : Levels (P := P) (V.changed ρ)} (L : X → Prop) (D₁ : ShortRecord S Reg Empty (fun _ => Unit) (X × V.Pf))
    (G : ι → Game) (D : (i : ι) → Wrap.Reduction S (G i).C (G i).R (G i).T) (J : ℝ) : Prop :=
  V.snd L (B₁ D₁) + Γ.euf Env.closed (B₂ D₁) ≤ 1 / (2 * J) ∧ ∀ i, (G i).of (B₅ (G i) (D i)) < 1 / J

/-- **The bound.** If `q` covers the outer prover's calls, such a proof needs
`card Salt ≤ 2 J (card Out + 1) card Reg`. -/
def BoundClaim : Prop :=
  ∀ {Γ : Scheme} {X P Salt Reg ι : Type} [Fintype Salt] [Nonempty Salt] [Fintype Reg] (V : Arg X)
    (ρ : Room Γ X V.Pf Salt) (S : Levels (P := P) (V.changed ρ)) [Fintype S.Out] (L : X → Prop)
    (D₁ : ShortRecord S Reg Empty (fun _ => Unit) (X × V.Pf)) (G : ι → Game)
    (D : (i : ι) → Wrap.Reduction S (G i).C (G i).R (G i).T) (q : ℕ) (η δ J : ℝ),
    Signs Γ η → S.Takes δ → 0 ≤ δ → δ + η ≤ 1 / 2 → 0 < J → (∀ p pp x π, (S.outer p pp x π).Calls (fun _ => true) q) →
    Proves (S := S) L D₁ G D q J → Hard L D₁ G D J →
    (Fintype.card Salt : ℝ) ≤ 2 * J * ((Fintype.card S.Out + 1) * Fintype.card Reg)

/-- **In bits.** An inner proof of `l` bits has room for a signature of 26,472 bits and a salt of `l - 26,472` bits, and
there are `2^(b + 1) - 1` strings of at most `b` bits. So outer proofs of at most `b` bits with their statements, under
a register of `L₀` bits, have `b ≥ l - 26,472 - L₀ - log₂ J - 2`. -/
def BitsClaim : Prop :=
  ∀ (l b L₀ salts values : ℕ) (J : ℝ), 26472 ≤ l → 0 < J → salts = 2 ^ (l - 26472) → values + 1 ≤ 2 ^ (b + 1) →
    (salts : ℝ) ≤ 2 * J * ((values + 1) * 2 ^ L₀) → (l : ℝ) - 26472 - L₀ - Real.logb 2 J - 2 ≤ b

end LowerBounds.Trapdoor.Wrap
