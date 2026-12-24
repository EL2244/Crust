import LowerBounds.Trapdoor.Statement
/-! # A middle layer needs more than the soundness of each layer

Take an aggregate with three layers: inner proofs over signatures, middle proofs that inner proofs verify, and an outer
proof, which alone draws challenges from a random oracle. A reduction reads the outer proof's witness from the oracle
calls, so it gets a middle statement with its proof. This file asks what a security proof can gain from there if it
must hold for *every* sound inner and middle argument. The answer comes from one change to an argument (`Arg.changed`):
its verifier also accepts a salt with a signature on the statement and the salt, under a key in its parameters. The
changed argument stays sound for provers that lack the secret key, and its proofs keep their length.

* (a) `FreeClaim`. If the middle prover draws its statement without the inner proof, and the middle relation reads that proof through its verifier's verdict alone, there are sound
  inner and middle arguments, the middle one for statements with honest inner parameters, under which anyone forges. So no proof from each layer's soundness exists, by any technique.
* (b) `GamesClaim` and `BoundClaim`. Let middle statements depend on the inner proof in any way. A proof by reductions
  that run the attacker once as a black box, and pass on the arguments' honest parameters, needs middle statements with
  about as many bits as the salt. For inner proofs of `l` bits and a loss `J`, that is `l - 26,472 - log₂ J - 2` bits
  (`BitsClaim`): the whole proof below, less one ML-DSA-65 signature. Only plain unforgeability is used.

One path through the tree is modelled: other children count as public data or are made by the provers. The condition
that carries both parts is `Layers.Takes`: anyone can invent an inner statement that names the victim, and the layers
above take it once its proof is accepted. A scheme whose upper layers check the victim's signature themselves is
outside, and so are proofs that use the structure of one named argument, a premise of knowledge type, the attacker's
code, rewinding, or parameters of the arguments that the reduction makes itself, with a trapdoor or in a lossy mode.
The bound is on proofs of security and breaks no scheme.

What is left out: running time (each reduction is written out and runs the given programs once), more than one middle
layer, and quantum programs. Whole trees, with siblings and any height, are Theorems 3 and 4 of `proofs/lower-bounds/merge-trees.md`, and `FreeClaim` is stated for a middle node whose
other children are public (`ManyClaim` gives its main step for hidden ones). `M` counts all values of a middle statement beyond parameters and public data,
where section 7.3 of `proofs/lower-bounds/trapdoor.md` counts them for fixed statements of the children. The claims hold for any signature scheme, and
`LowerBounds.Trapdoor.Mldsa.Statement` gives the instance at ML-DSA-65. Here `Room` takes the layout of a salt and a signature in `l` bits as given, middle proofs need room for a
signature too, and `Signs` binds every key and message, which for a fixed SHAKE is the heuristic that a call seldom gives
up. The argument `arithmetic` is efficient if `Arith` is decided efficiently; coins of the middle prover would join its proof. The bound is empty unless `l` passes `26,474 + log₂ J`. -/
noncomputable section
namespace LowerBounds.Trapdoor.Middle
open Classical Function Common
open scoped ENNReal

/-! ## Arguments, and one change to them -/

/-- An argument system for statements of type `X`: honest parameters, proofs and a verifier that calls no oracle. -/
structure Arg (X : Type) where
  Par : Type
  gen : PMF Par
  Pf : Type
  accepts : Par → X → Pf → Prop
/-- The soundness game for the language `L`: the chance that `B` gets a false statement accepted. -/
def Arg.snd {X : Type} (V : Arg X) (L : X → Prop) (B : V.Par → PMF (X × V.Pf)) : ℝ :=
  ((V.gen.bind fun par => (B par).map fun t => V.accepts par t.1 t.2 ∧ ¬ L t.1) True).toReal

/-- The signature verifier accepts with certainty. -/
def Valid (Γ : Scheme) (pk : Γ.PK) (m : Bytes) (s : Γ.Sig) : Prop := distr (Γ.verify pk m s) True = 1
/-- The signer's outputs are valid, and it gives up with chance at most `η`. -/
def Signs (Γ : Scheme) (η : ℝ) : Prop := ∀ k ∈ (distr Γ.keygen).support, ∀ m,
  (distr (Γ.sign k.2 m) none).toReal ≤ η ∧ ∀ s, some s ∈ (distr (Γ.sign k.2 m)).support → Valid Γ k.1 m s
/-- A proof string has room for a salt and a signature, and a statement with a salt has an encoding as a message. -/
structure Room (Γ : Scheme) (X Pf Salt : Type) where
  split : Pf → Salt × Γ.Sig
  join : Salt → Γ.Sig → Pf
  fits : ∀ sk m r s, some s ∈ (distr (Γ.sign sk m)).support → split (join r s) = (r, s)
  enc : X × Salt → Bytes
  enc_injective : Injective enc
/-- The message and signature that a statement and a proof string spell. -/
def Room.spell {Γ : Scheme} {X Pf Salt : Type} (ρ : Room Γ X Pf Salt) (t : X × Pf) : Bytes × Γ.Sig :=
  (ρ.enc (t.1, (ρ.split t.2).1), (ρ.split t.2).2)
/-- The changed argument: its parameters hold one more public key, and it also accepts a proof string that spells a valid
signature on the statement and a salt. -/
abbrev Arg.changed {Γ : Scheme} {X Salt : Type} (V : Arg X) (ρ : Room Γ X V.Pf Salt) : Arg X where
  Par := V.Par × Γ.PK
  gen := V.gen.bind fun p => (distr Γ.keygen).map fun k => (p, k.1)
  Pf := V.Pf
  accepts par x π := V.accepts par.1 x π ∨ Valid Γ par.2 (ρ.spell (x, π)).1 (ρ.spell (x, π)).2

/-! ## Three layers -/

/-- A middle statement: the inner parameters, the public data, and a value of `M`, which is what the bound counts. -/
abbrev Mid {X : Type} (W : Arg X) (P M : Type) := W.Par × P × M

/-- An aggregate over the inner argument `W₁` and the middle argument `W₂`. The public data `P` hold the victim's public
key and message, and no signature or secret of the victim. -/
structure Layers {X P M : Type} (W₁ : Arg X) (W₂ : Arg (Mid W₁ P M)) where
  /-- The outer proof's oracle, and what answers it in the real game. -/
  Q : Type
  A : Q → Type
  oracle : Env Q A
  setup : W₁.Par → W₂.Par → Prog Q A P
  /-- An inner statement that names the victim, made from public data alone. -/
  invent : P → X
  /-- The middle prover's statement over a child, and the relation that ties the two. It calls no oracle. -/
  mid : W₁.Par → P → X → W₁.Pf → PMF M
  Rel : W₁.Par → P → X → W₁.Pf → M → Prop
  mid_rel : ∀ p pp x π, ∀ s ∈ (mid p pp x π).support, Rel p pp x π s
  /-- The outer prover, and the verifier of an aggregate that names the victim. -/
  Out : Type
  outer : W₂.Par → Mid W₁ P M → W₂.Pf → Prog Q A Out
  verify : W₁.Par → W₂.Par → P → Option Out → Prog Q A Prop

namespace Layers
variable {X P M : Type} {W₁ : Arg X} {W₂ : Arg (Mid W₁ P M)} (S : Layers W₁ W₂)
/-- The middle language: some child with an accepted proof fits the statement. -/
def True₂ (z : Mid W₁ P M) : Prop := ∃ x π, W₁.accepts z.1 x π ∧ S.Rel z.1 z.2.1 x π z.2.2
/-- An attacker sees the parameters and the public data, and calls the oracle. It has no signature of the victim. -/
abbrev Attacker := W₁.Par → W₂.Par → P → Prog S.Q S.A (Option S.Out)
/-- The chance that the attacker's aggregate is accepted, which is a forgery. -/
def forges (B : S.Attacker) : ℝ := S.oracle.Pr do
  let p₁ ← sample W₁.gen
  let p₂ ← sample W₂.gen
  let pp ← S.setup p₁ p₂
  S.verify p₁ p₂ pp (← B p₁ p₂ pp)
/-- Runs the outer prover on a middle statement with its proof, if there is one. -/
def send (p₁ : W₁.Par) (p₂ : W₂.Par) (pp : P) : Option (M × W₂.Pf) → Prog S.Q S.A (Option S.Out)
  | some c => some <$> S.outer p₂ (p₁, pp, c.1) c.2
  | none => pure none
/-- **The layers above take an invented child.** For all parameters of the two arguments, honest or not, and after an honest set-up, if a proof of the invented statement is
accepted, a middle statement is made over it and its proof is accepted, then the outer proof is accepted but for `δ`. -/
def Takes (δ : ℝ) : Prop := ∀ p₁ p₂, ∀ o ∈ S.oracle.start.support,
  ∀ r ∈ (lawWith S.oracle.answer (S.setup p₁ p₂) o).support, ∀ π s π₂, W₁.accepts p₁ (S.invent r.1) π →
    s ∈ (S.mid p₁ r.1 (S.invent r.1) π).support → W₂.accepts p₂ (p₁, r.1, s) π₂ →
    1 - δ ≤ (((lawWith S.oracle.answer (S.send p₁ p₂ r.1 (some (s, π₂)) >>= S.verify p₁ p₂ r.1) r.2).map
      Prod.fst) True).toReal
end Layers

/-! ## Part (a): sound layers with a free forgery -/

/-- The argument for the middle layer's arithmetic alone. Its proof is the child's statement. -/
abbrev arithmetic {X P M : Type} (W₁ : Arg X) (Arith : P → X → M → Prop) : Arg (Mid W₁ P M) where
  Par := Unit
  gen := PMF.pure ()
  Pf := X
  accepts _ z x := Arith z.2.1 x z.2.2

section Free
variable {Γ : Scheme} {X Salt : Type} {V : Arg X} (ρ : Room Γ X V.Pf Salt) (B : (V.changed ρ).Par → PMF (X × V.Pf))
/-- A prover against the old argument: it makes the further key itself. -/
def againstOld (p : V.Par) : PMF (X × V.Pf) := (distr Γ.keygen).bind fun k => B (p, k.1)
/-- A forger that sees the public key alone. -/
def againstKey (pk : Γ.PK) : Prog Empty (fun _ => Unit) (Bytes × Γ.Sig) :=
  sample (V.gen.bind fun p => (B (p, pk)).map ρ.spell)
end Free

/-- **Part (a).** Let the middle prover (`sum`) and the middle relation (`Arith`) read the child's statement alone, as for signer sets and a digest that
is summed or selected from the children's. Change any inner argument, and prove the arithmetic alone in the middle.
Then (1) the inner argument stays sound up to a forgery from the public key alone, (2) the middle argument is complete,
(3) it accepts no false statement over honest inner parameters, and yet (4) an attacker with no secret forges. -/
def FreeClaim : Prop :=
  ∀ {Γ : Scheme} {X P M Salt : Type} [Nonempty Salt] (V : Arg X) (ρ : Room Γ X V.Pf Salt) (Arith : P → X → M → Prop)
    (S : Layers (V.changed ρ) (arithmetic (V.changed ρ) Arith)) (sum : P → X → PMF M) (η δ : ℝ),
    Signs Γ η → η < 1 → (∀ p pp x π, S.mid p pp x π = sum pp x) → (∀ p pp x π s, S.Rel p pp x π s ↔ Arith pp x s) →
    S.Takes δ → 0 ≤ δ →
    (∀ L B, (V.changed ρ).snd L B ≤ V.snd L (againstOld ρ B) + Γ.nma Env.closed (againstKey ρ B)) ∧
    (∀ p pp x π s, S.Rel p pp x π s → (arithmetic (V.changed ρ) Arith).accepts () (p, pp, s) x) ∧
    (∀ z x, z.1 ∈ (V.changed ρ).gen.support → (arithmetic (V.changed ρ) Arith).accepts () z x → S.True₂ z) ∧
    1 - δ ≤ S.forges fun p₁ p₂ pp => do
      let s ← sample (sum pp (S.invent pp))
      S.send p₁ p₂ pp (some (s, S.invent pp))

/-- **Part (a), many hidden children.** Over honest parameters of the changed argument, a middle statement has accepted
children that fit it exactly if some statements of children fit it. So an argument for the arithmetic alone is an
argument for the middle language, for any number of children. -/
def ManyClaim : Prop :=
  ∀ {Γ : Scheme} {X P M Salt : Type} [Nonempty Salt] (V : Arg X) (ρ : Room Γ X V.Pf Salt)
    (Arith : P → List X → M → Prop) (η : ℝ), Signs Γ η → η < 1 → ∀ p ∈ (V.changed ρ).gen.support, ∀ pp s,
    (∃ cs : List (X × V.Pf), (∀ c ∈ cs, (V.changed ρ).accepts p c.1 c.2) ∧ Arith pp (cs.map Prod.fst) s) ↔
      ∃ xs, Arith pp xs s

/-! ## Part (b): black-box reductions -/

/-- A straight-line, black-box reduction. It gets the honest parameters, makes the public data, answers the attacker's
oracle calls, sees its output once and returns a value of `T`. It may call a challenger (`C`, `R`). -/
structure Reduction {X P M : Type} {W₁ : Arg X} {W₂ : Arg (Mid W₁ P M)} (S : Layers W₁ W₂)
    (C : Type) (R : C → Type) (T : Type) where
  St : Type
  start : W₁.Par → W₂.Par → Prog C R (P × St)
  answer : (x : S.Q) → St → Prog C R (S.A x × St)
  finish : St → Option S.Out → Prog C R T
namespace Reduction
variable {X P M C T : Type} {R : C → Type} {W₁ : Arg X} {W₂ : Arg (Mid W₁ P M)} {S : Layers W₁ W₂}
  (D : Reduction S C R T)
/-- The rest of a run, once the public data are made. -/
def rest (st : D.St) (a : Prog S.Q S.A (Option S.Out)) : Prog C R T := do
  let (o, st) ← a.serve D.answer st
  D.finish st o
/-- One run beside the attacker `B`. -/
def play (B : S.Attacker) (p₁ : W₁.Par) (p₂ : W₂.Par) : Prog C R T := do
  let (pp, st) ← D.start p₁ p₂
  D.rest st (B p₁ p₂ pp)
end Reduction

/-- Any further game, such as forgery under the victim's key or a lattice problem: a challenger that answers calls and
judges the result, and a value (a chance or an advantage) read from the distribution of its verdict. -/
structure Game where
  C : Type
  R : C → Type
  env : Env C R
  T : Type
  judge : T → Prog C R Prop
  value : PMF Prop → ℝ
def Game.of (G : Game) (p : Prog G.C G.R G.T) : ℝ := G.value (G.env.law (p >>= G.judge))

/-- A forger with at most one request: it prepares, may ask for one signature, and then answers. -/
def oneRequest {Γ : Scheme} {α : Type} (before : Γ.PK → PMF α) (request : α → Option Bytes)
    (after : Γ.PK → α → Option Γ.Sig → PMF (Bytes × Γ.Sig)) : Γ.Forger (Bytes × Γ.Sig) := fun pk => do
  let a ← sample (before pk)
  match request a with
  | some m => sample (after pk a (← call (Sum.inr m)))
  | none => sample (after pk a none)

section Changed
variable {Γ : Scheme} {X P M Salt : Type} [Fintype Salt] [Nonempty Salt] {V₁ : Arg X} {ρ₁ : Room Γ X V₁.Pf Salt}
  {V₂ : Arg (Mid (V₁.changed ρ₁) P M)} {ρ₂ : Room Γ (Mid (V₁.changed ρ₁) P M) V₂.Pf Unit}
  (S : Layers (V₁.changed ρ₁) (V₂.changed ρ₂))
/-- The middle statement over the invented child whose proof is the salt `r` with the signature `σ`. -/
def above (p₁ : V₁.Par × Γ.PK) (pp : P) (r : Salt) : Option Γ.Sig → PMF (Option M)
  | some σ => (S.mid p₁ pp (S.invent pp) (ρ₁.join r σ)).map some
  | none => PMF.pure none
/-- With the first secret key: a uniform salt, its signature, and the middle statement. -/
def below (sk₁ : Γ.SK) (p₁ : V₁.Par × Γ.PK) (pp : P) : PMF (Option M) :=
  (unif Salt).bind fun r => (distr (Γ.sign sk₁ (ρ₁.enc (S.invent pp, r)))).bind (above S p₁ pp r)
/-- A middle statement with a signature in place of its proof. -/
def paired (ρ₂ : Room Γ (Mid (V₁.changed ρ₁) P M) V₂.Pf Unit) (s : Option M) (τ : Option Γ.Sig) : Option (M × V₂.Pf) :=
  s.bind fun s => τ.map fun τ => (s, ρ₂.join () τ)
/-- With the second secret key: the middle statement is signed. -/
def signed (ρ₂ : Room Γ (Mid (V₁.changed ρ₁) P M) V₂.Pf Unit) (sk₂ : Γ.SK) (p₁ : V₁.Par × Γ.PK) (pp : P) :
    Option M → PMF (Option (M × V₂.Pf))
  | some s => (distr (Γ.sign sk₂ (ρ₂.enc ((p₁, pp, s), ())))).map (paired ρ₂ (some s))
  | none => PMF.pure none
/-- The attacker with both secret keys, which is efficient. -/
def keyed (sk₁ sk₂ : Γ.SK) : S.Attacker := fun p₁ p₂ pp => do
  S.send p₁ p₂ pp (← sample ((below S sk₁ p₁ pp).bind (signed ρ₂ sk₂ p₁ pp)))
/-- The distribution of a secret key, given its public key. -/
def secretOf (Γ : Scheme) (pk : Γ.PK) : PMF Γ.SK := (given (distr Γ.keygen) fun k => k.1 = pk).map Prod.snd
/-- The same attacker as a function of public values alone: it finds the secret keys by search. A black-box reduction
must work beside it. -/
def unbounded : S.Attacker := fun p₁ p₂ pp => do
  let sk₁ ← sample (secretOf Γ p₁.2)
  let sk₂ ← sample (secretOf Γ p₂.2)
  keyed S sk₁ sk₂ p₁ p₂ pp

variable {S} (D₁ : Reduction S Empty (fun _ => Unit) (X × V₁.Pf))
  (D₂ : Reduction S Empty (fun _ => Unit) (Mid (V₁.changed ρ₁) P M × V₂.Pf))
/-- The reduction's chance in the inner soundness game for the language `L`, beside the attacker `B`. -/
def innerWin (L : X → Prop) (B : S.Attacker) : ℝ :=
  (V₁.changed ρ₁).snd L fun p₁ => (V₂.changed ρ₂).gen.bind fun p₂ => distr (D₁.play B p₁ p₂)
/-- Its chance in the middle soundness game. -/
def middleWin (B : S.Attacker) : ℝ :=
  (V₂.changed ρ₂).snd S.True₂ fun p₂ => (V₁.changed ρ₁).gen.bind fun p₁ => distr (D₂.play B p₁ p₂)
/-- Its value in a further game. -/
def gameWin (G : Game) (D : Reduction S G.C G.R G.T) (B : S.Attacker) : ℝ := G.of do
  let p₁ ← sample (V₁.changed ρ₁).gen
  let p₂ ← sample (V₂.changed ρ₂).gen
  D.play B p₁ p₂

/-- Against the old inner argument: make both keys and play the keyed attacker. -/
def B₁ (p : V₁.Par) : PMF (X × V₁.Pf) := (distr Γ.keygen).bind fun k₁ => V₂.gen.bind fun q =>
  (distr Γ.keygen).bind fun k₂ => distr (D₁.play (keyed S k₁.2 k₂.2) (p, k₁.1) (q, k₂.1))
/-- Against the first key: ask for the one signature on the invented statement and the salt. -/
def B₂ : Γ.Forger (Bytes × Γ.Sig) := oneRequest
  (fun pk => V₁.gen.bind fun p => V₂.gen.bind fun q => (distr Γ.keygen).bind fun k₂ =>
    (distr (D₁.start (p, pk) (q, k₂.1))).bind fun a => (unif Salt).map fun r => (p, q, k₂, a, r))
  (fun (_, _, _, a, r) => some (ρ₁.enc (S.invent a.1, r)))
  (fun pk (p, q, k₂, a, r) σ => ((above S (p, pk) a.1 r σ).bind (signed ρ₂ k₂.2 (p, pk) a.1)).bind fun c =>
    (distr (D₁.rest a.2 (S.send (p, pk) (q, k₂.1) a.1 c))).map ρ₁.spell)
/-- Against the old middle argument: make both keys and play the keyed attacker. -/
def B₃ (q : V₂.Par) : PMF (Mid (V₁.changed ρ₁) P M × V₂.Pf) := (distr Γ.keygen).bind fun k₂ => V₁.gen.bind fun p =>
  (distr Γ.keygen).bind fun k₁ => distr (D₂.play (keyed S k₁.2 k₂.2) (p, k₁.1) (q, k₂.1))
/-- Against the second key: ask for the one signature on the middle statement. -/
def B₄ : Γ.Forger (Bytes × Γ.Sig) := oneRequest
  (fun pk => V₂.gen.bind fun q => V₁.gen.bind fun p => (distr Γ.keygen).bind fun k₁ =>
    (distr (D₂.start (p, k₁.1) (q, pk))).bind fun a => (below S k₁.2 (p, k₁.1) a.1).map fun s => (q, (p, k₁.1), a, s))
  (fun (_, p₁, a, s) => s.map fun s => ρ₂.enc ((p₁, a.1, s), ()))
  (fun pk (q, p₁, a, s) τ => (distr (D₂.rest a.2 (S.send p₁ (q, pk) a.1 (paired ρ₂ s τ)))).map ρ₂.spell)
/-- In a further game: make all parameters and keys, and play the keyed attacker. -/
def B₅ (G : Game) (D : Reduction S G.C G.R G.T) : Prog G.C G.R G.T := do
  let p ← sample V₁.gen
  let k₁ ← sample (distr Γ.keygen)
  let q ← sample V₂.gen
  let k₂ ← sample (distr Γ.keygen)
  D.play (keyed S k₁.2 k₂.2) (p, k₁.1) (q, k₂.1)
end Changed

/-- **Part (b), game by game.** The unbounded attacker forges but for two refusals of the signer and the outer proof's
error. Beside it, a reduction wins the inner game only by breaking the old argument, forging, or guessing the salt from
a value of `M` or the signer's refusal. It wins the middle game only by breaking the old argument or forging, and a further game exactly as an
efficient program does. -/
def GamesClaim : Prop :=
  ∀ {Γ : Scheme} {X P M Salt : Type} [Fintype Salt] [Nonempty Salt] [Fintype M] (V₁ : Arg X) (ρ₁ : Room Γ X V₁.Pf Salt)
    (V₂ : Arg (Mid (V₁.changed ρ₁) P M)) (ρ₂ : Room Γ (Mid (V₁.changed ρ₁) P M) V₂.Pf Unit)
    (S : Layers (V₁.changed ρ₁) (V₂.changed ρ₂)) (η δ : ℝ), Signs Γ η →
    (S.Takes δ → 0 ≤ δ → 1 - δ - 2 * η ≤ S.forges (unbounded S)) ∧
    (∀ D₁ L, innerWin D₁ L (unbounded S) ≤
      V₁.snd L (B₁ D₁) + Γ.euf Env.closed (B₂ D₁) + (Fintype.card M + 1) / Fintype.card Salt) ∧
    (∀ D₂, middleWin D₂ (unbounded S) ≤ V₂.snd S.True₂ (B₃ D₂) + Γ.euf Env.closed (B₄ D₂)) ∧
    ∀ (G : Game) D, gameWin G D (unbounded S) = G.of (B₅ G D)

/-- A proof of security with loss `J`: beside every attacker that makes at most `q` oracle calls and forges with chance one
half, efficient or not, some reduction wins its game with chance or advantage `1 / J`. A proof that holds for every inner and middle argument gives
such reductions for the changed arguments too. -/
def Proves {Γ : Scheme} {X P M Salt ι : Type} [Fintype Salt] [Nonempty Salt] {V₁ : Arg X} {ρ₁ : Room Γ X V₁.Pf Salt}
    {V₂ : Arg (Mid (V₁.changed ρ₁) P M)} {ρ₂ : Room Γ (Mid (V₁.changed ρ₁) P M) V₂.Pf Unit}
    {S : Layers (V₁.changed ρ₁) (V₂.changed ρ₂)} (L : X → Prop) (D₁ : Reduction S Empty (fun _ => Unit) (X × V₁.Pf))
    (D₂ : Reduction S Empty (fun _ => Unit) (Mid (V₁.changed ρ₁) P M × V₂.Pf)) (G : ι → Game)
    (D : (i : ι) → Reduction S (G i).C (G i).R (G i).T) (q : ℕ) (J : ℝ) : Prop :=
  ∀ B : S.Attacker, (∀ p₁ p₂ pp, (B p₁ p₂ pp).Calls (fun _ => true) q) → 1 / 2 ≤ S.forges B →
    1 / J ≤ innerWin D₁ L B ∨ 1 / J ≤ middleWin D₂ B ∨ ∃ i, 1 / J ≤ gameWin (G i) (D i) B
/-- The assumptions hold for the efficient programs above: the old arguments are sound, the signature scheme is
unforgeable, and the further games are hard. The old middle argument is sound here also for provers that made the
inner parameters. -/
def Hard {Γ : Scheme} {X P M Salt ι : Type} [Fintype Salt] [Nonempty Salt] {V₁ : Arg X} {ρ₁ : Room Γ X V₁.Pf Salt}
    {V₂ : Arg (Mid (V₁.changed ρ₁) P M)} {ρ₂ : Room Γ (Mid (V₁.changed ρ₁) P M) V₂.Pf Unit}
    {S : Layers (V₁.changed ρ₁) (V₂.changed ρ₂)} (L : X → Prop) (D₁ : Reduction S Empty (fun _ => Unit) (X × V₁.Pf))
    (D₂ : Reduction S Empty (fun _ => Unit) (Mid (V₁.changed ρ₁) P M × V₂.Pf)) (G : ι → Game)
    (D : (i : ι) → Reduction S (G i).C (G i).R (G i).T) (J : ℝ) : Prop :=
  V₁.snd L (B₁ D₁) + Γ.euf Env.closed (B₂ D₁) ≤ 1 / (2 * J) ∧
  V₂.snd S.True₂ (B₃ D₂) + Γ.euf Env.closed (B₄ D₂) < 1 / J ∧ ∀ i, (G i).of (B₅ (G i) (D i)) < 1 / J

/-- **Part (b), the bound.** If `q` covers the outer prover's calls, such a proof needs at least `card Salt / (2 J) - 1`
values of the middle statement. -/
def BoundClaim : Prop :=
  ∀ {Γ : Scheme} {X P M Salt ι : Type} [Fintype Salt] [Nonempty Salt] [Fintype M] (V₁ : Arg X) (ρ₁ : Room Γ X V₁.Pf Salt)
    (V₂ : Arg (Mid (V₁.changed ρ₁) P M)) (ρ₂ : Room Γ (Mid (V₁.changed ρ₁) P M) V₂.Pf Unit)
    (S : Layers (V₁.changed ρ₁) (V₂.changed ρ₂)) (L : X → Prop) D₁ D₂ (G : ι → Game) D (q : ℕ) (η δ J : ℝ),
    Signs Γ η → S.Takes δ → 0 ≤ δ → δ + 2 * η ≤ 1 / 2 → 0 < J → (∀ p z π, (S.outer p z π).Calls (fun _ => true) q) →
    Proves (S := S) L D₁ D₂ G D q J → Hard L D₁ D₂ G D J →
    (Fintype.card Salt : ℝ) ≤ 2 * J * (Fintype.card M + 1)

/-- **In bits.** An inner proof of `l` bits has room for a signature of 26,472 bits and a salt of `l - 26,472` bits, and there
are `2^(b + 1) - 1` strings of at most `b` bits. So middle statements of at most `b` bits have `b ≥ l - 26,472 - log₂ J - 2`. -/
def BitsClaim : Prop :=
  ∀ (l b salts values : ℕ) (J : ℝ), 26472 ≤ l → 0 < J → salts = 2 ^ (l - 26472) → values + 1 ≤ 2 ^ (b + 1) →
    (salts : ℝ) ≤ 2 * J * (values + 1) → (l : ℝ) - 26472 - Real.logb 2 J - 2 ≤ b

end LowerBounds.Trapdoor.Middle
