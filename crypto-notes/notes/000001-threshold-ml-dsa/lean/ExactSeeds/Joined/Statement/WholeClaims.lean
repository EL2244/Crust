import ExactSeeds.Joined.Statement.Whole
/-! # The whole protocol: the reduction to one ideal key, and the claims

The reduction is that of `Joined.Statement.KeyClaims`, with the set-up below it. It runs the simulator of the set-up over its ideal step, and it
draws the streams of hidden keys label by label. For the planted key it names the values that the known streams give. It runs the
parties under all other keys in query form. The later reductions run the conditional draw of `rule`, and
`Joined.Statement.Written` puts a written program in its place. No claim counts its cost, which is that of the forger, of the parties under all other
keys, and of the simulators. At a spoil of key generation the simulator of the engine makes a conditional draw. The simulator of the
set-up makes all slots of the KEM at the start. Spare values fill entries of hidden keys in a named table, as in
`Keyed.Statement.Worlds`. They are one draw over all labels, which is cheap only entry by entry. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common Common.Regularity
open Shares (Engine)
open SeedEngine.Setting (Call Hash KCall hiddenKeys)
open SeedEngine.Keyed (fetch)
open SeedEngine.Setup.Setting (Serves Top Wire Look Draw gate onNames above wiredBound wiredSimulator setTerms)
open scoped BigOperators

namespace Suite
variable {Γ : Profile} {G : Engine Γ} {S : Suite Γ G} (Y : S.Keyring) {P : SeedEngine.Setup.Setting} (T : Serves S.E Y.keying P)
  (F : P.Dg → Y.keying.Fn) (W : P.Wiring)

/-! ## The reduction -/

/-- The code between the levels, the simulator and ideal step of the set-up with the named streams, its uniform values, the simulated
engine of key generation, and the streams of hidden keys under labels of keys. -/
structure Ground where
  gate : SeedEngine.Setup.Setting.Gate S.E P
  step : ((wiredSimulator W).σ × P.Func) × Y.keying.Named
  draws : (z : P.Draw) → Option (Draw.Ans P z)
  bench : S.Bench
  hidden : (y : S.E.KeyName × Y.keying.Other) → Option (Y.keying.Out y.2)
variable (rho : Rho) (t : Vec 6 Fq) (k : ℕ) {Q : Type} {R : Q → Type}
/-- The calls of an environment that names keys, and the uniform values of the set-up. Spare values fill the entries of hidden keys in
the named table. -/
def bottom : (c : KCall Y.keying ⊕ P.Draw) → Ground Y W → Prog Q R (Two (KCall.Ans Y.keying) (Draw.Ans P) c × Ground Y W)
  | .inl (.run (.fix _)), g => pure ((), g)
  | .inl (.run c), g => (fun y => (y.1, { g with bench := y.2 })) <$> g.bench.answer rho t k c
  | .inl (.fix known), g => do
    let spare ← sample (unif Y.keying.Streams)
    (fun y => (y.1, { g with bench := y.2 })) <$> g.bench.answer rho t k (.fix fun p => SeedEngine.Setting.Answers.table fun u =>
      Y.read₀ p u (if u.key ∈ hiddenKeys {S.E.plus} then spare (.inl u) else known.at (Classical.arbitrary _) (.inl u)))
  | .inl (.read a x), g => (fun y => (some y.1, { g with hidden := y.2 })) <$>
      fetch (fun y : S.E.KeyName × Y.keying.Other => unif (Y.keying.Out y.2)) (a, x) g.hidden
  | .inr z, g => (fun y => (y.1, { g with draws := y.2 })) <$> fetch (Draw.law P) z g.draws
/-- A call of set-up or engine. -/
def grounded (c : Above Y W) (g : Ground Y W) : Prog Q R (c.Ans × Ground Y W) :=
  let up := call (R := Two (Two Wire.Ans Look.Ans) (SeedEngine.Setup.Setting.Down.Ans (K := Y.keying)))
  (fun y => (y.1.1.1, { y.2 with gate := y.1.1.2, step := y.1.2 })) <$>
    ((gate T (fun c => up (.inl c)) (fun c => up (.inr c)) c g.gate).serve
      (onNames T F Wire.opens (wiredSimulator W) {S.E.plus}) g.step).serve (bottom Y W rho t k) g
/-- A call under the planted key goes on. The known streams are those that the set-up has named, and `y` holds the points of `C⁺`. -/
def passOn (kid : S.Kid) (e : kid.2.1 = rho) (known : Y.keying.Named) (y : G.H → G.Wires) :
    (x : kid.J.Calls) → (S.J (S.K.expandA rho)).Caller (kid.J.Answers x) :=
  let raw (l : Label kid) : Y.Raw kid l := known.at (Classical.arbitrary _) (.inr (Y.name kid l, ⟨kid, l⟩))
  fun
  | .inr (.fix ..) => handOn rho e y (.inr (.fix (fun p => SeedEngine.Setting.Answers.table fun u => Y.read₁ _ p u (raw (.inl u)))
      (Use.table fun u => Y.read₂ u (raw (.inr u))) y))
  | x => handOn rho e y x
abbrev Below := Above Y W ⊕ (kid : S.Kid) × (G.H → G.Wires) × kid.J.Calls
abbrev Below.Ans : Below Y W → Type := Two (Above.Ans Y W) fun y => y.1.J.Answers y.2.2
variable (H : Bytes → Out) (C : Finset G.H)
/-- Calls under the planted key go on from its draw, and all others are answered here. -/
def routes : (c : Below Y W) → Ground Y W × S.Stores → (S.J (S.K.expandA rho)).Caller (c.Ans × Ground Y W × S.Stores)
  | .inl c, (g, w) => (fun y => (y.1, y.2, w)) <$> grounded Y T F W rho t k c g
  | .inr ⟨kid, key, x⟩, (g, w) =>
    if e : kid.2.1 = rho ∧ kid.2.2 = t ∧ g.bench.state.2.2 = some kid.1 then
      (·, g, w) <$> passOn Y rho kid e.1 g.step.2 g.bench.named x
    else (fun y => (y.1.1, y.2, y.1.2)) <$> (onStore Y H C kid (streamed Y W kid) key x w).serve (grounded Y T F W rho t k) g
/-- The forger for one ideal key, which guesses among `n + 1` draws of a seed. -/
def toOne (n : ℕ) (B : S.Attacker W) : Joined.Forger S.J := fun pk =>
  if e : S.K.expandA pk.1.1 = pk.1.2 then e ▸ do
    let k ← sample (unif (Fin (n + 1)))
    let down (c : Below Y W) := call (R := Below.Ans Y W) c
    let g : Ground Y W := ⟨⟨none, fun _ => none, fun _ => False⟩, ((← sample (wiredSimulator W).first,
      ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩), Classical.arbitrary _), fun _ => none, .start S, fun _ => none⟩
    (·.1.1.2) <$> (B.serve (parties Y W (fun c => down (.inl c)) C fun kid key x (_ : Unit) => (·, ()) <$> down (.inr ⟨kid, key, x⟩))
      (⟨0, fun _ => [], fun _ _ => none⟩, ())).serve (routes Y T F W pk.1.1 pk.2 k H C) (g, Stores.start)
  else pure ([], ⟨[], 0, 0⟩)

/-! ## Premises and terms -/

/-- Values are read within `δ` of uniform, and keys for covers serve the same sets. -/
structure Keyring.Reads (δ : ℝ) (apart : ℕ) : Prop where
  key : Y.keying.Reads S.X δ apart
  batches : ∀ A, (Y.batches A).Reads (S.J A).X δ apart
  runs : ∀ u, statDist ((unif (Y.Raw₂ u)).map (Y.read₂ u)) (unif u.Ans) ≤ δ
  covers : ∀ A B, B ∈ (S.J A).E.family ↔ B.map ((S.J A).holder.symm.trans S.holder).toEmbedding ∈ S.E.family
variable {W}
/-- A class of the calls of `Statement.Keys`, and what a function reads from such calls. -/
def Acts.mark (o : S.Calls → Bool) : Acts S P W → Bool := Sum.elim (fun _ => false) o
def Acts.taken {β : Type} (f : (c : S.Calls) → S.Answers c → Option β) : (c : Acts S P W) → c.Ans → Option β
  | .inl _, _ => none
  | .inr c, a => f c a
/-- The program keeps to the counts `m` and `n` as in `Suite.Keeps`, and calls the hash for pair keys at most `q` times. -/
structure Attacker.Keeps (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts) (q : ℕ) : Prop where
  pairs : B.Calls (fun | .inl (.inl c) => Wire.isHash c | _ => false) q
  keyHashes : B.Calls (Acts.mark Sum.isLeft) m.hashes
  keySteps : B.Calls (Acts.mark fun | .inr (.start ..) | .inr (.join ..) | .inr (.round ..) => true | _ => false) m.steps
  keySalts : B.Calls (Acts.mark fun | .inr (.draw _) => true | _ => false) m.salts
  keyTests : B.Calls (Acts.mark fun | .inr (.join ..) | .inr (.verdict ..) => true | _ => false) m.tests
  keyNames : SeedEngine.Setting.Few (Acts.taken taken) m.names B ∅
  batchHashes : B.Calls (Acts.mark (onKeys fun | .inl (.inl _) => true | _ => false)) n.batch.hashes
  batchSteps : B.Calls (Acts.mark (onKeys fun | .inr (.start ..) | .inr (.join ..) | .inr (.round ..) => true | _ => false))
    n.batch.steps
  salts : B.Calls (Acts.mark (onKeys fun | .inr (.draw _) => true | _ => false)) n.batch.salts
  batchTests : B.Calls (Acts.mark (onKeys fun | .inr (.join ..) | .inr (.verdict ..) => true | _ => false)) n.batch.tests
  names : SeedEngine.Setting.Few (Acts.taken takenUnder) n.batch.names B ∅
  hashes : B.Calls (Acts.mark (onKeys fun | .inl (.inr _) => true | _ => false)) n.hashes
  steps : B.Calls (Acts.mark (onKeys fun | .inr (.run ..) | .inr (.reply ..) => true | _ => false)) n.steps
  tests : B.Calls (Acts.mark (onKeys fun | .inr (.reply _ _ _ (some _)) => true | _ => false)) n.tests
  approvals : B.Calls (Acts.mark (onKeys fun | .inr (.approved ..) => true | _ => false)) n.approvals
variable (W)
/-- The price of reading values from hidden streams under one key: in batches, and in the acts of runs. -/
def reading (J : Setup Γ G) (n : Counts) (δ : ℝ) (apart : ℕ) : ℝ :=
  J.E.readCost n.batch (n.batch.steps + n.batch.tests) δ apart + 2 * (G.most + 4 * Γ.N ^ 3) * (n.steps + n.approvals) * δ
/-- The terms that are paid once: KEM and set-up, the engine and the price of reading in key generation, and `F` under hidden seeds and
keys for covers. The first term holds `F` under pair keys. -/
def once (cap : ℕ) (strong : Bool) (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (q k : ℕ) (δ : ℝ) (apart : ℕ) : ℝ :=
  let A := whole Y W H C cap strong B
  wiredBound (above T S.X F A) q + SeedEngine.Setting.bound S.X m k 1 + S.E.readCost m (m.steps + m.tests) δ apart +
    |setTerms T S.X F Wire.opens (wiredSimulator W) {S.E.plus} A|
end Suite
open Suite

/-! ## The claims -/

/-- **The whole protocol reduces to the game with one ideal key and ideal streams.** Honest parties take at most `r + 1` inputs for key
generation, `η` bounds the price of reading under one key, and `apart` is 1 if programs read streams in more than one way. -/
def WholeReduces : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring)
    (C : Finset G.H) (cap k r q apart : ℕ) (δ η : ℝ) (strong : Bool) (B : S.Attacker W)
    (m : SeedEngine.Setting.Counts) (n : Counts), P.Ok → S.Fits expandA C k → (∀ A, (S.J A).Fits A C k) → G.Fits C k →
    Y.Reads δ apart → B.Keeps m n q → m.names ≤ r + 1 → (∀ A, reading (S.J A) n δ apart ≤ η) →
  wholeGame Y T F W H C cap strong B ≤ once Y T F W H C cap strong B m q k δ apart + (r + 1) *
    ((World.plain H expandA).Pr (game S.J H expandA C cap strong (toOne Y T F W H C r B)) +
      (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η)
/-- The forger for one key keeps to the counts under all keys. -/
def WholeCounted : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G) (Y : S.Keyring)
    (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn) (W : P.Wiring)
    (C : Finset G.H) (r q : ℕ) (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts),
  B.Keeps m n q → ∀ pk, Setup.Keeps (toOne Y T F W H C r B pk) n
/-- **The form of Theorem 10, for one set-up.** A forger of the whole protocol that corrupts at most `f` holders and the coordinator, while honest
parties take at most `r + 1` inputs for key generation and at most `Q` attempts go on under the winning key, gives a forger of the stock
signer with `L + 1` passes and all of `t` given, which asks for at most `Q` signatures. Unlike in `proofs/yedoma.md`, the factor also multiplies
the terms under a key, and the reduction reads and sets calls of `H'`. -/
def WholeUnforgeable : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (S : Suite Γ G)
    (h : ∀ A, (S.J A).D.Sound) (Y : S.Keyring) (P : SeedEngine.Setup.Setting) (T : Serves S.E Y.keying P) (F : P.Dg → Y.keying.Fn)
    (W : P.Wiring) (C : Finset G.H) (Q L k r q apart : ℕ) (δ η ε : ℝ)
    (B : S.Attacker W) (m : SeedEngine.Setting.Counts) (n : Counts), P.Ok → S.Fits expandA C k → (∀ A, (S.J A).Fits A C k) →
    G.Fits C k → Y.Reads δ apart → B.Keeps m n q → m.names ≤ r + 1 → (∀ A, reading (S.J A) n δ apart ≤ η) →
    (∀ A, (S.J A).term n k ≤ ε) → Γ.σ.delta < 1 →
  let V : World := .plain H expandA
  let U := Γ.setting
  let B' := Online.toStock V U L (toOnline S.J h V C Q (toOne Y T F W H C r B))
  let each : ℝ := (n.batch.hashes + n.hashes : ℕ) / 2 ^ 256 + η + ε + G.bound n.runs k
  wholeGame Y T F W H C Q false B ≤ once Y T F W H C Q false B m q k δ apart + (r + 1) * (each + U.theta ^ Q *
    (V.euf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * U.term (expandA rho))) + Q / 2 ^ 299)) ∧
  wholeGame Y T F W H C Q true B ≤ once Y T F W H C Q true B m q k δ apart + (r + 1) * (each + U.theta ^ Q *
    (V.suf65 true (L + 1) B' + (𝔼 rho, min 1 (Q * Further.strongTerm U L (expandA rho))) + Q / 2 ^ 299)) ∧
  ∀ pk, (B' pk).Calls Sum.isRight Q
end ExactSeeds.Joined
