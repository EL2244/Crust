import Glaze.Game.Statement.EngineParts

/-! # Glaze on the engine's real messages, with matrices, channel keys, pads and names from the key

Section 7 of specs/glaze.md (*The coins on the engine*) and lemma F of the proof. In `Statement/EngineWire` and `EngineParts` the escrow matrices and the keys of
honest pairs are drawn apart from the deal, the network names pools and the keys toward corrupt parties, and openings go bare. Here five more random oracles give
the matrices under a hash of the public key, one channel key for each pair from its pair key, and the name of a pool from the last digest of its session. Each
party pads its openings and its key step by zero-shares under these keys. The adversary calls the oracles too. It also wins if two sessions end with one name.
The adversary starts after the deal, as in all files.

*Early reads.* In place of earlier calls, the five oracles start from any table with few points, which may depend on the matrix of the key and its seed. It reads
no constant of the engine and no answer of another oracle, so the claims serve a dealt key and no key generation. Each solver holds the table, and one point can
hold any function of the matrix. So the table counts as advice, to be priced with the adversary. A first stage that draws its table is not stated.
*Still ideal:* nonces and the private coins of a run (the step *Coins* of lemma F), the constants of the reference string, and the store of outputs, which takes the
shares of all honest members under the name that `i₀` reads. All else is as the two files list it.
*Differences:* the oracles are typed. The last digest enters its oracle whole and not hashed. This covers the specification's name only if the hash of digests is a
random oracle, as proofs/glaze.md takes it at a price of `Q²/2⁵¹³ + 5 r Q/2⁵¹²` for `Q` calls. That step is in no claim here, and the term for collisions does not give it. Of the last
two replies the digest holds only what the specification sends, the openings of toss 3 and the responses. The task holds no name of the group. Parties read
matrices at the start and a channel key at each use. A pad of openings has `2²¹` values, of which a round reads the first. The bounds hold for any pad, so
`Cancels` alone ties it to the protocol, and for one view only.
*Terms.* `total` has those of `EngineWire`: trapdoors (*Trap*, for 256 names of matrices), commitments, tosses and tags, and one advantage against the PRF under one key
for each honest pair, 190 at most. `nameLoss` is the part of *Chan* for names. `Spread` is the guess of `t₁`, and `Hides` the guess of pair keys in *Pair*. `Statement/AllKeys`
bounds both. No term takes the factor `R` on an advantage, since the solvers run the dealer.
*Work is not counted*, and `OneDraw` and `FewDraws` are not carried here. By reading, a solver draws `2³³` values for a call of `G` for a whole toss and one for a call
for a part, `2^23.7` bits for a matrix and `2^26.5` bits for a pad. At the caps of `AllKeys` these are up to `2²¹³` values, `2^151.7` bits and, with 19 pads for each
reply, `2^102.7` bits. In `2²¹³` steps one of 190 keys of 256 bits is guessed with a chance near `2⁻³⁵`, and the terms for lattices have no content either. So the advantages
are small only for fewer calls for whole tosses. A call of a stream of Glaze or of its deal draws a whole answer too, as `Statement/InNumbers` says. -/
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Threshold Common.Channels Common.KeyOnly Function Classical JointTest OnEngine
open Finset hiding image
open Moulin (Fp)
open Moulin.Engine (Setup Face After Crs Digest Piece O Top nth)
open OnWire (limits desk)
open MoulinUnaided (EngineWire.Move EngineWire.Small EngineWire.Whole)
open MoulinUnaided.EngineWire (Suite Input PadInput Pad Matrix Asker Asking Asks Wider constants toHash guesses naming matrix nameOf lines atop
  paddingParts)

/-! ## Oracles and streams -/
section
variable {G : Setup} {α : Type} {F : Face G} {Φ : Suite G}
/-- The last digest of a session: the view on which toss 3 opens, the openings of this toss and the responses. -/
abbrev Last (G : Setup) := Digest G × (Fin G.n → Piece) × (Fin G.n → Fin 6 → O) × O
def last : Digest G → Last G
  | (t, r₈ :: r₇ :: l) => ((t, l), fun j => if j ∈ t.old then ((r₇.aux j).headD 0 : ℕ) else 0,
      fun j e => if j ∈ t.old then r₈.body.ring (.z (.rk j e)) else 0, r₈.body.ring (.z .ck))
  | d => (d, 0)
/-- The group's name from the public key, the seed from this name, the matrix of a party from the seed, a channel key from a pair key, and the
name of a pool from the last digest. -/
inductive Ora₆ (G : Setup) | group (pk : PK) | seed (g : Dig) | matrix (seed : Dig) (j : Fin G.n) | pair (key : B32) | name (y : Last G)
variable (F Φ) in
abbrev Ora₆.Ans : Ora₆ G → Type | .group _ | .seed _ => Dig | .matrix .. => Matrix | .pair _ => Φ.K | .name _ => F.W
variable [Fintype F.W] [Nonempty F.W]
def Ora₆.law : (z : Ora₆ G) → PMF (z.Ans F Φ)
  | .group _ | .seed _ => Common.unif _ | .matrix .. => MoulinUnaided.EngineWire.matrix | .pair _ => Common.unif _ | .name _ => Common.unif _
variable (F Φ) in
abbrev Table := (z : Ora₆ G) → Option (z.Ans F Φ)
/-- A value modulo `P` for each opening of a round. -/
abbrev Veil := Fin 2097152 → Fp
/-- Two parties, the lesser first, and the input of the pad of a round, with its number. -/
abbrev Peers (G : Setup) := Fin G.n × Fin G.n
abbrev VeilInput (G : Setup) := ℕ × PadInput G
/-- The PRF on all inputs. On tags and on the pad of the key step it is that of `Ψ`. -/
structure Widest (Ψ : Wider Φ) where
  F : Φ.K → (Input G Piece Piece ⊕ PadInput G) ⊕ VeilInput G → ((Φ.Tag × Moulin.Engine.Dealt) × Pad) × Veil
  agrees : ∀ k x, (F k (.inl x)).1 = Ψ.F k x

/-! ## The layer around the channel code -/
variable {Ψ : Wider Φ} (Ξ : Widest Ψ) (p : Fin G.n → Fin G.n → B32)
/-- Each run with its party and view, the nonces that it got, the names of the pools so far, and whether a name came twice. -/
structure Notes (F : Face G) where
  (views : List (Fin G.n × Digest G)) (nonces : ℕ → Fin G.n → ℕ ⊕ ℕ) (names : List F.W) (twice : Prop)
variable (F Φ) in
abbrev Upper := Prog ((EngineWire.Move F Φ ⊕ EngineWire.Small Φ) ⊕ Ora₆ G ⊕ Peers G × VeilInput G)
  (Two (Asking F Φ) (Two (Ora₆.Ans F Φ) fun _ => Veil))
def pass (x : EngineWire.Move F Φ) : Upper F Φ x.Reply := .ask (.inl (.inl x)) .ret
def ora (z : Ora₆ G) : Upper F Φ (z.Ans F Φ) := .ask (.inr (.inl z)) .ret
/-- The zero-share of party `i` on the view `d`. The lesser party of a pair adds, and the other subtracts. -/
def veil (i : Fin G.n) (d : Digest G) : Upper F Φ Veil := List.sum <$> ((d.1.old.erase i).sort (· ≤ ·)).mapM fun j =>
  let x := (d.2.length + 1, min i j, max i j, chain (Φ.hash ∘ .inl) (nameOf d) d.2)
  (fun y : Veil => if i < j then y else -y) <$>
    if j ∈ G.C then (fun k => (Ξ.F k (.inr x)).2) <$> ora (.pair (p i j)) else .ask (.inr (.inr ((min i j, max i j), x))) .ret
/-- A party starts pools alone, and reads its keys with corrupt peers from its pair keys `p`. It pads the values that it opens. The name of a pool is
read at the last digest. The network names no key and no pool. A start does not test pair keys or an own key for zero or repeats, which the specification's start does. -/
def layer : (x : (EngineWire.Move F Φ ⊕ EngineWire.Small Φ) ⊕ Ora₆ G) → Notes F →
    Upper F Φ (Two (Asking F Φ) (Ora₆.Ans F Φ) x × Notes F)
  | .inr z, b => (·, b) <$> ora z
  | .inl (.inr y), b => .ask (.inl (.inr y)) fun r => .ret (r, b)
  | .inl (.inl (.key ..)), b => pure ((), b)
  | .inl (.inl (.base x)), b => (·, b) <$> pass (.base x)
  | .inl (.inl (.G x)), b => (·, b) <$> pass (.G x)
  | .inl (.inl (.start j t)), b => match t.kind with
    | .batch _ home no _ => do
      let _ ← (G.C.sort (· ≤ ·)).mapM fun c => do pass (.key (.inl (home, no)) j c (← ora (.pair (p j c))))
      (fun r => (r, if r then { b with views := b.views ++ [(j, t, [])] } else b)) <$> pass (.start j t)
    | _ => pure (false, b)
  | .inl (.inl (.begin c ns)), b =>
      (fun r => (r, if r.isSome then { b with nonces := update b.nonces c ns } else b)) <$> pass (.begin c ns)
  | .inl (.inl (.reply c r held sum tags)), b => do
    let some (i, d) := b.views[c]? | pure (none, b)
    let some m ← pass (.reply c r held sum tags) | pure (none, b)
    let d := (d.1, MoulinUnaided.EngineWire.bare { r with nonces := if d.2 = [] then b.nonces c else r.nonces } :: d.2)
    let z ← veil Ξ p i d
    pure (some { m with body.vals := m.body.vals.mapIdx fun n v => v + nth z n }, { b with views := b.views.set c (i, d) })
  | .inl (.inl (.pass c _ tags)), b => do
    let some (_, d) := b.views[c]? | pure (none, b)
    let id ← ora (.name (last d))
    (fun r => (r, if r.isSome then { b with names := id :: b.names, twice := b.twice ∨ id ∈ b.names } else b)) <$> pass (.pass c id tags)
variable (F Φ) in
/-- An adversary makes the moves of `Statement/EngineParts`, and calls the five oracles. -/
abbrev Caller (α : Type) := F.I × Crs G → Prog ((EngineWire.Move F Φ ⊕ EngineWire.Small Φ) ⊕ Ora₆ G) (Two (Asking F Φ) (Ora₆.Ans F Φ)) α
variable (A : Caller F Φ α)
/-- The adversary's output, and whether a name came twice. -/
def layered (x : F.I × Crs G) : Upper F Φ (α × Prop) :=
  (fun r => (r.1, r.2.twice)) <$> (A x).serve (layer Ξ p) ⟨[], fun _ _ => .inr 0, [], False⟩

/-! ## The network below the layer -/
variable (ρ : Moulin.Engine.Rules G) (K : After F α)
/-- Programs that leave the streams of honest pairs open, with one stream for each pair. -/
abbrev Streams (Φ : Suite G) : K.Z ⊕ Peers G × ((Input G Piece Piece ⊕ PadInput G) ⊕ VeilInput G) → Type :=
  Two K.V fun _ => ((Φ.Tag × Moulin.Engine.Dealt) × Pad) × Veil
/-- The network of `OnParts.paddedGame`, where all key names of a pair read one stream. -/
def below (Ψ : Wider Φ) (s : Crs G) : (x : (EngineWire.Move F Φ ⊕ EngineWire.Small Φ) ⊕ Ora₆ G ⊕ Peers G × VeilInput G) → EngineWire.Whole Φ × K.σ →
    Prog _ (Two (Streams K Φ) (Ora₆.Ans F Φ)) (Two (Asking F Φ) (Two (Ora₆.Ans F Φ) fun _ => Veil) x × EngineWire.Whole Φ × K.σ)
  | .inl x, t => (fun r => (r.1.1, r.1.2, r.2)) <$> ((lines Ψ ρ limits s x t.1).serve (atop K) t.2).via fun
      | .inl z => .ask (.inl (.inl z)) .ret | .inr y => .ask (.inl (.inr (y.1.2, .inl y.2))) fun r => .ret r.1
  | .inr (.inl z), t => .ask (.inr z) fun r => .ret (r, t)
  | .inr (.inr y), t => .ask (.inl (.inr (y.1, .inr y.2))) fun r => .ret (r.2, t)
/-- After the deal. The adversary wins by the rule of the later game, or if a name came twice. -/
def play (s : Crs G) (y : F.I × K.σ) : Prog _ (Two (Streams K Φ) (Ora₆.Ans F Φ)) Prop := do
  let (a, t) ← (layered Ξ p A (y.1, s)).serve (below ρ K Ψ s) ((.init, desk s, (EngineWire.Whole.init (Γ := Φ)).2.2), y.2)
  (· = true ∨ a.2) <$> (K.last a.1 t.2).via fun z => .ask (.inl (.inl z)) .ret
/-- The table `T` with the name `g` at the key, the seed `sd` at this name and the matrices `W` at this seed. -/
def written (T : Table F Φ) (pk : PK) (g sd : Dig) (W : Fin G.n → Matrix) : Table F Φ
  | .group x => if x = pk then some g else T (.group x)
  | .seed x => if x = g then some sd else T (.seed x)
  | .matrix x j => if x = sd then some (W j) else T (.matrix x j)
  | z => T z
variable (pk : F.I → PK) (T : F.I → Table F Φ) (pair : K.σ → Fin G.n → Fin G.n → B32) (known : F.I → Fin G.n → Fin G.n → B32)
/-- **The real game.** The five oracles start from the table `T`. All parties read their matrices under the seed of the key, and two honest parties read their
streams under the hash of their pair key. -/
def real : Prog K.Z K.V Prop := do
  let s : Crs G ← constants; let y ← K.init
  let ora (z : Ora₆ G) : Prog _ (Two K.V (Ora₆.Ans F Φ)) (z.Ans F Φ) := .ask (.inr z) .ret
  let game : Prog _ (Two K.V (Ora₆.Ans F Φ)) Prop := do
    let sd ← ora (.seed (← ora (.group (pk y.1)))); let W ← each _ fun j => ora (.matrix sd j)
    (play Ξ (pair y.2) A ρ K { s with W } y).via fun
      | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr x) => (Ξ.F · x.2) <$> ora (.pair (pair y.2 x.1.1 x.1.2)) | .inr z => ora z
  Prod.fst <$> game.serve (keeps Ora₆.law) (T y.1)
/-- **The write.** A fresh name at the key, a fresh seed at this name, and the matrices of `s` at this seed. -/
def write (i : F.I) (s : Crs G) : PMF (Table F Φ) := do pure (written (T i) (pk i) (← Common.unif _) (← Common.unif _) s.W)
/-- The game after the write, with the streams of honest pairs left open. This is the solver against the PRF. `known` reads the pair keys of corrupt parties. -/
def openGame : Prog _ (Streams K Φ) Prop := do
  let s ← constants; let y ← K.init.via fun z => .ask (.inl z) .ret
  Prod.fst <$> (play Ξ (known y.1) A ρ K s y).serve (keeps Ora₆.law) (← sample (write pk T y.1 s))
/-- The adversary of `Statement/EngineParts`, which also tells whether a name came twice. It makes the write, keeps the five oracles, draws the pads of honest
pairs, and names keys and pools. -/
def tracked : Asker F Φ (α × Prop) := fun x => do
  let T ← sample (write pk T x.1 x.2)
  let B := Prod.fst <$> (layered Ξ (known x.1) A x).serve
    (keeps (V' := Two (Ora₆.Ans F Φ) fun _ => Veil) fun | .inl z => z.law | .inr _ => Common.unif _) fun | .inl z => T z | .inr _ => none
  aside (V' := fun _ : Peers G × PadInput G => Pad) (fun _ => Common.unif _) ((Prod.fst <$> B.serve (paddingParts Ψ) .init).via fun
    | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1.2, y.2)) .ret)
end

/-! ## The joined game -/
variable {Γ : Setting} {P : Above Γ} (M : Model P.scheme) {C : Finset (Party Γ.ρ)} {R : ℕ} (Φ : Suite (setup Γ C R))
abbrev Attacker := Caller (rest C R M).face Φ (Forgery (types Γ))
/-- What the five oracles hold before the key shows. It may depend on the matrix of the key and its seed. -/
abbrev Early := Rho × Mat → Table (rest C R M).face Φ
variable {M Φ} {Ψ : Wider Φ} (Ξ : Widest Ψ) (pair : P.S.State → Party Γ.ρ → B32) (r : ℕ) (T : Early M Φ) (A : Attacker M Φ)
/-- **The chance of a forgery or of a name that comes twice**, with at most `r` runs of the engine. `pair` reads the pair keys of a party. -/
def forgery : ℝ := (Env.random P.ν).Pr
  (real Ξ A (rules r) ((rest C R M).after layout) (·.1.1.pk) (T ·.1.1.1) fun k i => pair (k.1.state i))
/-- The keys that the corrupt parties hold. -/
def known (st : Party Γ.ρ → Option P.S.State) (j c : Party Γ.ρ) : B32 := (st c).elim 0 (pair · j)
/-- The adversary of `Statement/EngineParts`, and the one over ideal coins. -/
def inner : OnParts.Attacker M Φ := fun x => Prod.fst <$> tracked Ξ A (·.1.1.pk) (T ·.1.1.1) (known pair ·.2) x
def reduce : Adversary P.scheme (Forgery (types Γ)) := OnParts.reduce r (inner Ξ pair T A)
/-- The bound of `OnParts.total`, with the term for the PRF under one key for each pair, if `x` bounds the chance over ideal coins. -/
def total (m q : ℕ) (x : ℝ) : ℝ :=
  let K := (rest C R M).after layout; let D := (draw (M := M)).after layout; let ν := naming limits (setup Γ C R); let B := inner Ξ pair T A
  MoulinUnaided.Engine.Shared.trapdoorTerms ν (rules r) D (OnParts.compile B) + Moulin.Engine.soundnessError r +
    Moulin.Engine.factor r * (MoulinUnaided.Engine.Shared.hidingTerms ν (rules r) D (OnParts.compile B) + x) +
    prfMany (.random P.ν) Ξ.F (openGame Ξ A (rules r) K (·.1.1.pk) (T ·.1.1.1) (known pair ·.2)) +
    collision (.random P.ν) (fun y => pure (Φ.hash y)) (toHash K (OnParts.openGame (rules r) K B)) + guesses Φ m q
/-- At most `m` messages to honest parties of the engine, `q` calls of `G`, `h` calls of the five oracles and `h` points that are read early, `k` calls of the
protocol's oracles, and `l / 2` moves that call no oracle. -/
structure Counts (m q h k l : ℕ) : Prop where
  messages : ∀ x, (A x).Calls (· matches .inl (.inl (.begin ..)) | .inl (.inl (.reply ..)) | .inl (.inl (.pass ..))) m
  hashes : ∀ x, (A x).Calls (· matches .inl (.inl (.G _)) | .inl (.inr _)) q
  tosses : m ≤ R
  calls : ∀ x, (A x).Calls Sum.isRight h
  early : ∀ a, {z | T a z ≠ none}.encard ≤ h
  oracles : ∀ x, Law.Calls (Sum.elim OnParts.isOracle fun _ => false) (A x) k
  moves : ∀ x, Law.Calls (Sum.elim OnParts.isMove fun _ => false) (A x) (l / 2)

/-! ## What the protocol must keep -/
variable (P M C R)
/-- Both parties of a pair hold one key. -/
def Even : Prop := Leaves (fun x => ∀ i j, pair (x.2.1 i) j = pair (x.2.1 j) i) P.setup
/-- **The guess of `t₁`.** With a chance of at most `ε`, the public key lies among `h` keys that are named with its matrix in view. -/
def Spread (h : ℕ) (ε : ℝ) : Prop := ∀ S : Rho × Mat → Set PK, (∀ a, (S a).encard ≤ h) →
  (Env.random P.ν).Pr ((fun x => x.1.1.pk ∈ S x.1.1.1) <$> P.setup) ≤ ε
/-- **Pair keys stay hidden.** Let a program make the moves of the game, store any shares as coins, call the oracles `k` times and name strings. With a
chance of at most `ε`, it names the key of two honest parties among at most `h` strings, or two such pairs hold one key. -/
def Hides (k h : ℕ) (ε : ℝ) : Prop := let K := (rest C R M).after layout
  ∀ B : (rest C R M).I → Prog (Top (rest C R M).face) (Top.Reply _) (Set B32),
  (∀ i, Law.Calls (· matches .base (.inl (.oracle _))) (B i) k) → (Env.random P.ν).Pr (do
    let y ← K.init; let S ← (B y.1).serve K.around y.2; let p i := pair (y.2.1.state i)
    pure (∃ i ∉ C, ∃ j ∉ C, i < j ∧ (S.1.encard ≤ h ∧ p i j ∈ S.1 ∨ ∃ i' ∉ C, ∃ j' ∉ C, i' < j' ∧ (i, j) ≠ (i', j') ∧ p i j = p i' j'))) ≤ ε
/-- Two names of pools agree by chance, a name is read before toss 3 opens, a commitment opens late or in two ways, or the responses are not unique. -/
def nameLoss (r m q h : ℕ) : ℝ := r ^ 2 / 2 ^ 257 + (4 * m * (2 * h + m) + 2 * (q + 520 * m) ^ 2) / 2 ^ 512 + 1 / 2 ^ 93000

/-! ## The claims -/
/-- **The pads cancel.** Under any oracles and streams, the zero-shares of the honest parties on one view sum to the part that comes from their corrupt peers. -/
def Cancels : Prop := ∀ (G : Setup) (F : Face G) (Φ : Suite G) (Ψ : Wider Φ) (Ξ : Widest Ψ) p g (d : Digest G), ∃ z : Fin G.n → Veil,
  (∀ i, fixed g (veil (F := F) Ξ p i d) = .pure (z i)) ∧ ∑ i ∈ d.1.old \ G.C, z i = ∑ i ∈ d.1.old \ G.C, ∑ j ∈ d.1.old ∩ G.C,
    let y := (Ξ.F (g (.inr (.inl (.pair (p i j))))) (.inr (d.2.length + 1, min i j, max i j, chain (Φ.hash ∘ .inl) (nameOf d) d.2))).2
    if i < j then y else -y
/-- **A forger with all values from the key is a forger over ideal coins**, but for the terms of the engine and its channels, the names, the early reads and
the guesses of pair keys. -/
def ToCoins : Prop := ∀ Γ (P : Above Γ) (M : Model P.scheme) C R (Φ : Suite (setup Γ C R)) (Ψ : Wider Φ) (Ξ : Widest Ψ) pair r T (A : Attacker M Φ)
  m q h k l ε₁ ε₂, Γ.ρ ∈ rows → #C < Γ.ρ.T → Counts T A m q h k l → Even P pair → Spread P h ε₁ → Hides P M C R pair k (2 * h + Γ.ρ.N ^ 2) ε₂ →
  forgery Ξ pair r T A ≤ total Ξ pair r T A m q (OnEngine.advantage M C (reduce Ξ pair r T A)) + nameLoss r m q h + (ε₁ + 2 * h / 2 ^ 512) + ε₂ ∧
  Moves k l (reduce Ξ pair r T A)

end Glaze.Game.OnKeys
