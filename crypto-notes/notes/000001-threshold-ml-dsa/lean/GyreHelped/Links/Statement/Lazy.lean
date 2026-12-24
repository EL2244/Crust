import GyreHelped.Engine.Statement.Lazy
import GyreHelped.Links.Statement.Stored
/-! # The solvers on real links draw by the names in use

The solvers in the bounds of `GyreHelped.Links.Statement.Stored` have four costs that grow with the number of names, which
may be as large as the number of digests. The forgers draw the engine's whole table. The distinguishers of the KEM draw two
private seeds for each name of a run and each party, and end on a rule that ranges over all runs and keys. The simulator searches
all names of runs for the name of a key. This file writes the same solvers without these four costs, and states the bounds for them.

**The solvers.** `onKem` is the client of the KEM service with a party's two seeds drawn when its step 2 or 3 first reads them.
`simulator` keeps a list of the runs for which a helper has named a key, each once, and searches this list alone (`runIn`). `wins` is
the rule for winning on lists that the last state gives: the runs with a process or a stored key, and the keys that their parties
opened, keep or store. The forgers run `Engine.Lazy.toBare`, which draws the engine's table by cells.

**Claims.** `SameSeeds` and `SameNames`: the solvers have the distributions of the written ones under every host. `Seeds`: a pair of
seeds is read at most once in each step 2 or 3. `Names`, `Moves` and `Cells`: against an adversary with `a` moves other than calls
of the oracle, the list holds at most `2a` runs and none twice, the simulator makes at most `2a` moves of the ideal game other than calls of its
hashes, and so each forger makes at most `4a` reads of cells. `Started`: these meet at most one cell for each start of a batch and
each step 3 of the links. `Unforgeable` and `Unforgeable65` are `HeldUnforgeable` and `HeldUnforgeable65`, the
bounds under the wider rule for winning (a forgery under any key that an honest party holds), with the same left side and these
solvers on the right. `Asks` and `Decapsulates` count their calls. `Held`: the rule on lists is the wider rule.

**Figures.** At `M = N = 25`, 128 and 1,024, `2^64` batches and `2^32` key generations, each started at every party, draw under `2^110`,
`2^117` and `2^126` values for cells (`Engine.Lazy.Small`), whatever the caps on processes and names.

**What stays.** One read of a stream draws `len ≥ 2^60` values, whether a party or the adversary reads it, since the game hands a
stream over whole. A helper deals and takes twice in a batch, on `M` streams each time, so `2^64` batches at 25 helpers draw under
`2^135` values for streams at `len = 2^60`, far more than for cells, and `2^58` batches pass `2^128`. A call of the adversary at a stream, under any key that it makes up, is no
counted move and costs each solver as much. So at `len = 2^60` these draws stay under `2^128` only for up to `2^68` reads of streams in
all, and `Q = 2^128` calls draw `2^188` values, near the price of the problems that the solvers solve. `GyreHelped.Links.Statement.Places`
removes this cost for adversaries that read streams one place a call. The keys and encapsulations of the `R` runs that may start
are made ahead. These draws are written in the programs and are not counted by a claim. Work is not counted either. As written,
each call of the hash scans lists of up to `Q` entries, a decapsulation scans all links, and each move replays its process's plan. -/
noncomputable section
namespace GyreHelped.Links.Lazy
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open scoped BigOperators

/-! ## Seeds drawn when first read -/

section Seeds
variable {N : Net} {κ : Capsule Key} {S : ℕ}
/-- The real service, with reads of a party's two private seeds in a run. -/
abbrev Seeded (N : Net) (κ : Capsule Key) (S : ℕ) :=
  Prog ((Kem.Ask κ (N.Pair S) (N.Link S) ⊕ N.Raw κ) ⊕ N.R × N.P) (Two (Two Kem.Ask.Reply Net.Raw.Out) fun _ => Key × Key)
/-- The run and the party whose seeds a call reads: those of a step 2 or 3. -/
def seedsOf : N.Ask κ → Option (N.R × N.P) | .second r a .. | .third r a .. => some (r, a) | _ => none
/-- The answer to a call: read the seeds, if the call has them, and answer as `Net.real` does with these seeds in all places. -/
def real (pub : N.Pair S → κ.EK) (x : N.Ask κ) (u : N.Ends κ × List N.R) : Seeded N κ S (x.Reply × N.Ends κ × List N.R) := do
  let own : Key × Key ← (seedsOf x).elim (pure 0) fun c =>
    call (R := Two (Two Kem.Ask.Reply Net.Raw.Out) fun _ => Key × Key) (.inr c)
  (Net.real pub (fun _ _ => own) x u).via fun y => call (R := Two (Two Kem.Ask.Reply Net.Raw.Out) fun _ => Key × Key) (.inl y)
/-- The client, run once against these answers. -/
def seeded (S : ℕ) (B : N.Client κ) (pub : N.Pair S → κ.EK) : Seeded N κ S Prop :=
  Prod.fst <$> (B fun a => pub (none, a)).serve (real pub) (fun _ _ => .idle, [])
/-- The client on the real links, with seeds and values of the oracle drawn when they are first read. -/
def onKem (S : ℕ) (B : N.Client κ) : Kem.Client κ (N.Pair S) (N.Link S) := fun pub =>
  aside Net.Raw.law (aside (fun _ => unif (Key × Key)) (seeded S B pub))
end Seeds

/-! ## A search of the names in use -/

variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} (cap : Cap p)
/-- The least run in the list `l` whose key has the name `kid`. -/
def runIn (l : List (Run p)) (c : Core p) (kid : Digest) : Option (Run p) :=
  (l.filter fun r => (c.kids r).map (·.1) = some kid).argmin id
/-- `Core.meaning`, with the run of a key found in the list `l`. -/
def meaning (l : List (Run p)) (c : Core p) : Node p → Option (Meaning p)
  | .batch kid t ns => (runIn l c kid).bind fun r => if ∃ a, (a, r, ns a) ∈ c.starts then
      some (.batch ⟨r, t, fun a => cap.number c.starts a (ns a)⟩ []) else none
  | .label kid rid rq pub => (runIn l c kid).bind fun r => match c.get rid with
    | some (.batch b []) => if b.run = r then some (.label ⟨b, c.request cap rq, pub⟩)
        else if ∃ i, (i, r, rq.nonces i) ∈ c.nonces then some (.stray r) else none
    | _ => if ∃ i, (i, r, rq.nonces i) ∈ c.nonces then some (.stray r) else none
  | x => c.meaning cap x
/-- `Core.note`, with that meaning. -/
def note (l : List (Run p)) (c : Core p) (x : Node p) (d : Digest) : Core p := if x ∈ c.hashed then c else
  { c with hashed := x :: c.hashed, means := c.means ++ ((meaning cap l c x).map (d, ·)).toList }
/-- The list of runs after a signal: a run joins it when a helper first names its key. -/
def named (l : List (Run p)) : Signal p L → List (Run p) | .kid _ r .. => l.insert r | _ => l
/-- The simulator's answer to a call of the parties' code, as `Links.respond`, with the list beside its record. -/
def respond {S : ℕ} (z : Kem.Seeds κ ((net p L).Pair S) ((net p L).Link S)) :
    (x : Call p L κ) → ((net p L).Book κ × Core p) × List (Run p) →
      Outer p L κ (x.Reply × ((net p L).Book κ × Core p) × List (Run p))
  | .inr (.inl (.hash x)), (u, l) => (fun (d : Digest) => (d, (u.1, note cap l u.2 x d), l)) <$> table (.inl (.hash x))
  | .inr (.inr x), (u, l) => (fun y => (y.1, y.2, named l x)) <$> Links.respond cap z (.inr (.inr x)) u
  | x, (u, l) => (fun y => (y.1, y.2, l)) <$> Links.respond cap z x u
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- The adversary and the parties' code on shadows, run once against these answers. -/
def run (𝒜 : Adversary p L κ) (z : Kem.Seeds κ ((net p L).Pair cap.runs) ((net p L).Link cap.runs)) :
    Outer p L κ (((Run p × Bytes × Sig) × State p L) × ((net p L).Book κ × Core p) × List (Run p)) :=
  ((𝒜 fun a => (z.keys (none, a)).1).serve (answerWith Role.Bad cap.n H expandA sl) .empty).serve (respond cap z)
    ((.empty, .empty), [])
/-- **The simulator** that searches the names in use. -/
def simulator (𝒜 : Adversary p L κ) : Engine.Adversary p L := do
  let z ← sample (Kem.seeds κ ((net p L).host (S := cap.runs)))
  aside Own.law ((fun y => y.1.1) <$> run cap H expandA sl 𝒜 z)

/-! ## The rule for winning, on lists -/

/-- The runs with a process of key generation or a stored key. -/
def runs (s : State p L) : List (Run p) := s.keys.map (·.core.run) ++ s.accepted.map (·.2.1)
/-- The values of `ρ` in a view: each sealed list that follows a list. -/
def seedsIn (V : List (Input 1)) : List Rho :=
  V.tails.filterMap fun | .listed _ :: .sealed pr :: _ => some (Key.rhoOf (Key.atZero 32 pr)) | _ => none
/-- The keys in a view: each pair of sealed lists that follows a list. -/
def keysIn (V : List (Input 1)) : List (Rho × Vec 6 Fq) := V.tails.filterMap fun
  | .listed _ :: .sealed pr :: .sealed pt :: _ => some (Key.rhoOf (Key.atZero 32 pr), Key.atZero (6 * 256) pt) | _ => none
/-- The views of the helpers' processes in run `r`. -/
def views (s : State p L) (r : Run p) : List (List (Input 1)) :=
  (List.finRange p.M).filterMap fun a => (s.keyProc (.inl a) r).map (·.core.view)
/-- The keys of run `r` that helpers opened or keep, and that holders store. -/
def keysOf (s : State p L) (r : Run p) : List (Rho × Vec 6 Fq) :=
  (views s r).flatMap keysIn ++ ((List.finRange p.M).filterMap fun a => (s.helperKey expandA sl a r).map fun k => (k.2.rho, k.2.t)) ++
    (List.finRange p.N).filterMap fun i => (s.holderKey expandA sl i r).map (·.2.2)
/-- The rule: a forgery under the key that the game reads for a run that counts, within the caps, or a key or a `ρ` on these lists
that does not count. -/
def wins (count n : ℕ) (y : Run p × Bytes × Sig) (s : State p L) : Prop :=
  y.1 ∈ s.born ∧ Verifies H expandA ((s.keyOf expandA y.1).1.1, (s.keyOf expandA y.1).2) y.2.1 y.2.2 ∧ ¬ s.Signed y.1 y.2.1 ∧
      s.born.length ≤ count ∧ (∀ r ∈ s.born, #(s.lanes r) ≤ n) ∨
    ∃ r ∈ runs s, (∃ pk ∈ keysOf expandA sl s r, ¬ s.Counts expandA r pk) ∨
      ∃ rho ∈ (views s r).flatMap seedsIn, ¬ (r ∈ s.born ∧ rho = (s.keyOf expandA r).1.1)

/-! ## The claims -/

/-- **One distribution, seeds.** Under every host, the client with seeds on demand has the distribution of `Net.onKem`. -/
def SameSeeds : Prop := ∀ (N : Net) (κ : Capsule Key) (B : N.Client κ) (S : ℕ) pub, (onKem S B pub).Same (Net.onKem S B pub)
/-- **Few seeds.** A client with at most `a` steps 2 and 3 has at most `a` pairs of seeds read. -/
def Seeds : Prop := ∀ (N : Net) (κ : Capsule Key) (B : N.Client κ) (S a : ℕ), (∀ e, (B e).Calls Net.Ask.opens a) →
  ∀ pub, (seeded S B pub).Calls Sum.isRight a
/-- **One distribution, names.** Under every host, the simulator on its list has the distribution of `Links.simulator`. -/
def SameNames : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ), (simulator cap H expandA sl 𝒜).Same (Links.simulator cap H expandA sl 𝒜)
/-- A move other than a call of the oracle. -/
def acts : Move p L κ → Bool | .oracle _ | .raw _ => false | _ => true
/-- **Few names.** Against an adversary with at most `a` such moves, the list, which only grows, ends with at most `2a` runs, none twice. -/
def Names : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (a : ℕ), (∀ keys, (𝒜 keys).Calls acts a) →
  ∀ z, Leaves (fun y => y.2.2.length ≤ 2 * a ∧ y.2.2.Nodup) (run cap H expandA sl 𝒜 z)
/-- **Few moves.** The simulator then makes at most `2a` moves of the ideal game other than calls of its hashes. -/
def Moves : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (a : ℕ), (∀ keys, (𝒜 keys).Calls acts a) →
  (simulator cap H expandA sl 𝒜).Calls Engine.Lazy.acts (2 * a)
/-- **Few reads.** Each forger below then makes at most `4a` reads of cells of the engine's table. -/
def Cells : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (g n a : ℕ), (∀ keys, (𝒜 keys).Calls acts a) →
  ∀ pk, (Engine.Lazy.code H expandA sl g n (simulator cap H expandA sl 𝒜) pk).Calls Sum.isRight (4 * a)
/-- **Cells follow starts.** Against an adversary with at most `b` moves that start a batch and `r` steps 3 of the links, at any party,
each forger reads the cells of at most `b` batches and `r` runs. -/
def Started : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (g n b r : ℕ), (∀ keys, (𝒜 keys).Calls (fun mv => mv matches .start ..) b) →
    (∀ keys, (𝒜 keys).Calls (fun mv => mv matches .third ..) r) → ∀ pk, Leaves (fun y => #y.2.toLeft ≤ b ∧ #y.2.toRight ≤ r)
  ((Engine.Lazy.code H expandA sl g n (simulator cap H expandA sl 𝒜) pk).serve (Engine.Lazy.noting H expandA) ∅)

section Joined
open Common.Regularity
/-- **Unforgeability on real links**, as `Links.HeldUnforgeable`, with these solvers on the right. -/
def Unforgeable : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p lock κ) (count n Q Nn Qc QG Qb Rk passes : ℕ), p.Ok →
    lock.ℓ * sl.d ≤ 3124 → Counted cap H expandA sl 𝒜 Q Nn Qc QG Qb Rk → 6 ≤ passes →
  let W : World := .plain H expandA
  let G := ends H expandA sl cap.n (HeldWins H expandA sl count n) 𝒜
  let B₁ (g : ℕ) := Layer.toOnline H expandA p.T
    (Bare.toLayer H expandA lock p.Cs (Engine.Lazy.toBare H expandA sl g n (simulator cap H expandA sl 𝒜)))
  let B₂ (g : ℕ) := Online.toWrapped H expandA (B₁ g)
  Kem.chance (net p lock).host false (Net.onKem cap.runs G) ≤
    ∑ g ∈ range count, (W.euf65 true passes (prep.toStock H expandA passes (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe maskKey (Online.lieTest H expandA true (B₁ g) τ) -
        W.mlwe maskKey (Online.lieTest H expandA false (B₁ g) τ) + W.mlwe maskKey (prep.test H expandA passes (B₂ g) τ)) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk +
    terms (onKem cap.runs (ends H expandA sl cap.n (wins H expandA sl count n) 𝒜)) Q Nn
/-- **The same with the MLWE terms at ML-DSA-65's own instance**, as `Links.HeldUnforgeable65`. -/
def Unforgeable65 : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p lock κ) (count n Q Nn Qc QG Qb Rk passes : ℕ), p.Ok →
    lock.ℓ * sl.d ≤ 3124 → Counted cap H expandA sl 𝒜 Q Nn Qc QG Qb Rk → 6 ≤ passes →
  let W : World := .plain H expandA
  let G := ends H expandA sl cap.n (HeldWins H expandA sl count n) 𝒜
  let B₁ (g : ℕ) := Layer.toOnline H expandA p.T
    (Bare.toLayer H expandA lock p.Cs (Engine.Lazy.toBare H expandA sl g n (simulator cap H expandA sl 𝒜)))
  let B₂ (g : ℕ) := Online.toWrapped H expandA (B₁ g)
  Kem.chance (net p lock).host false (Net.onKem cap.runs G) ≤
    ∑ g ∈ range count, (W.euf65 true passes (prep.toStock H expandA passes (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H expandA passes (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk +
    terms (onKem cap.runs (ends H expandA sl cap.n (wins H expandA sl count n) 𝒜)) Q Nn
/-- **Signatures asked for**: each forger of the stock signer in these bounds asks for at most `n` signatures. -/
def Asks : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p lock κ) (g n Q Nn Qc QG Qb Rk passes : ℕ), p.Ok →
    lock.ℓ * sl.d ≤ 3124 → Counted cap H expandA sl 𝒜 Q Nn Qc QG Qb Rk →
  ∀ pk, (prep.toStock H expandA passes (Online.toWrapped H expandA (Layer.toOnline H expandA p.T (Bare.toLayer H expandA lock p.Cs
    (Engine.Lazy.toBare H expandA sl g n (simulator cap H expandA sl 𝒜))))) pk).Calls Sum.isRight n
end Joined
/-- **Decapsulations asked for**, under any rule at the end: against an adversary that makes at most `a` moves `second` and `third`, each distinguisher of
the KEM in these bounds asks for at most `(M + N) a` decapsulations and has at most `a` pairs of seeds read. -/
def Decapsulates : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (φ : Run p × Bytes × Sig → State p L → Prop) (a : ℕ),
    (∀ keys, (𝒜 keys).Calls (fun | .second .. | .third .. => true | _ => false) a) →
  let G := ends H expandA sl cap.n φ 𝒜
  (∀ m w, (Kem.opener (net p L).host (onKem cap.runs G) m w).Calls Sum.isRight ((p.M + p.N) * a)) ∧
    ∀ pub, (seeded cap.runs G pub).Calls Sum.isRight a
/-- **The rule on lists is the wider rule.** -/
def Held : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (H : Bytes → Out) (expandA : Rho → Mat) (count n : ℕ)
    (y : Run p × Bytes × Sig) (s : State p L), wins H expandA sl count n y s ↔ HeldWins H expandA sl count n y s
end GyreHelped.Links.Lazy
