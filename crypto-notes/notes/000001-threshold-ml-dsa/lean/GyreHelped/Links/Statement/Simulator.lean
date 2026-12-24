import GyreHelped.Links.Statement.Real
/-! # The simulator, and the claims on real links

The simulator plays an adversary of the engine on real links inside the ideal game `GyreHelped.Engine.game`. It runs the
ideal link service on seeds and tables of its own, and the parties' own code on *shadows* of the processes, which read streams
with corrupt peers alone. A shadow's values are void, but its plan stands where the true one does, since that place follows
from the public view. The simulator answers each signal of the code by a move of the ideal game: it names the streams and
masks with corrupt peers as the shadow read them, and takes the values that go out from the ideal game.

**Meanings.** A digest gets a *meaning* when it is first made, from the meanings of the digests in its input: a view of a key
generation or of a batch, a label, or a step of a chain of signing. An honest nonce stands for its number, and any other value
in its place for a number above the cap on processes, one for each of the `2^512` values. The name of a run's key is the one
that the least honest helper fixes at its last echo. Calls of the coin hash and of `G` at a digest with a meaning pass on to
the ideal game, and the simulator's own table answers the others.

**The claims.** `Mimics`: on the ideal links, the game is won, or an input is used in two runs, no more often than the ideal
game is won by the simulator, but for `Q²/2^512`: a new digest or nonce meets one that was made or named before. `Linked`
joins this with `Kem.Provides` and `Hides`, and `Unforgeable` and `Unforgeable65` join it with the engine's bounds. The terms
are the design's: `n_ct` terms of IND-CCA security and of failed decapsulation, `(4 Q + n_ct²)/2^256`, `N_p N_n²/2^257`
and `Q²/2^512`. Here `N_p` counts the honest parties, and `Q` all calls of the oracle by the adversary and by the parties' code
outside the links' three steps, where a test of MACs counts once. `n_ct = 2 R N_p (N_p - 1)` counts the encapsulations between
honest parties in the at most `R` key generations that start (`Cap.runs`). No term reads the number of names of runs, which may
be as large as the number of digests. What `n_ct²/2^256` covers is said with `Hides`.

**Figures.** At `Q = 2^128` the terms `4 Q/2^256` and `Q²/2^512` are `2^-126` and `2^-256`. At 50 honest parties, `R = 2^32` and
`N_n = 2^64`, `n_ct` is under `2^45`, so that `n_ct²/2^256` is under `2^-166`, the failures of ML-KEM-1024 (`2^-174.8` each) under
`2^-129`, and the term of seeds under `2^-123`.

**Cost.** `Asks` counts the signatures that the forger of the stock signer asks for, and `Decapsulates` the decapsulations
of the distinguishers of the KEM. As written, one read of a stream draws `len ≥ 2^60` values, and the forgers of the engine's bound
draw a table with a place for each list of numbers up to the ideal cap, which is over `2^512`. Two more costs grow with the number of
names of runs: `Net.onKem` draws both private seeds for every name and party, so each distinguisher of the KEM draws a table of
`p.runs (M + N)` places, and `Core.runOf` searches the list of all names. `GyreHelped.Links.Statement.Lazy` states the same bounds
for solvers that draw the table by cells and the seeds as they are first read, and search the names in use. `GyreHelped.Links.Statement.Places`
states them for solvers that draw streams place by place. The simulator, and so each forger and solver that runs it, also makes the KEM keys and the `n_ct`
encapsulations of the `R` runs that may start, as each distinguisher of the KEM does. Calls are classical, and the KEM, the hash `H`
and ExpandA are parameters. -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels Polynomial GyreHelped.Engine
open scoped BigOperators
variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}

/-- The caps of the game on links: `n` on processes and nonces of each kind, and `runs` on the key generations that start.
The ideal game's cap leaves room above `n` for one number for each value of 64 bytes. The game on links does not read the ideal cap, and no term of the bounds does. -/
structure Cap (p : Setup) where (n runs : ℕ) (room : n + 2 ^ 512 ≤ p.procs)
/-- What a digest stands for. A label under a run's key is *stray* if its request names for some honest holder a nonce that this holder drew under that key, and
its `rid` has no meaning as the name of a batch of that run; the simulator never reads
this mark, which serves the proof that no input is used in two runs. -/
inductive Meaning (p : Setup)
  | key (r : Run p) (V : List (Input 1)) | batch (rid : Rid p) (V : List (Input p.κ)) | label (lab : Label p) | stray (r : Run p)
  | d1 (d : Bare.D1 (Name p)) | d2 (d : Bare.D2 (Name p)) | d3 (d : Bare.D3 (Name p))
/-- The inputs that were hashed, the meanings, the name of each run's key with the view of its last echo, and the nonces of
helpers' batches and of holders, in order, with their parties and runs. -/
structure Core (p : Setup) where
  (hashed : List (Node p)) (means : List (Digest × Meaning p)) (kids : Run p → Option (Digest × List (Input 1)))
  (starts : List (Fin p.M × Run p × Digest)) (nonces : List (Fin p.N × Run p × Digest))
def Core.empty : Core p := ⟨[], [], fun _ => none, [], []⟩
variable (cap : Cap p)
/-- The number above the cap that stands for the value `v`. -/
def Cap.above (v : Digest) : Nonce p := ⟨cap.n + v.value, by have := v.value.2; have := cap.room; omega⟩
/-- The number of the nonce `v` of party `a` in the list `l`, or else the number above the cap. -/
def Cap.number {ι : Type} (l : List (ι × Run p × Digest)) (a : ι) (v : Digest) : Nonce p :=
  let n := l.findIdx fun y => y.1 = a ∧ y.2.2 = v
  if h : n < l.length ∧ n < cap.n then ⟨n, by have := cap.room; omega⟩ else cap.above v
namespace Core
variable (c : Core p)
def get (d : Digest) : Option (Meaning p) := (c.means.find? (·.1 = d)).map (·.2)
/-- The run whose key has the name `kid`. -/
def runOf (kid : Digest) : Option (Run p) := (List.finRange p.runs).find? fun r => (c.kids r).map (·.1) = some kid
def label (d : Digest) : Option (Label p) := (c.get d).bind fun | .label lab => some lab | _ => none
/-- A request with numbers in place of nonces. -/
def request (rq : Request p) : Engine.Request p := ⟨rq.groups, rq.signers, fun i => cap.number c.nonces i (rq.nonces i), rq.level, rq.senders⟩
/-- The meaning of a new digest. A batch has one if its list holds a nonce that an honest helper drew under the key that it
names. -/
def meaning : Node p → Option (Meaning p)
  | .name r => some (.key r [])
  | .keyNext d i => (c.get d).bind fun | .key r V => some (.key r (V ++ [i])) | _ => none
  | .kid .. => none
  | .batch kid t ns => (c.runOf kid).bind fun r => if ∃ a, (a, r, ns a) ∈ c.starts then
      some (.batch ⟨r, t, fun a => cap.number c.starts a (ns a)⟩ []) else none
  | .next d i => (c.get d).bind fun | .batch rid V => some (.batch rid (V ++ [i])) | _ => none
  | .label kid rid rq pub => (c.runOf kid).bind fun r => match c.get rid with
    | some (.batch b []) => if b.run = r then some (.label ⟨b, c.request cap rq, pub⟩)
        else if ∃ i, (i, r, rq.nonces i) ∈ c.nonces then some (.stray r) else none
    | _ => if ∃ i, (i, r, rq.nonces i) ∈ c.nonces then some (.stray r) else none
  | .attempt lab g l msg => (c.label lab).map fun b => .d1 ((b, g, l), msg)
  | .reply d e => (c.get d).bind fun | .d1 a => some (.d2 (a.1, a.2, e)) | _ => none
  | .replies d psi psi' => (c.get d).bind fun | .d2 a => some (.d3 (a.1, a.2.1, a.2.2, psi, psi')) | _ => none
/-- The record after the input `x` was hashed to `d`. -/
def note (x : Node p) (d : Digest) : Core p := if x ∈ c.hashed then c else
  { c with hashed := x :: c.hashed, means := c.means ++ ((c.meaning cap x).map (d, ·)).toList }
/-- The ideal game's input for a call of the coin hash, and for a call of `G`. -/
def coin (d : Digest) (t : Tag) : Option (CoinIn p) := (c.get d).bind fun
  | .key r V => some (.inr (r, V), t) | .batch rid V => some (.inl (rid, V), t) | _ => none
def lock (d : Digest) (j : Fin p.N) (g : L.F) : Option (GIn p L) := (c.get d).bind fun | .d3 a => some (a, j, g) | _ => none
/-- The record after a signal. -/
def after : Signal p L → Core p
  | .start j r _ v => { c with starts := c.starts ++ [(j, r, v)] }
  | .nonce i r v => { c with nonces := c.nonces ++ [(i, r, v)] }
  | .kid j r kid V => if j ∈ p.first ∧ c.kids r = none then { c with kids := update c.kids r (some (kid, V)) } else c
  | _ => c
end Core

/-! ## The simulator -/

/-- The simulator's own tables: for digests, coins and `G` where they have no meaning, and those of the ideal links. -/
abbrev Own (p : Setup) (L : Layer.LockField) (κ : Capsule Key) := In p L ⊕ (net p L).Cell κ
abbrev Own.Out : Own p L κ → Type := Two In.Out Net.Cell.Out
def Own.law : (x : Own p L κ) → PMF x.Out | .inl x => x.law | .inr x => x.law
/-- It calls the ideal game and its own tables. -/
abbrev Outer (p : Setup) (L : Layer.LockField) (κ : Capsule Key) :=
  Prog (Engine.Move p L ⊕ Own p L κ) (Two Engine.Move.Reply Own.Out)
def move (mv : Engine.Move p L) : Outer p L κ mv.Reply := call (R := Two Engine.Move.Reply Own.Out) (.inl mv)
def table (x : Own p L κ) : Outer p L κ x.Out := call (R := Two Engine.Move.Reply Own.Out) (.inr x)
def done {α : Type} (c : Outer p L κ α) : Outer p L κ Unit := (fun _ => ()) <$> c
/-- A call of the oracle. -/
def look (c : Core p) : (x : In p L) → Outer p L κ (x.Out × Core p)
  | .hash x => (fun (d : Digest) => (d, c.note cap x d)) <$> table (.inl (.hash x))
  | .coin d t => (·, c) <$> (c.coin d t).elim (table (.inl (.coin d t))) fun y => move (.coin y)
  | .lock d j g => (·, c) <$> (c.lock d j g).elim (table (.inl (.lock d j g))) fun y => move (.oracle y)
/-- The move of the ideal game for a signal. To strike a nonce with no take, it names a batch that no process can join. -/
def hear (c : Core p) : (x : Signal p L) → Outer p L κ x.Reply
  | .keygen x r => done (move (.keygen x r))
  | .start j r t _ => done (move (.start j r t))
  | .join n rid => match c.get rid with | some (.batch b []) => done (move (.join n b.nonces)) | _ => pure ()
  | .values n st named _ => match st with
    | .deal => move (.deal n named) | .echo => move (.echo n) | _ => move (.send n)
  | .moved n st named => match st with
    | .take got => done (move (.take n named got)) | .shown o => done (move (.shown n o)) | .pass _ => done (move (.pass n))
    | .lists Ls => done (move (.lists n Ls)) | .sealed Ls _ => done (move (.sealed n Ls)) | .toss => done (move (.toss n))
    | _ => pure ()
  | .kid .. => pure ()
  | .handoff n lab masks _ => (c.label lab).elim (pure []) fun b => move (.handoff n b.req masks)
  | .nonce i _ _ => done (move (.nonce i))
  | .accept y ok => done <| match (c.label y.lab).filter fun _ => ok with
    | some b => move (.accept y.i b y.masks)
    | none => move (.accept y.i ⟨⟨y.run, 0, fun _ => cap.above 0⟩, c.request cap y.rq, y.pub⟩ 0)
  | .receive i r y m named => (c.kids r).elim (pure ()) fun k => done (move (.receive i r ⟨k.2, fun a => ((y a).getD · 0), m, named⟩))
  | .round1 a msg _ => (c.label a.2.2.1).elim (pure 0) fun b => (·.getD 0) <$> move (.round1 (b, a.2.2.2) a.1 msg)
  | .round2 a e _ => (c.label a.2.2.1).elim (pure 0) fun b => (·.getD 0) <$> move (.round2 (b, a.2.2.2) a.1 e)
  | .round3 a psi psi' _ => (c.label a.2.2.1).elim (pure none) fun b => move (.round3 (b, a.2.2.2) a.1 psi psi')
/-- The simulator's answer to a call of the parties' code, with the seeds `z` of the ideal links. -/
def respond {S : ℕ} (z : Kem.Seeds κ ((net p L).Pair S) ((net p L).Link S)) :
    (x : Call p L κ) → (net p L).Book κ × Core p → Outer p L κ (x.Reply × (net p L).Book κ × Core p)
  | .inl x, u => (fun y => (y.1, y.2, u.2)) <$> (Net.ideal z x u.1).via fun w => table (.inr w)
  | .inr (.inl x), u => (fun y => (y.1, u.1, y.2)) <$> look cap u.2 x
  | .inr (.inr x), u => (·, u.1, u.2.after x) <$> hear cap u.2 x
variable (H : Bytes → Out) (expandA : Rho → Mat) (sl : Key.Slots L)
/-- **The simulator**: the adversary of the ideal game. -/
def simulator (𝒜 : Adversary p L κ) : Engine.Adversary p L := do
  let z ← sample (Kem.seeds κ ((net p L).host (S := cap.runs)))
  aside Own.law ((fun y => y.1.1) <$> ((𝒜 fun a => (z.keys (none, a)).1).serve
    (answerWith Role.Bad cap.n H expandA sl) .empty).serve (respond cap z) (.empty, .empty))

/-! ## The claims -/

/-- The calls of the oracle in the parties' code and by the adversary, outside the three steps of the links. -/
def Call.isOracle : Call p L κ → Bool
  | .inl (.first ..) | .inl (.second ..) | .inl (.third ..) | .inr (.inr _) => false
  | _ => true
/-- The counts. With the parties' code, the adversary makes at most `Q` calls of the oracle, and each party draws at most `Nn`
nonces. It calls the coin hash or has a process toss at most `Qc` times, calls `G` or asks for a round 3 at most `QG` times,
and starts at most `Qb` signing batches and ends the links of at most `Rk` key generations at the least honest helper. The
simulator calls `G` only for the adversary's own calls, so the round 3s in `QG` are slack, as the design's `Q_s T` is. -/
def Counted (𝒜 : Adversary p L κ) (Q Nn Qc QG Qb Rk : ℕ) : Prop := ∀ keys,
  (served cap.n H expandA sl 𝒜 keys).Calls Call.isOracle Q ∧
  (∀ a, (served cap.n H expandA sl 𝒜 keys).Calls (Sum.elim (Net.Ask.draws a) fun _ => false) Nn) ∧
  (𝒜 keys).Calls (fun | .oracle (.coin ..) | .step _ .toss => true | _ => false) Qc ∧
  (𝒜 keys).Calls (fun | .oracle (.lock ..) | .round3 .. => true | _ => false) QG ∧
  (𝒜 keys).Calls (fun | .start j .. => decide (j ∈ p.first) | _ => false) Qb ∧
  (𝒜 keys).Calls (fun | .third (.inl j) .. => decide (j ∈ p.first) | _ => false) Rk
/-- **On ideal links, the simulator follows the parties.** The game is won, or an input is used in two runs, at most as often
as the simulator wins the ideal game, but for digests or nonces that meet; and the simulator keeps the ideal game's counts. -/
def Mimics : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (count n Q Nn Qc QG Qb Rk : ℕ), p.Ok →
    Counted cap H expandA sl 𝒜 Q Nn Qc QG Qb Rk →
  Net.chance cap.runs (game cap.n H expandA sl count n 𝒜) ≤
      (Layer.W H expandA).Pr (Engine.game H expandA sl count n (simulator cap H expandA sl 𝒜)) + (Q : ℝ) ^ 2 / 2 ^ 512 ∧
    Bounded (simulator cap H expandA sl 𝒜) Qc QG Qb Rk
/-- The design's terms for links: IND-CCA security and failure of decapsulation for each link, guesses of keys and MACs,
repeated seeds of nonces, and digests or nonces that meet. -/
def terms {S : ℕ} (B : Kem.Client κ ((net p L).Pair S) ((net p L).Link S)) (Q Nn : ℕ) : ℝ :=
  let nct : ℝ := Fintype.card ((net p L).Link S)
  ∑ m, κ.kem.cca Env.closed (Kem.opener (net p L).host B m) + nct * κ.failure + (4 * Q + nct ^ 2) / 2 ^ 256 +
    #(net p L).honest * (Nn : ℝ) ^ 2 / 2 ^ 257 + (Q : ℝ) ^ 2 / 2 ^ 512
/-- **The engine on real links** is won no more often than the ideal game by the simulator, but for the design's terms. -/
def Linked : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p) (H : Bytes → Out)
    (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (count n Q Nn Qc QG Qb Rk : ℕ), p.Ok →
    Counted cap H expandA sl 𝒜 Q Nn Qc QG Qb Rk →
  let B := Net.onKem cap.runs (game cap.n H expandA sl count n 𝒜)
  Kem.chance (net p L).host false B ≤
      (Layer.W H expandA).Pr (Engine.game H expandA sl count n (simulator cap H expandA sl 𝒜)) + terms B Q Nn ∧
    Bounded (simulator cap H expandA sl 𝒜) Qc QG Qb Rk

section Joined
open Common.Regularity
/-- **Unforgeability on real links**: the bound of `Engine.Unforgeable` for the simulator, and the terms for links. -/
def Unforgeable : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p lock κ) (count n Q Nn Qc QG Qb Rk passes : ℕ), p.Ok →
    lock.ℓ * sl.d ≤ 3124 → Counted cap H expandA sl 𝒜 Q Nn Qc QG Qb Rk → 6 ≤ passes →
  let W : World := .plain H expandA
  let B := Net.onKem cap.runs (game cap.n H expandA sl count n 𝒜)
  let B₁ (g : ℕ) := Layer.toOnline H expandA p.T
    (Bare.toLayer H expandA lock p.Cs (toBare H expandA sl g n (simulator cap H expandA sl 𝒜)))
  let B₂ (g : ℕ) := Online.toWrapped H expandA (B₁ g)
  Kem.chance (net p lock).host false B ≤ ∑ g ∈ range count, (W.euf65 true passes (prep.toStock H expandA passes (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe maskKey (Online.lieTest H expandA true (B₁ g) τ) -
        W.mlwe maskKey (Online.lieTest H expandA false (B₁ g) τ) + W.mlwe maskKey (prep.test H expandA passes (B₂ g) τ)) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk +
    terms B Q Nn
/-- **The same with the MLWE terms at ML-DSA-65's own instance**, as `Engine.Unforgeable65`. The bound also rests on IND-CCA
security of the KEM and on the random oracles. -/
def Unforgeable65 : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p lock κ) (count n Q Nn Qc QG Qb Rk passes : ℕ), p.Ok →
    lock.ℓ * sl.d ≤ 3124 → Counted cap H expandA sl 𝒜 Q Nn Qc QG Qb Rk → 6 ≤ passes →
  let W : World := .plain H expandA
  let B := Net.onKem cap.runs (game cap.n H expandA sl count n 𝒜)
  let B₁ (g : ℕ) := Layer.toOnline H expandA p.T
    (Bare.toLayer H expandA lock p.Cs (toBare H expandA sl g n (simulator cap H expandA sl 𝒜)))
  let B₂ (g : ℕ) := Online.toWrapped H expandA (B₁ g)
  Kem.chance (net p lock).host false B ≤ ∑ g ∈ range count, (W.euf65 true passes (prep.toStock H expandA passes (B₂ g)) +
      ∑ τ ∈ range n, (W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA true (B₁ g) τ)) -
        W.mlwe65 (Ladder.widenM widening (Online.lieTest H expandA false (B₁ g) τ)) +
        W.mlwe65 (Ladder.widenM widening (prep.test H expandA passes (B₂ g) τ))) +
      n * (𝔼 rho, min 1 (7 / 4 * fine (expandA rho))) + n / 2 ^ 299 + 2 * QG / Fintype.card lock.F) + luck p Qc Qb Rk +
    terms B Q Nn
/-- **Signatures asked for**: each forger of the stock signer in the bounds above asks for at most `n` signatures. -/
def Asks : Prop := ∀ (p : Setup) (lock : Layer.LockField) (sl : Key.Slots lock) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p lock κ) (g n Q Nn Qc QG Qb Rk passes : ℕ), p.Ok →
    lock.ℓ * sl.d ≤ 3124 → Counted cap H expandA sl 𝒜 Q Nn Qc QG Qb Rk →
  ∀ pk, (prep.toStock H expandA passes (Online.toWrapped H expandA (Layer.toOnline H expandA p.T (Bare.toLayer H expandA lock p.Cs
    (toBare H expandA sl g n (simulator cap H expandA sl 𝒜))))) pk).Calls Sum.isRight n
end Joined
/-- **Decapsulations asked for**: against an adversary that makes at most `a` moves `second` and `third`, each distinguisher of
the KEM in the bounds above asks for at most `(M + N) a` decapsulations. -/
def Decapsulates : Prop := ∀ (p : Setup) (L : Layer.LockField) (sl : Key.Slots L) (κ : Capsule Key) (cap : Cap p)
    (H : Bytes → Out) (expandA : Rho → Mat) (𝒜 : Adversary p L κ) (count n a : ℕ),
    (∀ keys, (𝒜 keys).Calls (fun | .second .. | .third .. => true | _ => false) a) →
  ∀ m w, (Kem.opener (net p L).host (Net.onKem cap.runs (game cap.n H expandA sl count n 𝒜)) m w).Calls Sum.isRight
    ((p.M + p.N) * a)
end GyreHelped.Links
