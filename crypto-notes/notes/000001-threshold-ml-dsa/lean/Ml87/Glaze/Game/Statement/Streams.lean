import Ml87.Glaze.Game.Statement.ClosedCode
-- A copy of `Glaze.Game.Statement.Streams` at the constants of ML-DSA-87.
/-! # Glaze with its private values read from streams

Sections 9, 10 and 13 of specs/glaze.md, and lemma 8 (a) with the row on the seed of a block in Table 6 of proofs/glaze.md. In `Statement/Fixed` a signer
draws its words, secrets, salts and the coins of its blocks directly. Here each step gets a fresh seed of 32 bytes and reads them from a random
oracle at this seed, under a label that names pool, party and block. The coins of a block are read at the block's seed, which is a part of the
stream of Pool1. The adversary calls these oracles too. `unstreamed` answers such calls itself and runs the adversary once.

**Ideal here.** The oracles are typed. An answer holds the values that a call keeps of its stream, in order, so a call for Pool1 also names
the number of blocks. The stream of Commit cannot be cut in this way, since its tries depend on secrets. There an answer is a `Tape` of any form,
such as the first bytes of the stream, and `Tapes.Fair` asks that its reader gives the draws of the programs. The reader may draw more, as for
bytes beyond the tape. The tie to the code proves this for bytes at ML-DSA-65 alone, so no reader of the code's bytes is shown fair here. `tries` is a tape of another form.
No claim bounds how often a reader draws.

**Outside.** Seeds are uniform and never repeat by a fault. The seed of Prove is fresh too, where the specification hashes it from the party's own key and the names of pool, block and attempt, with no bytes from the caller. A step reads its stream before its checks, and a block's coins once, where the code
keeps the seed until Prove. One guess for each call rests on names of pools that serve once. The engine's own fresh bytes stay ideal, and guesses
of the secrets, salts and pad seeds themselves are paid in `Statement`, `Statement/Realize` and `Statement/Extract`. Work is not counted: for one call the reduction draws a whole
answer, which grows with the named number of blocks, where the adversary may read only a part. This number has no cap, and the solvers run the
law and the reader of the tape. One tape of `tries` holds `2^33.1` to `2^39.4` bytes by row, and a call for a whole deal costs up to `2^41.9` additions (`Statement/Seeded`).
`Statement/Parted` has the form with one part for a call. No claim shows that an honest run on streams signs. -/
noncomputable section
namespace Glaze.Game
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine
open Finset hiding image
variable {Γ : Setting}

/-- The draws of the type `β` take the values `v n, v (n + 1), …` in turn. -/
def feed {Q α β : Type} {R : Q → Type} (v : ℕ → β) : Prog Q R α → ℕ → Prog Q R α
  | .ret a, _ => .ret a
  | .draw (β := γ) p k, n => if h : β = γ then feed v (k (h ▸ v n)) (n + 1) else .draw p fun b => feed v (k b) n
  | .ask x k, n => .ask x fun r => feed v (k r) n
/-- The columns that hold `κ` and its digits are added to the coins of a block. -/
def Sealed.keyed (x : Sealed) (κ : Fin 128 → ℤ) : Sealed :=
  let key (g : Fin 224) := if h : g.val < 146 then
    coeffs 22 (through fun t : Fin 16 => if IsKey (⟨g, h⟩, t) then keyEntry κ (⟨g, h⟩, t) else 0) else 0
  { x with col := x.col + key }
/-- How Commit reads its stream, for each size of signer set: the seed of the pad, and radius and nonce of each attempt that has an entry and a twist. -/
structure Tapes (D : Draws Γ.Δ Γ.R) where
  (Tape : Type) (law : PMF Tape)
  read : ℕ → Mat → Pair → Block Γ (Option ((Entry × D.Fixed) × Twist Γ.R)) → Tape → PMF (B32 × Block Γ (Option ((ℤ × D.Latent) × Pair)))
/-- On a fresh tape the reader gives a uniform seed and independent draws of the programs. -/
def Tapes.Fair {D : Draws Γ.Δ Γ.R} (N : Tapes D) : Prop := ∀ t ≤ Γ.ρ.N, ∀ A x q, N.law.bind (N.read t A x q) = do
  pure (← Common.unif B32, ← each _ fun n => (q n).elim (pure none) fun y => some <$> D.committed t A x y.1 y.2)

namespace Streams
variable {P : Routine Γ.Δ Γ.R} (N : Tapes P.draws)
/-- The words of a direction, and the two indices. -/
abbrev Fixing := (Fin 257 → Word 192) × ZMod 32 × ZMod 32
/-- The streams of Pool1, Pool5, Commit, Score and Prove, and the coins of a block. -/
inductive Ora₅ (Γ : Setting)
  | pool (seed id : B32) (i : Party Γ.ρ) (B : ℕ) | salt (seed id : B32) (i : Party Γ.ρ) | commit (seed : B32) (b : Name Γ)
  | score (seed : B32) (b : Name Γ) | start (seed : B32) (b : Name Γ) (k : Fin Γ.ρ.K) | block (seed : B32) (b : Name Γ)
/-- Pool1 reads the words of each attempt, a seed for each block, a salt for each leaf and the two secrets. -/
abbrev Ans : Ora₅ Γ → Type
  | .pool _ _ _ B => (Fin (B * Γ.ρ.K) → Fixing) × (Fin B → B32) × (Fin (B * Γ.ρ.K) → B24) × (Fin 2 → B32)
  | .salt .. => B32 | .commit .. => N.Tape | .score .. => Block Γ (Word 192) | .start .. => Fin (2 ^ 63) | .block .. => Sealed
def law : (z : Ora₅ Γ) → PMF (Ans N z)
  | .pool .. => do
    pure (← each _ fun _ => do pure (← each 257 fun _ => normalWord, ← Common.unif _), ← Common.unif _, ← Common.unif _, ← Common.unif _)
  | .salt .. => Common.unif _ | .commit .. => N.law | .score .. => each _ fun _ => normalWord | .start .. => Common.unif _
  | .block .. => sealing 0
/-- What a step has read at its seed. -/
structure Supply where
  (fixing : ℕ → Fixing := 0) (seeds secrets : ℕ → B32 := 0) (salts : ℕ → B24 := 0) (tape : Option N.Tape := none)
  (dithers : ℕ → Word 192 := 0) (start : Fin (2 ^ 63) := 0)
/-- A list of values as a sequence. -/
def along {n : ℕ} {β : Type} [Zero β] (v : Fin n → β) (k : ℕ) : β := if h : k < n then v ⟨k, h⟩ else 0
abbrev Hashes₅ := Two (Hashes₃ Γ) (Ans N)
abbrev Calls₅ := Prog (((Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ) ⊕ Ask₃ Γ) (Two (Hashes₅ N) fun x => x.1.Ans)
def ora₅ (z : Ora₅ Γ) : Calls₅ N (Ans N z) := call (R := Two (Hashes₅ N) fun x : Ask₃ Γ => x.1.Ans) (.inl (.inr z))
def raised {α : Type} (p : Calls₃ Γ α) : Calls₅ N α := p.via fun
  | .inl y => call (R := Two (Hashes₅ N) fun x : Ask₃ Γ => x.1.Ans) (.inl (.inl y))
  | .inr y => call (R := Two (Hashes₅ N) fun x : Ask₃ Γ => x.1.Ans) (.inr y)
/-- The call of a step on its stream. -/
def supply (i : Party Γ.ρ) (seed : B32) : Command (types Γ) ⊕ In₂ Γ → Calls₅ N (Supply N)
  | .inr (.pool1 id _ B) => (fun x => { fixing := along x.1, seeds := along x.2.1, salts := along x.2.2.1, secrets := along x.2.2.2 }) <$>
      ora₅ N (.pool seed id i B)
  | .inr (.pool5 id _) => (fun x => { secrets _ := x }) <$> ora₅ N (.salt seed id i)
  | .inr (.commit id b) => (fun x => { tape := some x }) <$> ora₅ N (.commit seed (id, i, b))
  | .inr (.score id b _) => (fun x => { dithers := along x }) <$> ora₅ N (.score seed (id, i, b))
  | .inr (.prove id b k _) => (fun x => { start := x }) <$> ora₅ N (.start seed (id, i, b) k)
  | _ => pure {}
variable {N} (u : Supply N)
/-- `Draws.operate` on what the step has read. The number counts the dithers that are used. -/
def operate (k : Public) (i : Party Γ.ρ) : (x : Op Γ) → (Vault Γ × P.draws.Store) × ℕ → Calls Γ (x.Ans × (Vault Γ × P.draws.Store) × ℕ)
  | .join id S B, (s, m) => let κ := Γ.Δ.shape #S (Γ.Δ.rest s.1.key S i)
    (fun r => (r.1, r.2, m)) <$> feed (fun _ (n : Fin (B * Γ.ρ.K)) => let w := u.fixing n; let f := P.fix #S w.1
      (((⟨κ, fun t => round (2 ^ 12 * P.direction #S f t), w.2.1, w.2.2⟩, f)) : Entry × P.draws.Fixed)) (P.draws.operate k i (.join id S B) s) 0
  | .commit id S b, ((s, t), m) => do
    let q ← each Γ.ρ.K fun n => (fun w => do pure (← t.listed (id, number b n), (← w) i)) <$> ask (.twist id (number b n))
    let (sd, d) ← sample (u.tape.elim (pure (0, fun _ => none)) (N.read #S k.1.2 (Γ.Δ.rest s.key S i) q))
    let cm ← ora (.padCommit id i b sd)
    let r ← each Γ.ρ.K fun n => (d n).elim (pure 0) fun y => (cells (image k.1.2 y.2) + ·) <$> ora (.cellPad id i b sd n)
    pure ((cm, r), ({ s with seed := update s.seed (id, b) sd },
      { t with drawn := fun x => if h : ∃ n, x = (id, number b n) then d h.choose else t.drawn x }), m)
  | .score id S n c, ((s, t), m) => do
    match ← ask (.share id n), t.listed (id, n), t.drawn (id, n) with
    | some E, some p, some d => pure (E + round (P.units #S p.1.κ d.1.2 c (u.dithers m)), (s, t), m + 1)
    | _, _, _ => pure (0, (s, t), m)
  | x, (s, m) => (fun r => (r.1, r.2, m)) <$> P.draws.operate k i x s
/-- `Draws.step₂`, where the two secrets of a pool and the salt of a check share are fed in. -/
def step₂ (i : Party Γ.ρ) (run : ℕ) (x : Command (types Γ) ⊕ In₂ Γ) (s : State₂ Γ) (t : P.draws.Store) :
    Calls₂ Γ ((Said₂ Γ × State₂ Γ) × P.draws.Store) :=
  (feed u.secrets (outer i x s) 0).serve (fun
    | .inl y, t => (·, t) <$> call y
    | .inr (sent, y, s), t => (fun r => ((r.1.1.1, (s.1.1, r.1.1.2, r.1.2.1.1), r.2), r.1.2.1.2)) <$>
      ((control s.1.1 i run y s.1.2.1).serve (operate u s.1.1 i) ((s.1.2.2, t), 0)).serve
        (fun z p => feed u.secrets (adapt i s.1.2.2.pair sent z p) 0) s.2) t
/-- `argue`, where the coins of the blocks, the salts of the leaves and the start of the work are fed in. -/
def argue (i : Party Γ.ρ) (os : Party Γ.ρ → Option Opening) : (y : (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) ⊕ Ask₂ Γ) → Kept × Option Opening →
    Calls₅ N (Two (Hashes₂ Γ) Ask₂.Ans y × Kept × Option Opening)
  | .inr (.commit id e), s => do
    let x ← each (s.1.1 id) fun b => ora₅ N (.block (u.seeds b) (id, i, b))
    let coins (b : ℕ) := if h : b < s.1.1 id then (x ⟨b, h⟩).keyed ((e 0).elim 0 (·.1.κ)) else ⟨0, 0, 0, 0⟩
    raised N (feed u.salts (feed coins (Game.argue i os (.inr (.commit id e)) s) 0) 0)
  | y, s => raised N (feed (fun _ => u.start) (Game.argue i os y s) 0)
variable (N)
/-- `Draws.scheme` on streams. The coins of a step are its seed. -/
abbrev scheme : Scheme (types Γ) ((Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ) (Hashes₅ N) := { P.draws.scheme with
  Coins := B32
  coins := Common.unif B32
  setup := onOracles P.draws.scheme.setup
  step i run x seed s := if Empty₃ x then pure (((.inner .refused, none), []), s) else do
    let u ← supply N i seed (x.map id (·.1))
    (fun r => (((r.1.1.1, r.2.2), []), (r.1.1.2, r.2.1), r.1.2)) <$>
      (step₂ u i run (x.map id (·.1)) s.1.1 s.2).serve (argue u i (x.elim (fun _ _ => none) (·.2))) (s.1.2, none)
  ideal bad c x z := sample (ideal₂ bad c x.1 z)
  verify pub k m s := onOracles (P.draws.scheme.verify pub k m s) }
/-- The random oracles of the whole protocol and the streams. -/
abbrev oracles : (z : (Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ) → PMF (Hashes₅ N z) | .inl z => (glaze Γ).ν z | .inr z => law N z
/-- The caps of `model₃`. -/
def model (n : Numbers) (Qr : ℕ) : Model (scheme N) := { Model.static fun c => c.T - 1 with
  allows w := (P.draws.model n.Qa n.Qs Qr).allows ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩ }
variable {N}
/-- The adversary of the game with direct draws. It answers calls of streams from a table of its own. -/
def unstreamed {α : Type} (A : Adversary (scheme N) α) : Adversary P.draws.scheme α := fun x =>
  let move (y : Move P.draws.scheme) : Prog (Move P.draws.scheme) Move.Reply y.Reply := call y
  Prod.fst <$> (A x).serve (fun
    | .oracle (.inl y), T => (·, T) <$> move (.oracle y)
    | .oracle (.inr z), T => (T z).elim ((fun v => (v, update T z (some v))) <$> sample (law N z)) fun v => pure (v, T)
    | .step i run y, T => (·, T) <$> move (.step i run y)
    | .ideal c y, T => (·, T) <$> move (.ideal c y)
    | .corrupt _, T => pure (none, T)) (fun _ => none : (z : Ora₅ Γ) → Option (Ans N z))
/-- **Streams cost only the guesses of their seeds.** -/
def Fresh : Prop := ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws) C (n : Numbers) Qr (A : Adversary (scheme N) _), N.Fair →
  (∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM) → let M := model N n Qr
  M.adv (.random (oracles N)) C (M.unapproved 0) A ≤ P.draws.advantage C n Qr (unstreamed A) + (n.q + n.qM) / 2 ^ 256 ∧
    P.draws.Counted n (unstreamed A)
/-- **Both ways.** The output of each adversary has nearly the same distribution on streams and with direct draws. -/
def Alike : Prop := ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws) C (n : Numbers) Qr (α : Type) (A : Adversary (scheme N) α),
  N.Fair → (∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM) →
  statDist ((Env.random (oracles N)).law (Prod.fst <$> (model N n Qr).play C A))
    ((world₃ Γ).env.law (Prod.fst <$> (P.draws.model n.Qa n.Qs Qr).play C (unstreamed A))) ≤ (n.q + n.qM) / 2 ^ 256
/-- **No draw is left** in a step other than Commit. `Alike` shows that the values come from the streams. -/
def Fed : Prop := ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws) i run x seed s,
  ¬ (x matches .inr (.commit .., _)) → NoDraw ((scheme N).step i run x seed s)
/-- The same steps at the seed zero. -/
abbrev known (N : Tapes P.draws) := { scheme N with coins := pure 0 }
/-- **Control.** The seed must be secret. For some setting, routine and tape, an adversary with three moves and one call of a stream tells steps at the
seed zero from direct draws. In the proof it tells the secret that a party opens. -/
def KnownSeeds : Prop := ∀ ρ ∈ rows, ∃ (Γ : Setting) (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws) (A : Adversary (scheme N) Prop),
  Γ.ρ = ρ ∧ N.Fair ∧ (∀ x, Law.Calls Move.isOracle (A x) 1 ∧ Law.Calls (!·.isOracle) (A x) 3) ∧
  let move (y : Move (known N)) : Prog (Move (known N)) Move.Reply y.Reply := call y
  (Env.random (oracles N)).Pr (Prod.fst <$> (Model.static fun c => c.T - 1 : Model (known N)).play ∅ fun x => (A x).via fun
    | .oracle y => move (.oracle y) | .step i run y => move (.step i run y) | .ideal c y => move (.ideal c y) | .corrupt _ => pure none) = 1 ∧
  (world₃ Γ).env.Pr (Prod.fst <$> (Model.static fun c => c.T - 1 : Model P.draws.scheme).play ∅ (unstreamed A)) ≤ 2⁻¹ ^ 256

/-! ## A tape of tries -/
/-- The first value among the tries, or a draw from `last`. -/
def firstOf {n : ℕ} {α : Type} (f : Fin n → PMF (Option α)) (last : PMF α) : PMF α :=
  (List.finRange n).foldr (fun j rest => do (← f j).elim rest pure) last
/-- One try of a nonce: `n₀` for each size up to `N`, of which one is read, and for each coefficient 512 tries of a word for the table and a word for the coin. -/
abbrev Try (N : ℕ) := (Fin (N + 1) → Nonce) × (Fin (15 * 256) → Fin 512 → Word 128 × Word 64)
/-- The tape holds the seed of the pad and, for each attempt, the word of the radius and 64 tries. The reader draws only if all tries of a
coefficient or of a nonce fail. -/
def tries (P : Routine Γ.Δ Γ.R) : Tapes P.draws where
  Tape := B32 × Block Γ (Word 128 × (Fin 64 → Try Γ.ρ.N))
  law := do
    pure (← Common.unif _, ← each _ fun _ => do pure (← Common.unif _, ← each _ fun _ => do pure (← each _ fun t => P.base t, ← Common.unif _)))
  read t A x q tape := (tape.1, ·) <$> each _ fun n => (q n).elim (pure none) fun (p, w) => do
    let g := P.draw t p.2 w.word (p.1.shell w) (tape.2 n).1; let c := P.centre t x p.1.κ g; let keep := P.keep t x p.1.κ g
    let nonce (y : Try Γ.ρ.N) : PMF Nonce := let n₀ := y.1 (Fin.ofNat _ t); indep fun i => firstOf (fun j => pure do
      let v ← table (y.2 i j).1
      if (y.2 i j).2.val < 2 ^ 64 * keep n₀ i v then some (⌊c n₀ i + 1 / 2⌋ + v) else none)
      (JointTest.rounded (c n₀ i) (keep n₀ i))
    let y ← firstOf (fun j => (fun z => if (images A).image z ∈ (images A).good then some z else none) <$> nonce ((tape.2 n).2 j))
      (programNonce (images A) (P.base t) c keep)
    pure (some ((round (2 ^ 10 * P.radius t g), g), parts y))
/-- **This reader is fair** if the chances to keep have 64 bits, as those of the printed programs. -/
def TriesFair : Prop := ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R), (∀ t x κ g n i v, ∃ k : ℤ, P.keep t x κ g n i v = k / 2 ^ 64) → (tries P).Fair

/-! ## All parts -/
variable (N) (oneKey : Bool) (d : ℕ)
/-- Glaze on streams over ideal coins, with the dealer of `Statement/Seeded`. -/
abbrev protocol : Above Γ where
  ν | .inl z => oracles N z | .inr z => z.law
  S := reseeded (scheme N) (All.dealer P.draws oneKey d)
  setup := (reseeded (scheme N) (All.dealer P.draws oneKey d)).setup
  step := (reseeded (scheme N) (All.dealer P.draws oneKey d)).step
def seededModel (n : Numbers) (Qr : ℕ) : Model (protocol N oneKey d).scheme := sameModel (S := scheme N) (model N n Qr)
variable {N oneKey d}
/-- The adversary of the game with an ideal dealer, as `Game.unseeded`. -/
def unseeded (C : Finset (Party Γ.ρ)) {α : Type} (A : Adversary (protocol N oneKey d).scheme α) : Adversary (scheme N) α := fun (pub, st) => do
  let s ← sample (Common.unif _); let κ ← sample (Common.unif _)
  Prod.fst <$> (A (pub, fun i => (st i).map (·, handed oneKey s i))).serve
    (passing (S := scheme N) (setup := All.dealer P.draws oneKey d) Ora₄.law)
    (written oneKey C pub.1.1 (fun i => (st i).elim ⟨0, 0⟩ (·.1.1.1.2.2.key)) s κ)
/-- **Unforgeability with all parts, on streams.** `All.Secure` with the guesses of seeds beside the loss for the dealer's seeds. Here `qM/2` caps the moves that call no oracle. -/
def Secure : Prop := ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws) e oneKey d C R (n : Numbers) Qr
  (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (seededModel N oneKey d n Qr) Φ) m q,
  Γ.Specified n → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → N.Fair → C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  n.total ≤ 2 ^ 180 → let B := solver C n Qr U j (P.draws.recast (unstreamed (unseeded C (OnWire.reduce r A))))
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N + (n.q + n.qM) / 2 ^ 256 +
    redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) (n.inPrint Qr (hardness U B))) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- **With all choices made**, for the hand copies of the code's programs and each fair reader. -/
def Closed : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ L Qa Qs q₀ qM, Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 →
  let Γ := ρ.written L; let n := Numbers.proved Qa Qs q₀ qM; let P : Routine Γ.Δ Γ.R := Γ.Δ.code reciprocal root
  n.total ≤ 2 ^ 180 → ∀ (N : Tapes P.draws) oneKey d C R Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j
    (A : OnWire.Attacker (seededModel N oneKey d n Qr) Φ) m q, N.Fair → C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q →
  OnWire.Counted A n.q n.qM → let B := solver C n Qr U j (P.draws.recast (unstreamed (unseeded C (OnWire.reduce r A))))
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N + (n.q + n.qM) / 2 ^ 256 +
    redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price (2 ^ (-44.4 : ℝ))) (n.inPrint Qr (hardness U B))) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 22 * n.Qa)
end Streams

end Glaze.Game
