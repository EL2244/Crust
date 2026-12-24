import Glaze.Centred.Statement.Dealt
/-! # The centred row: private values from streams, with files and names

A copy of `Glaze.Game.Statement.Streams` for lists of rows, and then `Statement/Names` on it. Each step gets a fresh seed of 32 bytes and reads
its words, secrets, salts and the coins of its blocks from a random oracle at this seed, under a label that names pool, party and block. The adversary calls
these oracles too.

**Ideal here.** The oracles are typed. An answer holds the values that a call keeps of its stream, in order, so the calls for Pool1 and Score also name
their counts. The answer for Commit is a `Tape` of any form, and `Tapes.Fair` asks that its reader gives the draws of the programs. The reader may draw more. All
that `Statement/Names` keeps ideal stays ideal, and so do the dealer and the coins.

**Outside.** Seeds are uniform and never repeat by a fault. The seed of Prove is fresh too, where the specification hashes it from the party's own key and the names of pool, block and attempt, with no bytes from the caller. A step reads its stream before its checks, and a block's coins once. Work is not counted: for one
call the reduction draws a whole answer, which grows with the named counts. No claim shows that an honest run on streams signs.
The win is that of `Common/Threshold`: one command to move the key, which the parties refuse, at one honest party, makes the key count as lost, and no forgery counts after it. -/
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
/-- How Commit reads its stream at a row: the seed of the pad, and radius and nonce of each attempt that has an entry and a twist. -/
structure Tapes (D : Draws Γ.Δ Γ.R) where
  (Tape : Type) (law : PMF Tape)
  read : ℕ → Mat → Pair → (n : ℕ) → (Fin n → Option ((Entry × D.Fixed) × Twist Γ.R)) → Tape →
    PMF (B32 × (Fin n → Option ((ℤ × D.Latent) × Pair)))
/-- On a fresh tape the reader gives a uniform seed and independent draws of the programs. -/
def Tapes.Fair {D : Draws Γ.Δ Γ.R} (N : Tapes D) : Prop := ∀ r A x n q, N.law.bind (N.read r A x n q) = do
  pure (← Common.unif B32, ← each n fun k => (q k).elim (pure none) fun y => some <$> D.committed r A x y.1 y.2)

namespace Streams
variable {P : Routine Γ.Δ Γ.R} (N : Tapes P.draws)
/-- The words of a direction, and the two indices. -/
abbrev Fixing := (Fin 257 → Word 192) × ZMod 32 × ZMod 32
/-- The streams of Pool1, Pool5, Commit, Score and Prove, and the coins of a block. -/
inductive Ora₅ (Γ : Setting)
  | pool (seed id : B32) (i : Party Γ.ρ) (B K : ℕ) | salt (seed id : B32) (i : Party Γ.ρ) | commit (seed : B32) (b : Name Γ)
  | score (seed : B32) (b : Name Γ) (K : ℕ) | start (seed : B32) (b : Name Γ) (k : ℕ) | block (seed : B32) (b : Name Γ)
/-- Pool1 reads the words of each attempt, a seed for each block, a salt for each leaf and the two secrets. -/
abbrev Ans : Ora₅ Γ → Type
  | .pool _ _ _ B K => (Fin (B * K) → Fixing) × (Fin B → B32) × (Fin (B * K) → B24) × (Fin 2 → B32)
  | .salt .. => B32 | .commit .. => N.Tape | .score _ _ K => Fin K → Word 192 | .start .. => Fin (2 ^ 63) | .block .. => Sealed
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
/-- The call of a step on its stream, where `K` gives the attempts in a block of each pool that the party holds. -/
def supply (i : Party Γ.ρ) (seed : B32) (K : B32 → ℕ) : Command (types Γ) ⊕ In₂ Γ → Calls₅ N (Supply N)
  | .inr (.pool1 id _ B) => (fun x => { fixing := along x.1, seeds := along x.2.1, salts := along x.2.2.1, secrets := along x.2.2.2 }) <$>
      ora₅ N (.pool seed id i B.blocks B.K)
  | .inr (.pool5 id _) => (fun x => { secrets _ := x }) <$> ora₅ N (.salt seed id i)
  | .inr (.commit id b) => (fun x => { tape := some x }) <$> ora₅ N (.commit seed (id, i, b))
  | .inr (.score id b _) => (fun x => { dithers := along x }) <$> ora₅ N (.score seed (id, i, b) (K id))
  | .inr (.prove id b k _) => (fun x => { start := x }) <$> ora₅ N (.start seed (id, i, b) k)
  | _ => pure {}
variable {N} (u : Supply N)
/-- `Draws.operate` on what the step has read. The number counts the dithers that are used. -/
def operate (k : Public) (i : Party Γ.ρ) : (x : Op Γ) → (Vault Γ × P.draws.Store) × ℕ → Calls Γ (x.Ans × (Vault Γ × P.draws.Store) × ℕ)
  | .join id S B, (s, m) => let κ := Γ.Δ.shape B.row (Γ.Δ.rest s.1.key S i)
    (fun r => (r.1, r.2, m)) <$> feed (fun _ (n : Fin B.size) => let w := u.fixing n; let f := P.fix B.row w.1
      (((⟨κ, fun t => round (2 ^ 12 * P.direction B.row f t), w.2.1, w.2.2⟩, f)) : Entry × P.draws.Fixed)) (P.draws.operate k i (.join id S B) s) 0
  | .commit id S B b, ((s, t), m) => do
    let q ← each B.K fun n => (fun w => do pure (← t.listed (id, B.number b n), (← w) i)) <$> ask (.twist id (B.number b n))
    let (sd, d) ← sample (u.tape.elim (pure (0, fun _ => none)) (N.read B.row k.1.2 (Γ.Δ.rest s.key S i) B.K q))
    let cm ← ora (.padCommit id i b sd)
    let r ← each B.K fun n => (d n).elim (pure 0) fun y => (cellsAt B.rules.ten (image k.1.2 y.2) + ·) <$> ora (.cellPad id i b sd n)
    pure ((cm, padWith 0 r), ({ s with seed := update s.seed (id, b) sd },
      { t with drawn := fun x => if h : ∃ n : Fin B.K, x = (id, B.number b n) then d h.choose else t.drawn x }), m)
  | .score id _ B n c, ((s, t), m) => do
    match ← ask (.share id n), t.listed (id, n), t.drawn (id, n) with
    | some E, some p, some d => pure (E + round (P.units B.row p.1.κ d.1.2 c (u.dithers m)), (s, t), m + 1)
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
    let x ← each (s.1.1 id).blocks fun b => ora₅ N (.block (u.seeds b) (id, i, b))
    let coins (b : ℕ) := if h : b < (s.1.1 id).blocks then (x ⟨b, h⟩).keyed ((e 0).elim 0 (·.1.κ)) else ⟨0, 0, 0, 0⟩
    raised N (feed u.salts (feed coins (Game.argue i os (.inr (.commit id e)) s) 0) 0)
  | y, s => raised N (feed (fun _ => u.start) (Game.argue i os y s) 0)
variable (N)
/-- `Draws.scheme` on streams. The coins of a step are its seed. -/
abbrev scheme : Scheme (types Γ) ((Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ) (Hashes₅ N) := { P.draws.scheme with
  Coins := B32
  coins := Common.unif B32
  setup := onOracles P.draws.scheme.setup
  step i run x seed s := if Empty₃ x then pure (((.inner .refused, none), []), s) else do
    let u ← supply N i seed (fun id => (s.1.1.1.2.1.pools id).elim 0 (·.order.K)) (x.map id (·.1))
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

/-! ## Files and names on streams -/
open Named
abbrev Hash₈ (Γ : Setting) := ((Bytes ⊕ (Ora Γ ⊕ Ora₂ Γ) ⊕ Ora₃ Γ) ⊕ Ora₅ Γ) ⊕ Ora₇
variable (N)
abbrev Hashes₈ : Hash₈ Γ → Type := Two (Hashes₅ N) Ora₇.Ans
abbrev laws₈ : (z : Hash₈ Γ) → PMF (Hashes₈ N z) | .inl z => oracles N z | .inr z => z.law
/-- `scheme₇` with the steps on streams below it. -/
abbrev scheme₈ : Scheme (types Γ) (Hash₈ Γ) (Hashes₈ N) where
  In := In₇ Γ
  Out := Said₇ Γ
  State := (scheme N).State × Shelf
  Shared := Ideal Γ
  Ask := Ask₃ Γ
  Ans x := x.1.Ans
  setup := onOracles ((fun r => (r.1, fun i => (r.2.1 i, {}), r.2.2)) <$> (scheme N).setup)
  card _ i := i
  given pub h := h = holding pub.1
  Coins := B32
  coins := Common.unif B32
  step i run x seed s :=
    let ora (z : Hash₈ Γ) := call (R := Two (Hashes₈ N) fun x : Ask₃ Γ => x.1.Ans) (.inl z)
    let ask (x : Ask₃ Γ) := call (R := Two (Hashes₈ N) fun x : Ask₃ Γ => x.1.Ans) (.inr x)
    (fun r => ((r.1, []), r.2)) <$> wrapped s.1.1.1.1.1.1 (fun p => p.via fun | .inl y => ora (.inl (.inl (.inl y))) | .inr z => ora (.inr z))
      (fun y => (fun r => (r.1.1, r.2)) <$> ((scheme N).step i run y seed s.1).via fun
        | .inl z => ora (.inl z) | .inr ⟨.take id S B, _⟩ => ask ⟨.take id S (Named.bare B), rfl⟩ | .inr x => ask x) s.1 s.2 x
  ideal bad c x z := sample (ideal₂ bad c x.1 z)
  verify pub k m s := onOracles ((scheme N).verify pub k m s)
/-- A log, read as one of `scheme₇`. -/
def relog (w : Log (scheme₈ N)) : Log (scheme₇ P.draws) :=
  ⟨w.pub, w.events.map fun | .step i run x y n => .step i run x y n | .corrupt i => .corrupt i⟩
/-- The caps of `model₇`. -/
def model₈ (n : Numbers) (Qr : ℕ) : Model (scheme₈ N) := { Model.static fun c => c.T - 1 with
  allows w := (model₇ P.draws n.Qa n.Qs Qr).allows (relog N w) }
variable {N}
/-- `Clerk.pass` and `clerk`, with the game on streams below. -/
def passing₈ (g : Clerk Γ) : Option (scheme₃ Γ).In → Prog (Move (scheme N)) Move.Reply (Set B32)
  | some (.pool1 id S B, _) => (g.ideal.coins id).elim (pure g.passed) fun p =>
      if id ∉ g.passed ∧ p.set = S ∧ p.order = Named.bare B then
        (fun _ => insert id g.passed) <$> call (Move.ideal (S := scheme N) none ⟨.make id S B p.last p.named, rfl⟩)
      else pure g.passed
  | _ => pure g.passed
variable (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ)
def clerk₈ (a : Rho × Mat) : (x : Move (scheme₈ N)) → Log (scheme₈ N) × Clerk Γ →
    Prog (Move (scheme N)) Move.Reply (x.Reply × Log (scheme₈ N) × Clerk Γ) :=
  let move (x : Move (scheme N)) : Prog (Move (scheme N)) Move.Reply x.Reply := call x
  let own (z : Ora₇) (T : (z : Ora₇) → Option z.Ans) : Prog (Move (scheme N)) Move.Reply (z.Ans × ((z : Ora₇) → Option z.Ans)) :=
    (T z).elim ((fun v => (v, update T z (some v))) <$> sample z.law) fun v => pure (v, T)
  fun
  | .oracle (.inl z), g => (·, g) <$> move (.oracle z)
  | .oracle (.inr z), (w, g) => (fun r => (r.1, w, { g with table := r.2 })) <$> own z g.table
  | .corrupt _, g => pure (none, g)
  | .ideal c x, (w, g) => if ∀ i ∈ c, i ∈ C then (fun r => (some r.1, w, { g with ideal := r.2 })) <$> sample (ideal₂ (· ∈ C) c x.1 g.ideal)
      else pure (none, w, g)
  | .step i run x, (w, g) => if i ∉ C ∧ (model₈ N n Qr).allows w i run x ∧ (x.isLeft → ∀ t, ¬ w.Started i run t) then do
      let passed ← passing₈ g (x.getRight?.bind (g.shelf i).inward)
      let ask (y : Move (scheme N) ⊕ Ora₇) := call (R := Two Move.Reply Ora₇.Ans) y
      let (r, T) ← (wrapped a (fun p => p.via fun | .inl y => ask (.inl (.oracle (.inl (.inl y)))) | .inr z => ask (.inr z))
        (fun y => (fun r => (r.elim (.inner .refused, none) (·.1), ())) <$> ask (.inl (.step i run y))) () (g.shelf i) x).serve
        (fun | .inl y, T => (·, T) <$> move y | .inr z, T => own z T) g.table
      pure (some (r.1, []), w.add (.step i run x r.1 []), { g with table := T, shelf := update g.shelf i r.2.2, passed })
    else pure (none, w, g)
/-- The adversary of the game on streams, which names the file of each pool. -/
def unnamed₈ {α : Type} (A : Adversary (scheme₈ N) α) : Adversary (scheme N) α := fun (pub, st) =>
  Prod.fst <$> (A (pub, fun i => (st i).map (·, {}))).serve (clerk₈ C n Qr pub.1.1) (⟨pub, C.toList.map .corrupt⟩, {})
/-- The chance of a forgery with files and names, on streams. -/
def advantage₈ (A : Adversary (scheme₈ N) (Forgery (types Γ))) : ℝ := let M := model₈ N n Qr; M.adv (.random (laws₈ N)) C (M.unapproved 0) A
def Counted₈ {α : Type} (A : Adversary (scheme₈ N) α) : Prop := ∀ x, Law.Calls Move.isOracle (A x) n.q ∧ Law.Calls (!·.isOracle) (A x) n.qM
/-- **Names cost their collisions**, also on streams. -/
def NamesOn : Prop := ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws) C (n : Numbers) Qr (A : Adversary (scheme₈ N) _), Counted₈ n A →
  let M := model N n.unnamed Qr
  advantage₈ C n Qr A ≤ M.adv (.random (oracles N)) C (M.unapproved 0) (unnamed₈ C n Qr A) + nameLoss n ∧
  ∀ x, Law.Calls Move.isOracle (unnamed₈ C n Qr A x) n.unnamed.q ∧ Law.Calls (!·.isOracle) (unnamed₈ C n Qr A x) n.unnamed.qM
/-- The key-only forger: names, streams and programs give way, and then the simulators of `Unforgeable` run. -/
def forging₈ (U : PieceSet Γ.ρ) (j) (A : Adversary (scheme₈ N) (Forgery (types Γ))) :=
  solver C n.unnamed Qr U j (P.draws.recast (unstreamed (unnamed₈ C n Qr A)))
/-- The bound around the advantages `x` at the end, for programs with the bound `e` on their centres. -/
def bound₈ (e x : ℝ) : ℝ := nameLoss n + (n.unnamed.q + n.unnamed.qM) / 2 ^ 256 +
  redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) (n.unnamed.inPrint Qr x)
/-- **Theorem N on streams**, over ideal coins and an ideal dealer, for all rules of steering, sound dealers, programs that meet the table and fair readers. -/
def Secure₈ : Prop := ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) (N : Tapes P.draws) e C (n : Numbers) Qr (U : PieceSet Γ.ρ) j (A : Adversary (scheme₈ N) _),
  Γ.Specified n.unnamed → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → N.Fair → C ⊆ U.1 → Counted₈ n A → n.unnamed.total ≤ 2 ^ 180 →
  let B := forging₈ C n Qr U j A
  advantage₈ C n Qr A ≤ bound₈ C n Qr e (hardness U B) ∧ ∀ o k, Law.Calls (fun _ => true) (B o k) (n.unnamed.total + 2 ^ 22 * n.Qa)
end Streams

end Glaze.Game
