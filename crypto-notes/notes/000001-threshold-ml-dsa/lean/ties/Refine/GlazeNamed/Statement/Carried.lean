import Refine.GlazeNamed.Statement.Programs
import Refine.Glaze.Statement.Past
import Fips204.Statement.Derived
/-! # The forgery game with a list, files and names, played with the text of the steps

The honest signers of this game run the text of Refine.Glaze.Statement.Steps with the crate's programs for normal values, rotation, latent, nonce
and score. The adversary sends them bytes, has parties install any strings as files, and names set and steering name of each signer. The claim says that it forges
no more often than the adversary toModel A does in the game on streams with names (Glaze.Centred.Streams), so that its variant of Theorem N of
proofs/glaze-centred.md holds. The claims of this file are steps, with proofs in a form of the reduction, and Statement/InBytes states them with proofs in the crate's bytes. The code is this text
with the functions of ownWith: cSHAKE256, its own steering, Install and verifier, and its prover. Here these come from Calls and the game, so no bound speaks of
the code itself. Statement/Own joins parts of the text to the code, and names the parts that are not joined.

The idealizations are the game's, at the 36 rows for ML-DSA-65 and the argument's level 192.
* **Oracles** are independent random tables on the game's typed points. The adversary calls them as they are, and the text reads them through a hash that
  gives these values on their byte forms (ReadsAll). Calls has one such hash for each table and order, so neither cSHAKE256 nor one random function on bytes is
  an instance. A mask is uniform modulo q, where the crate reduces 80 bits. Each draw by rejection on these tables ends. The view on a centred row is a value
  at content and challenge, where the crate hashes the commitment hash, so two commitment hashes with one challenge give one view. The adversary sees L bytes
  of the stream of a Commit, and the bytes beyond are drawn at the call. L is free, no claim bounds how often a call reads past it, and the bias of masks has no price.
* **Taken from the game:** the dealer with exact draws and kappa, a uniform matrix apart from its seed, the verifier of signatures, the ideal coins with
  their pads, Install with Rate, the rules of steering, and the prover and its verifier under a byte form of proofs. The test that pair keys are not zero and differ is
  left out (apart is true, and its chance of about N^3/2^256 is in no bound), and so are the hedge, Load and stored keys. Key generation, with its name did,
  its tags on stores, its second draw and its guard, is not carried.
* **The host** keeps one signer for each seat of a party, gives each call 32 fresh bytes, takes the coins of a pool in the move that starts it, and keeps the
  caps. A block has the attempts of its row. The ideal coins make pools below 2^16 attempts, which neither text nor crate tests, and serve a name of a pool once, where the text tests its
  last pool alone. The host refuses unlisted sets and rows, and it forms key and coins for the seat, so the tests of the key and of held coins at Pool1 never refuse. A signer takes the file that its party holds under the name when it starts a pool. A kept pass may be false. Calls are atomic, no state is restored, and fewer than T
  parties are corrupt from the start. One call of Reveal at an honest signer approves its message, whatever the reply. A call that does not end counts as a win.
  The adversary sees each reply, and that a call was refused, but not the reason, the time or the counts of tries.
* **The reduction** reads public bytes alone. It parses them by choice (anyOf), where parses need not be unique, and runs enc and dec of Form, which are any functions.
  The claims count calls and not time. One call can draw an answer of any named length, and at L = 2^40 the answers to 2^127 calls hold 2^167 bytes. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call)
open Common.Threshold (Command Forgery Adversary)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series Shape
open Named (Sn rowOf)

/-! ## Tables, and a hash that reads them -/

/-- The key's class, the dealer's rules, steering, the sampler of heavy draws, kappa^-1 and phi at each row, the list that keys hold, the length of a tape, the corrupt parties
and the figures and caps of a claim. -/
structure Setup where
  (ρ : Row) (Δ : Dealer ρ) (rules : ℕ → Bytes → Rules)
  heavy : ℕ → Finset (Party ρ) → (Party ρ → Option Entry) → Chal → ℕ → PMF ((Party ρ → Twist .spec) × ℤ)
  (shape : ℕ → Shape) (list : List ℕ × List ℕ) (L : ℕ) (C : Finset (Party ρ)) (n : Numbers) (Qr : ℕ)
variable (Y : Setup)
abbrev Setup.G : Game := ⟨Y.ρ, .spec, Y.Δ, Y.rules, Y.heavy⟩
abbrev Setup.N : Tapes (Γ := Y.G) (routine Y.Δ Y.shape).draws := tapes Y.ρ Y.Δ Y.rules Y.heavy Y.shape Y.L
abbrev Setup.S := Streams.scheme₈ (Γ := Y.G) Y.N
abbrev Setup.Point := Streams.Hash₈ Y.G
abbrev Setup.Tables := (z : Y.Point) → Streams.Hashes₈ Y.N z
instance (z : Y.Point) : MeasurableSpace (Streams.Hashes₈ Y.N z) := ⊤
/-- Each entry is a value that the oracle can give. -/
def Setup.Drawn (g : Y.Tables) : Prop := ∀ z, g z ∈ (Streams.laws₈ Y.N z).support

/-- The functions that the text calls beside the samplers. -/
structure Outer where
  H : Hash
  shake : Bytes → Flow
  steer : Public → Bytes → List ℕ → Option Pick
  blockCommit : Bytes → Bytes → List ℤ → Option (Option Bytes)
  leaf : Bytes → Bytes → Before → Option (Option (List F))
  leafDigest : Bytes → ℕ → List F → Bytes → Bytes
  prove : Input → Before → ℕ → Bytes → Bytes → Option (Option Bytes)
  verify : Input → Bytes → Option Bool
/-- The numbers of the row of the order B, under the public key k. -/
def Setup.numbers (X : Outer) (k : Public) (B : Order Y.G) : Setting :=
  let σ := Y.Δ.row B.row; let v (b : Fin 3) : ℤ × ℤ := ((Spec.variance σ b).1, (Spec.variance σ b).2)
  { signers := σ.T', n := Y.ρ.N, k := 6, l := 5, bits := width B.rules.ten, chain := σ.chain, perBlock := σ.K, level := σ.start
    window := Row.window, b := σ.b, m0 := σ.m₀, halfB2 := σ.half, variances := [v 0, v 2], pk := k.pk.encode
    tr := read (X.shake k.pk.encode) 0 64, low := nats glaze.tables.LOW.val, high := nats glaze.tables.HIGH.val, salt := 24
    number := B.row, centred := σ.dev₀ ≠ 0, wide := v 1, tag := B.sn.map nameBytes, hash := 48, scale := Y.ρ.D }
variable {Y}
def leafList (x : Glaze.Game.Opened) : List F := Argument.listed x Argument.leafPlaces
def named (b : Name Y.G) : Bytes := context (str b.1) b.2.1 b.2.2

section
variable (X : Outer) (g : Y.Tables)
def argued (z : Ora₃ Y.G) : z.Ans := g (.inl (.inl (.inr (.inr z))))
def hashed (x : Bytes) : Out := g (.inl (.inl (.inl x)))
/-- The hash gives the value v at the point, in a call on a pool with the order B. Numbers of blocks have two bytes, and numbers of
attempts eight. True stands at the points that the text does not hash: pads of coins and oracles of prover and verifier. -/
def Gives (B : Order Y.G) : (z : (Bytes ⊕ (Ora Y.G ⊕ Ora₂ Y.G) ⊕ Ora₃ Y.G) ⊕ Streams.Ora₅ Y.G) → Streams.Hashes₅ Y.N z → Prop
  | .inl (.inl x), v => str v = read (X.shake x) 0 256
  | .inl (.inr (.inl (.inl z))), v => match z, v with
    | .padCommit id i b s, v => b < 2 ^ 16 → str v = padCommit X.H (str id) i b (str s)
    | .cellPad id i b s k, v => b < 2 ^ 16 → k < 2 ^ 64 → padList B.rules.ten v = cellPad X.H (str id) i b (str s) k 1536 (width B.rules.ten)
    | .content id tag b mu cms sums, v => b < 2 ^ 16 → (given cms).length = (Y.Δ.row B.row).T' → mu.length = 64 → sums = B.read sums →
        str v = digest X.H "glaze/content"
          ([str id, str tag, two b] ++ (given cms).map (two ·.1) ++ [mu] ++ (given cms).map (str ·.2) ++ [padded B sums])
    | .mask key ct n, v => n < 2 ^ 64 → ∀ x, v x = mask X.H (str key) (str ct) n x
  | .inl (.inr (.inl (.inr z))), v => match z, v with
    | .tossCommit id i s, v => str v = digest X.H "glaze/toss-commit" [str id, two i, str s]
    | .checkCommit id i s, v => str v = digest X.H "glaze/check-toss-commit" [str id, two i, str s]
    | .toss tr sn id l, v => tr.length = 64 → sn = B.sn → str v = digest X.H "glaze/toss"
        (tr :: (sn.map nameBytes).toList ++ [str id] ++ (given l).flatMap fun (j, x) => [two j, str x.1, str x.2.1, str x.2.2])
    | .link seed, v => linkChallenge X.H (str seed) = some (four v)
    | .tossOut seed i n, v => n < 2 ^ 64 → (v.shift.val, v.shift'.val) = shifts X.H (str seed) i n ∧
        ∃ r ∈ Rotation.expand X.H (str seed) i n, Turns r v.word ∧ Rotation.matrix X.H r = Argument.flat v.rounded
    | .checkSeed id seed l, v => str v = digest X.H "glaze/check" ([str id, str seed] ++ (given l).flatMap fun (j, x) => [two j, str x.1, str x.2])
    | .weights seed n, v => ∀ count > n, count ≤ 2 ^ 16 → ∃ rho ∈ coefficients X.H (str seed) count, ∀ j, ext (v j) = rho[4 * n + j.val]!
    | .view seed seed' links, v => links.length < 2 ^ 16 →
        str v = digest X.H "glaze/check-view" [str seed, str seed', putFours (links.map four)]
    | .pads .., _ => True
    | .checkPad key id view i l, v => i < l → pairPad X.H (str key) (str id) (str view) i l = some (ext v)
    | .shareCommit id i x salt, v => str v = checkCommit X.H (str id) i (ext x) (str salt)
  | .inl (.inr (.inr z)), v => match z, v with
    | .entries b k x salt, v => b.2.2 < 2 ^ 16 → k < 2 ^ 16 → X.leafDigest (named b) k (leafList x) (str salt) = str (widen v)
    | .tree l r, v => str v = node X.H (str l) (str r)
    | _, _ => True
  | .inr z, v => match z, v with
    | .pool seed id i B' K, v => (B', K) = (B.blocks, B.K) → B' < 2 ^ 16 → ∃ j, pooled B' _ (stream X.H "glaze/pool" [str seed, str id, two i]) 0 = some (v, j)
    | .salt seed id i, v => str v = read (stream X.H "glaze/check-salt" [str seed, str id, two i]) 0 32
    | .commit seed b, v => b.2.2 < 2 ^ 16 → v = string Y.L (stream X.H "glaze/commit" [str seed, str b.1, two b.2.1, two b.2.2]) 0
    | .score seed b K, v => b.2.2 < 2 ^ 16 → K = B.K →
        ∃ j, draws (word (stream X.H "glaze/score" [str seed, str b.1, two b.2.1, two b.2.2])) K 0 = some (List.ofFn v, j)
    | _, _ => True
/-- The challenge that the rules R pick. -/
def picked (R : Rules) (k : Public) (mu : Bytes) (w : Pad 11) : Option Chal :=
  let c (j : Fin 64) := Common.sampleInBall (hashed g (.ofFn (JointTest.seedOf (hashed g (mu ++ Common.w1Encode (R.high k w j))))))
  (R.pick k w c).map c
/-- The secrets of a block at its seed. -/
def sealedAt (b : Name Y.G) (seed : B32) (κ : Fin 128 → ℤ) : Sealed := (g (.inl (.inr (.block seed b)))).keyed κ
/-- A byte form of proofs, which is short for proofs of the printed shape. The crate's bytes share paths, so that reading them needs
the table. So this form is the reduction's own, and Statement/Recoded and Statement/InBytes put the crate's bytes on the wire. -/
structure Form where
  (enc : Proof → Bytes) (dec : Bytes → Option Proof) (back : ∀ π, dec (enc π) = some π)
  short : ∀ π : Proof, π.nonce < 2 ^ 64 → (∀ p, ∀ y ∈ π.shown p, y.2.2.length = 13) → (enc π).length < 2 ^ 30
/-- The functions read the tables, and steering, prover and verifier are the game's. -/
structure ReadsAll (φ : Form) (B : Order Y.G) : Prop where
  gives : ∀ z, Gives X B z (g (.inl z))
  steers : ∀ k mu w, (X.steer k mu (padList B.rules.ten w)).map (·.c) = (picked g B.rules k mu w).map chal
  /-- The digest of content and commitment hash is the game's value at the challenge. -/
  views : ∀ k mu w, ∀ p ∈ X.steer k mu w, ∀ ct c, p.c = chal c →
    digest X.H "glaze/pick-view" [str ct, p.ct.take 48] = str (g (.inr (.view ct c)))
  commits : ∀ (b : Name Y.G) seed κ f, Short κ → b.2.2 < 2 ^ 16 → fixed (argued g) ((sealedAt g b seed κ).commit b) = .pure f →
    X.blockCommit (named b) (str seed) (.ofFn κ) = some (some (str (widen f.digest)))
  opens : ∀ (b : Name Y.G) seed (x : Leaf), b.2.2 < 2 ^ 16 → X.leaf (named b) (str seed) (before x) =
    some (if x.1.Fits then some (leafList fun c => x.entries c - held (sealedAt g b seed x.1.κ).col c.1) else none)
  proves : ∀ k (r : Root Y.G) (s : FullClaim Y.G) seed seed' (m : Glaze.Game.Made) f (radius : ℕ) (o : Option Opening),
    let b : Name Y.G := (r.1, r.2.1, s.n / B.K); let x := m.values s.n; let z := sealedAt g b seed x.1.κ
    b.2.2 < 2 ^ 16 → s.size = B.row → m.B.K = B.K → s.n < m.B.size → m.block b.2.2 = some (z, f) → fixed (argued g) (z.commit b) = .pure f →
    (m.leaf s.n).1 = (fun c => x.entries c - held z.col c.1) →
    fixed (argued g) (feed (fun _ => g (.inl (.inr (.start seed' b (s.n % B.K))))) (m.prove r.1 r.2.1 s radius) 0) = .pure o →
    X.prove (statement (Y.numbers X k B) r s (str (widen f.digest)) (leafList (m.leaf s.n).1)) (before x) radius (str seed) (str seed') =
      some (o.map fun o => φ.enc o.proof)
  verifies : ∀ k (r : Root Y.G) (s : FullClaim Y.G) (d : Dig) x π, s.n / B.K < 2 ^ 16 → s.size = B.row →
    X.verify (statement (Y.numbers X k B) r s (str d) (leafList x)) π = some (decide (∃ p ∈ φ.dec π,
      fixed (argued g) (p.check (r.1, r.2.1, s.n / B.K) s.shown (narrow d) x) = .pure True))
end
/-- Functions that read each table, for a call on a pool with the order B. -/
structure Funs (Y : Setup) where (φ : Form) (X : Y.Tables → Order Y.G → Outer)
structure Calls (Y : Setup) extends Funs Y where
  reads : ∀ g B, Y.Drawn g → ReadsAll (X g B) g φ B

instance : Coe (Calls Y) (Funs Y) := ⟨Calls.toFuns⟩

/-! ## The game -/

section
variable (X : Outer) (s : Public × Ledger Y.G × Vault Y.G) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (B : Order Y.G)
/-- The key of party i for the set S and the row of B, from its part of the deal. -/
def keyFor : Key :=
  let Γ := Y.numbers X s.1 B
  { id := i, share := polys (s.2.2.key.share S i), scale := Y.ρ.D, kappa := .ofFn (selfAdjoint (Y.Δ.shape B.row (Y.Δ.rest s.2.2.key S i)))
    pairs := .ofFn fun j => str (s.2.2.pair j), set := across (G := Y.G) S (·.val), group := digest X.H "glaze/pool-group" [Γ.pk]
    variances := Γ.variances, bound := (Γ.m0, Γ.b), l := 5, polys := 11, restScale := Y.ρ.D, row := B.row, wide := Γ.wide, list := some Y.list
    apart := true }
/-- The crate's programs under this key. The stream of a Commit goes on with f after L bytes. -/
def programsFor (f : Flow) : Outside :=
  let σ := Y.Δ.row B.row; let x := Y.Δ.rest s.2.2.key S i
  { X with
    H := fun l y n => if l = "glaze/commit" ∧ Y.L ≤ n then f n else X.H l y n
    fix := Sample.fix
    expand := Rotation.expand X.H
    rounded := fun r => some (Rotation.matrix X.H r)
    latent := fun x s r f i => some (Sample.latent x s r f i)
    nonce := Nonce.build (restAt σ x (Y.shape B.row x (Y.Δ.shape B.row x))) (matrixOf s.1.1.2) (cellOf B.rules.ten)
    padded := Score.padded (inverseScale σ) σ.b
    dithered := Score.dithered
    steer := fun mu w _ => X.steer s.1 mu w }
end

/-- A request to a signer. With Reveal the adversary names the message that the application approves. -/
inductive Request
  | retire (b : ℕ) | start (m : Bytes) | echo (m : Bytes) | toss (m : Bytes) | link (m : Bytes) | check (m : Bytes) | settle (m : Bytes)
  | ready (m : Bytes) | commit (m : Bytes) | reveal (m approved : Bytes) | score (m : Bytes) | prove (m : Bytes) | answer (m : Bytes)
def Request.call (seed : Bytes) : Request → Call
  | retire b => .retire b | start m => .start m seed | echo m => .echo m | toss m => .toss m | link m => .link m
  | check m => .check m seed | settle m => .settle m | ready m => .ready m | commit m => .commit m seed
  | reveal m M => .reveal m M | score m => .score m seed | prove m => .prove m seed | answer m => .answer m
/-- The place of a signer: a set, and a steering name or none for the plain row of the set's size. -/
abbrev Seat (Y : Setup) := Finset (Party Y.ρ) × Option Sn
/-- A request to the signer of party i at a seat, a file to install with a kept pass or none, or a call of the ideal coins. -/
inductive Move (Y : Setup)
  | send (i : Party Y.ρ) (a : Seat Y) (x : Request) | install (i : Party Y.ρ) (row : ℕ) (file : Bytes) (kept : Option Dig)
  | coins (caller : Option (Party Y.ρ)) (x : Ask₃ Y.G)
abbrev Move.Reply : Move Y → Type | send .. => Option Bytes | install .. => Option Sn | coins _ x => Option x.1.Ans
abbrev Replies (Y : Setup) : Y.Point ⊕ Move Y → Type := Two (Streams.Hashes₈ Y.N) Move.Reply
/-- The adversary gets the public values and the states of the corrupt parties. A forgery is a formatted message and a signature. -/
abbrev Player (Y : Setup) := (Public × Pair) × (Party Y.ρ → Option Y.S.State) → Prog (Y.Point ⊕ Move Y) (Replies Y) (Bytes × Bytes)
/-- The signers with the file of their last pool, the installed files, the ideal coins, the pools asked for, the blocks answered, the approved
messages, and a mark that a call did not end. -/
structure Hosted (Y : Setup) where
  signers : Party Y.ρ → Seat Y → Signer := fun _ _ => ⟨none, none, none⟩
  (file : Party Y.ρ → Seat Y → Bytes := fun _ _ => []) (files : Party Y.ρ → Sn → Option Bytes := fun _ _ => none)
  (ideal : Ideal Y.G := {}) (asked : List (B32 × ℕ × Option ℕ × Option Sn) := []) (answered : List (Bytes × ℕ) := [])
  (approved : List Bytes := []) (broke : Bool := false)
/-- The order of a pool of b blocks at a seat, on a file. -/
def Seat.order (a : Seat Y) (b : ℕ) (file : Bytes) : Order Y.G := ⟨b, (rowOf (Γ := Y.G) a.1 a.2).getD 0, a.2.map (·.2), file⟩
/-- An honest party has a signer for each listed set that holds it, at each listed row of the set's size. The row is centred just if the seat has a name. -/
def HasSigner (i : Party Y.ρ) (a : Seat Y) : Prop := i ∉ Y.C ∧ i ∈ a.1 ∧ ∃ r ∈ rowOf (Γ := Y.G) a.1 a.2, a.1.card = (Y.Δ.row r).T' ∧ Y.Δ.listed a.1 r ∧
  (a.2.isSome ↔ (Y.Δ.row r).Centred) ∧ r ∈ Y.list.1 ∧ (Y.list.2 = [] ∨ setMask (across (G := Y.G) a.1 (·.val)) ∈ Y.list.2)
/-- The pool and the count of blocks that a request for Pool1 names, if it names the set S. -/
def opening₁ (S : Finset (Party Y.ρ)) (m : Bytes) : Option (B32 × ℕ) := anyOf fun x =>
  x.2 < 2 ^ 16 ∧ m = str x.1 ++ two S.card ++ (across (G := Y.G) S (two ·)).flatten ++ two x.2
/-- The outcome of a call on uniform bytes f. If it has no law, the call does not end. -/
def overTail {α : Type} (S : Flow → Option α) : PMF (Option α) :=
  let m (v : Option α) := flows {f | S f = v}
  if h : HasSum m 1 then ⟨m, h⟩ else .pure none
variable (K : Funs Y) (g : Y.Tables) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G)
/-- The coins of a pool, with the pads that the engine adds. They carry the steering name. -/
def delivered (X : Outer) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (id : B32) (B : Order Y.G) (u : ℕ → Glaze.Game.Coin) : Coins :=
  let κ := keyFor X (dealt i) i S B; let Γ := Y.numbers X (dealt i).1 B
  ⟨str id, κ.set, i, κ.group, Γ.chain, Γ.far, Γ.tag, (List.range B.size).map fun n => coin (u n +
    signed (Γ := Y.G) S i fun l => g (.inl (.inl (.inr (.inl (.inr (.pads ((dealt i).2.2.pair l) id (min i l) (max i l) n)))))))⟩
/-- The signer σ takes the request under the order B. It keeps the file of a pool that it starts. -/
def runs (i : Party Y.ρ) (a : Seat Y) (x : Request) (seed : B32) (B : Order Y.G) (σ : Signer) (s : Hosted Y) :
    PMF (Option Bytes × Hosted Y) :=
  let X := K.X g B
  let step (f : Flow) := σ.step (programsFor X (dealt i) i a.1 B f) (Y.numbers X (dealt i).1 B) (keyFor X (dealt i) i a.1 B) (x.call (str seed))
  (if x matches .commit _ then overTail step else .pure (step fun _ => 0)).map fun
    | some (y, σ') => (y.toOption, { s with
        signers := update s.signers i (update (s.signers i) a σ')
        file := match x, y with | .start _, .ok _ => update s.file i (update (s.file i) a B.file) | _, _ => s.file
        answered := match x, y with | .answer m, .ok _ => (m.take 32, blockIn m) :: s.answered | _, _ => s.answered })
    | none => (none, { s with broke := true })
/-- The table, as the game's Install calls it. -/
def publicly : (z : Bytes ⊕ Named.Ora₇) → Two (fun _ => Out) Named.Ora₇.Ans z | .inl x => hashed g x | .inr z => g (.inr z)
/-- The host. -/
def host : (y : Y.Point ⊕ Move Y) → Hosted Y → PMF (Replies Y y × Hosted Y)
  | .inl z, s => .pure (g z, s)
  | .inr (.coins c x), s => if ∀ i ∈ c, i ∈ Y.C then
      (ideal₂ (Γ := Y.G) (· ∈ Y.C) c x.1 s.ideal).map fun r => (some r.1, { s with ideal := r.2 }) else .pure (none, s)
  | .inr (.install i r file kept), s => if i ∈ Y.C then .pure (none, s) else
      (fixed (publicly g) (Named.install Y.G (dealt i).1.1 r file kept)).map fun sn =>
        (sn, sn.elim s fun x => { s with files := update s.files i (update (s.files i) x (some file)) })
  | .inr (.send i a x), s => if ¬ HasSigner i a then .pure (none, s) else (Common.unif B32).bind fun seed =>
    let σ := s.signers i a; let B₀ := a.order 0 (s.file i a)
    match x with
    | .start m => match opening₁ a.1 m with
      | some (id, b) => let y := (id, b, rowOf (Γ := Y.G) a.1 a.2, a.2)
        if ∑ p ∈ insert y s.asked.toFinset, p.2.1 * p.2.2.1.elim 0 (fun r => (Y.Δ.row r).K) ≤ Y.n.Qa ∧ s.asked.length < Y.Qr then
          match a.2.elim (some []) (s.files i) with
          | none => .pure (none, { s with asked := y :: s.asked })
          | some file => let B := a.order b file
            (if b = 0 then .pure (none, s.ideal) else ideal₂ (Γ := Y.G) (· ∈ Y.C) (some i) (.take id a.1 (Named.bare B)) s.ideal).bind fun r =>
              runs K g dealt i a x seed B { σ with coins := r.1.map (delivered g dealt (K.X g B) i a.1 id B) }
                { s with ideal := r.2, asked := y :: s.asked }
        else .pure (none, s)
      | none => runs K g dealt i a x seed B₀ σ s
    | .reveal _ M => runs K g dealt i a x seed B₀ σ { s with approved := M :: s.approved }
    | .answer m => if (insert (m.take 32, blockIn m) s.answered.toFinset).card ≤ Y.n.Qs then runs K g dealt i a x seed B₀ σ s
        else .pure (none, s)
    | _ => runs K g dealt i a x seed B₀ σ s
/-- A call did not end, or the verifier accepts a string that is not the format of an approved message. -/
def Wins (k : Public) (o : Bytes × Bytes) (s : Hosted Y) : Prop := s.broke ∨
  fixed g (Y.S.verify (k, 0) k.pk o.1 (Fips204.decodeSig o.2)) = .pure True ∧ ∀ M ∈ s.approved, o.1 ≠ [0, 0] ++ M
variable (A : Player Y)
/-- The chance of a win on the tables g. The deal is the game's. -/
def wins : ENNReal := ((fixed g Y.S.setup).bind fun d =>
  (lawWith (host K g fun i => (d.2.1 i).1.1.1.1) (A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) {}).map fun z =>
    Wins g d.1.1 z.1 z.2) True
/-- Its mean from above, over tables that are drawn whole from the laws of the game's oracles. -/
def chance : ℝ := (⨅ (u : Y.Tables → ENNReal) (_ : Measurable u) (_ : (wins K · A) ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => (Streams.laws₈ Y.N z).toMeasure).toReal

/-! ## The adversary of the game on streams -/

/-- A reply to Prove past its view and link, with the bytes π of the proof. -/
def openingBytes (o : Opening) (π : Bytes) : Bytes := putF (leafList o.leaf) ++ str o.salt ++ (o.path.reverse.map str).flatten ++
  str o.block ++ (o.blockPath.reverse.map str).flatten ++ le 4 π.length ++ π
def viewBytes (v : (Dig × ℕ × Score) × Glaze.Game.Four) : Bytes :=
  Pool.view (str v.1.1) v.1.2.1 (field v.1.2.2) ++ putF (List.ofFn (four v.2))
/-- What a party says on a pool with the order B, as bytes. -/
def spoken (φ : Form) (B : Order Y.G) : Said₂ Y.G × Option Opening → Option Bytes
  | (.line x, _) => some (str x.1 ++ str x.2.1 ++ str x.2.2)
  | (.secret x, _) | (.inner (.seed x), _) => some (str x)
  | (.links l, _) => some (putFours (l.map four))
  | (.commit x, _) => some (str x)
  | (.opening x salt, _) => some (putF3 (ext x) ++ str salt)
  | (.inner .done, _) => some []
  | (.inner (.commit cm x), _) => some (str cm ++ padded B x)
  | (.inner (.scores o), _) => some (putF (List.ofFn fun k : Fin B.K => field (o k)))
  | (.proved (.proved ct k _ o) link, some x) => some (viewBytes ((ct, k, o), link) ++ openingBytes x (φ.enc x.proof))
  | (.inner (.response z), _) => some (pack 23 (List.ofFn fun x => (z x).val))
  | _ => none
/-- The view, the link and the opening in a reply to Prove. -/
def heard (φ : Form) (B : Order Y.G) (raw : Bytes) : Option (((Dig × ℕ × Score) × Glaze.Game.Four) × Opening) := anyOf fun x =>
  x.1.1.2.1 < 2 ^ 16 ∧ x.2.path.length = Glaze.Game.depth B.shape ∧ x.2.blockPath.length = Glaze.Game.depth B.shape ∧
  ∃ π, π.length < 2 ^ 32 ∧ φ.dec π = some x.2.proof ∧ raw = viewBytes x.1 ++ openingBytes x.2 π
/-- What the front notes: the pool of each signer with its order, the installed files, the ready pools, the retired blocks, and the next run. -/
structure Notes (Y : Setup) where
  (pool : Party Y.ρ → Seat Y → Option (B32 × Order Y.G) := fun _ _ => none) (files : Party Y.ρ → Sn → Option Bytes := fun _ _ => none)
  (ready : Set (Party Y.ρ × B32) := ∅) (retired : Set (Name Y.G) := ∅) (run : ℕ := 0)
/-- The input of the game that a request on the pool id with the order B carries, if its bytes are well formed. -/
def carried (φ : Form) (t : Notes Y) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (id : B32) (B : Order Y.G) (x : Request) :
    Option (In₂ Y.G × (Party Y.ρ → Option Opening)) :=
  let Open (b : ℕ) := b < B.blocks ∧ (id, i, b) ∉ t.retired
  match x with
  | .answer m => if 34 ≤ m.length ∧ m.take 32 = str id ∧ Open (blockIn m) then
      let raw := anyOf fun raw : Party Y.ρ → Bytes => (∀ j, (raw j).length < 2 ^ 32) ∧
        m.drop 34 = (across (G := Y.G) (S.erase i) fun j => le 4 (raw j).length ++ raw j).flatten
      let got (j) := raw.bind fun raw => heard φ B (raw j)
      some (.answer id (blockIn m) fun j => (got j).map (·.1), fun j => (got j).map (·.2))
    else none
  | x => (anyOf fun y : In₂ Y.G => Carries id S B y (x.call []) ∧ match y, x with
      | .pool4 .., .link m => m.length = 24 * B.size
      | .commit id' b, _ | .score id' b _, _ => id' = id ∧ Open b
      | .prove id' b k _, _ => id' = id ∧ Open b ∧ k < B.K
      | .reveal id' b .., .reveal _ M => id' = id ∧ Open b ∧ M.length < 2 ^ 32
      | _, _ => True).map (·, fun _ => none)
abbrev Below (Y : Setup) := Prog (Common.Threshold.Move Y.S) Common.Threshold.Move.Reply
def stepAt (i : Party Y.ρ) (run : ℕ) (x : Command (types Y.G) ⊕ Y.S.In) : Below Y (Option Y.S.Out) :=
  (·.map (·.1)) <$> call (R := Common.Threshold.Move.Reply) (.step i run x)
/-- The bytes of a reply of the game. -/
def said (φ : Form) (B : Order Y.G) (y : Option Y.S.Out) : Option Bytes := y.bind fun | .inner y => spoken φ B y | .installed _ => none
/-- The front passes calls of oracles, coins and Install on. It passes a request on if its bytes are well formed and name an open block
of the signer's pool, with an approval in a new run before each Reveal, and it answers Retire itself. -/
def front (φ : Form) (k : Public) : (y : Y.Point ⊕ Move Y) → Notes Y → Below Y (Replies Y y × Notes Y)
  | .inl z, t => (·, t) <$> call (R := Common.Threshold.Move.Reply) (.oracle z)
  | .inr (.coins c x), t => (·, t) <$> call (R := Common.Threshold.Move.Reply (S := Y.S)) (.ideal c x)
  | .inr (.install i r file kept), t => do
    let sn := (← stepAt i 0 (.inr (.install r file kept))).bind fun | .installed sn => sn | .inner _ => none
    pure (sn, sn.elim t fun x => { t with files := update t.files i (update (t.files i) x (some file)) })
  | .inr (.send i a x), t => if ¬ HasSigner i a then pure (none, t) else
    match x, t.pool i a with
    | .start m, _ => (opening₁ a.1 m).elim (pure (none, t)) fun (id, b) => do
      let B := a.order b ((a.2.bind (t.files i)).getD [])
      let y := said φ B (← stepAt i 0 (.inr (.request id a.1 b a.2)))
      pure (y, if y.isSome then { t with pool := update t.pool i (update (t.pool i) a (some (id, B))) } else t)
    | .retire b, some (id, B) =>
      pure (if b < B.blocks ∧ (i, id) ∈ t.ready then (some [], { t with retired := insert (id, i, b) t.retired }) else (none, t))
    | x, some (id, B) => (carried φ t i a.1 id B x).elim (pure (none, t)) fun y => match x with
      | .reveal _ M => do
        let _ ← stepAt i t.run (.inl (.sign ⟨holding k, a.1, [0, 0] ++ M, ()⟩))
        pure (said φ B (← stepAt i t.run (.inr (.other y))), { t with run := t.run + 1 })
      | x => do
        let z := said φ B (← stepAt i 0 (.inr (.other y)))
        pure (z, if (x matches .ready _) ∧ z.isSome then { t with ready := insert (i, id) t.ready } else t)
    | _, none => pure (none, t)
/-- The reduction runs the adversary once, behind the front, and decodes its signature. -/
def toModel : Adversary Y.S (Forgery (types Y.G)) := fun x =>
  (fun z => ⟨holding x.1.1, z.1.1, Fips204.decodeSig z.1.2⟩) <$> (A x).serve (front K.φ x.1.1) {}

/-! ## The claims -/

abbrev Setup.model (Y : Setup) := Streams.model₈ (Γ := Y.G) Y.N Y.n Y.Qr
/-- The adversary makes at most q calls of oracles and M moves. -/
def Counted₅ (q M : ℕ) : Prop := ∀ x, Common.Law.Calls Sum.isLeft (A x) q ∧ Common.Law.Calls Sum.isRight (A x) M
/-- **The text forges no more often than the game behind the front**, on each table of values that the oracles can give, and
in the mean. The front adds no call of an oracle, and at most one move to a move. -/
def Carried : Prop := ∀ (Y : Setup) (K : Calls Y) (A : Player Y) R, Y.ρ ∈ rows → Y.Δ.OnRows → Y.Δ.Sound R → Y.C.card < Y.ρ.T →
  (∀ g, Y.Drawn g → wins K g A ≤ fixed g (Y.model.game Y.C (Y.model.unapproved 0) (toModel K A)) True) ∧
  chance K A ≤ Streams.advantage₈ Y.C Y.n Y.Qr (toModel K A) ∧
  ∀ q M, Counted₅ A q M → ∀ x, Common.Law.Calls Common.Threshold.Move.isOracle (toModel K A x) q ∧
    Common.Law.Calls (!·.isOracle) (toModel K A x) (2 * M)
/-- **Theorem N of proofs/glaze-centred.md, in its variant on streams, holds for the text**, for rows of the table, a sound dealer, a sampler that covers and
the caps (Specified), if kappa^-1 and phi have
the errors that the game asks at each row in use. hardness holds the advantages of the solver against SelfTargetMSIS of ML-DSA-65 and against MLWE with the
deviations 7.2 and 1.475, or on a grid near them at T < N, which is not the MLWE of ML-DSA-65. SelfTargetMSIS has the form with two calls of the hash. Qr has no cap here, and its term is Qr/2^130.7.
At 2^180 calls and Qr up to 2^64 the other terms reach about 2^-11.7: total/2^191.8 is 2^-11.8, and the factor for the draws is under 2^0.1. The solver runs
4,096 steerings for an install. The moves hold no command to move the key. -/
def Secure : Prop := ∀ (Y : Setup) (K : Calls Y) (A : Player Y) (U : PieceSet Y.ρ) j M, Y.G.Specified Y.n.unnamed → Y.C ⊆ U.1 →
  (∀ r, Y.Δ.Uses r → (Y.shape r).Sharp (Y.Δ.row r)) → Counted₅ A Y.n.q M → 2 * M ≤ Y.n.qM → Y.n.unnamed.total ≤ 2 ^ 180 →
  let B := Streams.forging₈ Y.C Y.n Y.Qr U j (toModel K A)
  chance K A ≤ Streams.bound₈ (Γ := Y.G) Y.C Y.n Y.Qr (2 ^ (-44.2 : ℝ)) (hardness (Γ := Y.G) U B) ∧
  ∀ o k, Common.Law.Calls (fun _ => true) (B o k) (Y.n.unnamed.total + 2 ^ 22 * Y.n.Qa)

/-! ## Dealer, steering, heavy draws and shape chosen -/

/-- The list L with its key check in integers, SteerC and Steer, the written sampler of heavy draws, kappa^-1 and phi by the printed steps of Newton
from the given starts, and the proved figures. -/
def Setup.listing {ρ : Row} (l : Listing ρ) (cut : Finset (Party ρ) → Party ρ → (Finset (Party ρ) → Pair) → Pair) (reciprocal root : (Fin 256 → ℤ) → Fin 256 → ℤ) (L : ℕ) (C : Finset (Party ρ)) (n : Numbers)
    (Qr : ℕ) : Setup :=
  let Γ := l.setting cut
  ⟨ρ, Γ.Δ, Γ.rules, Γ.heavy, fun r x κ => let y := Spec.shape (Γ.row r) reciprocal root x κ; (.ofFn y.1, .ofFn y.2),
    (l.numbers, l.sets.map fun S => ∑ i ∈ S, 2 ^ i.val), L, C, n, Qr⟩

/-! ## Witnesses and controls -/

/-- Witness: such functions exist. -/
def Readable : Prop := ∀ Y : Setup, Y.ρ ∈ rows → Y.Δ.OnRows → Nonempty (Calls Y)
/-- Control: the game can be won. In the proof SHAKE256 is zero on the table, and the adversary makes no call. -/
def CanWin : Prop := ∀ (Y : Setup) (K : Funs Y), ∃ g A, Y.Drawn g ∧ wins K g A = 1

end Refine.Glaze.Play
