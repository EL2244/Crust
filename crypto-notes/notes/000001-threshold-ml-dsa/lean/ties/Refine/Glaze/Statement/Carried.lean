import Refine.Glaze.Statement.GameStreams
import Refine.Glaze.Statement.GameSharp
import Fips204.Statement.Derived
/-! # The forgery game, played with the text of the steps

The honest signers of this game run the text of Steps with the crate's programs for normal values, rotation, latent, nonce
and score. The adversary sends them bytes. The claim says that it forges no more often than the adversary toModel A does in
the game on streams (Glaze.Game.Statement.Streams), which makes no more oracle calls, so that the game's bound holds. The claims of this
file are steps, with proofs in a form of the reduction. Statement/InBytes states them with proofs in the crate's bytes.
The code is the text of Steps with the functions of own (session, ownParts): cSHAKE256, its own steering and verifier, and its
prover. Here these come from Calls and the game, so no bound speaks of the code itself.

Read Steps, then Streams and Whole of the game, then this file. The idealizations are the game's, at the 12 rows of Table 1
and the argument's level 192.
* **Oracles** are independent random tables on the game's typed points. The adversary calls them as they are, and the text
  reads them through a hash that gives these values on their byte forms (ReadsAll). Calls has one such hash for each table and
  each count of blocks, so neither cSHAKE256 nor one random function on bytes is an instance. A mask is uniform modulo q, where
  the crate reduces 80 bits: the sum of the distances passes one at 2^64 answers, so it needs a divergence, which this file
  does not price. Each draw by rejection on these tables ends, also on the private streams of Pool1 and Score. The adversary sees L
  bytes of the stream of a Commit, and the bytes beyond are drawn at the call. L is free and the bound does not read it. No
  claim bounds the chance that Commit reads past L, and a call of that stream costs the solver L bytes.
* **Taken from the game:** the dealer with kappa, a uniform matrix apart from its seed, the verifier of signatures, the ideal
  coins with their pads, the rule of steering, and the prover and its verifier under a byte form of proofs. The coins serve
  a pool id once at a party, below 2^16 attempts, where the text alone tests the last id. kappa^-1 and phi are any function.
  The test that pair keys are not zero and differ is left out (apart is true). Uniform keys fail it with a chance below
  N^3/2^256 (by hand), which no claim counts.
  Statement/GameShape says how far key::shape has the errors that Secure asks.
* **The host** keeps one signer for each listed set of a party, gives each call 32 fresh bytes, takes the coins of a pool in
  the move that starts it, and keeps the caps. Calls are atomic, no state is restored, and fewer than T parties are corrupt
  from the start. One call of Reveal at an honest signer approves its message, whatever the reply. A call that does not end
  counts as a win. The adversary sees each reply, and that a call was refused. Statement/Reasons adds the reason. It does
  not see the time or the counts of tries.
* **The reduction** reads public bytes alone. It parses them by choice (anyOf), not always in one way, and runs enc and dec of
  Form, which are any functions. Statement/Written writes one pair that it can run. The claims count calls and not time, and a call of the oracle of Pool1 grows with its count of
  blocks. Statement/InBytes shows that text and game reply alike. Statement/Relayed shows that an honest session
  can sign, at a zero key and with values kappa^-1 and phi that miss the premise of Secure. -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call)
open Common.Threshold (Command Forgery Adversary)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number

/-! ## Tables, and a hash that reads them -/

/-- The row, the dealer's rules, steering, the sampler of heavy draws, kappa^-1 and phi, the length of a tape, the corrupt parties, and the figures and caps of a claim. -/
structure Setup where
  (ρ : Row) (Δ : Dealer ρ) (rules : Rules)
  heavy : Finset (Party ρ) → (Party ρ → Option Entry) → Chal → ℕ → PMF ((Party ρ → Twist .spec) × ℤ)
  (shape : Shape) (L : ℕ) (C : Finset (Party ρ)) (n : Numbers) (Qr : ℕ)
variable (Y : Setup)
abbrev Setup.G : Game := ⟨Y.ρ, .spec, Y.Δ, Y.rules, Y.heavy⟩
abbrev Setup.N : Tapes (Γ := Y.G) (routine Y.ρ Y.shape).draws := tapes Y.ρ Y.Δ Y.rules Y.heavy Y.shape Y.L
abbrev Setup.S := Streams.scheme (Γ := Y.G) Y.N
abbrev Setup.Point := (Bytes ⊕ (Ora Y.G ⊕ Ora₂ Y.G) ⊕ Ora₃ Y.G) ⊕ Streams.Ora₅ Y.G
abbrev Setup.Tables := (z : Y.Point) → Streams.Hashes₅ Y.N z
instance (z : Y.Point) : MeasurableSpace (Streams.Hashes₅ Y.N z) := ⊤
/-- Each entry is a value that the oracle can give. -/
def Setup.Drawn (g : Y.Tables) : Prop := ∀ z, g z ∈ (Streams.oracles Y.N z).support

/-- The functions that the text calls beside the samplers. -/
structure Outer where
  H : Hash
  shake : Bytes → Flow
  steer : Public → Bytes → List ℕ → Option Pick
  blockCommit : Bytes → Bytes → List ℤ → Option (Option Bytes)
  leaf : Bytes → Bytes → Before → Option (Option (List F))
  leafDigest : Bytes → ℕ → List F → Bytes → Bytes
  prove : Input → Before → ℕ → Bytes → Bytes → Option (Option Bytes)
  /-- The verifier, which may read the hash. -/
  verify : Hash → Input → Bytes → Option Bool
/-- The numbers of the row, under the public key k. -/
def Setup.numbers (X : Outer) (k : Public) : Setting :=
  let v (b : Bool) : ℤ × ℤ := ((Spec.variance Y.ρ b).1, (Spec.variance Y.ρ b).2)
  { signers := Y.ρ.T, n := Y.ρ.N, k := 6, l := 5, bits := 10, chain := Y.ρ.chain, perBlock := Y.ρ.K, level := Y.ρ.start
    window := Row.window, b := Y.ρ.b, m0 := Y.ρ.m₀, halfB2 := Y.ρ.half, variances := [v false, v true], pk := k.pk.encode
    tr := read (X.shake k.pk.encode) 0 64, low := nats glaze.tables.LOW.val, high := nats glaze.tables.HIGH.val, salt := 24
    number := 0, centred := false, wide := v true, tag := none, hash := 48, scale := Y.ρ.D }
variable {Y}
def leafList (x : Glaze.Game.Opened) : List F := Argument.listed x Argument.leafPlaces
def named (b : Name Y.G) : Bytes := context (str b.1) b.2.1 b.2.2

section
variable (X : Outer) (g : Y.Tables)
def argued (z : Ora₃ Y.G) : z.Ans := g (.inl (.inr (.inr z)))
/-- The hash gives the value v at the point, in a call on a pool of B blocks. Numbers of blocks have two bytes, and numbers of
attempts eight. True stands at the points that the text does not hash: pads of coins and oracles of prover and verifier. -/
def Gives (B : ℕ) : (z : Y.Point) → Streams.Hashes₅ Y.N z → Prop
  | .inl (.inl x), v => str v = read (X.shake x) 0 256
  | .inl (.inr (.inl (.inl z))), v => match z, v with
    | .padCommit id i b s, v => b < 2 ^ 16 → str v = padCommit X.H (str id) i b (str s)
    | .cellPad id i b s k, v => b < 2 ^ 16 → padList v = cellPad X.H (str id) i b (str s) k 1536 10
    | .content id tag b mu cms sums, v => b < 2 ^ 16 → (given cms).length = Y.ρ.T → mu.length = 64 → str v = digest X.H "glaze/content"
        ([str id, str tag, two b] ++ (given cms).map (two ·.1) ++ [mu] ++ (given cms).map (str ·.2) ++ [padded sums])
    | .mask key ct n, v => n < 2 ^ 64 → ∀ x, v x = mask X.H (str key) (str ct) n x
  | .inl (.inr (.inl (.inr z))), v => match z, v with
    | .tossCommit id i s, v => str v = digest X.H "glaze/toss-commit" [str id, two i, str s]
    | .checkCommit id i s, v => str v = digest X.H "glaze/check-toss-commit" [str id, two i, str s]
    | .toss tr id l, v => tr.length = 64 → str v = digest X.H "glaze/toss"
        ([tr, str id] ++ (given l).flatMap fun (j, x) => [two j, str x.1, str x.2.1, str x.2.2])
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
    | .pool seed id i B', v => B' = B → B' < 2 ^ 16 → ∃ j, pooled B' _ (stream X.H "glaze/pool" [str seed, str id, two i]) 0 = some (v, j)
    | .salt seed id i, v => str v = read (stream X.H "glaze/check-salt" [str seed, str id, two i]) 0 32
    | .commit seed b, v => b.2.2 < 2 ^ 16 → v = string Y.L (stream X.H "glaze/commit" [str seed, str b.1, two b.2.1, two b.2.2]) 0
    | .score seed b, v => b.2.2 < 2 ^ 16 →
        ∃ j, draws (word (stream X.H "glaze/score" [str seed, str b.1, two b.2.1, two b.2.2])) Y.ρ.K 0 = some (List.ofFn v, j)
    | _, _ => True
/-- The challenge that the game's steering picks. -/
def picked (k : Public) (mu : Bytes) (w : Pad 10) : Option Chal :=
  let hash (x : Bytes) : Out := g (.inl (.inl x))
  let c (j : Fin 64) := Common.sampleInBall (hash (.ofFn (JointTest.seedOf (hash (mu ++ Common.w1Encode (Y.rules.high k w j))))))
  (Y.rules.pick k w c).map c
/-- The secrets of a block at its seed. -/
def sealedAt (b : Name Y.G) (seed : B32) (κ : Fin 128 → ℤ) : Sealed := (g (.inr (.block seed b))).keyed κ
/-- A byte form of proofs, which is short for proofs of the printed shape. The crate's bytes share paths, so that reading them needs
the table. So this form is the reduction's own, and Statement/Recoded and Statement/InBytes put the crate's bytes on the wire. -/
structure Form where
  (enc : Proof → Bytes) (dec : Bytes → Option Proof) (back : ∀ π, dec (enc π) = some π)
  short : ∀ π : Proof, π.nonce < 2 ^ 64 → (∀ p, ∀ y ∈ π.shown p, y.2.2.length = 13) → (enc π).length < 2 ^ 30
/-- The functions read the tables, and steering, prover and verifier are the game's. -/
structure ReadsAll (φ : Form) (B : ℕ) : Prop where
  gives : ∀ z, Gives X B z (g z)
  steers : ∀ k mu w, (X.steer k mu (padList w)).map (·.c) = (picked g k mu w).map chal
  commits : ∀ (b : Name Y.G) seed κ f, Short κ → b.2.2 < 2 ^ 16 → fixed (argued g) ((sealedAt g b seed κ).commit b) = .pure f →
    X.blockCommit (named b) (str seed) (.ofFn κ) = some (some (str (widen f.digest)))
  opens : ∀ (b : Name Y.G) seed (x : Leaf), b.2.2 < 2 ^ 16 → X.leaf (named b) (str seed) (before x) =
    some (if x.1.Fits then some (leafList fun c => x.entries c - held (sealedAt g b seed x.1.κ).col c.1) else none)
  proves : ∀ k (r : Root Y.G) (s : FullClaim Y.G) seed seed' (m : Glaze.Game.Made) (a : Fin Y.ρ.K) f (radius : ℕ) (o : Option Opening),
    let b : Name Y.G := (r.1, r.2.1, s.n / Y.ρ.K); let x := m.values s.n; let z := sealedAt g b seed x.1.κ
    b.2.2 < 2 ^ 16 → a.val = s.n % Y.ρ.K → s.n < m.B * Y.ρ.K → m.block b.2.2 = some (z, f) → fixed (argued g) (z.commit b) = .pure f →
    (m.leaf s.n).1 = (fun c => x.entries c - held z.col c.1) →
    fixed (argued g) (feed (fun _ => g (.inr (.start seed' b a))) (m.prove r.1 r.2.1 s radius) 0) = .pure o →
    X.prove (statement (Y.numbers X k) r s (str (widen f.digest)) (leafList (m.leaf s.n).1)) (before x) radius (str seed) (str seed') =
      some (o.map fun o => φ.enc o.proof)
  verifies : ∀ H k (r : Root Y.G) (s : FullClaim Y.G) (d : Dig) x π, s.n / Y.ρ.K < 2 ^ 16 →
    X.verify H (statement (Y.numbers X k) r s (str d) (leafList x)) π = some (decide (∃ p ∈ φ.dec π,
      fixed (argued g) (p.check (r.1, r.2.1, s.n / Y.ρ.K) s.shown (narrow d) x) = .pure True))
end
/-- Functions that read each table, for a call on a pool of B blocks. -/
structure Funs (Y : Setup) where (φ : Form) (X : Y.Tables → ℕ → Outer)
structure Calls (Y : Setup) extends Funs Y where
  reads : ∀ g B, Y.Drawn g → ReadsAll (X g B) g φ B

instance : Coe (Calls Y) (Funs Y) := ⟨Calls.toFuns⟩

/-! ## The game -/

def polys (x : Pair) : List R := .ofFn fun j : Fin 11 => .ofFn (Spec.poly (Spec.flat x) j)
section
variable (X : Outer) (s : Public × Ledger Y.G × Vault Y.G) (i : Party Y.ρ) (S : Finset (Party Y.ρ))
/-- The key of party i for the set S, from its part of the deal. -/
def keyFor : Key :=
  let Γ := Y.numbers X s.1
  { id := i, share := polys (s.2.2.key.share S i), scale := Y.ρ.D, kappa := .ofFn (selfAdjoint (Y.Δ.shape (Y.Δ.rest s.2.2.key S i)))
    pairs := .ofFn fun j => str (s.2.2.pair j), set := across (G := Y.G) S (·.val), group := digest X.H "glaze/pool-group" [Γ.pk]
    variances := Γ.variances, bound := (Γ.m0, Γ.b), l := 5, polys := 11, restScale := Y.ρ.D, row := 0, wide := Γ.wide, list := none
    apart := true }
/-- The crate's programs under this key. The stream of a Commit goes on with f after L bytes. -/
def programsFor (f : Flow) : Outside :=
  let x := Y.Δ.rest s.2.2.key S i; let t := Y.shape x (Y.Δ.shape x)
  { X with
    H := fun l y n => if l = "glaze/commit" ∧ Y.L ≤ n then f n else X.H l y n
    fix := Sample.fix
    expand := Rotation.expand X.H
    rounded := fun r => some (Rotation.matrix X.H r)
    latent := fun x s r f i => some (Sample.latent x s r f i)
    nonce := Nonce.build (l := 5) (k := 6) ⟨polys x, Y.ρ.D, t.1, t.2, Spec.variance Y.ρ false, Spec.variance Y.ρ true,
      Spec.variance Y.ρ true⟩
      (.ofFn fun a => .ofFn fun b => Fips204.ntt (.ofFn (s.1.1.2 a b))) 8184
    padded := Score.padded (inverseScale Y.ρ) Y.ρ.b
    dithered := Score.dithered
    steer := fun mu w _ => X.steer s.1 mu w
    verify := X.verify X.H }
end

/-- A request to a signer. With Reveal the adversary names the message that the application approves. -/
inductive Request
  | retire (b : ℕ) | start (m : Bytes) | echo (m : Bytes) | toss (m : Bytes) | link (m : Bytes) | check (m : Bytes) | settle (m : Bytes)
  | ready (m : Bytes) | commit (m : Bytes) | reveal (m approved : Bytes) | score (m : Bytes) | prove (m : Bytes) | answer (m : Bytes)
def Request.call (seed : Bytes) : Request → Call
  | retire b => .retire b | start m => .start m seed | echo m => .echo m | toss m => .toss m | link m => .link m
  | check m => .check m seed | settle m => .settle m | ready m => .ready m | commit m => .commit m seed
  | reveal m M => .reveal m M | score m => .score m seed | prove m => .prove m seed | answer m => .answer m
/-- A request to the signer of party i for the set S, or a call of the ideal coins. -/
inductive Move (Y : Setup)
  | send (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (x : Request) | coins (caller : Option (Party Y.ρ)) (x : Ask₃ Y.G)
abbrev Move.Reply : Move Y → Type | send .. => Option Bytes | coins _ x => Option x.1.Ans
abbrev Replies (Y : Setup) : Y.Point ⊕ Move Y → Type := Two (Streams.Hashes₅ Y.N) Move.Reply
/-- The adversary gets the public values and the states of the corrupt parties. A forgery is a formatted message and a signature. -/
abbrev Player (Y : Setup) := (Public × Pair) × (Party Y.ρ → Option Y.S.State) → Prog (Y.Point ⊕ Move Y) (Replies Y) (Bytes × Bytes)
/-- The signers, the ideal coins, the pools asked for, the blocks answered, the approved messages, and a mark that a call did
not end. -/
structure Hosted (Y : Setup) where
  signers : Party Y.ρ → Finset (Party Y.ρ) → Signer := fun _ _ => ⟨none, none, none⟩
  (ideal : Ideal Y.G := {}) (asked : List (B32 × ℕ) := []) (answered : List (Bytes × ℕ) := []) (approved : List Bytes := [])
  broke : Bool := false
/-- An honest party has a signer for each listed set of T parties that holds it. -/
def HasSigner (i : Party Y.ρ) (S : Finset (Party Y.ρ)) : Prop := i ∉ Y.C ∧ i ∈ S ∧ S.card = Y.ρ.T ∧ Y.Δ.listed S
/-- The pool and the count of blocks that a request for Pool1 names, if it names the set S. -/
def opening₁ (S : Finset (Party Y.ρ)) (m : Bytes) : Option (B32 × ℕ) := anyOf fun x =>
  x.2 < 2 ^ 16 ∧ m = str x.1 ++ two S.card ++ (across (G := Y.G) S (two ·)).flatten ++ two x.2
/-- The outcome of a call on uniform bytes f. If it has no law, the call does not end. -/
def overTail {α : Type} (S : Flow → Option α) : PMF (Option α) :=
  let m (v : Option α) := flows {f | S f = v}
  if h : HasSum m 1 then ⟨m, h⟩ else .pure none
variable (K : Funs Y) (g : Y.Tables) (dealt : Party Y.ρ → Public × Ledger Y.G × Vault Y.G)
/-- The coins of a pool, with the pads that the engine adds. -/
def delivered (X : Outer) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (id : B32) (B : ℕ) (u : ℕ → Glaze.Game.Coin) : Coins :=
  let κ := keyFor X (dealt i) i S
  ⟨str id, κ.set, i, κ.group, Y.ρ.chain, (Y.numbers X (dealt i).1).far, none, (List.range (B * Y.ρ.K)).map fun n => coin (u n +
    signed (Γ := Y.G) S i fun l => g (.inl (.inr (.inl (.inr (.pads ((dealt i).2.2.pair l) id (min i l) (max i l) n))))))⟩
/-- The signer σ takes the request, on a pool of B blocks if it starts one. -/
def runs (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (x : Request) (seed : B32) (B : ℕ) (σ : Signer) (s : Hosted Y) :
    PMF (Option Bytes × Hosted Y) :=
  let X := K.X g B
  let step (f : Flow) := σ.step (programsFor X (dealt i) i S f) (Y.numbers X (dealt i).1) (keyFor X (dealt i) i S) (x.call (str seed))
  (if x matches .commit _ then overTail step else .pure (step fun _ => 0)).map fun
    | some (y, σ') => (y.toOption, { s with
        signers := update s.signers i (update (s.signers i) S σ')
        answered := match x, y with | .answer m, .ok _ => (m.take 32, blockIn m) :: s.answered | _, _ => s.answered })
    | none => (none, { s with broke := true })
/-- The host. -/
def host : (y : Y.Point ⊕ Move Y) → Hosted Y → PMF (Replies Y y × Hosted Y)
  | .inl z, s => .pure (g z, s)
  | .inr (.coins c x), s => if ∀ i ∈ c, i ∈ Y.C then
      (ideal₂ (Γ := Y.G) (· ∈ Y.C) c x.1 s.ideal).map fun r => (some r.1, { s with ideal := r.2 }) else .pure (none, s)
  | .inr (.send i S x), s => if ¬ HasSigner i S then .pure (none, s) else (Common.unif B32).bind fun seed =>
    let σ := s.signers i S
    match x with
    | .start m => match opening₁ S m with
      | some (id, B) => if ∑ p ∈ insert (id, B) s.asked.toFinset, p.2 * Y.ρ.K ≤ Y.n.Qa ∧ s.asked.length < Y.Qr then
          (if B = 0 then .pure (none, s.ideal) else ideal₂ (Γ := Y.G) (· ∈ Y.C) (some i) (.take id S B) s.ideal).bind fun r =>
            runs K g dealt i S x seed B { σ with coins := r.1.map (delivered g dealt (K.X g B) i S id B) }
              { s with ideal := r.2, asked := (id, B) :: s.asked }
        else .pure (none, s)
      | none => runs K g dealt i S x seed 0 σ s
    | .reveal _ M => runs K g dealt i S x seed 0 σ { s with approved := M :: s.approved }
    | .answer m => if (insert (m.take 32, blockIn m) s.answered.toFinset).card ≤ Y.n.Qs then runs K g dealt i S x seed 0 σ s
        else .pure (none, s)
    | _ => runs K g dealt i S x seed 0 σ s
/-- A call did not end, or the verifier accepts a string that is not the format of an approved message. -/
def Wins (k : Public) (o : Bytes × Bytes) (s : Hosted Y) : Prop := s.broke ∨
  fixed g (Y.S.verify (k, 0) k.pk o.1 (Fips204.decodeSig o.2)) = .pure True ∧ ∀ M ∈ s.approved, o.1 ≠ [0, 0] ++ M
variable (A : Player Y)
/-- The chance of a win on the tables g. The deal is the game's. -/
def wins : ENNReal := ((fixed g Y.S.setup).bind fun d =>
  (lawWith (host K g fun i => (d.2.1 i).1.1.1) (A (d.1, fun i => if i ∈ Y.C then some (d.2.1 i) else none)) {}).map fun z =>
    Wins g d.1.1 z.1 z.2) True
/-- Its mean from above, over tables that are drawn whole from the laws of the game's oracles. -/
def chance : ℝ := (⨅ (u : Y.Tables → ENNReal) (_ : Measurable u) (_ : (wins K · A) ≤ u),
  ∫⁻ g, u g ∂Measure.infinitePi fun z => (Streams.oracles Y.N z).toMeasure).toReal

/-! ## The adversary of the game on streams -/

/-- A reply to Prove past its view and link, with the bytes π of the proof. -/
def openingBytes (o : Opening) (π : Bytes) : Bytes := putF (leafList o.leaf) ++ str o.salt ++ (o.path.reverse.map str).flatten ++
  str o.block ++ (o.blockPath.reverse.map str).flatten ++ le 4 π.length ++ π
def viewBytes (v : (Dig × Fin Y.ρ.K × Score) × Glaze.Game.Four) : Bytes :=
  Pool.view (str v.1.1) v.1.2.1 (field v.1.2.2) ++ putF (List.ofFn (four v.2))
/-- What a party says, as bytes. -/
def spoken (φ : Form) : Said₂ Y.G × Option Opening → Option Bytes
  | (.line x, _) => some (str x.1 ++ str x.2.1 ++ str x.2.2)
  | (.secret x, _) | (.inner (.seed x), _) => some (str x)
  | (.links l, _) => some (putFours (l.map four))
  | (.commit x, _) => some (str x)
  | (.opening x salt, _) => some (putF3 (ext x) ++ str salt)
  | (.inner .done, _) => some []
  | (.inner (.commit cm x), _) => some (str cm ++ padded x)
  | (.inner (.scores o), _) => some (putF (List.ofFn fun k => field (o k)))
  | (.proved (.proved ct k o) link, some x) => some (viewBytes ((ct, k, o), link) ++ openingBytes x (φ.enc x.proof))
  | (.inner (.response z), _) => some (pack 23 (List.ofFn fun x => (z x).val))
  | _ => none
/-- The view, the link and the opening in a reply to Prove, for a pool of B blocks. -/
def heard (φ : Form) (B : ℕ) (raw : Bytes) : Option (((Dig × Fin Y.ρ.K × Score) × Glaze.Game.Four) × Opening) := anyOf fun x =>
  x.2.path.length = Glaze.Game.depth Y.G B ∧ x.2.blockPath.length = Glaze.Game.depth Y.G B ∧
  ∃ π, π.length < 2 ^ 32 ∧ φ.dec π = some x.2.proof ∧ raw = viewBytes x.1 ++ openingBytes x.2 π
/-- What the front notes: the pool of each signer with its count of blocks, the ready pools, the retired blocks, and the next
run. -/
structure Notes (Y : Setup) where
  pool : Party Y.ρ → Finset (Party Y.ρ) → Option (B32 × ℕ) := fun _ _ => none
  (ready : Set (Party Y.ρ × B32) := ∅) (retired : Set (Name Y.G) := ∅) (run : ℕ := 0)
/-- The input of the game that a request on the pool id of B blocks carries, if its bytes are well formed. -/
def carried (φ : Form) (t : Notes Y) (i : Party Y.ρ) (S : Finset (Party Y.ρ)) (id : B32) (B : ℕ) (x : Request) : Option Y.S.In :=
  let Open (b : ℕ) := b < B ∧ (id, i, b) ∉ t.retired
  match x with
  | .answer m => if 34 ≤ m.length ∧ m.take 32 = str id ∧ Open (blockIn m) then
      let raw := anyOf fun raw : Party Y.ρ → Bytes => (∀ j, (raw j).length < 2 ^ 32) ∧
        m.drop 34 = (across (G := Y.G) (S.erase i) fun j => le 4 (raw j).length ++ raw j).flatten
      let got (j) := raw.bind fun raw => heard φ B (raw j)
      some (.answer id (blockIn m) fun j => (got j).map (·.1), fun j => (got j).map (·.2))
    else none
  | x => (anyOf fun y : In₂ Y.G => Carries i id S y (x.call []) ∧ match y, x with
      | .pool4 .., .link m => m.length = 24 * (B * Y.ρ.K)
      | .commit id' b, _ | .score id' b _, _ | .prove id' b .., _ => id' = id ∧ Open b
      | .reveal id' b .., .reveal _ M => id' = id ∧ Open b ∧ M.length < 2 ^ 32
      | _, _ => True).map (·, fun _ => none)
abbrev Below (Y : Setup) := Prog (Common.Threshold.Move Y.S) Common.Threshold.Move.Reply
def stepAt (i : Party Y.ρ) (run : ℕ) (x : Command (types Y.G) ⊕ Y.S.In) : Below Y (Option Y.S.Out) :=
  (·.map (·.1)) <$> call (R := Common.Threshold.Move.Reply) (.step i run x)
/-- The front passes calls of oracles and coins on. It passes a request on if its bytes are well formed and name an open block
of the signer's pool, with an approval in a new run before each Reveal, and it answers Retire itself. -/
def front (φ : Form) (k : Public) : (y : Y.Point ⊕ Move Y) → Notes Y → Below Y (Replies Y y × Notes Y)
  | .inl z, t => (·, t) <$> call (R := Common.Threshold.Move.Reply) (.oracle z)
  | .inr (.coins c x), t => (·, t) <$> call (R := Common.Threshold.Move.Reply (S := Y.S)) (.ideal c x)
  | .inr (.send i S x), t => if ¬ HasSigner i S then pure (none, t) else
    match x, t.pool i S with
    | .start m, _ => (opening₁ S m).elim (pure (none, t)) fun (id, B) => do
      let y := (← stepAt i 0 (.inr (.pool1 id S B, fun _ => none))).bind (spoken φ)
      pure (y, if y.isSome then { t with pool := update t.pool i (update (t.pool i) S (some (id, B))) } else t)
    | .retire b, some (id, B) =>
      pure (if b < B ∧ (i, id) ∈ t.ready then (some [], { t with retired := insert (id, i, b) t.retired }) else (none, t))
    | x, some (id, B) => (carried φ t i S id B x).elim (pure (none, t)) fun y => match x with
      | .reveal _ M => do
        let _ ← stepAt i t.run (.inl (.sign ⟨holding k, S, [0, 0] ++ M, ()⟩))
        pure ((← stepAt i t.run (.inr y)).bind (spoken φ), { t with run := t.run + 1 })
      | x => do
        let z := (← stepAt i 0 (.inr y)).bind (spoken φ)
        pure (z, if (x matches .ready _) ∧ z.isSome then { t with ready := insert (i, id) t.ready } else t)
    | _, none => pure (none, t)
/-- The reduction runs the adversary once, behind the front, and decodes its signature. -/
def toModel : Adversary Y.S (Forgery (types Y.G)) := fun x =>
  (fun z => ⟨holding x.1.1, z.1.1, Fips204.decodeSig z.1.2⟩) <$> (A x).serve (front K.φ x.1.1) {}

/-! ## The claims -/

abbrev Setup.model (Y : Setup) := Streams.model (Γ := Y.G) Y.N Y.n Y.Qr
/-- The adversary makes at most q calls of oracles and M moves. -/
def Counted₅ (q M : ℕ) : Prop := ∀ x, Common.Law.Calls Sum.isLeft (A x) q ∧ Common.Law.Calls Sum.isRight (A x) M
/-- **The text forges no more often than the game behind the front**, on each table of values that the oracles can give, and
in the mean. The front adds no call of an oracle, and at most one move to a move. -/
def Carried : Prop := ∀ (Y : Setup) (K : Calls Y) (A : Player Y) R, Y.ρ ∈ rows → Y.Δ.Sound R → Y.C.card < Y.ρ.T →
  (∀ g, Y.Drawn g → wins K g A ≤ fixed g (Y.model.game Y.C (Y.model.unapproved 0) (toModel K A)) True) ∧
  chance K A ≤ Y.model.adv (.random (Streams.oracles Y.N)) Y.C (Y.model.unapproved 0) (toModel K A) ∧
  ∀ q M, Counted₅ A q M → ∀ x, Common.Law.Calls Common.Threshold.Move.isOracle (toModel K A x) q ∧
    Common.Law.Calls (!·.isOracle) (toModel K A x) (2 * M)
variable (B : Adversary Y.S (Forgery (types Y.G)))
/-- The key-only forger that the solvers of the lattice problems run: the game's reductions around an adversary B of the game. -/
def solving₅ (U : PieceSet Y.ρ) (j : Party Y.ρ) :=
  forger (Γ := Y.G) Y.n.extracted.realized Y.C U j (realize Y.C Y.n.Qa Y.n.Qs Y.Qr (extracting Y.C Y.n.Qa Y.n.Qs Y.Qr
    (Draws.recast (Γ := Y.G) (routine Y.ρ Y.shape).draws (Streams.unstreamed B))))
/-- The bound in print for the game with samplers, with the guesses of seeds. hardness holds the advantages of these solvers against
SelfTargetMSIS and MLWE, on a grid at T < N. -/
def printed (U : PieceSet Y.ρ) (j : Party Y.ρ) (k : ℕ) (f b : ℝ) : ℝ :=
  let n := Y.n
  (n.q + n.qM) / 2 ^ 256 + 2⁻¹ ^ 219 + n.Qa / 2 ^ k +
    f * (n.total / 2 ^ (191.8 : ℝ) + Y.Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162) ^ (1 - 1 / 16384 : ℝ) +
    2 ^ b * n.R * max (2⁻¹ ^ 192) (hardness U (solving₅ B U j) + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)
/-- The chance x meets the bound for each corrupt set, and the finer one for at most seven honest members. The forger's calls
are counted. -/
def Bounded (U : PieceSet Y.ρ) (j : Party Y.ρ) (x : ℝ) : Prop :=
  x ≤ printed B U j 204 1.053 0.56 ∧ (honest Y.C ≤ 7 → x ≤ printed B U j 206 1.017 0.51) ∧
  ∀ o k, Common.Law.Calls (fun _ => true) (solving₅ B U j o k) (Y.n.extracted.realized.calls + (64 * (Y.n.L + 1) + 2) * Y.n.Qa)
/-- **The bound in print holds for the text**, at a listed row with a sound dealer, a sampler that covers and the caps (Specified),
if kappa^-1 and phi have the errors that the game asks. R, spill and Qr are free, and ClosedInBytes fixes them. -/
def Secure : Prop := ∀ (Y : Setup) (K : Calls Y) (A : Player Y) (U : PieceSet Y.ρ) j M, Y.G.Specified Y.n → Y.C ⊆ U.1 →
  Y.shape.Sharp Y.ρ → Counted₅ A Y.n.q M → 2 * M ≤ Y.n.qM → Y.n.total ≤ 2 ^ 180 → Bounded (toModel K A) U j (chance K A)
/-- Five programs of the signers are those that Serves names, by unfolding. SameAsOwn joins them to the code. -/
def SameCode : Prop := ∀ (Y : Setup) X s i S f, let x := Y.Δ.rest s.2.2.key S i
  ∃ t A, Programs (programsFor (Y := Y) X s i S f) Y.ρ t A ∧ Holding Y.ρ t x ∧ Y.shape x (Y.Δ.shape x) = (t.inverse, t.phi) ∧ SameMatrix A s.1
/-- Witness: at each row such functions exist. -/
def Readable : Prop := ∀ Y : Setup, Y.ρ ∈ rows → Nonempty (Calls Y)

end Refine.Glaze.Play
