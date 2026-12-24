import Refine.Glaze.Statement.Past
import Refine.Glaze.Statement.Apart
import Glaze.Game.Statement.Fixed
import Mathlib.Probability.ProductMeasure
/-! # The signer follows the party of the game

Glaze.Game has a party over coins and a board, with any samplers (Draws.step₂). Here its oracles are read from the
hashes of the code, and its coins and board from the code's coins, tree and proofs. The claim is that all replies of a signer
are replies of that party, on one chain of states. Each draw of the party is a value that a sampler of the code read from the
stream of the call, and on uniform bytes that sampler has the law of the draw. No claim makes the streams uniform, so no bound
on forgery is carried to the code.

Where code and game differ.
* The code holds one pool and forgets the one before. The game keeps all pools, and joins a name once.
* The code refuses more: bad lengths, another set, a key or coins that do not fit, another scale, pair keys that are zero or repeat, a long kappa c, a retired block. The game's
  party makes no move on a request that the code refuses.
* The caller passes the approved message M to Reveal. The game's party first approves 0 ‖ 0 ‖ M in a run of its own.
* The code's coins hold their pads already, and the game adds them. Coins are any values here, and Once says that a delivery
  serves one pool.
* The game caps a pool at 2^16 attempts, and never joins a name again after a Pool1 that it refused for a long entry. The code has neither rule.
* The refusal on a long kappa c depends on a secret. Whom a refusal names is outside the game.
* No clause ties the share to the public key, or the count of signers to T. The places and arguments of the draws
  are free in Read, and the steps (Refines) fix them.
* Keyed asks that the prover refuses a direction past four digits, which Refine.Glaze.Laws.prover shows of the crate's prover.
* The game's ideal coins and board do not run. Coins are any values, and the board is read from the prover and the verifier.
* The game has a board in place of leaves, paths and proofs. Besides says what the code does with these bytes.
* If SampleInBall runs out of its 256 bytes, the game drops that candidate, and the code tests it as any other. Even c = 0
  passes that test.
* The game has no steering name and no list of rows. Keyed asks for a group with no name.
* The game has the 12 rows of Table 1, whose numbers are the code's (SameRows). The 19 rows of Table 3 lie in the games of
  Glaze.Finer (7) and Ml87.Glaze (12), and no claim joins these games to the code.
* On a chain of ones the game's coin is far plus a point of the comb, as in the engine. comb::exponential gives far alone.
* The game's dealer meets the key check at D0 = 0.0159925 in real numbers, and the code's check is shown to give 0.016.
  InGame (GameShape) joins the two checks.
* A key of the code serves one set. The game has a list of sets, which holds it. A party in several sets runs several signers,
  and no claim joins them. -/
noncomputable section
namespace Refine.Glaze.Play
open Aeneas Aeneas.Std Rust glaze Classical MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal cells)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting

abbrev Game := Glaze.Game.Setting
variable {G : Game}

/-- The values that draws may take. -/
class Source where ok : {β : Type} → PMF β → β → Prop
/-- The program may give v, if each call gets an answer that ans allows, and each draw a value of the source. -/
inductive May [src : Source] {Q α : Type} {A : Q → Type} (ans : (x : Q) → A x → Prop) : Prog Q A α → α → Prop
  | ret (a) : May ans (.ret a) a
  | draw {β} {p : PMF β} {k v} (b) : Source.ok p b → May ans (k b) v → May ans (.draw p k) v
  | ask {x k v} (r) : ans x r → May ans (k r) v → May ans (.ask x k) v

/-- The samplers of the game, how they keep the code's values, and when a twist turns as a rotation of the code. -/
class Kit (G : Game) where
  D : Draws G.ρ G.R
  fixed : Fixed → D.Fixed
  latent : Latent → D.Latent
  turns : Rot → Twist G.R → Prop
/-- The state of the party, with the values that it drew. -/
structure St (G : Game) [Kit G] where
  party : (scheme G).State
  rounds : Glaze.Game.Rounds G
  store : Draws.Store (Γ := G) Kit.D

/-! ## The game's values as the code's -/

def field : Score ≃+* F := ZMod.ringEquivCongr (by norm_num [Moulin.P])
def four (x : Glaze.Game.Four) : Four := fun j => field (x j)
def ext (x : Glaze.Game.Ext) : F3 := Moulin.coords.symm fun j => field (x j)
def coin (x : Glaze.Game.Coin) : Coin := ⟨field x.1, four x.2.1, ext x.2.2.1, Fin.cons (ext x.2.2.2.1) fun j => ext (x.2.2.2.2 j)⟩
def str {n : ℕ} (x : Fin n → Fin 256) : Bytes := List.ofFn x
def chal (c : Chal) : R := .ofFn c
def padList (x : Pad 10) : List ℕ := List.ofFn fun i => (x i).val
def padded (x : Glaze.Game.Block G (Pad 10)) : Bytes := pack 10 (List.ofFn fun k => padList (x k)).flatten
/-- The polynomials y, laid flat, are the pair. -/
def Flat (y : List R) (v : Pair) : Prop :=
  (∀ i, v.1 i = (y[i.val / 256]!)[i.val % 256]!) ∧ ∀ i, v.2 i = (y[5 + i.val / 256]!)[i.val % 256]!
/-- A value for each member of S, in order. -/
def across {α : Type} (S : Finset (Party G.ρ)) (f : Party G.ρ → α) : List α := ((List.finRange _).filter (· ∈ S)).map f
/-- The parties that have a value, with it, in order. -/
def given {α : Type} (l : Party G.ρ → Option α) : List (ℕ × α) := (List.finRange _).filterMap fun j => (l j).map (j.val, ·)

def fn {n : ℕ} (x : List ℤ) : Fin n → ℤ := fun e => x[e.val]!
def pairOf (y : List R) : Pair := (fun i => (y[i.val / 256]!)[i.val % 256]!, fun i => (y[5 + i.val / 256]!)[i.val % 256]!)
variable [Kit G]
def entryOf (h : Fin 128 → ℤ) (x : Fixed) : Entry × (Kit.D (G := G)).Fixed := (⟨h, fn x.a, x.j, x.j'⟩, Kit.fixed x)
def drawnOf (y : Latent × Nonce) : (ℤ × (Kit.D (G := G)).Latent) × Pair :=
  (((y.1.rho + 2 ^ 53) / 2 ^ 54 % 2 ^ 32, Kit.latent y.1), pairOf y.2.y)

/-! ## Draws -/
variable (O : Outside) (Γ : Setting)

/-- Streams of uniform bytes. -/
def flows : Measure Flow := Measure.infinitePi fun _ => (Common.unif (Fin 256) : PMF _).toMeasure
/-- The sampler S reads forward, and on such a stream it ends with a value, read by view, that has the distribution p. -/
def HasLaw {α β : Type} (S : Flow → ℕ → Option (α × ℕ)) (view : α → β) (p : PMF β) : Prop :=
  Local S ∧ ∀ i b, flows {f | ∃ y ∈ S f i, view y.1 = b} = p b
/-- The latent, and then the nonce, as Commit draws them. -/
def attempting (x : Fixed) (s : ℕ × ℕ) (r : Rot) (f : Flow) (i : ℕ) : Option ((Latent × Nonce) × ℕ) :=
  (O.latent x s r f i).bind fun l => (O.nonce (l.1.g.take 256) f l.2).map fun y => ((l.1, y.1), y.2)
/-- A value that a sampler of the code read from the stream f, where the sampler has the law of the draw. -/
inductive Read (G : Game) [Kit G] (f : Flow) : {β : Type} → PMF β → β → Prop
  | bytes (i) (x : B32) : str x = read f i 32 → Read G f (Common.unif B32) x
  | fixed {n i h p x j} : draws (O.fix f) n i = some (x, j) →
      HasLaw (fun f i => draws (O.fix f) n i) (fun x (k : Fin n) => entryOf (G := G) h x[k.val]!) p → Read G f p fun k => entryOf h x[k.val]!
  | drawn {x s r i p y j} : attempting O x s r f i = some (y, j) → HasLaw (attempting O x s r) (drawnOf (G := G)) p → Read G f p (drawnOf y)
  | scored {θ i p u j} : O.dithered θ f i = some (u, j) → HasLaw (O.dithered θ) id p → Read G f p u
/-- The stream of a call on the pool id, if it has a seed for draws. -/
def streamOf (κ : Key) (id : Bytes) : Call → Option Flow
  | .start _ seed => some (stream O.H "glaze/pool" [seed, id, two κ.id])
  | .check _ seed => some (stream O.H "glaze/check-salt" [seed, id, two κ.id])
  | .commit m seed => some (stream O.H "glaze/commit" [seed, id, two κ.id, two (blockIn m)])
  | .score m seed => some (stream O.H "glaze/score" [seed, id, two κ.id, two (blockIn m)])
  | _ => none
/-- For the set of the key, kappa is the dealer's, and the samplers of the code have the laws of the game's draws at the rest of
the party, under the key k and the part d of the deal. -/
def Lawful (κ : Key) (i : Party G.ρ) (k : Public) (d : Deal G.ρ) : Prop := ∀ S, across S (·.val) = κ.set →
  let x := G.Δ.rest d S i; let h := G.Δ.shape x
  List.ofFn h = κ.kappa.toList.take 128 ∧
  (∀ n, HasLaw (fun f i => draws (O.fix f) n i) (fun y (k : Fin n) => entryOf (G := G) h y[k.val]!)
    (Common.each n fun _ => (Kit.D (G := G)).listed h)) ∧
  (∀ y r (w : Twist G.R), (∃ f i j, O.fix f i = some (y, j)) → Kit.turns r w →
    HasLaw (attempting O y (w.shift.val, w.shift'.val) r) (drawnOf (G := G)) ((Kit.D (G := G)).committed k.1.2 x (entryOf h y) w)) ∧
  ∀ c l, (∃ y s r f i j, O.latent y s r f i = some (l, j)) →
    HasLaw (O.dithered (O.padded (Mldsa.intProduct κ.kappa (chal c)) l)) id ((Kit.D (G := G)).scored x h (Kit.latent l) c)

/-! ## Oracles, coins and board -/

/-- A table answers each oracle of the game as the code computes it, where that has a value. -/
def Reads : (z : Bytes ⊕ Ora G ⊕ Ora₂ G) → Hashes₂ G z → Prop
  | .inl x, v => str v = read (O.shake x) 0 256
  | .inr (.inl (.padCommit id i b s)), v => str v = padCommit O.H (str id) i b (str s)
  | .inr (.inl (.cellPad id i b s k)), v => padList v = cellPad O.H (str id) i b (str s) k 1536 10
  | .inr (.inl (.content id tag b mu cms sums)), v => str v = digest O.H "glaze/content"
      ([str id, str tag, two b] ++ (given cms).map (two ·.1) ++ [mu] ++ (given cms).map (str ·.2) ++ [padded sums])
  | .inr (.inl (.mask key ct n)), v => ∀ x, v x = mask O.H (str key) (str ct) n x
  | .inr (.inr (.tossCommit id i s)), v => str v = digest O.H "glaze/toss-commit" [str id, two i, str s]
  | .inr (.inr (.checkCommit id i s)), v => str v = digest O.H "glaze/check-toss-commit" [str id, two i, str s]
  | .inr (.inr (.toss tr id l)), v => str v = digest O.H "glaze/toss"
      ([tr, str id] ++ (given l).flatMap fun (j, x) => [two j, str x.1, str x.2.1, str x.2.2])
  | .inr (.inr (.link seed)), v => ∀ x ∈ linkChallenge O.H (str seed), four v = x
  | .inr (.inr (.tossOut seed i n)), v => (v.shift.val, v.shift'.val) = shifts O.H (str seed) i n ∧
      (∀ r ∈ O.expand (str seed) i n, Kit.turns r v) ∧ ∀ m ∈ O.expand (str seed) i n >>= O.rounded, (List.ofFn fun r => List.ofFn (v.rounded r)).flatten = m
  | .inr (.inr (.checkSeed id seed l)), v => str v = digest O.H "glaze/check"
      ([str id, str seed] ++ (given l).flatMap fun (j, x) => [two j, str x.1, str x.2])
  | .inr (.inr (.weights seed n)), v => ∀ count > n, ∀ rho ∈ coefficients O.H (str seed) count, ∀ j, ext (v j) = rho[4 * n + j.val]!
  | .inr (.inr (.view seed seed' links)), v => str v = digest O.H "glaze/check-view" [str seed, str seed', putFours (links.map four)]
  | .inr (.inr (.pads ..)), _ => True
  | .inr (.inr (.checkPad key id view i l)), v => ∀ x ∈ pairPad O.H (str key) (str id) (str view) i l, ext v = x
  | .inr (.inr (.shareCommit id i x salt)), v => str v = checkCommit O.H (str id) i (ext x) (str salt)

/-- The values of a leaf, as the prover takes them. -/
def before (x : Leaf) : Before := ⟨List.ofFn x.1.a, List.ofFn x.1.κ, x.1.j.val, x.1.j'.val, field x.2.1, List.ofFn (four x.2.2)⟩
/-- The statement of the argument for a claim of the game, with the block's commitment and the opened leaf. -/
def statement (r : Root G) (s : FullClaim G) (block : Bytes) (values : List F) : Input where
  party := two r.2.1
  content := str s.ct
  attempt := s.n
  challenge := List.ofFn s.c
  rotation := (List.ofFn fun i => List.ofFn (s.w.rounded i)).flatten
  shifts := [s.w.shift.val, s.w.shift'.val]
  low := Γ.low
  high := Γ.high
  lambda := List.ofFn (four s.lam)
  sent := field s.o
  links := List.ofFn (four s.link)
  b := Γ.b.toNat
  halfB2 := Γ.halfB2
  m0 := Γ.m0.toNat
  context := context (str r.1) r.2.1 (s.n / Γ.perBlock)
  block := block
  opened := values
/-- The root is that of the tree on the commitments of B blocks under these seeds, and on the leaves of the values e. -/
def Binds (r : Root G) (e : ℕ → Option Leaf) (B : ℕ) (seeds : ℕ → Bytes) : Prop := ∃ blocks leaves : List Bytes,
  str r.2.2 = root (levels O.H (blocks ++ leaves)) ∧ blocks.length = B ∧ leaves.length = B * Γ.perBlock ∧
  ∀ n < B * Γ.perBlock, ∃ x ∈ e n, let c := context (str r.1) r.2.1 (n / Γ.perBlock)
    O.blockCommit c (seeds (n / Γ.perBlock)) (before x).kappa = some (some blocks[n / Γ.perBlock]!) ∧
    ∃ values salt, O.leaf c (seeds (n / Γ.perBlock)) (before x) = some (some values) ∧
      leaves[n]! = O.leafDigest c (n % Γ.perBlock) values salt
/-- The answers of coins and board. The coins are any values. A root binds what the code hashed into it. A proof is taken
only if the code's prover gave one on the bound values, and a statement counts as proved only if the verifier accepts some
proof of it, on a leaf and a block that lead to the root. -/
def Board (i : Party G.ρ) : (x : Ask₂ G) → x.Ans → Prop
  | .commit id e, root => ∃ B seeds, Binds O Γ (id, i, root) e B seeds
  | .prove r s radius, ok => ok → ∃ e B seeds, Binds O Γ r e B seeds ∧ ∃ x ∈ e s.n, ∃ block values seed π,
      O.prove (statement Γ r s block values) (before x) radius.toNat (seeds (s.n / Γ.perBlock)) seed = some (some π)
  | .verify r s, ok => ok → ∃ B values salt path block path' π,
      Leads O.H (str r.2.2) (O.leafDigest (context (str r.1) r.2.1 (s.n / Γ.perBlock)) (s.n % Γ.perBlock) values salt) (B + s.n) path ∧
      Leads O.H (str r.2.2) block (s.n / Γ.perBlock) path' ∧ O.verify (statement Γ r s block values) π = some true
  | _, _ => True

/-- A table for all oracles. -/
abbrev Table (G : Game) := (z : Bytes ⊕ Ora G ⊕ Ora₂ G) → Hashes₂ G z
/-- Party i, in the run that approved or not, takes the input x from the state s to s' and says y. It draws from the stream f. -/
def Moves (T : Table G) (i : Party G.ρ) (f : Option Flow) (run : ℕ) (x : Common.Threshold.Command (types G) ⊕ In₂ G) (s : St G)
    (y : Said₂ G) (s' : St G) : Prop :=
  May (src := ⟨fun p b => ∃ g ∈ f, Read O G g p b⟩) (fun | .inl z, v => v = T z | .inr a, v => Board O Γ i a v)
    (Kit.D.step₂ i run x (s.1, s.2) s.3) ((y, s'.1, s'.2), s'.3)

/-! ## Requests and replies -/

/-- The call c of the code carries the input x of the game, for the pool id of the set S. -/
def Carries (i : Party G.ρ) (id : B32) (S : Finset (Party G.ρ)) : In₂ G → Call → Prop
  | .pool1 id' S' B, .start m _ => m = str id' ++ two S'.card ++ (across S' (two ·)).flatten ++ two B
  | .pool2 id' l, .echo m => id' = id ∧ m = (across S fun j => str (l j).1 ++ str (l j).2.1 ++ str (l j).2.2).flatten
  | .pool3 id' x, .toss m | .pool5 id' x, .check m _ => id' = id ∧ m = (across S fun j => str (x j)).flatten
  | .pool4 id' l, .link m => id' = id ∧ m = putFours ((List.range (m.length / 24)).map fun n => four (l n))
  | .pool6 id' x, .settle m => id' = id ∧ m = (across S fun j => str (x j)).flatten
  | .pool7 id' x, .ready m => id' = id ∧ m = (across S fun j => putF3 (ext (x j).1) ++ str (x j).2).flatten
  | .commit id' b, .commit m _ => m = str id' ++ two b
  | .reveal id' b cms sums, .reveal m M => m = str id' ++ two b ++ le 4 M.length ++ M ++ (across S fun j => str (cms j)).flatten ++ padded sums
  | .score id' b x, .score m _ => m = str id' ++ two b ++ (across S fun j => str (x j)).flatten
  | .prove id' b k os, .prove m _ => m = str id' ++ two b ++ two k ++ putF (across S fun j => field (os j))
  | .answer id' b replies, .answer m => (str id' ++ two b).IsPrefix m ∧ ((∀ j, replies j = none) ∨ ∃ raw : Party G.ρ → Bytes,
      m = str id' ++ two b ++ (across (S.erase i) fun j => le 4 (raw j).length ++ raw j).flatten ∧ ∀ j ∈ S.erase i, ∃ r ∈ replies j,
        (Pool.view (str r.1.1) r.1.2.1 (field r.1.2.2) ++ putF (List.ofFn (four r.2))).IsPrefix (raw j))
  | _, _ => False
/-- The reply of the code shows what the party says. A reply to Prove goes on with leaf, paths and proof. -/
def Shows : Said₂ G → Except Abort Bytes → Prop
  | .inner .refused, .error _ => True
  | .line x, .ok out => out = str x.1 ++ str x.2.1 ++ str x.2.2
  | .secret x, .ok out | .inner (.seed x), .ok out => out = str x
  | .links l, .ok out => out = putFours (l.map four)
  | .commit x, .ok out => out = str x
  | .opening x salt, .ok out => out = putF3 (ext x) ++ str salt
  | .inner .done, .ok out => out = []
  | .inner (.commit cm x), .ok out => out = str cm ++ padded x
  | .inner (.scores o), .ok out => out = putF (List.ofFn fun k => field (o k))
  | .proved (.proved ct k o) link, .ok out => (Pool.view (str ct) k (field o) ++ putF (List.ofFn (four link))).IsPrefix out
  | .inner (.response z), .ok out => out = pack 23 (List.ofFn fun x => (z x).val)
  | _, _ => False

/-! ## States -/
section
variable (p : Pool) (id : B32) (r : Round G) (v : Vault G) (u : Draws.Store (Γ := G) Kit.D)
/-- The coins and the values fixed for block b are those of the code. -/
def Kept (κ : Key) (b : ℕ) : Prop := ∀ k < Γ.perBlock, let n := b * Γ.perBlock + k
  coin (r.coins n) = p.coins[n]! ∧ (∃ f i j, O.fix f i = some (p.fixed[n]!, j)) ∧ ∃ h, u.listed (id, n) = some (entryOf h p.fixed[n]!) ∧
    before ((entryOf (G := G) h p.fixed[n]!).1, (r.coins n).1, (r.coins n).2.1) = κ.before p.fixed[n]! p.coins[n]!
/-- The radius, the latent and the nonce of attempt n are those of the code. -/
def Drew (n : ℕ) (x : Latent × Nonce) : Prop :=
  u.drawn (id, n) = some (drawnOf x) ∧ ∃ y s r f i j, O.latent y s r f i = some (x.1, j)
def Picked (bd : Bound) (picks : Glaze.Game.Block G (Option Chal)) (o : Glaze.Game.Block G Score) : Prop :=
  bd.picks.map (·.map (·.c)) = List.ofFn (fun k => (picks k).map chal) ∧ bd.scores = List.ofFn fun k => field (o k)
/-- The stage of block b in the game, for its state in the code. A used block of the code may be retired, and then the game
has it at any stage. -/
def Staged (κ : Key) (b : ℕ) : Block → Stage G → Prop
  | .fresh, .fresh => Kept O Γ p id r u κ b
  | .committed drawn seed cm, .committed cm' => Kept O Γ p id r u κ b ∧ str cm' = cm ∧ str (v.seed (id, b)) = seed ∧
      ∀ k < Γ.perBlock, Drew O id u (b * Γ.perBlock + k) drawn[k]!
  | .bound drawn bd, .bound w ct => Kept O Γ p id r u κ b ∧ (∀ k < Γ.perBlock, Drew O id u (b * Γ.perBlock + k) drawn[k]!) ∧
      bd.picks = [] ∧ str ct = bd.content ∧ bd.mu = read (O.shake (Γ.tr ++ w.msg)) 0 64 ∧
      bd.cms = across r.set (fun j => str (w.cms j)) ∧ bd.sums = padded w.sums
  | .bound drawn bd, .scored ct picks o => Kept O Γ p id r u κ b ∧ (∀ k < Γ.perBlock, Drew O id u (b * Γ.perBlock + k) drawn[k]!) ∧
      bd.picks ≠ [] ∧ str ct = bd.content ∧ Picked bd picks o
  | .proved y links bd k sent, .proved ct k' c os => k = k' ∧ str ct = bd.content ∧ (∃ x ∈ bd.picks[k]!, x.c = chal c) ∧
      sent = across r.set (fun j => field (os j)) ∧ links = four ((r.coins (b * Γ.perBlock + k)).link r.lam) ∧
      ∃ d ∈ u.drawn (id, b * Γ.perBlock + k), Flat y d.2
  | .used, _ => True
  | _, _ => False
def Tossed (t : Toss) : Prop := str r.seed = t.seed ∧ four r.lam = t.lambda
def Opened (t : Toss) : Prop := Tossed r t ∧ t.links = (List.range r.size).map fun n => four (r.links n)
/-- The step of the round in the game, for the link of the pool in the code. -/
def Linked : Link → Prop
  | .started => r.step = 1
  | .echoed => r.step = 2
  | .tossed t => r.step = 3 ∧ Tossed r t
  | .opened t => r.step = 4 ∧ Opened r t
  | .committed t share salt commit => r.step = 5 ∧ Opened r t ∧ ext r.share = share ∧ str r.salt = salt ∧ str r.commit = commit
  | .settling t commits => r.step = 6 ∧ Opened r t ∧ commits = across r.set fun j => str (r.commits j)
  | .ready => r.step = 7 ∧ ∀ t ∈ p.toss, Opened r t
end
/-- The game's party i holds the pool p under the name id. -/
structure Holds (κ : Key) (i : Party G.ρ) (p : Pool) (s : St G) (id : B32) (h : Held G) (r : Round G) : Prop where
  named : str id = p.id ∧ s.1.2.1.pools id = some h ∧ s.2 id = some r
  set : across h.set (·.val) = p.set ∧ r.set = h.set ∧ h.blocks = p.blocks ∧ r.size = p.blocks * Γ.perBlock
  own : str r.own.1 = root p.tree ∧ str r.own.2.1 = p.tossCommit ∧ str r.own.2.2 = p.checkCommit ∧
    str r.secret = p.tossSecret ∧ str r.checkSecret = p.checkSecret
  binds : ∃ seeds, Binds O Γ (id, i, r.own.1) (fun n => (s.3.listed (id, n)).map fun x => (x.1, (r.coins n).1, (r.coins n).2.1))
    p.blocks seeds ∧ ∀ b < p.blocks, (p.state[b]! matches .fresh | .committed .. | .bound ..) → seeds b = p.seeds[b]!
  lines : p.link ≠ .started → p.roots = across r.set (fun j => str (r.lines j).1) ∧
    p.tossCommits = across r.set (fun j => str (r.lines j).2.1) ∧ p.checkCommits = across r.set fun j => str (r.lines j).2.2
  link : Linked p r p.link
  tag : h.tag.map str = p.toss.map (·.seed)
  stages : ∀ b < p.blocks, Staged O Γ p id r s.1.2.2 s.3 κ b p.state[b]! (h.stage b)
/-- Sizes, window, public key, share and pair keys are those of the game, at ML-DSA-65 with cells of 10 bits, and the game lists
the set of the key. The numbers of the relation are the code's own, which SameRows compares. -/
structure Keyed (κ : Key) (i : Party G.ρ) (s : St G) : Prop where
  sizes : Γ.k = 6 ∧ Γ.l = 5 ∧ Γ.bits = 10 ∧ Γ.n = G.ρ.N ∧ Γ.perBlock = G.ρ.K ∧ 2 ≤ Γ.signers
  window : Γ.level = G.ρ.start ∧ Γ.window = Row.window
  pk : Γ.pk = s.1.1.pk.encode ∧ Γ.tr = read (O.shake Γ.pk) 0 64
  key : κ.id = i ∧ κ.scale = G.ρ.D ∧ (∀ j : Party G.ρ, κ.pairs[j.val]! = str (s.1.2.2.pair j)) ∧
    ∀ S, across S (·.val) = κ.set → ∀ x, (s.1.2.2.key.share S i).1 x = (κ.share[x.val / 256]!)[x.val % 256]!
  /-- A nonce comes with the cells of its image, and the prover refuses a direction that does not fit four digits. -/
  cells : ∀ g f j, ∀ y ∈ O.nonce g f j, ∀ w, Flat y.1.y w → y.1.cells = padList (cells (Common.image s.1.1.1.2 w))
  fits : ∀ c seed x, ∀ y ∈ (O.leaf c seed x).join, ∀ a ∈ x.a, |a| ≤ 3280
  listed : ∀ S, across S (·.val) = κ.set → G.Δ.listed S
  lawful : Lawful O κ i s.1.1 s.1.2.2.key
  /-- The group has no steering name. -/
  plain : Γ.tag = none
/-- The state s of the game's party i mirrors the signer σ. -/
def Mirrors (κ : Key) (i : Party G.ρ) (σ : Signer) (s : St G) : Prop :=
  Keyed O Γ κ i s ∧ ∀ p ∈ σ.pool, ∃ id h r, Holds O Γ κ i p s id h r

/-! ## The claims -/

/-- The game's steering under the key k gives the challenge of the code on mu and the opened sum w. -/
def Agrees (T : Table G) (k : Public) (mu : Bytes) (w : Pad 10) (n : ℕ) : Prop := ∃ c,
  May (src := ⟨fun _ _ => False⟩) (fun | .hash y, v => v = T (.inl y) | _, _ => False) (steer (Γ := G) k mu w) c ∧
  c.map chal = (O.steer mu (padList w) n).map (·.c)
/-- At Score, the two steerings agree on each sum that the request opens. -/
def Steered (T : Table G) (k : Public) (σ : Signer) : Call → Prop
  | .score m _ => ∀ p ∈ σ.pool, ∀ drawn bd, p.state[blockIn m]! = .bound drawn bd →
      ∀ seeds, Parse.many 32 p.set.length (m.drop 34) = some (seeds, []) →
      ∀ x ∈ openSums O.H Γ p.id p.set (blockIn m) bd.sums seeds, ∀ w, padList w ∈ x → Agrees O T k bd.mu w p.set.length
  | _ => True
/-- How the game's party follows one call that took the signer from σ to σ' with the outcome y. On a reply, and on a refusal
that ends the pool or uses a block up, it makes the move that the call carries, after the approval at Reveal. It says the
same, and a block that is used up in this way is used in the game. On all other calls it stays. -/
def Follows (κ : Key) (T : Table G) (i : Party G.ρ) (σ : Signer) (c : Call) (y : Except Abort Bytes) (σ' : Signer) (s s' : St G) : Prop :=
  if (c matches .takeCoins _ | .retire _) ∨ ((y matches .error _) ∧ σ'.pool = σ.pool) then s' = s else
  ∃ id S x run said s₀, Carries i id S x c ∧ (∀ m seed, c = .start m seed → str id = m.take 32) ∧ (∀ p ∈ σ.pool, (c matches .start ..) ∨ str id = p.id ∧ across S (·.val) = p.set) ∧
    (match c with
      | .reveal _ M => Moves O Γ T i none run (.inl (.sign ⟨holding s.1.1, S, [0, 0] ++ M, ()⟩)) s (.inner .done) s₀
      | _ => s₀ = s) ∧
    Moves O Γ T i (streamOf O κ (str id) c) run (.inr x) s₀ said s' ∧ Shows said y ∧ s'.1.1 = s.1.1 ∧
    (∀ id', s'.1.2.1.pools id' ≠ none → s.1.2.1.pools id' ≠ none ∨ poolIn (c, y) = some (str id')) ∧
    ∀ m, (c = .answer m ∨ (y matches .error _) ∧ ∃ seed, c = .prove m seed) → ∀ h ∈ s'.1.2.1.pools id, h.stage (blockIn m) = .used

/-- **Each call follows the game.** Let the party mirror a reached signer, and let the table read the code's hashes. Take a
call that returns, on which steering agrees, and which starts no pool that the party has joined. Then the party follows it,
and mirrors the signer again. -/
def Steps : Prop := ∀ [glaze.Ext] g K O ρ, Premises g K O ρ → ∀ (G : Game) [Kit G] (T : Table G) (i : Party G.ρ),
  (∀ z, Reads O z (T z)) → ∀ σ, Reached g K σ → ∀ s, Mirrors O (setting g) (keyOf K) i (signerOf σ) s →
  ∀ (a : Glaze.Ask) y σ', a.Ok → a.run σ = .ok (y, σ') → Steered O (setting g) T s.1.1 (signerOf σ) a.call →
    (∀ id, poolIn (a.call, y) = some (str id) → s.1.2.1.pools id = none) →
    ∃ s', Follows O (setting g) (keyOf K) T i (signerOf σ) a.call y (signerOf σ') s s' ∧ Mirrors O (setting g) (keyOf K) i (signerOf σ') s'

section
variable [glaze.Ext] (g : session.Group) (K : session.Key) (T : Table G)
/-- A history on which steering agrees at each Score. -/
inductive Tame (k : Public) : List Event → session.Signer → Prop
  | new {σ} : session.Signer.new ⟨g⟩ K = .ok σ → Tame k [] σ
  | step {h σ a y σ'} : Tame k h σ → a.Ok → Glaze.Ask.run σ a = .ok (y, σ') → Steered O (setting g) T k (signerOf σ) a.call →
      Tame k (h ++ [(a.call, y)]) σ'
/-- The party follows all calls of a history, from the state s₀. -/
inductive Played (i : Party G.ρ) (s₀ : St G) : List Event → session.Signer → St G → Prop
  | new {σ} : session.Signer.new ⟨g⟩ K = .ok σ → Played i s₀ [] σ s₀
  | step {h σ s a y σ' s'} : Played i s₀ h σ s → Glaze.Ask.run σ a = .ok (y, σ') →
      Follows O (setting g) (keyOf K) T i (signerOf σ) a.call y (signerOf σ') s s' → Played i s₀ (h ++ [(a.call, y)]) σ' s'
end
/-- **All replies of a history are those of the game's party**, from a dealt state with no pool, if no pool id is started
twice and steering agrees. -/
def Whole : Prop := ∀ [glaze.Ext] g K O ρ, Premises g K O ρ → ∀ (G : Game) [Kit G] (T : Table G) (i : Party G.ρ) (s₀ : St G),
  (∀ z, Reads O z (T z)) → Keyed O (setting g) (keyOf K) i s₀ → (∀ id, s₀.1.2.1.pools id = none) →
  ∀ h σ, Tame O g K T s₀.1.1 h σ → (h.filterMap poolIn).Nodup →
    ∃ s, Played O g K T i s₀ h σ s ∧ Mirrors O (setting g) (keyOf K) i (signerOf σ) s

/-- The request passes the point from which its block, or the pool, is spent whatever follows. -/
def Spends (p : Pool) : Call → Prop
  | .prove m _ => ∃ x, p.called Γ m = .ok x
  | .answer m => 34 ≤ m.length ∧ m.take 32 = p.id ∧ blockIn m < p.blocks ∧ (p.state[blockIn m]! matches .proved ..)
  | .ready m => ∃ x, p.opened O m = .ok x
  | _ => False
/-- **What the game leaves free is fixed too.** A request that spends its block or pool never leaves the pool as it was, so
the party moves. Each score is the share plus the dithered score of the latent. The reply to Prove opens the leaf, the block
and a proof of the named attempt. A response follows only if each other reply in the request was accepted at its place. -/
def Besides : Prop := ∀ [glaze.Ext] g K O ρ, Premises g K O ρ → ∀ σ, Reached g K σ → ∀ (a : Glaze.Ask) y σ', a.Ok →
  a.run σ = .ok (y, σ') → let Γ := setting g; let κ := keyOf K
  ∀ p ∈ (signerOf σ).pool, (Spends O Γ p a.call → (signerOf σ').pool ≠ some p) ∧ ∀ out, y = .ok out → match a.call with
    | .score m seed => ∃ drawn bd bd', p.state[blockIn m]! = .bound drawn bd ∧ out = putF bd'.scores ∧
        (signerOf σ').pool = some (p.put (blockIn m) (.bound drawn bd')) ∧ ∀ k < Γ.perBlock,
          Scores O κ p (blockIn m) k bd' seed drawn[k]!.1 p.coins[blockIn m * Γ.perBlock + k]!.e
    | .prove m _ => ∃ k sent drawn bd links values π, p.called Γ m = .ok (blockIn m, k, sent, drawn, bd) ∧ ∃ pick ∈ bd.picks[k]!,
        let n := blockIn m * Γ.perBlock + k
        O.leaf (context p.id κ.id (blockIn m)) p.seeds[blockIn m]! (κ.before p.fixed[n]! p.coins[n]!) = some (some values) ∧
        out = Pool.view (Pool.head O Γ bd.content pick) k bd.scores[k]! ++ putF (List.ofFn (n := 4) links) ++ putF values ++ p.salts[n]! ++
          (path p.tree (p.blocks + n)).flatten ++ p.digests[blockIn m]! ++ (path p.tree (blockIn m)).flatten ++ le 4 π.length ++ π
    | .answer m => ∃ A : Asked, A.At (signerOf σ) m ∧ ∀ l < p.set.length, l ≠ p.place → A.Accepts O Γ l
    | _ => True

end Refine.Glaze.Play
