import Refine.Pingo.Statement.Calls
/-! # The steps on bytes are steps of the model's party

A table answers the oracles and tapes of Pingo.Statement.Protocol from the streams of a signer. Under it, each reply or
refusal of a step of Statement.Steps (Reveal past the test of its approval), on the encoding of a request of the model, is one that the model's party can give. A request
on which a step replies is such an encoding, each other refusal is matched by a request that the model refuses, and the states stay
joined from Name on. No bound of the game is carried.

**Departures.** All that the head of Statement.Steps lists stand, and these too.
* There is a table for each signer, layout, block and result of the engine, and no claim joins them. A table also answers for
  groups without the signer and for the signer alone, where no step uses the answer.
* The engine's requests and replies are not bound. Its result is what O gives on the request of Roots, and only its shape
  is joined to the model's coins.
* Draws, steering and the room of the pad enter by the premise Agree. Statement.Programs shows its clauses on draws at the model's
  programs, under premises on rotations and shapes, and Statement.Whole all clauses for a loaded key, under its unproved laws and premise. Fresh bytes,
  salts and sd pass as any value of a uniform draw, no law is claimed, and a step that does not end passes.
* Agree asks that the steering is the model's on each input, and that strings give the model's integer rotations on each input,
  where the crate proposes values in floating point. Statement.Steering shows both for a group that holds a public key of the
  model and its table, under two laws on floats, which only a sketch and tests support.
* The party is that of the scheme with ideal coins, and the coins here are whatever the engine returns.
* The claims also hold on copied pools and on repeated fresh bytes, which the model excludes. A pool is to be used once.
* That a message was approved for this signer set is a premise here. Statement.Code shows that reveal_for tests the set, on the
  approval that its caller gives. That this approval is the application's own stays a premise on the caller.
* The reply of a keeper in Reveal is translated with the covers, which the signer's pair seeds give, so this one translation is
  not public.
* A request leaves out the signer's own message, which the model's request holds, and Name refuses layouts above the caller's bound. -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open _root_.Pingo.Relation (Entry Leaf Later)
open _root_.Pingo renaming Stage → MStage, Pool → MPool, Block → MBlock, Roots → MRoots, Pick → MPick, Proof → MProof
open Refine.Pingo.Signer (sizes leafOf kappaWidths entryWidths)
open Common (Two)
open List (ofFn)
variable {Γ : Family}

/-- A signer of the text beside a party of the model. drew and kept join what the code drew to what the model's draws keep, and
live marks the engines of this pool. -/
structure World (Γ : Family) where
  (K : Signer Γ) (O : Outside) (L : Layout Γ) (key : Common.KeyOnly.Public) (part : Finset (Party Γ) → Part)
  (toW : latent.Twist → Γ.tw.W) (drew : latent.Fixed → Γ.draws.Held → Prop) (kept : glaze.latent.Latent → Γ.draws.Held → Prop)
  (live : engine.Engine → Prop)
namespace World
variable (W : World Γ)

/-! ## Encodings -/

def putCells (x : Cells) : List ℕ := (List.range W.L.size).flatMap fun k => ofFn fun c => (x (.ofNat _ k) c).val
def putCoins (d : Coins) : List ℕ := (List.range W.L.blocks).flatMap fun b => (List.range W.L.size).map fun k => (d (.ofNat _ b) (.ofNat _ k)).val
/-- Coins are zero past the layout. -/
def Cut (d : Coins) : Prop := ∀ b k, ¬ (b < W.L.blocks ∧ k < W.L.size) → d b k = 0
def kappaAt (m : MRoots Γ) (n : ℕ) : List ℤ := (m.kappa (turnOf W.K.j (.ofNat _ n))).elim [] ofFn
def putRoots (m : MRoots Γ) : Bytes :=
  ((List.range (min W.L.blocks Γ.turns)).flatMap fun n => (m.kappa (turnOf W.K.j (.ofNat _ n))).elim [] fun v => putSigned (kappaWidths Γ) (ofFn v)) ++
  (List.range W.L.blocks).flatMap fun b => (m.root (.ofNat _ b)).elim [] ofFn
def readRoots (m : MRoots Γ) : Roots :=
  ((List.range (min W.L.blocks Γ.turns)).map (W.kappaAt m), (List.range W.L.blocks).map fun b => ofFn ((m.root (.ofNat _ b)).getD 0))
def putProof (π : MProof) : Bytes := ofFn π.salt ++ π.path.flatMap ofFn ++ putSigned (entryWidths Γ) (order (Sum.elim π.leaf π.later)) ++
  (listed π.pairs π.last).flatMap putF
def scores (o : Slot Γ → Coin.Score) : Bytes := (ofFn fun a => two (o a).val).flatten
def pickOf (c : Pick) : MPick := ⟨fix 48 (bytes c.c_tilde.val), fun i => (c.c.val[i.val]!).val⟩
/-- The bytes of a request. Those of Roots are the engine's. -/
def request : In Γ → Bytes
  | .coins list => (ofFn fun p => ofFn (list p)).flatten
  | .roots => []
  | .toss m => (ofFn fun p => if p = W.K.j then [] else W.putRoots (m p)).flatten
  | .ready a => (ofFn a).flatMap putF
  | .commit b => two b
  | .reveal _ b cm sum => two b ++ (ofFn fun a => ofFn (cm a)).flatten ++
      sum.elim (fun x => putBits (.replicate (W.L.size * 1536) 10) (W.putCells x)) ofFn
  | .score b sd => two b ++ (ofFn fun a => ofFn (sd a)).flatten
  | .prove b k o => two b ++ two k ++ scores o
  | .answer b k pick o π => two b ++ two k ++ ofFn pick ++ scores o ++
      (ofFn fun a => if Γ.seat W.K.j b a = W.K.j then [] else putProof (Γ := Γ) (π a)).flatten

/-! ## The table -/

def named (pid : Dig) (b : Serial) (i : Party Γ) : Bytes := input (ofFn pid) [b, i]
def point : Point Γ → Bytes
  | .pool L list => poolName W.K.kid (Pingo.request (ofFn fun p => (L.S p).val) L.blocks L.size) (ofFn fun p => ofFn (list p)).flatten
  | .leaf pid b k i salt v => leafName (named pid b i) k (ofFn salt) ((order (Sum.elim v 0)).take 258)
  | .node pid b i p x y => digest cshake "pingo/node" [named pid b i, le 4 p, ofFn x, ofFn y]
  | .list pid m => digest cshake "pingo/list" (ofFn pid :: ofFn fun p => W.putRoots (m p))
  | .turn lst g d a => turnName (ofFn lst) (ofFn g) (W.putCoins d) ((ofFn a).flatMap putF)
  | .commit pid b i sd => commitment (named pid b i) (ofFn sd)
  | .sum pid b x => sumName (ofFn pid) b (putBits (.replicate (W.L.size * 1536) 10) (W.putCells x))
  | .content tr b mu cm sum => content (ofFn tr) b mu (ofFn fun a => ofFn (cm a)).flatten (ofFn sum)
def oracle : (z : Ora Γ) → z.Ans
  | .first y => folds 0 (.first ⟨statement (named y.1.pid y.1.b y.1.i) (ofFn y.1.ct) y.1.k (ofFn y.1.pick), y.sent.val,
      order (Sum.elim y.leaf y.later)⟩)
  | .level l h v => folds 0 (.level l h v)
  | .last h x => folds 0 (.last h x)
  | .view u => folds Γ.row.active (.view (ofFn u.ct :: (two u.k ++ ofFn u.pick ++ scores u.o) :: ofFn fun a => putProof (Γ := Γ) (u.π a)))
  | .other (.digest p) => fix 64 (W.point p)
  | .other (.twist tr b k i) => (W.O.twist (ofFn tr) b k i).elim (Classical.choice Γ.tw.some) W.toW
  | .other (.pad pid b i sd k) => fun c => (cellPad (named pid b i) (ofFn sd) (k * 1536 + c) : ℕ)
  | .other (.cover ct p i g) => fix 48 (read (stream cshake "pingo/cover" [ofFn ct, two p, two i, ofFn g]) 0 48)
  | .other (.lock vw i x) => vector (lockOf (ofFn vw) i x) 0
  | .other (.fips y) => fun i => Fips204.real.H y i.val
/-- The slot of a party in block b. -/
def slotOf (b : ℕ) (i : Party Γ) : ℕ := (List.finRange _).findIdx fun a => W.L.S (Γ.seat W.K.j b a) = i
/-- The bits of piece e of a stream, and zeros up to 256 bits. -/
def from256 (f : Flow) (m : List ℕ) (e : ℕ) (i : Fin 256) : Bool := i.val < Masks.width (m[e]! + 43) && bitsOf f (place m e + i)
/-- A cell, on the streams s of a set and t of a pair. -/
def cell (b : ℕ) (s t : String → Bytes → Flow) : (c : Cell Γ) → c.Ans
  | .bit pid n k p l => bitsOf (s "pingo/bit" (input (ofFn pid) [n])) (16 * (k * Γ.row.active + W.slotOf n (W.L.S p)) + l)
  | .piece (.kappa pid n i e) => from256 (s "pingo/kappa" (input (ofFn pid) [n, i])) (.replicate 128 Relation.kappaSize) e
  | .piece (.leaf pid n i e) => from256 (s "pingo/early" (named pid n i)) (sizes.take 258) e.index
  | .piece (.later ct k i e) => from256 (s "pingo/late" (named ct k i)) (sizes.drop 258) (e.index - 258)
  | .elem (.fold ct k i m) => element (s "pingo/late" (named ct k i)) (sizes.drop 258) (m.elim 18 fun x => 2 * x.1 + x.2.toNat)
  | .elem (.toss lst) => drawF (s "pingo/toss" (ofFn lst)) 0
  | .elem (.key vw i) => drawF (s "pingo/key" (ofFn vw)) (32 * W.slotOf b i)
  | .elem (.blind vw i) => drawF (s "pingo/blind" (ofFn vw)) (32 * W.slotOf b i)
  | .elem (.pad vw i) => drawF (t "pingo/pad" (ofFn vw)) (32 * W.slotOf b i)
  | .gate ct p i => fix 32 (read (t "pingo/gate" (input (ofFn ct) [p, i])) 0 32)
  | .mask vw => vector (t "pingo/mask" (ofFn vw)) 0
/-- The table for block b, when the engine gave r. The tape of a group is read from the seed of its set or of its pair. -/
def table (b : ℕ) (r : Option (Coins × Dig)) : (q : Ora Γ ⊕ Ask Γ) → Two Ora.Ans Ask.Ans q
  | .inl z => W.oracle z
  | .inr (.read G c) => W.cell b (fun l x => if h : ∃ U, W.L.group U = G then W.K.ofSet l x h.choose else 0)
      (fun l x => if h : ∃ p, {W.L.S W.K.j, W.L.S p} = G then W.K.ofPair l x h.choose else 0) c
  | .inr (.result ..) => r
  | .inr (.peek ..) => none
  | .inr (.start ..) | .inr (.pass ..) => ()

/-! ## Premises and states -/

/-- The key is the party's, the strings keep their values, the pad has room at each pick, the engine's coins have the shape of the
model's, and the steering and the draws are ones that the model can give. -/
structure Agree : Prop where
  row : Γ.row ∈ Coin.rows.take 10
  layout : W.K.S = W.L.S.toEmbedding ∧ W.K.blocks = W.L.blocks ∧ W.K.size = W.L.size ∧ 0 < W.K.size
  tr : W.K.tr = Fips204.real.h W.key.pk.encode 64
  part : ∀ n, Γ.Active n W.K.j → W.K.part (n % Γ.turns) = some ((W.part (W.L.team n)).share, (W.part (W.L.team n)).kappa)
  twist : ∀ tr b k i w, W.O.twist tr b k i = some w →
    Γ.tw.shift (W.toW w) = w.shift.val ∧ Γ.tw.matrix (W.toW w) = W.O.matrix w ∧ (Γ.tw.void (W.toW w) ↔ W.O.void w = true)
  steer : ∀ mu x, Common.fixed (fun y i => Fips204.real.H y i.val) (steer Γ.rules W.key mu x) =
    pure ((W.O.steer mu (ofFn fun c => (x c).val)).map pickOf)
  room : ∀ mu x, ∀ c ∈ W.O.steer mu x, ∀ n, Γ.Active n W.K.j →
    ∑ t, Relation.spin (pickOf c).c (Relation.whole (W.part (W.L.team n)).kappa) t ^ 2 ≤ (Γ.row.Bt : ℤ) ^ 2
  start : ∀ pid, ∀ y ∈ W.O.start pid W.L.blocks W.L.size, W.live y.1
  goes : ∀ e x y, W.live e → W.O.step e x = some (.ok (.inl y)) → W.live y.1
  coins : ∀ e x c, W.live e → W.O.step e x = some (.ok (.inr c)) → ∃ d, ∃ g : Dig, c = (W.putCoins d, ofFn g)
  fix : ∀ f i x i', W.O.fix f i = some (x, i') → ∃ h, (leafOf x, h) ∈ Γ.draws.fix.support ∧ W.drew x h
  commit : ∀ x h w f i l i' n y i'', Γ.Active n W.K.j → (∃ tr b k p, W.O.twist tr b k p = some w) → W.drew x h →
    W.O.latent x w f i = some (l, i') → W.O.nonce (n % Γ.turns) l f i' = some (y, i'') →
    ∃ z h', (z, h') ∈ (Γ.draws.commit W.key.1.2 (W.part (W.L.team n)) (W.toW w) (leafOf x) h).support ∧ W.kept l h' ∧
      y = (Common.modq (JointTest.parts z).1, ofFn fun c => (JointTest.cells (Common.image W.key.1.2 (JointTest.parts z)) c).val)
  score : ∀ l h n c f i v i', Γ.Active n W.K.j → (∃ mu x, c ∈ W.O.steer mu x) → W.kept l h →
    Signer.scoreOf Γ (W.part (W.L.team n)).kappa c l f i = some (some v, i') →
    ∃ h', (v, h') ∈ (Γ.draws.score (W.part (W.L.team n)) (pickOf c).c h).support ∧ W.kept l h'
  radius : ∀ l h, W.kept l h → l.rho.val ∈ (Γ.draws.radius h).support

variable (pid tr : Dig) (v : Vault Γ) (b : Serial)
def Leaves (l : List Dig) (y : Serial → Dig) : Prop := l = (List.range W.L.size).map fun k => y (.ofNat _ k)
/-- The vault holds the attempts of block b. -/
def Holds (a : List Attempt) : Prop := a.length = W.L.size ∧ ∀ (k : Serial) (z : Attempt), a[k.val]? = some z → ∃ u ∈ v.att b k,
  u.leaf = leafOf z.fixed ∧ ofFn u.salt = z.salt ∧ W.kept z.latent u.held ∧ z.nonce = Common.modq (JointTest.parts u.nonce).1 ∧
  ∃ w ∈ W.O.twist (ofFn tr) b k (W.K.party W.K.j), z.void = W.O.void w
def Shaped (π : MProof) : Prop := π.path.length = W.L.depth ∧
  (∀ e, Relation.Fits (e.size + Γ.row.extra) (π.leaf e)) ∧ ∀ e, Relation.Fits (e.size + Γ.row.extra) (π.later e)
def SameBlock : Block → MBlock Γ → Prop
  | .idle, .idle => ¬ Γ.Active b W.K.j
  | .approved ct, .approved ct' => ¬ Γ.Active b W.K.j ∧ ct = ofFn ct'
  | .rooted seed l, .rooted y => Γ.Active b W.K.j ∧ W.Leaves l y ∧ ∃ x ∈ W.K.fixes W.O (ofFn pid) b seed, x.length = W.L.size ∧
      ∀ (k : Serial) z, x[k.val]? = some z → ∃ u ∈ v.att b k, u.leaf = leafOf z.1 ∧ ofFn u.salt = z.2 ∧ W.drew z.1 u.held
  | .committed l a sd cm, .committed y cm' => Γ.Active b W.K.j ∧ W.Leaves l y ∧ W.Holds tr v b a ∧ sd = ofFn (v.sd b) ∧ cm = ofFn cm'
  | .bound l a ct mu cms x, .bound y ct' mu' cm sum => Γ.Active b W.K.j ∧ W.Leaves l y ∧ W.Holds tr v b a ∧ ct = ofFn ct' ∧ mu = mu' ∧
      cms = (ofFn fun s => ofFn (cm s)).flatten ∧ x = putBits (.replicate (W.L.size * 1536) 10) (W.putCells sum)
  | .scored l a ct picks sent, .scored y ct' r => Γ.Active b W.K.j ∧ W.Leaves l y ∧ W.Holds tr v b a ∧ ct = ofFn ct' ∧
      ∀ k : Serial, match picks[k.val]!, r k with
        | some c, some c' => k.val < W.L.size ∧ c'.1 = pickOf c.1 ∧ c'.2.val = sent[k.val]! ∧ (∀ u ∈ v.att b k, u.score = c.2) ∧ ∀ z ∈ a[k.val]?, z.void = false
        | none, none => True
        | _, _ => False
  | .proved p, .proved ct k c o π => Γ.Active b W.K.j ∧ p.ct = ofFn ct ∧ p.k = k ∧ p.hash = ofFn c.ct ∧ p.sent = o.val ∧
      p.proof = putProof (Γ := Γ) π ∧ W.Shaped π ∧ W.O.twist (ofFn tr) b k (W.K.party W.K.j) = some p.twist ∧ W.O.void p.twist = false ∧
      ∃ u ∈ v.att b k, p.nonce = Common.modq (JointTest.parts u.nonce).1
  | .used, .used => True
  | _, _ => False
omit pid b in
def SamePool (x : Pool) (y : MPool Γ) : Prop := x.pid = ofFn y.pid ∧ x.digest = ofFn y.dig ∧ x.coins = W.putCoins y.coins ∧
  x.blocks.length = W.L.blocks ∧ W.Cut y.coins ∧ ∀ b : Serial, b < W.L.blocks → W.SameBlock y.pid tr v b x.blocks[b.val]! (y.block b)
omit tr v b in
/-- The own message of Roots has its shape and holds kappa under the own masks. -/
def Own (m : MRoots Γ) : Prop := m.Shaped W.L W.K.j ∧ ∀ n, ∀ u ∈ m.kappa n,
  u = fun t => (W.part (W.L.team n)).kappa t + value (without W.K.j (W.K.kappaPieces (ofFn pid) n W.K.j t))
omit pid tr b in
def Same : Stage → MStage Γ → Prop
  | .named request fresh, .named x => request = Pingo.request (ofFn W.K.party) W.L.blocks W.L.size ∧ fresh = ofFn x
  | .coins pid e, .started pid' => pid = ofFn pid' ∧ W.live e
  | .rooted x own, .rooted y m => (∀ tr, W.SamePool tr v x y) ∧ own = W.putRoots m ∧ W.Own y.pid m
  | .tossed x lst e n, .tossed y m lst' e' => (∀ tr, W.SamePool tr v x y) ∧ lst = ofFn lst' ∧ e = e' ∧
      n = ofFn (fun p => W.readRoots (m p)) ∧ (∀ p, (m p).Shaped W.L p) ∧ W.Own y.pid (m W.K.j)
  | .ready x tr n, .ready y m tr' => W.SamePool tr' v x y ∧ tr = ofFn tr' ∧
      n = ofFn (fun p => W.readRoots (m p)) ∧ (∀ p, (m p).Shaped W.L p) ∧ W.Own y.pid (m W.K.j)
  | .ended, .ended => True
  | _, _ => False
end World

namespace World
variable (W : World Γ) (ok : ℕ → Option (Approval Γ))
/-- The step of the text for a request of this kind, with the fresh bytes of the call and the approved message. -/
def step (fresh : Bytes) : In Γ → Bytes → Stage → Option (Except Abort Bytes × Stage)
  | .coins _ => Signer.pooling (W.K.start W.O)
  | .roots => Signer.pooling (W.K.roots W.O fresh)
  | .toss _ => Signer.pooling W.K.toss
  | .ready _ => Signer.pooling W.K.ready
  | .commit _ => blocking fun x tr _ b => W.K.commit W.O x tr b fresh
  | .reveal n .. => blocking fun x tr _ b => W.K.reveal x tr b ((ok n).elim [] (·.2.1)) ((ok n).elim [] (·.2.2))
  | .score .. => blocking fun x _ _ b => W.K.score W.O x b fresh
  | .prove .. => blocking fun x tr _ b => W.K.prove W.O x tr b
  | .answer .. => blocking fun x tr m b => W.K.answer W.O x tr m b
/-- The caller reveals only on a message that was approved for this signer set. -/
def Approved : In Γ → Prop
  | .reveal n .. => ∃ r ∈ ok n, r.1 = Finset.univ.map W.L.S.toEmbedding ∧ r.2.1.length < 256
  | _ => True
/-- x encodes the request y, which has the shape that bytes force and holds the own message of the state z. -/
def Encodes (z : MStage Γ) (y : In Γ) (x : Bytes) : Prop := match y with
  | .roots => True
  | .toss m => x = W.request y ∧ (∀ p, (m p).Shaped W.L p) ∧ ∀ u own, z = .rooted u own → m W.K.j = own
  | .reveal _ _ _ sum => x = W.request y ∧ ∀ c ∈ sum.getLeft?, ∀ k, W.L.size ≤ k → c k = 0
  | .answer b _ _ _ π => x = W.request y ∧ (∀ a, W.Shaped (π a)) ∧
      ∀ u m tr ct k c o π', z = .ready u m tr → u.block b = .proved ct k c o π' → ∀ a, Γ.seat W.K.j b a = W.K.j → π a = π'
  | _ => x = W.request y
/-- The covers that the model adds to sd under the content ct. -/
def cover (b : ℕ) (ct : Dig) (p : Place Γ) : Sd := if W.K.j ∈ Γ.keepers b ∧ ¬ Γ.Active b p then
  W.oracle (.other (.cover ct (W.L.S p) (W.L.S W.K.j) (fix 32 (W.K.gate p (ofFn ct) p W.K.j)))) else 0
/-- The bytes r say what the model says in block b, where z is its next state. -/
def Says (b : ℕ) (z : MStage Γ) (r : Bytes) : Said Γ → Prop
  | .fresh x => r = ofFn x
  | .done => ∀ u m tr, z = .ready u m tr → r = []
  | .roots m => r = W.putRoots m
  | .point y => r = putF y
  | .commit cm x => r = ofFn cm ++ putBits (.replicate (W.L.size * 1536) 10) (W.putCells x)
  | .sd x => ∃ u m tr y ct mu cm sum, z = .ready u m tr ∧ u.block (.ofNat _ b) = .bound y ct mu cm sum ∧
      r = (List.finRange _).foldl (fun s p => List.zipWith (· ^^^ ·) s (ofFn (W.cover b ct p))) (ofFn (x - ∑ p, W.cover b ct p))
  | .gates x => r = (ofFn fun a => (x a).elim [] ofFn).flatten
  | .scores o => r = (List.range W.L.size).flatMap fun k => two (o (.ofNat _ k)).val
  | .proof π => r = putProof (Γ := Γ) π
  | .answer parts y => r = (ofFn fun a => (parts a).elim [] putF).flatten ++
      y.elim [] fun y => putBits (.replicate 1280 23) (ofFn fun i => (y i).val)
/-- The result of the engine on the request x. -/
def result (x : Bytes) : Stage → Option (Coins × Dig)
  | .coins _ e => if h : W.O.verdict e = true ∧ ∃ c : Coins × Dig, W.Cut c.1 ∧ W.O.step e x = some (.ok (.inr (W.putCoins c.1, ofFn c.2)))
      then some h.2.choose else none
  | _ => none
/-- The model's party can give, on y, the outcome s of the step, when the engine gave res. -/
def Gives (res : Option (Coins × Dig)) (s : Except Abort Bytes × Stage) (z : MStage Γ) (v : Vault Γ) (y : In Γ) : Prop :=
  let b := y.block.elim 0 (·.val)
  ∃ out z' v', ((out, z'), v') ∈ (Common.fixed (W.table b res)
      ((z.step W.key ok W.L W.K.j y).serve (Vault.serve W.key.1.2 W.part W.L W.K.j) v)).support ∧ W.Same v' s.2 z' ∧
    match s.1, out with
    | .ok r, some said => W.Says b z' r said
    | .error _, none => True
    | _, _ => False
end World

/-- On the encoding of a request of the model, each outcome of the step is one that the model's party can give. -/
def Follows : Prop := ∀ (Γ : Family) (W : World Γ) ok fresh s z v y x, W.Agree → W.Same v s z → W.Approved ok y → W.Encodes z y x →
  ∀ r ∈ W.step ok fresh y x s, W.Gives ok (W.result x s) r z v y
/-- A request on which a step replies encodes a request of the model of that kind. -/
def Decodes : Prop := ∀ (Γ : Family) (W : World Γ) ok fresh s z v y x r s', W.Agree → W.Same v s z → W.Approved ok y →
  W.step ok fresh y x s = some (.ok r, s') → ∃ y', W.step ok fresh y' = W.step ok fresh y ∧ W.Approved ok y' ∧ W.Encodes z y' x
/-- A refusal on any bytes, and close, change the state as some request does that the model refuses. -/
def Stops : Prop := ∀ (Γ : Family) (W : World Γ) ok fresh s z v e s', W.Same v s z →
  (∃ y x, W.step ok fresh y x s = some (.error e, s')) ∨ (∃ x, Signer.pooling (Signer.coins W.O) x s = some (.error e, s')) ∨
    (∃ b, s' = close b s) → ∃ y, W.Gives ok none (.error e, s') z v y
/-- The engine's middle messages and work ahead leave the model's state. -/
def Rests : Prop := ∀ (Γ : Family) (W : World Γ) s z v, W.Agree → W.Same v s z →
  (∀ x r s', Signer.pooling (Signer.coins W.O) x s = some (.ok r, s') → W.Same v s' z) ∧ ∀ b, W.Same v (ahead b s).2 z
/-- Name replies only on the encoding of a layout on the signer set that passes the model's test, with fresh bytes and joined states. -/
def Opens : Prop := ∀ (Γ : Family) (K : Signer Γ) (S : Place Γ ↪o Party Γ) most fresh x r ℓ s t, K.S = S.toEmbedding →
  (opens K most fresh x).run = some (.ok ((r, ℓ, s), t)) → ∃ (L : Layout Γ) (y : Salt), L.S = S ∧ ℓ = (L.blocks.val, L.size.val) ∧
    x = request (ofFn fun p => (S p).val) L.blocks L.size ∧
    0 < L.blocks.val * L.size ∧ L.blocks.val * L.size ≤ 2 ^ 16 ∧ r = ofFn y ∧ ∀ (W : World Γ) v, W.K.S = K.S → W.L = L → W.Same v s (.named y)

def Plays : Prop := Opens ∧ Follows ∧ Decodes ∧ Stops ∧ Rests

end Refine.Pingo
