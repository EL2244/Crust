import Refine.Nunatak.Statement.EngineBody
import Refine.Nunatak.Statement.Steps
import Rust.Nunatak.Funs.Engine
import Nunatak.Engine.Statement.Batch
/-!
# The engine's values and outside calls, against the model of the engine

Nunatak.Engine states a batch over values: plans, requests, the seed that each pair key gives a batch, the parts of
the dealer's message and the oracles. This file says which bytes of the crate these are, and gives the laws on the calls that
leave the translated code. Seeded says that a pair key's streams and expansions give the fields of the model's seeds.
Answers, Digests and Seals say that the crate's hashes are the model's oracles at the values that the bytes name. The layout
of a part depends on the plan, so Digests speaks of one batch's name and Seals of one key. Calls that meet Defined of
Statement.Total meet Seeded for some seeds and, for each valid plan, the laws on oracles for some table (Witness.Engine). A string of
bits is read from bytes with the low bit of the first byte first.
-/
noncomputable section
namespace Refine.Nunatak.Engine
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Engine _root_.Nunatak.Protocol Classical
open _root_.Nunatak.Adder (Bit bit Slot)

/-! ## Bits and bytes -/

/-- Bit n of the bytes, and zero past their end. -/
def bitIn (x : Bytes) (n : ℕ) : Bit := bit (x.getD (n / 8) 0).val (n % 8)
/-- The n bits from byte a. -/
def bitsFrom (n : ℕ) (x : Bytes) (a : ℕ) : Fin n → ZMod 2 := fun i => bitIn x (8 * a + i.val)
def toB32 (x : Bytes) : B32 := bitsFrom 256 x 0
def toB64 (x : Bytes) : B64 := bitsFrom 512 x 0
/-- The bytes of x, each XORed with the byte of y at its place. -/
def xorWith (x y : Bytes) : Bytes := List.zipWith (fun a b => Fin.ofNat 256 (a.val ^^^ b.val)) x y
/-- The label nunatak/s. -/
def lab (s : String) : Bytes := ascii ("nunatak/" ++ s)

/-! ## Plans and requests -/

/-- The crate's plan r is the model's plan p, which names each old nonce once, as the crate asks beside Plan.Ok. -/
structure IsPlan (r : nunatak.engine.Plan) (p : Plan) : Prop where
  roles : r.roles.dealer.val = p.roles 0 ∧ r.roles.first.val = p.roles 1 ∧ r.roles.second.val = p.roles 2
  fresh : r.fresh.val = p.fresh
  old : r.old.val.map (fun o => (bytes o.sid.val, o.number.val)) = p.old.map fun o => (b64Bytes o.1, o.2.val)
  attempts : nats r.attempts.val = p.attempts
  once : p.old.Nodup
/-- A plan: three times the dealer plus E₁, the count of fresh nonces, the count of old nonces and each by its batch's name
and its number in four bytes, the count of attempts and each attempt's place. -/
def planBytes (p : Plan) : Bytes :=
  .ofNat 256 (3 * (p.roles 0).val + (p.roles 1).val) :: .ofNat 256 p.fresh :: .ofNat 256 p.old.length ::
    (p.old.flatMap (fun o => b64Bytes o.1 ++ le 4 o.2.val) ++ .ofNat 256 p.attempts.length :: p.attempts.map (.ofNat 256))
/-- A request under the key's hash tr. -/
def requestBytes (tr : Bytes) (rq : Request) : Bytes :=
  lab "request" ++ tr ++ planBytes rq.plan ++ b32Bytes rq.n₁ ++ b32Bytes rq.n₂

/-! ## The parts of the dealer's message -/

/-- The plane of a slot among the dealt planes of a side: carries 1 to n - 1, four products, and products 3 to b - 1. -/
def dealtPlane (s : Side) : Slot s.n → Option ℕ
  | .carry i => if 0 < i.val then some (i.val - 1) else none
  | .first j => some (s.n - 1 + j.val)
  | .mask _ => none
  | .prod i => if 3 ≤ i.val ∧ i.val < s.b then some (s.n + 3 + (i.val - 3)) else none
/-- The bytes of the dealt planes of a side with this many items. -/
def sideLen (s : Side) (items : ℕ) : ℕ := (s.n + s.b) * items * s.coords / 8
/-- The halves of a side that bytes hold from byte a: plane after plane, and in a plane item after item. -/
def sideOf (s : Side) (items : ℕ) (x : Bytes) (a : ℕ) : Halves s := fun k c slot =>
  if k.val < items then (dealtPlane s slot).elim 0 fun P => bitIn x (8 * a + (P * items + k.val) * s.coords + c.val) else 0
def dealtLen (p : Plan) : ℕ := sideLen .nonce p.fresh + sideLen .commit p.attempts.length
/-- The dealt halves: the nonce side, then the commitment side. -/
def dealtOf (p : Plan) (x : Bytes) : Halves .nonce × Halves .commit :=
  (sideOf .nonce p.fresh x 0, sideOf .commit p.attempts.length x (sideLen .nonce p.fresh))
/-- The products in a lane of the dealer's proof, and of a signer's. -/
def dealerSlots (p : Plan) : ℕ := 5600 * p.fresh + 6144 * p.attempts.length
def signerSlots (p : Plan) : ℕ := 3200 * p.fresh + 3744 * p.attempts.length
/-- The n values of a level, from byte a. -/
def levelOf (n : ℕ) (x : Bytes) (a : ℕ) : LevelVals gfField := fun j => if j.val < n then fieldAt x (a + 32 * j.val) else 0
/-- A tag's nine words of three bytes, from byte a. -/
def wordsAt (x : Bytes) (a : ℕ) : TagWords := fun r => bitsFrom 24 x (a + 3 * r.val)
/-- The end of each part, from byte a: the final pair, five tags on coins, 256 key tags, and for each of n attempts the tag on
η, the tag on ξ and the tag on ξ'. -/
def tailOf (n : ℕ) (x : Bytes) (a : ℕ) :
    FinalPair gfField × (Fin 5 → GF) × (Fin 256 → TagWords) × (Fin cap → AttemptWords etaMac) :=
  ((fieldAt x a, fieldAt x (a + 32)), fun k => fieldAt x (a + 64 + 32 * k.val), fun k => wordsAt x (a + 224 + 27 * k.val),
    fun t => if t.val < n then let b := a + 7136 + 86 * t.val; (wordsAt x (b + 32), wordsAt x (b + 59), fieldAt x b) else 0)
def oneLen (p : Plan) : ℕ := 384 + 7136 + 86 * p.attempts.length
/-- The part for E₁: six digests, then the end. -/
def oneOf (p : Plan) (x : Bytes) : PartOne gfField etaMac :=
  (fun i => bitsFrom 512 x (64 * i.val), tailOf p.attempts.length x 384)
def levelsLen (p : Plan) : ℕ := 32 * ∑ i ∈ Finset.range 5, Check.count (dealerSlots p) i
def twoLen (p : Plan) : ℕ := dealtLen p + levelsLen p + 7136 + 86 * p.attempts.length
/-- The part for E₂: the dealt halves, the five levels, then the end. -/
def twoOf (p : Plan) (x : Bytes) : PartTwo gfField etaMac :=
  (dealtOf p x, fun i => levelOf (Check.count (dealerSlots p) i) x (dealtLen p + 32 * Check.offset (dealerSlots p) i),
    tailOf p.attempts.length x (dealtLen p + levelsLen p))

/-! ## Seeds -/

/-- The element that the 32 bytes from place i of a stream name. -/
def elemAt (f : ℕ → Fin 256) (i : ℕ) : GF := fieldAt (Mldsa.read f i 32) 0
/-- Place a holds the first draw of 32 bytes from place i that is no node, that is, whose number is at least 2^16. -/
def PointAt (f : ℕ → Fin 256) (i a : ℕ) : Prop := ∃ m, a = i + 32 * m ∧ 2 ^ 16 ≤ number (Mldsa.read f a 32) ∧
  ∀ j < m, number (Mldsa.read f (i + 32 * j) 32) < 2 ^ 16
/-- hash::coin_words gives the first draw that is no node, where there is one. -/
def CoinWords [nunatak.Ext] : Prop := ∀ st f i a, Mldsa.Gives st f i → PointAt f i a →
  nunatak.hash.coin_words st ⦃ r => gf r.1 = elemAt f a ∧ Mldsa.Gives r.2 f (a + 32) ⦄
/-- The stream of the key at the name s, under the label l and the number n, has bytes that meet P. -/
def Reads [nunatak.Ext] (key : Bytes) (s : Sid) (l : Bytes) (n : ℕ) (P : (ℕ → Fin 256) → Prop) : Prop :=
  ∀ k sid (l' : Slice U8) (n' : U32), bytes k.val = key → bytes sid.val = b64Bytes s → bytes l'.val = l → n'.val = n →
    nunatak.hash.stream k sid l' n' ⦃ st => ∃ f, Mldsa.Gives st f 0 ∧ P f ⦄
/-- The plane of a slot among those that seed A draws (carries 1 to n - 1, four products, masks and products 3 to b - 1) and
among those that seed B draws (masks 3 to b - 1). -/
def planeA (s : Side) : Slot s.n → Option ℕ
  | .mask i => if 3 ≤ i.val ∧ i.val < s.b then some (s.n + 3 + (i.val - 3)) else none
  | .prod i => if 3 ≤ i.val ∧ i.val < s.b then some (s.n + s.b + (i.val - 3)) else none
  | l => dealtPlane s l
def planeB (s : Side) : Slot s.n → Option ℕ
  | .mask i => if 3 ≤ i.val ∧ i.val < s.b then some (i.val - 3) else none
  | _ => none
def adderLabel : Side → Bytes | .nonce => lab "adder-nonce" | .commit => lab "adder-commit"
/-- The halves h of one item are the planes of the stream f, at the slots that have a plane. -/
def Drawn (s : Side) (plane : Slot s.n → Option ℕ) (h : Fin s.coords → Adder.Seed s.n) (f : ℕ → Fin 256) : Prop :=
  ∀ c slot, ∀ P ∈ plane slot, h c slot = bit (f ((P * s.coords + c.val) / 8)).val (c.val % 8)
/-- The draws of a proof's stream. -/
def Draws (st : Stream gfField) (f : ℕ → Fin 256) : Prop := ∀ j, st j = elemAt f (32 * j.val)
/-- A call on the key, a name and a number below 64. -/
def OnItem {α : Type} (key : Bytes) (call : Std.Array U8 32#usize → Std.Array U8 64#usize → U32 → Result α)
    (P : Sid → Fin cap → α → Prop) : Prop := ∀ k sid (n : U32) s (j : Fin cap), bytes k.val = key →
  bytes sid.val = b64Bytes s → n.val = j.val → call k sid n ⦃ r => P s j r ⦄
/-- **The seeds of a pair key**, by the name of the batch, are what the crate's expansions and streams give under it. -/
structure Seeded [nunatak.Ext] (key : Bytes) (seed : Sid → Seed gfField etaMac) : Prop where
  nonce : OnItem key nunatak.hash.nonce_piece fun s j r => IsNonce ⟨r.1, r.2⟩ ((seed s).nonce j)
  attempt : OnItem key nunatak.hash.attempt_piece fun s j r => IsAttempt ⟨r.1, r.2.1, r.2.2⟩ ((seed s).attempt j)
  eta : OnItem key nunatak.hash.eta fun s j r => Below 16 r.val ((seed s).eta j)
  masks : OnItem key nunatak.hash.tag_masks fun s j r =>
    IsTag r.1 ((seed s).attemptKey j).1 ∧ IsTag r.2 ((seed s).attemptKey j).2.1
  etaKey : OnItem key nunatak.hash.eta_key fun s j r =>
    (fieldAt (bytes r.1.val) 0, fieldAt (bytes r.2.val) 0) = ((seed s).attemptKey j).2.2
  batchKey : ∀ k sid s, bytes k.val = key → bytes sid.val = b64Bytes s →
    nunatak.hash.chi k sid ⦃ r => IsChi ⟨r⟩ (seed s).batchKey.1 ⦄ ∧
    nunatak.hash.key_masks k sid ⦃ r => IsTags r.val (seed s).batchKey.2 ⦄ ∧
    nunatak.hash.online_mac_key k sid ⦃ r => bytes r.val = b32Bytes (seed s).onlineMac ⦄
  halves : ∀ s side (i : Fin cap), Reads key s (adderLabel side) i fun f =>
    Drawn side (planeA side) ((seed s).halves side i) f ∧ Drawn side (planeB side) ((seed s).halvesB side i) f
  salt : ∀ s, Reads key s (lab "salt") 0 fun f => Mldsa.read f 0 32 = b32Bytes (seed s).salt
  proofDealer : ∀ s, Reads key s (lab "proof-dealer") 0 (Draws (seed s).proofDealer)
  coins : ∀ s i, Reads key s (labelOf "coins" i) 0 fun f => ((seed s).coins i).1 = elemAt f 0 ∧ ∃ a : ℕ → ℕ, a 0 = 0 ∧
    ∀ k : Fin 5, PointAt f (a k + 32) (a (k + 1)) ∧ (((seed s).coins i).2 k).1 = elemAt f (a (k + 1))
  proof : ∀ s i, Reads key s (labelOf "proof" i) 0 (Draws ((seed s).proof i))
  coinKeys : ∀ s i, Reads key s (labelOf "coin-keys" i) 0 fun f =>
    ((seed s).coinKeys i).1 = elemAt f 0 ∧ ∀ k, ((seed s).coinKeys i).2 k = elemAt f (32 * (k.val + 1))
  pads : ∀ s, Reads key s (lab "dealer") 0 fun f => ∀ rq : Request, rq.plan.Ok →
    (seed s).padOne.restrict rq = oneOf rq.plan (Mldsa.read f 0 (oneLen rq.plan)) ∧
    ((seed s).padTwo (toCount rq.plan.fresh) (toCount rq.plan.attempts.length)).restrict rq =
      twoOf rq.plan (Mldsa.read f 0 (twoLen rq.plan))
  linkMac : ∀ s, Reads key s (lab "link-mac") 0 fun f => Mldsa.read f 0 32 = b32Bytes (seed s).linkMac
  requestTag : ∀ s i, Reads key s (labelOf "request" i) 0 fun f => Mldsa.read f 0 32 = b32Bytes ((seed s).requestTag i)
  exchangeMac : ∀ s, Reads key s (lab "exchange-mac") 0 fun f => Mldsa.read f 0 32 = b32Bytes (seed s).exchangeMac

/-! ## Oracles -/

/-- The input of a coin of the dealer's proof: the first digest, then each earlier coin with the digest after it. -/
def chainBytes : List B64 → List GF → Bytes
  | g :: gs, c :: cs => b64Bytes g ++ fieldBytes c ++ chainBytes gs cs
  | g :: _, [] => b64Bytes g
  | [], _ => []
/-- The list holds the first n weights of w. -/
def Weighs (w : Weights gfField) (n : ℕ) (l : List (Std.Array U64 4#usize)) : Prop :=
  l.length = n ∧ ∀ j : Fin relCap, ∀ x ∈ l[j.val]?, gf x = w j
/-- **The oracles**: the names of the requests of plan p under the key's hash tr, the coins and the weights. The first coin binds the weights alone, whose first is the head of
the chain, and a later coin binds the point alone. The MAC on a signer's end is in Statement.Signer. -/
structure Answers [nunatak.Ext] (tr : Bytes) (p : Plan) (g : (z : Call gfField etaMac) → z.Reply) : Prop where
  sid : ∀ (x : Slice U8) n₁ n₂, bytes x.val = requestBytes tr ⟨p, n₁, n₂⟩ →
    nunatak.hash.sid x ⦃ r => bytes r.val = b64Bytes (g (.sid ⟨p, n₁, n₂⟩)) ⦄
  first : ∀ sid d (n : Usize) s g₀, bytes sid.val = b64Bytes s → bytes d.val = b64Bytes g₀ → n.val ≤ relCap →
    nunatak.hash.oracle_words sid d n ⦃ r => Weighs (g (.coin s [g₀] [])).1 n.val r.val ⦄
  head : ∀ sid (x : Slice U8) s g₀, bytes sid.val = b64Bytes s → bytes x.val = b64Bytes g₀ →
    nunatak.hash.coin_head sid x ⦃ r => bytes r.val = fieldBytes ((g (.coin s [g₀] [])).1 ⟨0, by norm_num⟩) ⦄
  later : ∀ sid (x : Slice U8) s gs cs, cs ≠ [] → cs.length ≤ 5 → gs.length = cs.length + 1 → bytes sid.val = b64Bytes s →
    bytes x.val = chainBytes gs cs → nunatak.hash.point_words sid x ⦃ r => gf r = (g (.coin s gs cs)).2.1 ⦄
  weights : ∀ seed (n : Usize), n.val ≤ relCap →
    nunatak.hash.weight_words seed n ⦃ r => Weighs (g (.weights (fieldAt (bytes seed.val) 0))) n.val r.val ⦄
/-- The digests of the dealer's proof in the batch of plan p and name s. -/
structure Digests [nunatak.Ext] (p : Plan) (s : Sid) (g : (z : Call gfField etaMac) → z.Reply) : Prop where
  dealt : ∀ salt (x : Slice U8) y, bytes x.val = b64Bytes s ++ 0 :: y → y.length = dealtLen p →
    nunatak.hash.digest salt x ⦃ r => bytes r.val = b64Bytes (g (.digest (toB32 (bytes salt.val)) s (.dealt (dealtOf p y)))) ⦄
  level : ∀ salt (x : Slice U8) (i : Fin 5) y, bytes x.val = b64Bytes s ++ .ofNat 256 (i.val + 1) :: y →
    y.length = 32 * Check.count (dealerSlots p) i → nunatak.hash.digest salt x ⦃ r => bytes r.val =
      b64Bytes (g (.digest (toB32 (bytes salt.val)) s (.level i (levelOf (Check.count (dealerSlots p) i) y 0)))) ⦄
/-- The MAC under key on a part of len bytes, which read names. -/
def Seals [nunatak.Ext] (key : B32) (len : ℕ) (read : Bytes → MacIn gfField etaMac)
    (g : (z : Call gfField etaMac) → z.Reply) : Prop := ∀ k (l x : Slice U8), bytes k.val = b32Bytes key →
  bytes l.val = lab "dealer" → x.val.length = len →
    nunatak.hash.mac k l x ⦃ r => bytes r.val = b32Bytes (g (.mac key (read (bytes x.val)))) ⦄
abbrev SealsOne [nunatak.Ext] (p : Plan) (key : B32) := Seals key (oneLen p) fun x => .one (oneOf p x)
abbrev SealsTwo [nunatak.Ext] (p : Plan) (key : B32) := Seals key (twoLen p) fun x => .two (twoOf p x)

end Refine.Nunatak.Engine
