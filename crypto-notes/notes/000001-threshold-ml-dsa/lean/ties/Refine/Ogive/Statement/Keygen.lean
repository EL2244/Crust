import Refine.Ogive.Statement.Keys
/-! # Key generation (section 4, on section 5 of specs/rime.md and section 4 of specs/rime-variants.md)

Lists by party start at party 1. The test (V3) reads the signatures of all parties, the own one included. -/
noncomputable section
namespace Refine.Ogive
open Classical Aeneas Aeneas.Std Result Rust ogive
open Common hiding fixed
open Fips204 (part)
open Rime (ascii)
variable (φ : Fns)

/-! ## Lengths -/
namespace Terms
variable (τ : Terms)
/-- The parties above i, and those below it. -/
def above (i : ℕ) : List ℕ := List.range' (i + 1) (τ.N - i)
def coinLen : ℕ := if τ.form = .three then 96 else 64
/-- The blocks whose seeds i deals to l. -/
def sent (i l : ℕ) : List ℕ := (τ.dealt i).filter (¬ has · l)
/-- 1 if j deals a piece, and the bytes of its hidden images. -/
def deals (j : ℕ) : ℕ := min (τ.dealt j).length 1
def hiddenLen (j : ℕ) : ℕ := 64 * τ.deals j + 4416 * (τ.dealt j).length
/-- The bytes of the entry of party j in round k, and of the private message from i to l. -/
def entryLen (k j : ℕ) : ℕ :=
  match k with
  | 1 => 32 + τ.coinLen + 64 * (τ.N - j) | 2 => 1568 + 32 | 3 => 64 * (τ.N - j) + τ.idsLen j + τ.hiddenLen j | _ => 48 * τ.deals j
def privateLen (i l : ℕ) : ℕ := 1568 + 32 * (τ.sent i l).length
/-- The digest of the deal from i to l in the first entry of i. -/
def listedDeal (first : Bytes) (i l : ℕ) : Bytes := part first (32 + τ.coinLen + 64 * (l - i - 1)) 64
end Terms
def below (i : ℕ) : List ℕ := List.range' 1 (i - 1)
/-- The parts of b with the given lengths, which must fill it. -/
def split (lens : List ℕ) (b : Bytes) : Option (List Bytes) :=
  if h : ∃ v : List Bytes, v.map List.length = lens ∧ v.flatten = b then some h.choose else none

/-! ## The public side of a run -/
/-- The open round, from 1 to 4 and then 5, the views before it, the entries of the closed rounds, and the public data. -/
structure Board where (d : Description) (round : ℕ) (views : List Bytes) (entries : List (List Bytes)) (rho sid pub : Bytes)
namespace Board
variable (t : Board)
def start (d : Description) : Board := ⟨d, 1, [d.did φ], [], zeros 32, zeros 64, []⟩
def view : Bytes := t.views.getLastD []
def entry (k j : ℕ) : Bytes := (t.entries[k - 1]!)[j - 1]!
/-- The bytes of the entry of party j in the open round, in round 2 with its signature. -/
def listedLen (j : ℕ) : ℕ := t.d.τ.entryLen t.round j + if t.round = 2 then 4627 else 0
def coinDigest (j : ℕ) (coin : Bytes) : Bytes := φ.H t.d.τ.form "dkg/coin" [t.d.did φ, le 2 j, coin] t.d.τ.coinLen
def dealDigest (i l : ℕ) (deal : Bytes) : Bytes := φ.H t.d.τ.form "dkg/deal" [t.d.did φ, le 2 i, le 2 l, deal]
def signed (j : ℕ) (entry : Bytes) : Bytes := φ.HK "round" [t.view, le 2 t.round, le 2 j, φ.HK "entry" [entry]]
def imagePad (j : ℕ) (op : Bytes) (size : ℕ) : Bytes := φ.H t.d.τ.form "dkg/image" [t.views[2]!, le 2 j, op] size
/-- The string of party j from round 3, less the pad of op. -/
def opened (j : ℕ) (op : Bytes) : Bytes :=
  let hidden := (t.entry 3 j).drop (64 * (t.d.τ.N - j) + t.d.τ.idsLen j)
  xor (t.imagePad φ j op hidden.length) hidden
/-- The tests of the open round that name nobody, on the entry e of party j and its signature s: (V2), (V3), none, and (V7). -/
def Passes (j : ℕ) (e s : Bytes) : Prop :=
  let τ := t.d.τ
  match t.round with
  | 1 => ∀ l ∈ τ.above j, τ.sent j l = [] → τ.listedDeal e j l = t.dealDigest φ j l []
  | 2 => t.d.Signed φ j "round" (t.signed φ j e) s
  | 3 => True
  | _ => (t.opened φ j e).take 64 = zeros (64 * τ.deals j) ∧ ∀ p < 1536 * (τ.dealt j).length, unpackQ ((t.opened φ j e).drop 64) p < q
/-- The tests of the open round on the entries e and the signatures s. Only (V4), on signed entries, names a party. They give the
public data, which are empty before round 4. -/
def test (e s : ℕ → Bytes) : Step Bytes := do
  let τ := t.d.τ
  need (∀ j ∈ τ.parties, t.Passes φ j (e j) (s j)) .nobody
  match t.round with
  | 1 => pure []
  | 2 => do
    blame τ.parties fun j => φ.rime.valid (fix 1568 (e j))
    blame τ.parties fun j => part (t.entry 1 j) 32 τ.coinLen = t.coinDigest φ j ((e j).drop 1568)
    pure []
  | 3 => pure []
  | _ => pure (t.rho ++ t.sid ++ τ.parties.flatMap (fun j => part (t.entry 3 j) (64 * (τ.N - j)) (τ.idsLen j)) ++
      τ.blocks.flatMap fun U => part (t.opened φ (dealer U) (e (dealer U))) (64 + 4416 * (τ.dealt (dealer U)).idxOf U) 4416)
/-- Closes the round on the list l of entries, in round 2 with their signatures. -/
def close (l : List Bytes) : Step Board := do
  let e (j : ℕ) := l[j - 1]!.take (t.d.τ.entryLen t.round j)
  let all := t.d.τ.parties.map e
  let pub ← t.test φ e fun j => l[j - 1]!.drop (t.d.τ.entryLen t.round j)
  let both := if t.round = 2 then φ.H t.d.τ.form "dkg/rho" [t.view, all.flatMap (·.drop 1568)] 96 else t.rho ++ t.sid
  pure ⟨t.d, t.round + 1, t.views ++ [φ.HK "view" [t.view, le 2 t.round, all.flatMap (φ.HK "entry" [·]), []]],
    t.entries ++ [all], both.take 32, both.drop 32, pub⟩
/-- The parts of a message of party j: its entry with its signature, then the private messages of round 3. -/
def parts (j : ℕ) (b : Bytes) : Option (List Bytes) :=
  split (t.listedLen j :: if t.round = 3 then (t.d.τ.above j).map (t.d.τ.privateLen j) else []) b
/-- The coordinator's replies to the messages of a round. -/
def relay (v : List Bytes) : Step (List Bytes × Board) := do
  let τ := t.d.τ
  need (v.length = τ.N ∧ t.round ≤ 4) .refused
  need (∀ j ∈ τ.parties, (t.parts j v[j - 1]!).isSome) .nobody
  let part (j a : ℕ) : Bytes := ((t.parts j v[j - 1]!).getD [])[a]!
  let l := τ.parties.map (part · 0)
  pure (τ.parties.map fun i => l.flatten ++ if t.round = 3 then (below i).flatMap fun j => part j (i - j) else [], ← t.close φ l)
/-- b is a box with the signature of party j on it. -/
def Certifies (j : ℕ) (b : Bytes) : Prop :=
  let n := t.d.τ.secretLen j + 64
  b.length = t.d.τ.certLen j ∧ t.d.Signed φ j "certify" (certified φ (keyName φ (t.d.did φ) t.view t.pub) j (b.take n)) (b.drop n)
/-- The message b at the place of party j passes those tests of the relay that name nobody. -/
def Takes (j : ℕ) (b : Bytes) : Prop := j ∈ t.d.τ.parties ∧ if 4 < t.round then t.Certifies φ j b else
  ∃ v ∈ t.parts j b, t.Passes φ j (v[0]!.take (t.d.τ.entryLen t.round j)) (v[0]!.drop (t.d.τ.entryLen t.round j))
/-- The recovery data, from the certifications of all parties. -/
def finish (v : List Bytes) : Step Bytes := do
  let τ := t.d.τ
  need (v.length = τ.N ∧ t.round = 5) .refused
  need (∀ j ∈ τ.parties, t.Certifies φ j v[j - 1]!) .nobody
  pure (le 4 t.d.bytes.length ++ t.d.bytes ++ t.view ++ t.pub ++ v.flatten)
end Board

/-! ## A party's run -/
/-- run and role are those of the specification, dz is the seed of the key of ML-KEM, lower and upper hold the pair keys, deals
holds the deals of the lower parties, and mine is the last entry, in round 2 with its signature. -/
structure KeyRun where (t : Board) (seed : Bytes) (i : ℕ) (run role dz lower upper : Bytes) (deals : List Bytes) (mine : Bytes)
/-- What follows a reply: the message of the next round, or the certification. -/
inductive Keying | round (u : KeyRun) (message : Bytes) | certified (message : Bytes)
def pairSecret (key view : Bytes) (i l : ℕ) (ct : Bytes) : Bytes := φ.HK "pair" [key, view, le 2 i, le 2 l, ct]
def padded (ps x : Bytes) : Bytes := xor (φ.HK "pad" [ps] x.length) x
def dealTag (ps x : Bytes) : Bytes := φ.HK "tag" [ps, x]
def pairKey (form : Form) (ps : Bytes) : Bytes := φ.H form "dkg/pairkey" [φ.HK "give" [ps]] 32
namespace KeyRun
variable (u : KeyRun)
abbrev τ : Terms := u.t.d.τ
def draw (title : String) (more : List Bytes) (size : ℕ) : Bytes := φ.HK "draw" ([u.run, u.t.view, ascii title] ++ more) size
def deal (title : String) (x : Bytes) (size := 32) : Bytes := φ.H u.τ.form "dkg/draw" [u.role, ascii title, x] size
def coin : Bytes := u.deal φ "coin" [0, 0]
def root : Bytes := u.deal φ "root" [0, 0]
/-- The seed of a dealt block, and deal(i, l). -/
def seedOf (U : ℕ) : Bytes := u.deal φ "seed" (le 2 U)
def dealTo (l : ℕ) : Bytes := (u.τ.sent u.i l).flatMap (u.seedOf φ)
/-- Round 1. -/
def start (seed description fresh : Bytes) : Step (KeyRun × Bytes) := do
  let d ← readDescription description
  let i ← d.partyOf φ seed
  need (fresh ≠ zeros 32 ∧ fresh ≠ seed) .refused
  let u : KeyRun := ⟨.start φ d, seed, i, φ.HK "run" [seed, d.did φ, fresh], zeros 64, zeros 64, [], [], [], []⟩
  let u := { u with role := u.draw φ "role" [] 64 }
  let entry := u.draw φ "nonce" [] 32 ++ u.t.coinDigest φ i (u.coin φ) ++
    (d.τ.above i).flatMap fun l => u.t.dealDigest φ i l (u.dealTo φ l)
  pure ({ u with mine := entry }, entry)
/-- The tests on a reply: (V2), (V6) in round 3, and those of the board. -/
def take (b : Bytes) : Step KeyRun := do
  let senders := if u.t.round = 3 then below u.i else []
  let parts ← must .coordinator (split (u.τ.parties.map u.t.listedLen ++ senders.map (u.τ.privateLen · u.i)) b)
  need (parts[u.i - 1]! = u.mine) .coordinator
  let ct (j : ℕ) := parts[u.τ.N + j - 1]!.take 1568
  let x (j : ℕ) := parts[u.τ.N + j - 1]!.drop 1568
  let ps (j : ℕ) := pairSecret φ (φ.rime.dec (fix 64 u.dz) (fix 1568 (ct j))).bytes u.t.views[2]! j u.i (ct j)
  need (∀ j ∈ senders, part parts[j - 1]! (64 * (u.i - j - 1)) 64 = dealTag φ (ps j) (x j)) .nobody
  need (∀ j ∈ senders, u.τ.listedDeal (u.t.entry 1 j) j u.i = u.t.dealDigest φ j u.i (padded φ (ps j) (x j))) .nobody
  let t ← u.t.close φ (parts.take u.τ.N)
  pure (if u.t.round = 3 then
    { u with t := t, lower := senders.flatMap (pairKey φ u.τ.form <| ps ·), deals := senders.map fun j => padded φ (ps j) (x j) }
    else { u with t := t })
def second : Step Keying := do
  let dz := u.draw φ "kem" [] 64
  let entry := (φ.rime.ek (fix 64 dz)).bytes ++ u.coin φ
  let mine := entry ++ (← identitySign φ u.seed "round" (u.t.signed φ u.i entry) (u.draw φ "sig" [] 32))
  pure (.round { u with dz := dz, mine := mine } mine)
def opening : Bytes := u.deal φ "opening" u.t.views[2]! (48 * u.τ.deals u.i)
/-- Step 13 with (V5). -/
def hidden : Step Bytes := do
  let A ← matrix u.t.rho
  let pieces ← must .nobody ((u.τ.dealt u.i).mapM fun U => piece φ u.τ (u.seedOf φ U) u.t.sid U)
  pure (xor (zeros (64 * u.τ.deals u.i) ++ pieces.flatMap (packQ <| image A ·)) (u.t.imagePad φ u.i (u.opening φ) (u.τ.hiddenLen u.i)))
def third : Step Keying := do
  let form := u.τ.form
  let sent (l : ℕ) := let ek := (u.t.entry 2 l).take 1568; φ.rime.enc (fix 1568 ek) (fix 32 (u.draw φ "m" [le 2 l, ek] 32))
  let ps (l : ℕ) := pairSecret φ (sent l).2.bytes u.t.views[2]! u.i l (sent l).1.bytes
  let x (l : ℕ) := padded φ (ps l) (u.dealTo φ l)
  let ids := if form = .three then (u.τ.dealt u.i).flatMap fun U => seedId φ form (u.seedOf φ U) u.t.sid U
    else keyId φ form (rootKey φ form (u.root φ)) u.t.sid u.i u.i ++
      (u.τ.above u.i).flatMap fun l => keyId φ form (pairKey φ form (ps l)) u.t.sid u.i l
  let mine := (u.τ.above u.i).flatMap (fun l => dealTag φ (ps l) (x l)) ++ ids ++ (← u.hidden φ)
  pure (.round { u with upper := (u.τ.above u.i).flatMap (pairKey φ form <| ps ·), mine := mine }
    (mine ++ (u.τ.above u.i).flatMap fun l => (sent l).1.bytes ++ x l))
/-- The seed of a held block, which this party or a lower one dealt, and the secret in the box. -/
def heldSeed (U : ℕ) : Bytes :=
  if dealer U = u.i then u.seedOf φ U else part u.deals[dealer U - 1]! (32 * (u.τ.sent (dealer U) u.i).idxOf U) 32
def secret : Bytes := (if u.τ.form = .three then [] else u.root φ ++ u.lower ++ u.upper) ++ (u.τ.held u.i).flatMap (u.heldSeed φ)
variable [ogive.Ext]
def certify : Step Keying := do
  let g ← u.t.d.group φ u.t.view u.t.pub
  let box := closeBox φ u.seed g.gid u.i (u.secret φ)
  let _ ← load φ g u.i (← openBox φ u.seed g.gid u.i box)
  pure (.certified (box ++ (← identitySign φ u.seed "certify" (certified φ g.gid u.i box) (u.draw φ "sig" [] 32))))
def reply (b : Bytes) : Step Keying := do
  let u ← u.take φ b
  match u.t.round with
  | 2 => u.second φ
  | 3 => u.third φ
  | 4 => pure (.round { u with mine := u.opening φ } (u.opening φ))
  | _ => u.certify φ
end KeyRun

/-! ## The claims -/
def IsKeying (run : keygen.KeyGen → KeyRun → Prop) : keygen.Keying → Keying → Prop
  | .Round x m, .round u b => run x u ∧ Same m b
  | .Certified m, .certified b => Same m b
  | _, _ => False
structure KeygenClaims [ogive.Ext] (run : keygen.KeyGen → KeyRun → Prop) (relay : keygen.Relay → Board → Prop) : Prop where
  start : ∀ seed (description : Slice U8) fresh, keygen.KeyGen.start seed description fresh ⦃ r =>
    Gave (Sends run) r (KeyRun.start φ (bytes seed.val) (bytes description.val) (bytes fresh.val)) ⦄
  reply : ∀ x u (b : Slice U8), run x u → keygen.KeyGen.reply x b ⦃ r => Gave (IsKeying run) r (u.reply φ (bytes b.val)) ⦄
  new : ∀ description : Slice U8, keygen.Relay.new description ⦃ r =>
    Gave relay r ((readDescription (bytes description.val)).map (Board.start φ)) ⦄
  takes : ∀ x t j (b : Slice U8), relay x t → keygen.Relay.takes x j b ⦃ (· = true ↔ t.Takes φ j.val (bytes b.val)) ⦄
  /-- A refusal leaves the relay as it was. -/
  round : ∀ x t (v : Slice (alloc.vec.Vec U8)), relay x t → keygen.Relay.round x v ⦃ r x' =>
    Gave (fun out z => Sames out z.1 ∧ relay x' z.2) r (t.relay φ (owned v.val)) ∧ ∀ e, r = .Err e → relay x' t ⦄
  finish : ∀ x t (v : Slice (alloc.vec.Vec U8)), relay x t → keygen.Relay.finish x v ⦃ r => Gave Same r (t.finish φ (owned v.val)) ⦄
end Refine.Ogive
