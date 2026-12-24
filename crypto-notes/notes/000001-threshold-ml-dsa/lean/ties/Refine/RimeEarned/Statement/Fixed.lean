import Refine.RimeEarned.Statement.Session
import Refine.RimeCapped.Statement.Keys
/-! # Keys of a fixed set (section 5, on section 6 of the first file)

Parties are numbered from 1, and lists by party from 0. The names others, keyName, certified, boxLen, closeBox, split, pairSecret
and tag are those of Refine.RimeCapped.Statement.Keys. -/
noncomputable section
namespace Refine.RimeEarned.FixedSet
open Classical Finset Rust Fips204 RimeCapped
open Rime (ascii xorBytes)
open Rime.Lemmas.Sampler (blk)
variable (φ : Fns)

/-! ## Descriptions and identity keys -/
structure Description where (bytes : Bytes) (ρ : Row) (keys : List Bytes)
def Description.pid (d : Description) : Bytes := φ.HK "description" [d.bytes]
def suite (ρ : Row) : ℕ := if ρ.k = 6 then 21 else 22
/-- The bytes that describe writes where the lengths fit. -/
def written (ρ : Row) (title : Bytes) (keys : List Bytes) : Bytes :=
  [1, suite ρ, ρ.T, keys.length, title.length, ρ.number].flatMap (le 1) ++ ρ.digest φ ++ title ++ keys.flatten
/-- (V1) but for the own key. A head that fits a row with another digest is refused, and all else that fails is malformed. -/
def describe (b : Bytes) : Except Why Description := do
  need (70 ≤ b.length) .malformed
  let ρ ← must .malformed (Row.find (num b 5 1))
  need (ρ.kind = .fixed ∧ num b 0 1 = 1 ∧ num b 1 1 = suite ρ ∧ num b 2 1 = ρ.T ∧ num b 3 1 = ρ.T) .malformed
  need (part b 6 64 = ρ.digest φ) .refused
  let start := 70 + num b 4 1; let keys := (List.range ρ.T).map fun j => part b (start + 2592 * j) 2592
  need (b.length = start + 2592 * ρ.T) .malformed
  need keys.Nodup .malformed
  pure ⟨b, ρ, keys⟩
/-- A seed of zeros has no key. -/
def identityKey (seed : Bytes) : Except Why Bytes := do
  need (seed ≠ List.replicate 32 0) .refused
  let vk := φ.identity (φ.HK "identity" [seed] 32); need (vk.length = 2592) .nobody; pure vk
/-- A seed with no key, or with no place in the description, is a fault. -/
def Description.partyOf (d : Description) (seed : Bytes) : Except Why ℕ := do
  let vk ← (identityKey φ seed).mapError fun _ => .fault; need (vk ∈ d.keys) .fault; pure (d.keys.idxOf vk + 1)
def identitySign (seed : Bytes) (context : String) (msg rnd : Bytes) : Except Why Bytes :=
  must .nobody (φ.sign (φ.HK "identity" [seed] 32) (ascii ("rime/keygen/" ++ context)) msg rnd)
def Description.Signed (d : Description) (j : ℕ) (context : String) (msg sig : Bytes) : Prop :=
  φ.verify d.keys[j - 1]! (ascii ("rime/keygen/" ++ context)) msg sig

/-! ## Pieces, groups and Load -/
def pieceKey (P : Params) (seed sid U : Bytes) : Bytes := φ.HR P "piece/key" [seed, sid, U] 32
/-- Sample at the variances R1 and R2, from byte i of block m. The rule on 4 (l + k) lanes is that of Refine.Gauss. -/
def Sample (ρ : Row) (block : (m i : ℕ) → Fin 256) : Option (ℕ → ℤ) :=
  let per := (ρ.l + ρ.k) / 2; let B₁ := blk ρ.X1 1; let B₂ := blk ρ.X2 1
  let X (i p : ℕ) : Bool := decide (i < 64 ∧ p < 1088 * per) && (block (per * i + p / 1088) (p / 8 % 136)).val.testBit (p % 8)
  if Gauss.fails ρ.l ρ.k X B₁ B₂ then none else some fun p =>
    if p < 256 * ρ.l then Gauss.first ρ.l ρ.k X B₁ (p / 256) (p % 256) else Gauss.second ρ.l ρ.k X B₁ B₂ (p / 256 - ρ.l) (p % 256)
/-- Draw r of the integer piece. -/
def piece (ρ : Row) (key sid U : Bytes) (r : ℕ) : Option (ℕ → ℤ) := Sample ρ fun m => φ.F key 7 m (φ.HR ρ.P "piece" [sid, U, le 1 r])
/-- Line 1 of the key check. -/
def Short (ρ : Row) (x : ℕ → ℤ) : Prop := let n := 256 * ρ.l
  (∀ p < n, -2 ^ ρ.nb1 ≤ x p ∧ x p < 2 ^ ρ.nb1) ∧ (∀ p < ρ.nP, -2 ^ ρ.nb2 ≤ x (n + p) ∧ x (n + p) < 2 ^ ρ.nb2) ∧
  ρ.a1 * ρ.X2 * ∑ p ∈ range n, x p ^ 2 + ρ.a2 * ρ.X1 * ∑ p ∈ range ρ.nP, x (n + p) ^ 2 ≤ ρ.nr * ρ.X1 * ρ.X2
/-- The image of the key part x >> 10, and pack_q. -/
def image {P : Params} (A : Matrix P) (x : ℕ → ℤ) : Vector Rq P.k :=
  add (A.times (x · >>> (10 : ℕ))) (modq (polys P.k fun p => x (256 * P.l + p) >>> (10 : ℕ)))
def packQ {k : ℕ} (t : Vector Rq k) : Bytes := packed 23 k (entries t ·)
def keyId (P : Params) (key sid : Bytes) (i l : ℕ) : Bytes :=
  (φ.block key 1 (2 ^ 8 * min i l + 2 ^ 20 * max i l) (φ.HR P "id" [sid])).take 64
def ownKey (P : Params) (root : Bytes) : Bytes := (φ.HR P "root/key" [root]).take 32
/-- ExpandA (cut at the bound of the crate mldsa) and tr are those of FIPS 204 on SHAKE128 and SHAKE256, whatever φ is. -/
def matrix (P : Params) (rho : Bytes) : Except Why (Matrix P) := must .nobody (expandA P real Mldsa.used rho)
def imageLen (ρ : Row) : ℕ := 736 * ρ.k
def publicLen (ρ : Row) : ℕ := 96 + 32 * ρ.T * (ρ.T + 1) + imageLen ρ * ρ.T
/-- A group with sid and the identifiers that each party listed in round 3. -/
structure Made where (g : Group) (sid : Bytes) (ids : List Bytes)
/-- The group of a description, the last view and public data. The images follow the sets, so they start with party T. -/
def Description.made (d : Description) (view pub : Bytes) : Except Why Made := do
  let T := d.ρ.T; let listed (l : ℕ) := unpacked 23 (part pub (pub.length - imageLen d.ρ * (l + 1)) (imageLen d.ρ))
  need (∀ l < T, ∀ p < d.ρ.nP, listed l p < q) .malformed
  let A ← matrix d.ρ.P (pub.take 32); let images := (List.range T).map fun l => modq (polys d.ρ.k (listed l))
  let t := images.foldl add (.replicate _ (.replicate _ 0))
  let pk := pkEncode d.ρ.P (pub.take 32) (t.map (·.map fun r => (power2Round r).1))
  let ids := (List.range T).map fun l => part pub (96 + 64 * ∑ m ∈ range l, (T - m)) (64 * (T - l))
  pure ⟨⟨d.ρ, d.pid φ, keyName φ (d.pid φ) view pub, A, pk, real.h pk 64, fun p => (power2Round (t[p / 256]!)[p % 256]!).2, images⟩,
    part pub 32 64, ids⟩
/-- The identifier that the lower of two parties listed for their key. -/
def Made.keyId (m : Made) (i l : ℕ) : Bytes := part m.ids[min i l - 1]! (64 * (max i l - min i l)) 64
/-- Check (V10) on recovery data, which must hold the trusted description. It gives the boxes too. -/
def check (description data : Bytes) : Except Why (Description × Made × (ℕ → Bytes)) := do
  let d ← describe φ description; let T := d.ρ.T; let head := le 4 description.length ++ description
  need (head <+: data) .refused
  let start := head.length + 64; let stop := start + publicLen d.ρ; let len := boxLen T + 4627
  need (data.length = stop + T * len) .malformed
  let m ← d.made φ (part data head.length 64) (part data start (publicLen d.ρ))
  let box (j : ℕ) := part data (stop + (j - 1) * len) (boxLen T)
  need (∀ j ∈ Icc 1 T, d.Signed φ j "certify" (certified φ m.g.gid j (box j)) (part data (stop + (j - 1) * len + boxLen T) 4627)) .nobody
  pure (d, m, box)
def openBox (seed gid : Bytes) (i : ℕ) (box : Bytes) : Except Why Bytes := do
  let len := box.length - 64; let secret := xorBytes (φ.HK "box" [seed, box.drop len] len) (box.take len)
  need (φ.HK "mac" [seed, gid, le 2 i, secret] = box.drop len) .fault; pure secret
/-- The key that the secret of party i holds for its pair with l has the listed identifier. -/
def Made.Matches (m : Made) (i : ℕ) (secret : Bytes) (l : ℕ) : Prop :=
  FixedSet.keyId φ m.g.ρ.P (part secret (32 * if i < l then l - 1 else l) 32) m.sid i l = m.keyId i l
/-- Load (V8). The secret holds the root, the pair keys, the seed of the piece and the number of its draw. A test on values that the
party listed itself fails as a fault, and the last test reads identifiers that lower parties listed. The second draw of the crate
equals the first. For the one signer set, X is the piece and Z is the first part of its key part. A session reads no pair key. -/
def load (m : Made) (i : ℕ) (secret : Bytes) : Except Why Signer := do
  let ρ := m.g.ρ; let T := ρ.T; let key := ownKey φ ρ.P (secret.take 32); let r := num secret (32 * (T + 1)) 1; let U := others T i
  need (keyId φ ρ.P key m.sid i i = m.keyId i i ∧ r < 64 ∧ ∀ l ∈ Ioc i T, m.Matches φ i secret l) .fault
  let x ← must .fault (piece φ ρ (pieceKey φ ρ.P (part secret (32 * T) 32) m.sid U) m.sid U r)
  need (packQ (image m.g.A x) = packQ m.g.images[i - 1]!) .fault
  need (∀ l ∈ Ico 1 i, m.Matches φ i secret l) .nobody
  pure ⟨m.g, i, key, fun _ => [], fun _ => some ⟨x, (x · >>> (10 : ℕ))⟩⟩
/-- The key of a seed in data that passed Check. -/
def unboxed (seed : Bytes) (d : Description) (m : Made) (box : ℕ → Bytes) : Except Why Signer := do
  let i ← d.partyOf φ seed; load φ m i (← openBox φ seed m.g.gid i (box i))
/-- Recover. Each refusal after Check is a fault. -/
def recover (seed description data : Bytes) : Except Why Signer := do
  let (d, m, box) ← check φ description data; (unboxed φ seed d m box).mapError fun _ => .fault

/-! ## The public side of a run -/
/-- A failed test on values that their party has not signed names nobody. -/
def quiet (T : ℕ) (passes : ℕ → Prop) : Except Why Unit := need (∀ j ∈ List.range' 1 T, passes j) .nobody
/-- The open round, from 1 to 4 and then 5, the views before it, the entries of the closed rounds, and the public data. -/
structure Board where (d : Description) (round : ℕ) (views : List Bytes) (entries : List (List Bytes)) (rho sid pub : Bytes)
namespace Board
variable (t : Board)
def start (d : Description) : Board := ⟨d, 1, [d.pid φ], [], List.replicate 32 0, List.replicate 64 0, []⟩
def view : Bytes := t.views.getLastD []
def entry (k j : ℕ) : Bytes := (t.entries[k - 1]!)[j - 1]!
/-- The bytes of the entry of party j in the open round, and with its signature. -/
def entryLen (j : ℕ) : ℕ := let above := t.d.ρ.T - j
  match t.round with | 1 => 96 + 64 * above | 2 => 1568 + 32 | 3 => 64 * above + 64 * (above + 1) + 64 + imageLen t.d.ρ | _ => 48
def listedLen (j : ℕ) : ℕ := t.entryLen j + if t.round = 2 then 4627 else 0
def coinDigest (j : ℕ) (coin : Bytes) : Bytes := φ.HR t.d.ρ.P "dkg/coin" [t.d.pid φ, le 2 j, coin]
def dealDigest (i j : ℕ) : Bytes := φ.HR t.d.ρ.P "dkg/deal" [t.d.pid φ, le 2 i, le 2 j, []]
def signed (j : ℕ) (entry : Bytes) : Bytes := φ.HK "round" [t.view, le 2 t.round, le 2 j, φ.HK "entry" [entry]]
def imagePad (j : ℕ) (op : Bytes) : Bytes := φ.HR t.d.ρ.P "dkg/image" [t.views[2]!, le 2 j, op] (64 + imageLen t.d.ρ)
/-- The entry e of party j with the signature s passes the tests of the open round that name nobody: (V2) in round 1, (V3) in round
2, none in round 3, and (V7) in round 4. -/
def Fits (j : ℕ) (e s : Bytes) : Prop := let T := t.d.ρ.T
  match t.round with
  | 1 => ∀ l ∈ Ioc j T, part e (96 + 64 * (l - j - 1)) 64 = t.dealDigest φ j l
  | 2 => t.d.Signed φ j "round" (t.signed φ j e) s
  | 3 => True
  | _ => let opened := xorBytes (t.imagePad φ j e) ((t.entry 3 j).drop (64 * (2 * (T - j) + 1)))
    opened.take 64 = List.replicate 64 0 ∧ ∀ p < t.d.ρ.nP, unpacked 23 (opened.drop 64) p < q
/-- The tests of the open round on the entries e and the signatures s, with (V4) in round 2, which alone names a party.
They give the public data, which are empty before round 4. -/
def test (e s : ℕ → Bytes) : Except Why Bytes := do
  let T := t.d.ρ.T
  quiet T fun j => t.Fits φ j (e j) (s j)
  match t.round with
  | 1 => pure []
  | 2 => do
    blame T fun j => φ.valid ((e j).take 1568)
    blame T fun j => part (t.entry 1 j) 32 64 = t.coinDigest φ j ((e j).drop 1568); pure []
  | 3 => pure []
  | _ =>
    let opened (j : ℕ) := xorBytes (t.imagePad φ j (e j)) ((t.entry 3 j).drop (64 * (2 * (T - j) + 1)))
    pure (t.rho ++ t.sid ++ (List.range' 1 T).flatMap (fun j => part (t.entry 3 j) (64 * (T - j)) (64 * (T - j + 1))) ++
      (List.range' 1 T).reverse.flatMap fun j => (opened j).drop 64)
/-- Closes the round on the list l of entries with their signatures. -/
def close (l : List Bytes) : Except Why Board := do
  let e (j : ℕ) := l[j - 1]!.take (t.entryLen j); let all := (List.range' 1 t.d.ρ.T).map e
  let pub ← t.test φ e fun j => l[j - 1]!.drop (t.entryLen j)
  let both := if t.round = 2 then φ.HR t.d.ρ.P "dkg/rho" [t.view, all.flatMap (·.drop 1568)] 96 else t.rho ++ t.sid
  pure ⟨t.d, t.round + 1, t.views ++ [φ.HK "view" [t.view, le 2 t.round, all.flatMap (φ.HK "entry" [·]), []]],
    t.entries ++ [all], both.take 32, both.drop 32, pub⟩
/-- The coordinator's replies to the messages of a round, each an entry and then the private messages of round 3. -/
def relay (v : List Bytes) : Except Why (List Bytes × Board) := do
  let T := t.d.ρ.T; need (v.length = T ∧ t.round ≤ 4) .refused
  let parts (j : ℕ) := split (t.listedLen j :: List.replicate (if t.round = 3 then T - j else 0) 1568) v[j - 1]!
  quiet T fun j => (parts j).isSome
  let part (j a : ℕ) : Bytes := ((parts j).getD [])[a]!; let l := (List.range' 1 T).map (part · 0)
  pure ((List.range' 1 T).map fun i => l.flatten ++
    if t.round = 3 then (List.range' 1 (i - 1)).flatMap fun j => part j (i - j) else [], ← t.close φ l)
/-- b is a box with the signature of party j on it. -/
def Certifies (j : ℕ) (b : Bytes) : Prop := let n := boxLen t.d.ρ.T
  b.length = n + 4627 ∧ t.d.Signed φ j "certify" (certified φ (keyName φ (t.d.pid φ) t.view t.pub) j (b.take n)) (b.drop n)
/-- The recovery data, from the certifications of all parties. -/
def finish (v : List Bytes) : Except Why Bytes := do
  let T := t.d.ρ.T; need (v.length = T ∧ t.round = 5) .refused
  quiet T fun j => t.Certifies φ j v[j - 1]!
  pure (le 4 t.d.bytes.length ++ t.d.bytes ++ t.view ++ t.pub ++ v.flatten)
/-- b has the length of a message of party j in the open round and passes Fits, or is its certification after round 4. In
rounds 1 and 3 anyone can form a message that passes, and one of another run passes too. -/
def Takes (j : ℕ) (b : Bytes) : Prop := let T := t.d.ρ.T
  1 ≤ j ∧ j ≤ T ∧ if t.round ≤ 4 then b.length = t.listedLen j + 1568 * (if t.round = 3 then T - j else 0) ∧
    t.Fits φ j (b.take (t.entryLen j)) ((b.take (t.listedLen j)).drop (t.entryLen j)) else t.Certifies φ j b
end Board

/-! ## A party's run -/
/-- run and role are those of the specification, dz is the seed of the key of ML-KEM, lower and upper hold the pair keys, kept is
the number of the draw that passed, mine is the last entry with its signature, and first is the message of round 1. The steps have no
guard, so the claims on the code say that it passes on what calls made. -/
structure Run where (t : Board) (seed : Bytes) (i : ℕ) (run role dz lower upper : Bytes) (kept : ℕ) (mine first : Bytes)
/-- A message with its mark (S8), and the run that goes on after it. -/
structure Pending where (u : Run) (mark message : Bytes)
/-- A run whose draw r of the piece passed line 1 of the key check. -/
structure Search where (u : Run) (r : ℕ) (x : ℕ → ℤ)
/-- What follows a reply: a message, the sample of the key check, or the certification. -/
inductive Next | round (p : Pending) | check (s : Search) | certified (mark message : Bytes)
/-- The hits at each level among the samples from start on and below stop, under a label, with the row under which they were
counted. -/
structure Tally where (ρ : Row) (label : Bytes) (start stop : ℕ) (hits : ℕ → ℕ)
def pairKey (P : Params) (ps : Bytes) : Bytes := φ.HR P "dkg/pairkey" [φ.HK "give" [ps]] 32
namespace Run
variable (u : Run)
def draw (title : String) (more : List Bytes) (size : ℕ) : Bytes := φ.HK "draw" ([u.run, u.t.view, ascii title] ++ more) size
def deal (title : String) (x : Bytes) (size := 32) : Bytes := φ.HR u.t.d.ρ.P "dkg/draw" [u.role, ascii title, x] size
def above : List ℕ := List.range' (u.i + 1) (u.t.d.ρ.T - u.i)
def U : Bytes := others u.t.d.ρ.T u.i
def key : Bytes := pieceKey φ u.t.d.ρ.P (u.deal φ "seed" u.U) u.t.sid u.U
/-- The mark of the open round. The certification is round 5. -/
def mark : Bytes := φ.H "mark" [u.first, le 1 u.t.round]
def hold (message : Bytes) : Pending := ⟨u, u.mark φ, message⟩
def start (seed description fresh : Bytes) : Except Why Pending := do
  let d ← describe φ description; let i ← d.partyOf φ seed
  need (fresh ≠ List.replicate 32 0 ∧ fresh ≠ seed) .refused
  let u : Run := ⟨.start φ d, seed, i, φ.HK "run" [seed, d.pid φ, fresh], [], List.replicate 64 0, [], [], 0, [], []⟩
  let u := { u with role := u.draw φ "role" [] 64 }
  let entry := u.draw φ "nonce" [] 32 ++ u.t.coinDigest φ i (u.deal φ "coin" [0, 0]) ++ u.above.flatMap (u.t.dealDigest φ i)
  pure (hold φ { u with mine := entry, first := entry } entry)
/-- The tests on a reply: (V2), (V6) in round 3, and those of the board. -/
def take (b : Bytes) : Except Why Run := do
  let T := u.t.d.ρ.T; let below := if u.t.round = 3 then u.i - 1 else 0
  let parts ← must .malformed (split ((List.range' 1 T).map u.t.listedLen ++ List.replicate below 1568) b)
  need (parts[u.i - 1]! = u.mine) .nobody
  let ps (j : ℕ) := let ct := parts[T + j - 1]!; pairSecret φ (φ.dec u.dz ct) u.t.views[2]! j u.i ct
  quiet below fun j => part parts[j - 1]! (64 * (u.i - j - 1)) 64 = tag φ (ps j)
  let lower := if u.t.round = 3 then (List.range' 1 below).flatMap fun j => pairKey φ u.t.d.ρ.P (ps j) else u.lower
  pure { u with t := ← u.t.close φ (parts.take T), lower := lower }
def second : Except Why Next := do
  let dz := u.draw φ "kem" [] 64; let entry := φ.ek dz ++ u.deal φ "coin" [0, 0]
  let mine := entry ++ (← identitySign φ u.seed "round" (u.t.signed φ u.i entry) (u.draw φ "sig" [] 32))
  pure (.round (hold φ { u with dz := dz, mine := mine } mine))
/-- (V5) The first draw from number r on that fails or passes line 1 of the key check. A failed draw, or the end of all draws, is a
fault. -/
def search (r : ℕ) : Except Why Next := do
  let x := piece φ u.t.d.ρ (u.key φ) u.t.sid u.U
  let r ← must .fault ((List.range' r (64 - r)).find? fun r => ∀ y ∈ x r, Short u.t.d.ρ y)
  pure (.check ⟨u, r, ← must .fault (x r)⟩)
def opening : Bytes := u.deal φ "opening" u.t.views[2]! 48
def third (r : ℕ) (x : ℕ → ℤ) : Except Why Next := do
  let P := u.t.d.ρ.P
  let sent (j : ℕ) := let ek := (u.t.entry 2 j).take 1568; φ.enc ek (u.draw φ "m" [le 2 j, ek] 32)
  let ps (j : ℕ) := pairSecret φ (sent j).2 u.t.views[2]! u.i j (sent j).1
  let hidden := xorBytes (u.t.imagePad φ u.i (u.opening φ)) (List.replicate 64 0 ++ packQ (image (← matrix P u.t.rho) x))
  let mine := u.above.flatMap (tag φ <| ps ·) ++ keyId φ P (ownKey φ P (u.deal φ "root" [0, 0])) u.t.sid u.i u.i ++
    u.above.flatMap (fun j => keyId φ P (pairKey φ P (ps j)) u.t.sid u.i j) ++ hidden
  pure (.round (hold φ { u with upper := u.above.flatMap (pairKey φ P <| ps ·), kept := r, mine := mine }
    (mine ++ u.above.flatMap (sent · |>.1))))
def certify : Except Why Next := do
  let m ← u.t.d.made φ u.t.view u.t.pub
  let box := closeBox φ u.seed m.g.gid u.i (u.deal φ "root" [0, 0] ++ u.lower ++ u.upper ++ u.deal φ "seed" u.U ++ le 1 u.kept)
  let _ ← load φ m u.i (← openBox φ u.seed m.g.gid u.i box)
  let sig ← identitySign φ u.seed "certify" (certified φ m.g.gid u.i box) (u.draw φ "sig" [] 32)
  pure (.certified (u.mark φ) (box ++ sig))
def reply (b : Bytes) : Except Why Next := do
  let u ← u.take φ b
  match u.t.round with
  | 2 => u.second φ
  | 3 => u.search φ 0
  | 4 => pure (.round (hold φ { u with mine := u.opening φ } (u.opening φ)))
  | _ => u.certify φ
end Run
namespace Search
variable (s : Search)
def label : Bytes := φ.HR s.u.t.d.ρ.P "check" [s.u.t.sid, s.u.U, le 1 s.r]
/-- The hits among the samples from start on and below stop, cut to nc. -/
def part (start stop : ℕ) : Tally := let ρ := s.u.t.d.ρ; let stop := min stop ρ.nc; let start := min start stop
  ⟨ρ, s.label φ, start, stop, hits φ ρ s.x (s.u.key φ) (s.label φ) start stop⟩
/-- The tallies bear the label and, in their order, cover the samples from a on and below nc once each. -/
def Tiles : ℕ → List Tally → Prop
  | a, [] => a = s.u.t.d.ρ.nc
  | a, x :: l => x.label = s.label φ ∧ x.start = a ∧ a ≤ x.stop ∧ Tiles x.stop l
/-- The last line of the key check, then round 3 or the next draw. -/
def finish (l : List Tally) : Except Why Next := do
  let ρ := s.u.t.d.ρ; need (s.Tiles φ 0 l) .refused
  if ∀ z < ρ.counts.length, (l.map (·.hits z)).sum ≤ ρ.counts[z]! then s.u.third φ s.r s.x else s.u.search φ (s.r + 1)
end Search
end Refine.RimeEarned.FixedSet
