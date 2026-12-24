import Refine.RimeCapped.Statement.Session
/-! # Keys (section 6, on sections 5 and 6 of specs/rime.md)

Parties are numbered from 1, and lists by party from 0. -/
noncomputable section
namespace Refine.RimeCapped
open Classical Finset Rust Fips204
open Rime (ascii xorBytes)
variable (φ : Fns)

/-! ## Descriptions and identity keys -/
structure Description where (bytes : Bytes) (ρ : Row) (way : Way) (keys : List Bytes)
def Description.pid (d : Description) : Bytes := φ.HK "description" [d.bytes]
/-- The bytes that describe writes where the lengths fit. -/
def written (ρ : Row) (way : Way) (title : Bytes) (keys : List Bytes) : Bytes :=
  [1, 20] ++ [ρ.T, keys.length, title.length, ρ.number].flatMap (le 1) ++
    (match way with | .disk => [0] | .clock start stop => 1 :: le 8 start ++ le 8 stop) ++ title ++ keys.flatten
/-- (V1) but for the own key and the clock. -/
def Describes (d : Description) : Prop := d.ρ ∈ rows ∧ d.keys.length = d.ρ.T ∧ d.keys.Nodup ∧ (∀ k ∈ d.keys, k.length = 2592) ∧
  (∀ start stop, d.way = .clock start stop → start < stop ∧ stop ≤ start + 2 ^ 32 ∧ stop < 2 ^ 64) ∧
  ∃ title, title.length < 256 ∧ d.bytes = written d.ρ d.way title d.keys
def describe (b : Bytes) : Except Why Description := must .malformed (decode Describes (·.bytes) b)
def identityKey (seed : Bytes) : Except Why Bytes := do
  let vk := φ.identity (φ.HK "identity" [seed] 32); need (vk.length = 2592) .nobody; pure vk
def Description.partyOf (d : Description) (seed : Bytes) : Except Why ℕ := do
  let vk ← identityKey φ seed; need (vk ∈ d.keys) .nobody; pure (d.keys.idxOf vk + 1)
def identitySign (seed : Bytes) (context : String) (msg rnd : Bytes) : Except Why Bytes :=
  must .nobody (φ.sign (φ.HK "identity" [seed] 32) (ascii ("rime/keygen/" ++ context)) msg rnd)
def Description.Signed (d : Description) (j : ℕ) (context : String) (msg sig : Bytes) : Prop :=
  φ.verify d.keys[j - 1]! (ascii ("rime/keygen/" ++ context)) msg sig

/-! ## Pieces, groups and Load -/
/-- The set of all parties but i. -/
def others (T i : ℕ) : Bytes := le ((T + 7) / 8) (2 ^ T - 1 - 2 ^ (i - 1))
def pieceKey (seed sid U : Bytes) : Bytes := φ.HR "piece/key" [seed, sid, U] 32
/-- Draw r of the integer piece, by the Sample of Rime's model. -/
def piece (ρ : Row) (key sid U : Bytes) (r : ℕ) : Option (ℕ → ℤ) :=
  (Rime.gaussianSample (ρ.X1, 1) (ρ.X2, 1) fun m i => φ.F key 7 m (φ.HR "piece" [sid, U, le 1 r]) i).map fun x p =>
    if p < 1280 then x.1 (.ofNat _ p) else x.2 (.ofNat _ (p - 1280))
/-- The image of the key part x >> 10, and pack_q. -/
def image (A : Matrix) (x : ℕ → ℤ) : Vector Rq 6 := add (A.times (x · >>> (10 : ℕ))) (modq (polys 6 fun p => x (1280 + p) >>> (10 : ℕ)))
def packQ (t : Vector Rq 6) : Bytes := packed 23 6 (entries t ·)
def keyId (key sid : Bytes) (i l : ℕ) : Bytes := (φ.block key 1 (2 ^ 8 * min i l + 2 ^ 20 * max i l) (φ.HR "id" [sid])).take 64
def ownKey (root : Bytes) : Bytes := (φ.HR "root/key" [root]).take 32
def keyName (pid view pub : Bytes) : Bytes := φ.HK "group" [pid, view, φ.HK "public" [pub]]
def certified (gid : Bytes) (i : ℕ) (box : Bytes) : Bytes := φ.HK "certify" [gid, le 2 i, box]
/-- ExpandA and tr are those of FIPS 204 on SHAKE128 and SHAKE256, whatever φ is. ExpandA is cut at 336 candidates for each entry, the bound of the crate mldsa,
and refuses if these give too few values. -/
def matrix (rho : Bytes) : Except Why Matrix := must .nobody (expandA ml65 real Mldsa.used rho)
def boxLen (T : ℕ) : ℕ := 32 * (T + 1) + 1 + 64
def publicLen (T : ℕ) : ℕ := 96 + 32 * T * (T + 1) + 4416 * T
/-- The group of a description, the last view and public data. The images follow the sets, so they start with party T. -/
def Description.group (d : Description) (view pub : Bytes) : Except Why Group := do
  let T := d.ρ.T; let listed (l : ℕ) := unpacked 23 (part pub (pub.length - 4416 * (l + 1)) 4416)
  need (∀ l < T, ∀ p < 1536, listed l p < q) .malformed
  let A ← matrix (pub.take 32); let images := (List.range T).map fun l => modq (polys 6 (listed l))
  let t := images.foldl add (.replicate _ (.replicate _ 0))
  let pk := pkEncode ml65 (pub.take 32) (t.map (·.map fun r => (power2Round r).1))
  let ids := (List.range T).map fun l => part pub (96 + 64 * ∑ m ∈ range l, (T - m)) (64 * (T - l))
  pure ⟨d.ρ, d.way, d.pid φ, keyName φ (d.pid φ) view pub, part pub 32 64, ids, A, images, pk, real.h pk 64⟩
/-- The identifier that the lower of two parties listed for their key. -/
def Group.keyId (g : Group) (i l : ℕ) : Bytes := part g.ids[min i l - 1]! (64 * (max i l - min i l)) 64
/-- Check (V10) on recovery data, which must hold the trusted description. It gives the boxes too. -/
def check (description data : Bytes) : Except Why (Description × Group × (ℕ → Bytes)) := do
  let d ← describe description; let T := d.ρ.T; let head := le 4 description.length ++ description
  need (head <+: data) .refused
  let start := head.length + 64; let stop := start + publicLen T; let len := boxLen T + 4627
  need (data.length = stop + T * len) .malformed
  let g ← d.group φ (part data head.length 64) (part data start (publicLen T))
  let box (j : ℕ) := part data (stop + (j - 1) * len) (boxLen T)
  need (∀ j ∈ Icc 1 T, d.Signed φ j "certify" (certified φ g.gid j (box j)) (part data (stop + (j - 1) * len + boxLen T) 4627)) .nobody
  pure (d, g, box)
def closeBox (seed gid : Bytes) (i : ℕ) (secret : Bytes) : Bytes := let mac := φ.HK "mac" [seed, gid, le 2 i, secret]
  xorBytes (φ.HK "box" [seed, mac] secret.length) secret ++ mac
def openBox (seed gid : Bytes) (i : ℕ) (box : Bytes) : Except Why Bytes := do
  let len := box.length - 64; let secret := xorBytes (φ.HK "box" [seed, box.drop len] len) (box.take len)
  need (φ.HK "mac" [seed, gid, le 2 i, secret] = box.drop len) .nobody; pure secret
/-- Load (V8). The secret holds the root, the pair keys, the seed of the piece and the number of its draw. -/
def load (g : Group) (i : ℕ) (secret : Bytes) : Except Why Signer := do
  let T := g.ρ.T; let key := ownKey φ (secret.take 32); let r := num secret (32 * (T + 1)) 1; let U := others T i
  need (keyId φ key g.sid i i = g.keyId i i ∧ r < 64 ∧ ∀ l ∈ Icc 1 T, l ≠ i →
    keyId φ (part secret (32 * if l < i then l else l - 1) 32) g.sid i l = g.keyId i l) .nobody
  let x ← must .nobody (piece φ g.ρ (pieceKey φ (part secret (32 * T) 32) g.sid U) g.sid U r)
  need (packQ (image g.A x) = packQ g.images[i - 1]!) .nobody; pure ⟨g, i, key, x⟩
def recover (seed description data : Bytes) : Except Why Signer := do
  let (d, g, box) ← check φ description data; let i ← d.partyOf φ seed
  load φ g i (← openBox φ seed g.gid i (box i))

/-! ## The public side of a run -/
/-- The open round, from 1 to 4 and then 5, the views before it, the entries of the closed rounds, and the public data. -/
structure Board where (d : Description) (round : ℕ) (views : List Bytes) (entries : List (List Bytes)) (rho sid pub : Bytes)
/-- The parts of b with the given lengths, which must fill it. -/
def split (lens : List ℕ) (b : Bytes) : Option (List Bytes) := decode (·.map List.length = lens) List.flatten b
namespace Board
variable (t : Board)
def start (d : Description) : Board := ⟨d, 1, [d.pid φ], [], List.replicate 32 0, List.replicate 64 0, []⟩
def view : Bytes := t.views.getLastD []
def entry (k j : ℕ) : Bytes := (t.entries[k - 1]!)[j - 1]!
/-- The bytes of the entry of party j in the open round, and with its signature. -/
def entryLen (j : ℕ) : ℕ := let above := t.d.ρ.T - j
  match t.round with | 1 => 96 + 64 * above | 2 => 1568 + 32 | 3 => 64 * above + 64 * (above + 1) + 64 + 4416 | _ => 48
def listedLen (j : ℕ) : ℕ := t.entryLen j + if t.round = 2 then 4627 else 0
def coinDigest (j : ℕ) (coin : Bytes) : Bytes := φ.HR "dkg/coin" [t.d.pid φ, le 2 j, coin]
def dealDigest (i j : ℕ) : Bytes := φ.HR "dkg/deal" [t.d.pid φ, le 2 i, le 2 j, []]
def signed (j : ℕ) (entry : Bytes) : Bytes := φ.HK "round" [t.view, le 2 t.round, le 2 j, φ.HK "entry" [entry]]
def imagePad (j : ℕ) (op : Bytes) : Bytes := φ.HR "dkg/image" [t.views[2]!, le 2 j, op] (64 + 4416)
/-- The string that party j hid in round 3, under the opening op. -/
def opened (j : ℕ) (op : Bytes) : Bytes := xorBytes (t.imagePad φ j op) ((t.entry 3 j).drop (64 * (2 * (t.d.ρ.T - j) + 1)))
/-- The tests of the board that name nobody, on the entry e and the signature s of party j: (V2), (V3), none, and (V7). -/
def Passes (j : ℕ) (e s : Bytes) : Prop :=
  match t.round with
  | 1 => ∀ l ∈ Ioc j t.d.ρ.T, part e (96 + 64 * (l - j - 1)) 64 = t.dealDigest φ j l
  | 2 => t.d.Signed φ j "round" (t.signed φ j e) s
  | 3 => True
  | _ => (t.opened φ j e).take 64 = List.replicate 64 0 ∧ ∀ p < 1536, unpacked 23 ((t.opened φ j e).drop 64) p < q
/-- The tests of the open round on the entries e and the signatures s. Only (V4), on signed entries, names a party. They give the
public data, which are empty before round 4. -/
def test (e s : ℕ → Bytes) : Except Why Bytes := do
  let T := t.d.ρ.T; need (∀ j ∈ Icc 1 T, t.Passes φ j (e j) (s j)) .nobody
  match t.round with
  | 1 | 3 => pure []
  | 2 => do
    blame T fun j => φ.valid ((e j).take 1568)
    blame T fun j => part (t.entry 1 j) 32 64 = t.coinDigest φ j ((e j).drop 1568); pure []
  | _ => pure (t.rho ++ t.sid ++ (List.range' 1 T).flatMap (fun j => part (t.entry 3 j) (64 * (T - j)) (64 * (T - j + 1))) ++
      (List.range' 1 T).reverse.flatMap fun j => (t.opened φ j (e j)).drop 64)
/-- Closes the round on the list l of entries with their signatures. -/
def close (l : List Bytes) : Except Why Board := do
  let e (j : ℕ) := l[j - 1]!.take (t.entryLen j); let all := (List.range' 1 t.d.ρ.T).map e
  let pub ← t.test φ e fun j => l[j - 1]!.drop (t.entryLen j)
  let both := if t.round = 2 then φ.HR "dkg/rho" [t.view, all.flatMap (·.drop 1568)] 96 else t.rho ++ t.sid
  pure ⟨t.d, t.round + 1, t.views ++ [φ.HK "view" [t.view, le 2 t.round, all.flatMap (φ.HK "entry" [·]), []]],
    t.entries ++ [all], both.take 32, both.drop 32, pub⟩
/-- The message b of party j, as its entry and then the private messages of round 3. -/
def parts (j : ℕ) (b : Bytes) : Option (List Bytes) :=
  split (t.listedLen j :: List.replicate (if t.round = 3 then t.d.ρ.T - j else 0) 1568) b
/-- The coordinator's replies to the messages of a round. -/
def relay (v : List Bytes) : Except Why (List Bytes × Board) := do
  let T := t.d.ρ.T; need (v.length = T ∧ t.round ≤ 4) .refused
  let parts (j : ℕ) := t.parts j v[j - 1]!
  need (∀ j ∈ Icc 1 T, (parts j).isSome) .nobody
  let part (j a : ℕ) : Bytes := ((parts j).getD [])[a]!; let l := (List.range' 1 T).map (part · 0)
  pure ((List.range' 1 T).map fun i => l.flatten ++
    if t.round = 3 then (List.range' 1 (i - 1)).flatMap fun j => part j (i - j) else [], ← t.close φ l)
/-- b is a box with the signature of party j on it. -/
def Certifies (j : ℕ) (b : Bytes) : Prop := let T := t.d.ρ.T; b.length = boxLen T + 4627 ∧
  t.d.Signed φ j "certify" (certified φ (keyName φ (t.d.pid φ) t.view t.pub) j (b.take (boxLen T))) (b.drop (boxLen T))
/-- The recovery data, from the certifications of all parties. -/
def finish (v : List Bytes) : Except Why Bytes := do
  let T := t.d.ρ.T; need (v.length = T ∧ t.round = 5) .refused
  need (∀ j ∈ Icc 1 T, t.Certifies φ j v[j - 1]!) .nobody
  pure (le 4 t.d.bytes.length ++ t.d.bytes ++ t.view ++ t.pub ++ v.flatten)
/-- The message b at the place of party j passes the tests of the board that name nobody. In round 3 this is the length alone, since
(V6) is the receiver's, and in round 1 an entry of another run on this description passes. -/
def Takes (j : ℕ) (b : Bytes) : Prop := j ∈ Icc 1 t.d.ρ.T ∧ if 4 < t.round then t.Certifies φ j b else
  ∃ l ∈ t.parts j b, t.Passes φ j (l[0]!.take (t.entryLen j)) (l[0]!.drop (t.entryLen j))
end Board

/-! ## A party's run -/
/-- run and role are those of the specification, dz is the seed of the key of ML-KEM, lower and upper hold the pair keys, kept is
the number of the draw that passed, and mine is the last entry with its signature. -/
structure Run where (t : Board) (seed : Bytes) (i : ℕ) (run role dz lower upper : Bytes) (kept : ℕ) (mine : Bytes)
/-- A run whose draw r of the piece passed line 1 of the key check. -/
structure Search where (u : Run) (r : ℕ) (x : ℕ → ℤ)
/-- What follows a reply: a message, the sample of the key check, or the certification with the counts at zero on disk. -/
inductive Next | round (u : Run) (message : Bytes) | check (s : Search) | certified (held : Option Held) (message : Bytes)
/-- The hits at each level among the samples from start on and below stop, under a label, with the row under which they were
counted. -/
structure Tally where (ρ : Row) (label : Bytes) (start stop : ℕ) (hits : ℕ → ℕ)
def pairSecret (key view : Bytes) (i j : ℕ) (ct : Bytes) : Bytes := φ.HK "pair" [key, view, le 2 i, le 2 j, ct]
def tag (ps : Bytes) : Bytes := φ.HK "tag" [ps, []]
def pairKey (ps : Bytes) : Bytes := φ.HR "dkg/pairkey" [φ.HK "give" [ps]] 32
namespace Run
variable (u : Run)
def draw (title : String) (more : List Bytes) (size : ℕ) : Bytes := φ.HK "draw" ([u.run, u.t.view, ascii title] ++ more) size
def deal (title : String) (x : Bytes) (size := 32) : Bytes := φ.HR "dkg/draw" [u.role, ascii title, x] size
def above : List ℕ := List.range' (u.i + 1) (u.t.d.ρ.T - u.i)
def U : Bytes := others u.t.d.ρ.T u.i
def key : Bytes := pieceKey φ (u.deal φ "seed" u.U) u.t.sid u.U
def start (seed description fresh : Bytes) (early : ℕ) : Except Why (Run × Bytes) := do
  let d ← describe description; let i ← d.partyOf φ seed
  need (∀ start stop, d.way = .clock start stop → start ≤ early ∧ early ≤ stop) .refused
  need (fresh ≠ List.replicate 32 0 ∧ fresh ≠ seed) .refused
  let u : Run := ⟨.start φ d, seed, i, φ.HK "run" [seed, d.pid φ, fresh], [], List.replicate 64 0, [], [], 0, []⟩
  let u := { u with role := u.draw φ "role" [] 64 }
  let entry := u.draw φ "nonce" [] 32 ++ u.t.coinDigest φ i (u.deal φ "coin" [0, 0]) ++ u.above.flatMap (u.t.dealDigest φ i)
  pure ({ u with mine := entry }, entry)
/-- The tests on a reply: (V2), (V6) in round 3, and those of the board. -/
def take (b : Bytes) : Except Why Run := do
  let T := u.t.d.ρ.T; let below := if u.t.round = 3 then u.i - 1 else 0
  let parts ← must .nobody (split ((List.range' 1 T).map u.t.listedLen ++ List.replicate below 1568) b)
  need (parts[u.i - 1]! = u.mine) .nobody
  let ps (j : ℕ) := let ct := parts[T + j - 1]!; pairSecret φ (φ.dec u.dz ct) u.t.views[2]! j u.i ct
  need (∀ j ∈ Icc 1 below, part parts[j - 1]! (64 * (u.i - j - 1)) 64 = tag φ (ps j)) .nobody
  let lower := if u.t.round = 3 then (List.range' 1 below).flatMap fun j => pairKey φ (ps j) else u.lower
  pure { u with t := ← u.t.close φ (parts.take T), lower := lower }
def second : Except Why Next := do
  let dz := u.draw φ "kem" [] 64; let entry := φ.ek dz ++ u.deal φ "coin" [0, 0]
  let mine := entry ++ (← identitySign φ u.seed "round" (u.t.signed φ u.i entry) (u.draw φ "sig" [] 32))
  pure (.round { u with dz := dz, mine := mine } mine)
/-- (V5) The first draw from number r on that fails, which ends the run, or passes line 1 of the key check. -/
def search (r : ℕ) : Except Why Next := do
  let x := piece φ u.t.d.ρ (u.key φ) u.t.sid u.U
  let r ← must .nobody ((List.range' r (64 - r)).find? fun r => ∀ y ∈ x r, u.t.d.ρ.Short y)
  pure (.check ⟨u, r, ← must .nobody (x r)⟩)
def opening : Bytes := u.deal φ "opening" u.t.views[2]! 48
def third (r : ℕ) (x : ℕ → ℤ) : Except Why Next := do
  let sent (j : ℕ) := let ek := (u.t.entry 2 j).take 1568; φ.enc ek (u.draw φ "m" [le 2 j, ek] 32)
  let ps (j : ℕ) := pairSecret φ (sent j).2 u.t.views[2]! u.i j (sent j).1
  let hidden := xorBytes (u.t.imagePad φ u.i (u.opening φ)) (List.replicate 64 0 ++ packQ (image (← matrix u.t.rho) x))
  let mine := u.above.flatMap (tag φ <| ps ·) ++ keyId φ (ownKey φ (u.deal φ "root" [0, 0])) u.t.sid u.i u.i ++
    u.above.flatMap (fun j => keyId φ (pairKey φ (ps j)) u.t.sid u.i j) ++ hidden
  pure (.round { u with upper := u.above.flatMap (pairKey φ <| ps ·), kept := r, mine := mine } (mine ++ u.above.flatMap (sent · |>.1)))
def certify : Except Why Next := do
  let g ← u.t.d.group φ u.t.view u.t.pub
  let box := closeBox φ u.seed g.gid u.i (u.deal φ "root" [0, 0] ++ u.lower ++ u.upper ++ u.deal φ "seed" u.U ++ le 1 u.kept)
  let _ ← load φ g u.i (← openBox φ u.seed g.gid u.i box)
  let sig ← identitySign φ u.seed "certify" (certified φ g.gid u.i box) (u.draw φ "sig" [] 32)
  pure (.certified (if g.way = .disk then some ((Counts.zero g.gid u.i g.ρ .disk).hold φ []).1 else none) (box ++ sig))
def reply (b : Bytes) : Except Why Next := do
  let u ← u.take φ b
  match u.t.round with
  | 2 => u.second φ
  | 3 => u.search φ 0
  | 4 => pure (.round { u with mine := u.opening φ } (u.opening φ))
  | _ => u.certify φ
end Run
namespace Search
variable (s : Search)
def label : Bytes := φ.HR "check" [s.u.t.sid, s.u.U, le 1 s.r]
def part (start stop : ℕ) : Tally := let ρ := s.u.t.d.ρ; let stop := min stop ρ.nc; let start := min start stop
  ⟨ρ, s.label φ, start, stop, hits φ ρ s.x (s.u.key φ) (s.label φ) start stop⟩
/-- The tallies bear the label and, in their order, cover the samples from a on and below nc once each. -/
def Tiles : ℕ → List Tally → Prop
  | a, [] => a = s.u.t.d.ρ.nc
  | a, x :: l => x.label = s.label φ ∧ x.start = a ∧ a ≤ x.stop ∧ Tiles x.stop l
/-- Line 7 of the key check, then round 3 or the next draw. -/
def finish (l : List Tally) : Except Why Next := do
  let ρ := s.u.t.d.ρ; need (s.Tiles φ 0 l) .refused
  if ∀ z < ρ.counts.length, (l.map (·.hits z)).sum ≤ ρ.counts[z]! then s.u.third φ s.r s.x else s.u.search φ (s.r + 1)
end Search
end Refine.RimeCapped
