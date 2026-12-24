import Refine.RimeEarned.Statement.Apart
import Refine.RimeEarned.Statement.Fixed
import Refine.RimeEarned.Statement.Pieces
import Refine.RimeEarned.Statement.GroupsDeal
/-! # The hash inputs of key generation, deals and the key check lie apart

The claims of Statement/Apart for the steps that make and load keys. They name the head or label and the parts of each input, and show that an input fixes them. They speak
of the text alone, hold for all functions and bound no chance. HW joins its parts with no lengths, so its claims take keys, digests and fresh bytes at the lengths that the
types of the crate give them. Runs on small groups, the framing of Hx and the host are outside. -/
noncomputable section
namespace Refine.RimeEarned.Keys
open Classical Rust Fips204 RimeCapped
open Rime (ascii xorBytes)

/-- The heads of HK and HR, the labels of H, and the labels of HW with the lengths of the parts before and after the one part of free length. -/
def heads : List String :=
  ["identity", "description", "run", "draw", "entry", "round", "view", "pair", "tag", "give", "group", "public", "mac", "box", "certify"].map ("rime/keygen/" ++ ·) ++
  ["rime/earned-65/", "rime/earned-87/"].flatMap fun s =>
    ["piece/key", "piece", "id", "root/key", "dkg/coin", "dkg/deal", "dkg/image", "dkg/rho", "dkg/pairkey", "dkg/draw", "check"].map (s ++ ·)
def tags : List String := ["echo", "wait", "low", "high", "view", "view2", "view3", "order", "pick", "tag", "mask", "draw", "token", "seeds", "file", "row", "rate", "fresh",
  "filed", "guard", "held", "paired", "mark", "part", "check", "own", "pair", "mac", "box", "drawn", "vector", "ask", "parcel", "parcel-pad", "link", "deal-bytes", "sealed"]
def shapes : List (String × List ℕ × List ℕ) :=
  [("piece", [32, 64], []), ("group-key", [8], []), ("noise", [32, 64], []), ("sub-seed", [64], []), ("sub-seed-64", [64], []), ("description", [], []),
   ("entry", [64, 64, 1, 2], []), ("key-identifier", [64, 64], [64]), ("group", [], []), ("salt", [64, 64], []), ("opening", [], []), ("view", [64, 1], []),
   ("run", [], [64, 32]), ("draw", [64], []), ("coin-commitment", [64, 2], [32]), ("pair", [64, 64, 2, 2], [32]), ("seal", [], [8]), ("seed-digest", [64, 64, 8], []),
   ("keygen-mask", [], [64]), ("contribution", [64, 64, 2], [])]
def pad (head : String) : Bytes := ascii head ++ List.replicate (64 - head.length) 0
def form (P : Params) : String := if P.k = 6 then "rime/earned-65/" else "rime/earned-87/"
def Fits (label : String) (parts : List Bytes) : Prop := ∃ s ∈ shapes.lookup label, parts.length = s.1.length + 1 + s.2.length ∧
  (parts.take s.1.length).map List.length = s.1 ∧ (parts.drop (s.1.length + 1)).map List.length = s.2
/-- The bytes x are HK, HR, H or HW of these parts, under a listed name. -/
def IsHK (φ : Fns) (x : Bytes) (tag : String) (parts : List Bytes) (size := 64) : Prop :=
  x = first (φ.shake (pad ("rime/keygen/" ++ tag) ++ framed parts)) size ∧ "rime/keygen/" ++ tag ∈ heads
def IsHR (φ : Fns) (P : Params) (x : Bytes) (tag : String) (parts : List Bytes) (size := 64) : Prop :=
  x = first (φ.shake (pad (form P ++ tag) ++ framed parts)) size ∧ form P ++ tag ∈ heads
def IsH (φ : Fns) (x : Bytes) (tag : String) (parts : List Bytes) (size := 64) : Prop := x = first (φ.labelled (label tag) (framed parts)) size ∧ tag ∈ tags
def Flows (φ : Fns) (x : ℕ → Fin 256) (tag : String) (parts : List Bytes) : Prop := x = φ.wide (ascii ("rime-wider/" ++ tag)) parts.flatten ∧ Fits tag parts
def IsHW (φ : Fns) (x : Bytes) (tag : String) (parts : List Bytes) (size := 64) : Prop := ∃ y, Flows φ y tag parts ∧ x = first y size

/-- **Inputs.** An input fixes its name and its parts, and the titles of draws differ. -/
def Parted : Prop := heads.Nodup ∧ (tags.map label).Nodup ∧ (shapes.map fun s => ascii ("rime-wider/" ++ s.1)).Nodup ∧
  (∀ s ∈ heads, ∀ s' ∈ heads, ∀ p p', Short p → Short p' → pad s ++ framed p = pad s' ++ framed p' → s = s' ∧ p = p') ∧
  (∀ l p p', Fits l p → Fits l p' → p.flatten = p'.flatten → p = p') ∧
  (["role", "nonce", "kem", "sig", "m"].map ascii).Nodup ∧ (["coin", "root", "seed", "opening"].map ascii).Nodup ∧
  let titles := ["kem-coins", "seed", "coin", "sig", "commit-fresh"]
  ∀ t ∈ titles, ∀ t' ∈ titles, ∀ n n', ascii t ++ le 8 n = ascii t' ++ le 8 n' → t = t' ∧ le 8 n = le 8 n'
/-- **The key check.** A sample reads the label of its check and its number, with the purposes 19 and 16 of F under the key of the check. -/
def Sampled : Prop := ∀ (φ : Fns) (ρ : Row) key lab s, ∃ lb, IsH φ lb "part" [lab, le 8 (s / 2 ^ 20)] ∧ sample φ ρ key lab s = do
  let c ← (List.range 256).findSome? fun r => (terms (ρ.P.tau - 1) (first (φ.F key 19 (256 * (s % 2 ^ 20) + r) lb) 136)).filter (Passes ρ)
  pure (c, ← sets ρ ((List.range 3).flatMap fun a => first (φ.F key 16 (3 * (s % 2 ^ 20) + a) lb) 136))
end Refine.RimeEarned.Keys
namespace Refine.RimeEarned.FixedSet
open Classical Rust Fips204 RimeCapped Keys
open Rime (ascii xorBytes)
/-- **A fixed set.** -/
def Apart : Prop := ∀ φ : Fns,
  (∀ d : Description, IsHK φ (d.pid φ) "description" [d.bytes]) ∧
  (∀ seed, ∃ y, IsHK φ y "identity" [seed] 32 ∧ (∀ vk, identityKey φ seed = .ok vk → vk = φ.identity y) ∧
    ∀ c msg rnd, identitySign φ seed c msg rnd = must .nobody (φ.sign y (ascii ("rime/keygen/" ++ c)) msg rnd)) ∧
  (∀ pid view pub, ∃ y, IsHK φ y "public" [pub] ∧ IsHK φ (keyName φ pid view pub) "group" [pid, view, y]) ∧ (∀ gid i box, IsHK φ (certified φ gid i box) "certify" [gid, le 2 i, box]) ∧
  (∀ seed gid i x, ∃ m y, IsHK φ m "mac" [seed, gid, le 2 i, x] ∧ IsHK φ y "box" [seed, m] x.length ∧ closeBox φ seed gid i x = xorBytes y x ++ m) ∧
  (∀ key view i j ct, IsHK φ (pairSecret φ key view i j ct) "pair" [key, view, le 2 i, le 2 j, ct]) ∧
  (∀ P ps, IsHK φ (tag φ ps) "tag" [ps, []] ∧ ∃ y, IsHK φ y "give" [ps] ∧ IsHR φ P (pairKey φ P ps) "dkg/pairkey" [y] 32) ∧
  (∀ P seed sid U, IsHR φ P (pieceKey φ P seed sid U) "piece/key" [seed, sid, U] 32) ∧ (∀ P root, ∃ y, IsHR φ P y "root/key" [root] ∧ ownKey φ P root = y.take 32) ∧
  (∀ (ρ : Row) key sid U r, ∃ y, IsHR φ ρ.P y "piece" [sid, U, le 1 r] ∧ piece φ ρ key sid U r = Sample ρ fun m => φ.F key 7 m y) ∧
  (∀ P key sid i l, ∃ y, IsHR φ P y "id" [sid] ∧ keyId φ P key sid i l = (first (φ.F key 1 (2 ^ 8 * min i l + 2 ^ 20 * max i l) y) 136).take 64) ∧
  (∀ t : Board, let P := t.d.ρ.P
    (∀ j c, IsHR φ P (t.coinDigest φ j c) "dkg/coin" [t.d.pid φ, le 2 j, c]) ∧ (∀ i j, IsHR φ P (t.dealDigest φ i j) "dkg/deal" [t.d.pid φ, le 2 i, le 2 j, []]) ∧
    (∀ j e, ∃ y, IsHK φ y "entry" [e] ∧ IsHK φ (t.signed φ j e) "round" [t.view, le 2 t.round, le 2 j, y]) ∧
    (∀ j op, IsHR φ P (t.imagePad φ j op) "dkg/image" [t.views[2]!, le 2 j, op] (64 + imageLen t.d.ρ)) ∧
    ∀ l t', t.close φ l = .ok t' → ∃ (all : List Bytes) (y : Bytes → Bytes) (v : Bytes), t'.entries = t.entries ++ [all] ∧ (∀ e, IsHK φ (y e) "entry" [e]) ∧
      IsHK φ v "view" [t.view, le 2 t.round, all.flatMap y, []] ∧ t'.views = t.views ++ [v] ∧
      (t.round = 2 → IsHR φ P (t'.rho ++ t'.sid) "dkg/rho" [t.view, all.flatMap (·.drop 1568)] 96)) ∧
  (∀ seed d fresh p, Run.start φ seed d fresh = .ok p → IsHK φ p.u.run "run" [seed, p.u.t.d.pid φ, fresh] ∧ p.u.role = p.u.draw φ "role" [] 64 ∧
    p.u.draw φ "nonce" [] 32 ++ p.u.t.coinDigest φ p.u.i (p.u.deal φ "coin" [0, 0]) <+: p.message) ∧
  (∀ u : Run, (∀ t more n, IsHK φ (u.draw φ t more n) "draw" ([u.run, u.t.view, ascii t] ++ more) n) ∧ (∀ t x n, IsHR φ u.t.d.ρ.P (u.deal φ t x n) "dkg/draw" [u.role, ascii t, x] n) ∧
    u.key φ = pieceKey φ u.t.d.ρ.P (u.deal φ "seed" u.U) u.t.sid u.U ∧ u.opening φ = u.deal φ "opening" u.t.views[2]! 48 ∧ IsH φ (u.mark φ) "mark" [u.first, le 1 u.t.round] ∧
    (∀ p, u.second φ = .ok (.round p) → p.u.dz = u.draw φ "kem" [] 64 ∧ let e := φ.ek p.u.dz ++ u.deal φ "coin" [0, 0]
      ∃ sig, identitySign φ u.seed "round" (u.t.signed φ u.i e) (u.draw φ "sig" [] 32) = .ok sig ∧ p.message = e ++ sig) ∧
    (∀ m b, u.certify φ = .ok (.certified m b) → ∃ gid, closeBox φ u.seed gid u.i (u.deal φ "root" [0, 0] ++ u.lower ++ u.upper ++ u.deal φ "seed" u.U ++ le 1 u.kept) <+: b) ∧
    ∀ r x p, u.third φ r x = .ok (.round p) → let sent (j : ℕ) := φ.enc ((u.t.entry 2 j).take 1568) (u.draw φ "m" [le 2 j, (u.t.entry 2 j).take 1568] 32)
      let ps (j : ℕ) := pairSecret φ (sent j).2 u.t.views[2]! u.i j (sent j).1
      p.u.upper = u.above.flatMap (pairKey φ u.t.d.ρ.P <| ps ·) ∧
      u.above.flatMap (tag φ <| ps ·) ++ keyId φ u.t.d.ρ.P (ownKey φ u.t.d.ρ.P (u.deal φ "root" [0, 0])) u.t.sid u.i u.i <+: p.u.mine) ∧
  ∀ s : Search, IsHR φ s.u.t.d.ρ.P (s.label φ) "check" [s.u.t.sid, s.u.U, le 1 s.r]
end Refine.RimeEarned.FixedSet
namespace Refine.RimeEarned.Pieces
open Classical Rust Fips204 RimeCapped Keys
open Rime (ascii xorBytes)
open RimeCappedAny (bitset whole)
/-- **Replicated pieces.** -/
def Apart : Prop := ∀ φ : Fns,
  (∀ (ρ : Row) seed salt m, seed.length = 32 → salt.length = 64 → ∃ x, Flows φ x "piece" [seed, salt, le 8 m] ∧ piece φ ρ seed salt m = ρ.gaussian ρ.gam x) ∧
  (∀ ρ seed G, IsHW φ (groupKey φ ρ seed G) "group-key" [le 8 (bitset G), common ρ seed G] 32) ∧
  (∀ (ρ : Row) seed salt n, salt.length = 64 → ∃ x, Flows φ x "noise" [groupKey φ ρ seed ρ.groups[n]!, salt, le 8 n] ∧ noise φ ρ seed salt n = ρ.gaussian (ρ.v ρ.groups[n]!.length) x) ∧
  (∀ ρ gid salt i seeds s, shares φ ρ gid salt i seeds = .ok s → IsH φ s.own "own" [gid, le 2 i, seeds] 32 ∧
    ∀ l, IsH φ (s.pair l) "pair" [gid, le 2 (min i l), le 2 (max i l), common ρ (fun m => part seeds (32 * (ρ.held i).idxOf m) 32) [i, l]] 32) ∧
  (∀ gid i, IsH φ (checkLabel φ gid i) "check" [gid, le 2 i]) ∧
  (∀ seed i (g : Group) view x, ∃ m y, IsH φ m "mac" [seed, le 2 i, g.did, g.gid, view, x] ∧ IsH φ y "box" [seed, m] x.length ∧ closeBox φ seed i g view x = xorBytes y x ++ m) ∧
  (∀ seed, seed.length = 64 → IsHW φ (identitySeed φ seed) "sub-seed" [seed, ascii "identity"] 32 ∧ IsHW φ (kemSeed φ seed) "sub-seed-64" [seed, ascii "kem"]) ∧
  (∀ d : Description, IsHW φ (d.did φ) "description" [d.bytes] ∧ (∀ under r j b, under.length = 64 → IsHW φ (d.signed φ under r j b) "entry" [d.did φ, under, le 1 r, le 2 j, b]) ∧
    (∀ view x, view.length = 64 → ∃ y, IsHW φ y "group" [x] ∧ IsHW φ (d.kid φ view x) "key-identifier" [d.did φ, view, part x 68 32, y]) ∧ ∀ x g, d.group φ x = .ok g → IsHW φ g.gid "group" [x]) ∧
  (∀ t : Board, ((t.view 1).length = 64 → IsHW φ (t.toss φ) "salt" [t.d.did φ, t.view 1, t.bodies[3]!.flatten] 96) ∧
    (∀ j b, (t.view 4).length = 64 → t.round = 7 → t.Passes φ j b → IsHW φ (t.body 5 j) "contribution" [t.d.did φ, t.view 4, le 2 j, b]) ∧
    ∀ b e t', (t.view (t.round - 1)).length = 64 → t.close φ b e = .ok t' → ∃ v, IsHW φ v "view" [t.view (t.round - 1), le 1 t.round, b] ∧ t'.views = t.views ++ [v]) ∧
  (∀ seed d fresh u m, fresh.length = 32 → Run.start φ seed d fresh = .ok (u, m) → IsHW φ u.run "run" [seed, u.t.d.did φ, fresh] ∧ u.seeds = u.draw φ "seed" ∧
    (∀ j, u.pair j = (φ.enc ((u.t.d.enrolment j).drop 2592) (u.draw φ "kem-coins" j)).2) ∧
    ∃ cts, IsHW φ u.pledge "coin-commitment" [u.t.d.did φ, le 2 u.i, cts, u.draw φ "coin" 0] ∧ u.mine = u.pledge ++ cts) ∧
  ∀ u : Run, u.run.length = 64 → (u.t.view 1).length = 64 → (∀ t n, IsHW φ (u.draw φ t n) "draw" [u.run, ascii t ++ le 8 n] 32) ∧
    (∀ l m x, ∃ y, IsHW φ y "seal" [u.pair l, le 8 m] 32 ∧ u.sealed φ l m x = xorBytes y x) ∧
    (∀ j, ∃ theirs, theirs = φ.dec (kemSeed φ u.seed) (part (u.t.body 1 j) (64 + 1568 * (u.t.d.parties.erase j).idxOf u.i) 1568) ∧ ((u.pair j).length = 32 → theirs.length = 32 →
      IsHW φ ((u.second φ).1.pair j) "pair" ([u.t.d.did φ, u.t.view 1, le 2 (min u.i j), le 2 (max u.i j)] ++ if u.i < j then [u.pair j, theirs] else [theirs, u.pair j]) 32)) ∧
    (∃ y : ℕ → Bytes, (∀ m, IsHW φ (y m) "seed-digest" [u.t.d.did φ, u.t.view 1, le 8 m, (u.third φ).1.seeds m]) ∧ (u.third φ).2 = u.held.flatMap y) ∧
    ∀ u' b, (u.t.view 4).length = 64 → u.fifth φ = .ok (u', b) → IsHW φ b "contribution" [u.t.d.did φ, u.t.view 4, le 2 u.i, u'.opening] ∧ ∃ (x : List (ℕ → ℤ)) (A : Matrix u.t.d.ρ.P) (mask : ℕ → Bytes),
      (u.held.filter u.Deals).mapM (fun m => piece φ u.t.d.ρ (u.seeds m) (u.t.salt φ) m) = some x ∧ matrix u.t.d.ρ (u.t.rho φ) = .ok A ∧ let σ (p : ℕ) := (x.map (whole · p)).sum
      (∀ j, IsHW φ (mask j) "keygen-mask" [u.pair j, u.t.salt φ] (2560 * u.t.d.ρ.k)) ∧ u'.opening = packed 23 u.t.d.ρ.k (fun p =>
        (entries (A.times σ) p + σ (256 * u.t.d.ρ.l + p) + (u.others.map fun j => (if u.i < j then 1 else -1) * (num (mask j) (10 * p) 10 : ℤ)).sum) % q) ++ u.draw φ "commit-fresh" 0
end Refine.RimeEarned.Pieces
namespace Refine.RimeEarned.Groups
open Classical Rust Fips204 RimeCapped Keys
open Rime (ascii xorBytes)
/-- **A deal on small groups.** The dealer's draws have the purposes 0 to 5 under a key that reads description, seed and fresh bytes. Links, parcels and pads read description and place. -/
def Apart : Prop := ∀ φ : Fns,
  (∀ (d : Description) i, (∀ ek, IsH φ (d.asked φ i ek) "ask" [d.did, le 2 i, ek]) ∧ (∀ ek y, IsH φ (d.signed φ i ek y) "parcel" [d.did, le 2 i, ek, y]) ∧
    ∀ ct ss n, IsH φ (d.pad φ i ct ss n) "parcel-pad" [d.did, le 2 i, ct, ss] n) ∧
  (∀ (d : Description) seed fresh, ∃ y, IsH φ y "deal-bytes" [d.did, seed, fresh] ∧ d.dealKey φ seed fresh = first (Hx "deal" [d.did, cd d.ρ, y]) 64) ∧
  (∀ key a G n, draw key a G n = first (Hx "deal-draw" [key, le 1 a, le 4 G]) n) ∧
  (∀ ρ key i, sidOf key ++ saltOf key ++ rhoOf key = draw key 0 0 160 ∧ (seeded ρ key i).own = draw key 1 (2 ^ i) 32 ∧ ∀ G, (seeded ρ key i).shared G = draw key 1 G 32) ∧
  (∀ seed d asks fresh u, Deal.start φ seed d asks fresh = .ok u → ∃ (d' : Description) (parts : List (ℕ → ℤ)), Deal.opens φ seed d asks fresh = .ok d' ∧ u.key = d'.dealKey φ seed fresh ∧
    (List.range d'.ρ.N).mapM (fun i => (seeded d'.ρ u.key i).part (draw u.key 3 (2 ^ i) 64)) = some parts ∧ u.share = shared d'.ρ u.key parts.sum) ∧
  (∀ (u : Deal) i x, let sent := φ.enc u.links[i]! (draw u.key 4 (2 ^ i) 32)
    let store := u.x.write (seeded u.x.d.ρ u.key i) (fun j => draw u.key 2 (2 ^ i ||| 2 ^ j) 32) (fun p => (u.share i p).val) x
    let y := sent.1 ++ u.x.bytes ++ xorBytes store (u.x.d.pad φ i sent.1 sent.2 store.length)
    u.parcel φ i x = (φ.sign (identitySeed u.seed) context (u.x.d.signed φ i u.links[i]! y) (draw u.key 5 (2 ^ i) 32)).map (y ++ ·)) ∧
  (∀ seed d fresh u m, Receiver.start φ seed d fresh = .ok (u, m) → ∃ y, IsH φ y "link" [u.d.did, le 2 u.i, seed, fresh] 96 ∧ u.dz = y.take 64) ∧
  ∀ host kind x, ∃ y, IsH φ y "sealed" [host, le 1 kind, x] 32 ∧ keyed φ host kind x = x ++ y
end Refine.RimeEarned.Groups
