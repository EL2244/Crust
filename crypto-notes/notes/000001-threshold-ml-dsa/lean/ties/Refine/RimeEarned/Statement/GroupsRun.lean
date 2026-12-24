import Refine.RimeEarned.Statement.GroupsDeal
/-! # The five rounds on small groups (section 7, on version 3 in section 4 of specs/glaze-keygen.md)

A run keeps its name and its lasting seed to the end, where the code erases the name and the seed of ML-KEM early and keeps
roots, sums and the hedge. This file has no guard and no second draw, so the claims on the code say that these tests pass. Guards
shows the guard on other values. -/
noncomputable section
namespace Refine.RimeEarned.Groups
open Classical Finset Rust Fips204 RimeCapped
open Rime (ascii xorBytes)

/-! ## Dealers, points and lengths -/
/-- The member of rank x mod h deals the seed of the set at index x. -/
def dealer (ρ : Row) (H : ℕ) : ℕ := (members H)[(ordered (all ρ.N) ρ.h).idxOf H % ρ.h]!
/-- The sets whose seeds i deals and j holds, in order. -/
def handed (ρ : Row) (i j : ℕ) : List ℕ := (ordered (all ρ.N) ρ.h).filter fun H => dealer ρ H = i ∧ H.testBit j
/-- j derives from i. -/
def Derives (ρ : Row) (i j : ℕ) : Prop := (j + ρ.N - i) % ρ.N < ρ.T
/-- Try number t: the low e bits of 3 bytes. -/
def tried (f : ℕ → Fin 256) (e t : ℕ) : ℕ := number [f (3 * t), f (3 * t + 1), f (3 * t + 2)] % 2 ^ e
/-- Value number p among the tries below the bound, and a stream that holds n such tries. -/
def kept (f : ℕ → Fin 256) (e bound p : ℕ) : ℤ := tried f e (Nat.nth (tried f e · < bound) p)
def Rich (f : ℕ → Fin 256) (e bound n : ℕ) : Prop := ∃ t, n ≤ Nat.count (tried f e · < bound) t
/-- The value at x of the polynomial of least degree with the value v u at each listed place u. -/
def across (places : List ℕ) (v : ℕ → ZMod prime) (x : ℕ) : ZMod prime := (places.map fun u =>
  ((places.filter (· ≠ u)).map fun w : ℕ => ((x : ZMod prime) - w) * ((u : ZMod prime) - w)⁻¹).prod * v u).sum
/-- The parts of a hash on a name, sender, receiver and more, then a ciphertext and its shared key. -/
def linked (nm : Bytes) (i j : ℕ) (more : Bytes) (y : Bytes × Bytes) : List Bytes := [nm, le 2 i, le 2 j, more, y.1, y.2]
def commitment (sid : Bytes) (j : ℕ) (op : Bytes) : Bytes := first (Hk "commit" [sid, le 2 j, op]) 64
def toss (sid coins : Bytes) : Bytes := first (Hk "toss" [sid, coins]) 96
namespace Description
variable (d : Description)
def coin (j : ℕ) (x : Bytes) : Bytes := first (Hk "coin" [d.did, le 2 j, x]) 64
def view (listed : Bytes) : Bytes := first (Hk "view" [d.did, listed]) 64
/-- The bytes of the value for all in round n, and of the part from i to j. -/
def common (n : ℕ) : ℕ := if n = 4 then 736 * d.ρ.k + 32 else if n = 5 then 4627 else 64
def width (n i j : ℕ) : ℕ := if i = j ∨ 4 ≤ n then 0 else if n = 1 then 1568 + 32 * (handed d.ρ i j).length + 32
  else if n = 2 ∨ Derives d.ρ i j then 32 else 640 * d.ρ.l + 32
/-- (G7) and the record of step 12. -/
def joined (sid rho salt listed b : Bytes) : Except Why Bytes := do
  let op (j : ℕ) := part b (d.common 4 * j) (d.common 4)
  need (b.length = d.common 4 * d.ρ.N) .malformed
  need (∀ j < d.ρ.N, commitment sid j (op j) = part listed (64 * j) 64 ∧ ∀ p < d.ρ.nP, unpacked 23 (op j) p < q) .nobody
  pure (d.did ++ sid ++ first (Hk "list" [sid, listed]) 64 ++ salt ++ rho ++
    packed 23 d.ρ.k fun p => (∑ j ∈ range d.ρ.N, unpacked 23 (op j) p) % q)
/-- The coordinator, after the values for all of the closed rounds: the values of this round, and the reply to each party. -/
def relay (seen v : List Bytes) : Except Why (Bytes × List Bytes) := do
  let n := seen.length + 1; let N := d.ρ.N
  need (v.length = N ∧ n ≤ 5) .refused
  need (∀ i < N, v[i]!.length = d.common n + ∑ j ∈ range N, d.width n i j) .malformed
  let all := v.flatMap (·.take (d.common n))
  pure (all, (List.range N).map fun j =>
    all ++ (List.range N).flatMap fun i => part v[i]! (d.common n + ∑ l ∈ range j, d.width n i l) (d.width n i j))
/-- The record with its name, from round 4 on. -/
def relayed (seen : List Bytes) : Except Why (Bytes × Bytes) := do
  need (4 ≤ seen.length) .refused
  let sid := d.view seen[0]!; let x := toss sid seen[1]!
  let b ← d.joined sid (x.take 32) (x.drop 32) seen[2]! seen[3]!
  pure (b, first (Hk "id" [b]) 64)
end Description

/-! ## A party's run -/
/-- d is the description, seed the lasting seed and run the name of this run. round is that of the last message, and k holds the
party with its seeds so far and with sid and the salt once they are known. sent holds the ciphertext and key for each other
party, own is cm or com, and listed is the last list of such values. Round 3 sets rho, opening, drawn and share. -/
structure Run where
  (d : Description) (seed run : Bytes) (round : ℕ) (k : Seeds) (sent : ℕ → Bytes × Bytes) (own listed rho opening drawn : Bytes)
  (share : ℕ → ZMod prime)
/-- The name of the key, the party, the string before its keyed tag and the signature. -/
structure Certified where (kid : Bytes) (i : ℕ) (string signature : Bytes)
namespace Run
variable (φ : Fns) (u : Run)
def draw (kind x size : ℕ) : Bytes := first (Hk "draw" [u.run, le 1 kind, le 4 x]) size
def others : List ℕ := (List.range u.d.ρ.N).erase u.k.i
def root (j : ℕ) : Bytes := u.k.root (2 ^ u.k.i ||| 2 ^ j)
/-- The part from j in a reply. -/
def piece (b : Bytes) (j : ℕ) : Bytes :=
  part b (64 * u.d.ρ.N + ∑ l ∈ range j, u.d.width u.round l u.k.i) (u.d.width u.round j u.k.i)
def sized (b : Bytes) : Except Why Unit := need (b.length = 64 * u.d.ρ.N + ∑ l ∈ range u.d.ρ.N, u.d.width u.round l u.k.i) .malformed
/-- The list at the head of a reply, if the own value stands at its place. -/
def list (b : Bytes) : Except Why Bytes := do
  u.sized b; need (part b (64 * u.k.i) 64 = u.own) .nobody; pure (b.take (64 * u.d.ρ.N))
def same (i j other : ℕ) (y : Bytes × Bytes) : Bytes := first (Hk "same" (linked u.k.sid i j [] y ++ [u.root other])) 32
/-- Round 1. -/
def start (seed description : Bytes) (count : ℕ) (fresh : Bytes) : Except Why (Run × Bytes) := do
  let d ← forRuns φ description; let i ← d.partyOf φ seed
  need (1 ≤ count ∧ count ≤ 2 ^ 20 ∧ fresh ≠ zeros 64 ∧ fresh ≠ seed) .refused
  let u : Run :=
    { d, seed, run := first (Hk "run" [seed, d.did, le 2 i, le 4 count, fresh]) 64, round := 1
      k := { ρ := d.ρ, sid := [], salt := [], i, own := [], shared := fun _ => [] }
      sent := fun _ => ([], []), own := [], listed := [], rho := [], opening := [], drawn := [], share := 0 }
  let cm := d.coin i (u.draw 0 0 64); let sent (j : ℕ) := φ.enc (d.kem j) (u.draw 2 j 32)
  let shared (H : ℕ) := if dealer d.ρ H = i then u.draw 1 ((holding d.ρ (2 ^ i)).idxOf H) 32 else zeros 32
  pure ({ u with k := { u.k with own := u.draw 6 0 32, shared }, sent, own := cm }, cm ++ u.others.flatMap fun j =>
    let y := linked d.did i j cm (sent j); let plain := (handed d.ρ i j).flatMap shared
    let box := xorBytes (first (Hk "pad" y) plain.length) plain
    (sent j).1 ++ box ++ first (Hk "tag" (y ++ [box])) 32)
/-- Round 2. -/
def compare (b : Bytes) : Except Why (Run × Bytes) := do
  let listed ← u.list b; let i := u.k.i
  let got (j : ℕ) := let ct := (u.piece b j).take 1568; (ct, φ.dec (kemSeed u.seed) ct)
  let box (j : ℕ) := part (u.piece b j) 1568 (32 * (handed u.d.ρ j i).length)
  let y (j : ℕ) := linked u.d.did j i (part listed (64 * j) 64) (got j)
  need (∀ j ∈ u.others, (u.piece b j).drop (1568 + (box j).length) = first (Hk "tag" (y j ++ [box j])) 32) .nobody
  let shared (H : ℕ) := let j := dealer u.d.ρ H; if j = i then u.k.shared H else
    part (xorBytes (first (Hk "pad" (y j)) (box j).length) (box j)) (32 * (handed u.d.ρ j i).idxOf H) 32
  let u := { u with listed, k := { u.k with shared, sid := u.d.view listed } }
  pure (u, u.draw 0 0 64 ++ u.others.flatMap fun j => u.same i j j (got j))
/-- The streams of P from one end of the pair with the other party to the other end, and of the mask of this pair. -/
def pointFlow (i j other : ℕ) : ℕ → Fin 256 :=
  Hk (if Derives u.d.ρ i j then "point" else "cover") [u.k.salt, le 2 i, le 2 j, u.root other]
def maskFlow (j : ℕ) : ℕ → Fin 256 := Hk "mask" [u.k.salt, le 8 (2 ^ u.k.i ||| 2 ^ j), u.root j]
def point (i j other : ℕ) : ℕ → ℤ := kept (u.pointFlow i j other) 20 prime
def agree (i j other : ℕ) (e : Bytes) : Bytes := first (Hk "agree" [u.k.salt, le 2 i, le 2 j, u.root other,
  words u.d.ρ ((u.k.sum other).getD 0), packed 20 u.d.ρ.l (u.point i j other), e]) 32
/-- The run after step 6, on the coins at the head of a reply. -/
def tossed (b : Bytes) : Run := let x := toss u.k.sid (b.take (64 * u.d.ρ.N))
  { u with rho := x.take 32, k := { u.k with salt := x.drop 32 } }
/-- The streams of points, covers and masks hold enough values in range. -/
def Ends : Prop := ∀ j ∈ u.others, Rich (u.pointFlow u.k.i j j) 20 prime (256 * u.d.ρ.l) ∧
  Rich (u.pointFlow j u.k.i j) 20 prime (256 * u.d.ρ.l) ∧ Rich (u.maskFlow j) 23 q (256 * u.d.ρ.k)
/-- f_i at x, for the part a. -/
def poly (a : ℕ → ℤ) (x p : ℕ) : ZMod prime := across (0 :: (u.others.filter (Derives u.d.ρ u.k.i)).map (· + 1))
  (fun w => if w = 0 then (a p : ZMod prime) else u.point u.k.i (w - 1) (w - 1) p) x
/-- The tests of round 3 on the reply. -/
def tests (b : Bytes) : Except Why Unit := do
  u.sized b
  need ((∀ l < u.d.ρ.N, u.d.coin l (part b (64 * l) 64) = part u.listed (64 * l) 64) ∧
    ∀ j ∈ u.others, u.piece b j = u.same j u.k.i j (u.sent j)) .nobody
/-- Round 3. A failed draw is a fault. -/
def commit (b : Bytes) : Except Why (Run × Bytes) := do
  let i := u.k.i; let ρ := u.d.ρ
  u.tests b
  let u := u.tossed b
  let a ← must .fault (u.k.part (u.draw 5 0 64)); let drawn ← must .fault u.k.drawn
  need (∀ j ∈ u.others, (u.k.sum j).isSome) .fault
  let e (j : ℕ) := if Derives ρ i j then [] else packed 20 ρ.l fun p => (u.poly a (j + 1) p + u.point i j j p).val
  let t ← image ρ u.rho a
  let opening := packed 23 ρ.k (fun p => (t p + (u.others.map fun j =>
    (if i < j then 1 else -1) * kept (u.maskFlow j) 23 q p).sum) % q) ++ u.draw 3 0 32
  let share (p : ℕ) := u.poly a (i + 1) p + ((u.others.filter (Derives ρ · i)).map fun j => (u.point j i j p : ZMod prime)).sum
  let com := commitment u.k.sid i opening
  pure ({ u with opening, drawn, share, own := com }, com ++ u.others.flatMap fun j => e j ++ u.agree i j j (e j))
/-- Round 4. -/
def «open» (b : Bytes) : Except Why (Run × Bytes) := do
  let listed ← u.list b; let i := u.k.i
  let e (j : ℕ) := (u.piece b j).take (u.d.width 3 j i - 32)
  need (∀ j ∈ u.others, (u.piece b j).drop (e j).length = u.agree j i j (e j) ∧
    (¬ Derives u.d.ρ j i → ∀ p < 256 * u.d.ρ.l, unpacked 20 (e j) p < prime)) .nobody
  let share (p : ℕ) := u.share p +
    ((u.others.filter (¬ Derives u.d.ρ · i)).map fun j => (unpacked 20 (e j) p - u.point j i j p : ZMod prime)).sum
  pure ({ u with listed, share }, u.opening)
/-- Round 5. -/
def certify (b : Bytes) : Except Why Certified := do
  let record ← u.d.joined u.k.sid u.rho u.k.salt u.listed b
  let kid := first (Hk "id" [record]) 64; let i := u.k.i
  let body := (← u.d.inner record).write u.k (fun j => first (Hk "pair" [kid, le 8 (2 ^ i ||| 2 ^ j), u.root j]) 32)
    (fun p => (u.share p).val) u.drawn
  let sig ← must .nobody (φ.sign (identitySeed u.seed) (ascii "glaze/certify") (kid ++ le 2 i) (u.draw 4 0 32))
  pure ⟨kid, i, le 2 i ++ record ++ body ++ first (Hk "store" [kid, le 2 i, body]) 32, sig⟩
def reply (b : Bytes) : Except Why (Run × Bytes ⊕ Certified) :=
  if u.round = 4 then .inr <$> u.certify φ b else (fun y => .inl ({ y.1 with round := u.round + 1 }, y.2)) <$>
    if u.round = 1 then u.compare φ b else if u.round = 2 then u.commit b else u.open b
end Run
/-- The string of step 13, under a host key that is not zero. -/
def Certified.filed (φ : Fns) (c : Certified) (host : Bytes) : Except Why Bytes := do
  need (host ≠ zeros 32) .refused; pure (keyed φ host 1 c.string)
end Refine.RimeEarned.Groups
