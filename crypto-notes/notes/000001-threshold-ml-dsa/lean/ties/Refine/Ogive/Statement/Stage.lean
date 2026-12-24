import Refine.Ogive.Statement.Values
/-! # Three signers after the message (section 10)

Entry e of a vector of a stage is bit e of a word. A party's own values stand in the order led, held. -/
noncomputable section
namespace Refine.Ogive
open Classical Finset Common
open Rust (le number bytes)
open Fips204 (part)
open Refine.Mldsa (read)
open AllLive (shift)
variable (φ : Fns)

/-- The word whose bit k is f k, for k below n. -/
def wordOf (n : ℕ) (f : ℕ → Bool) : ℕ := ∑ k ∈ range n, if f k then 2 ^ k else 0
/-- The bits above k of a word. -/
def above (k w : ℕ) : ℕ := (w >>> (k + 1)) <<< (k + 1)
/-- Words(G, tag, ..)[m], on the digest d. -/
def Link.word (G : Link) (tag : String) (d : Bytes) (m : ℕ) : ℕ := number (read (G.flow φ tag [d]) (8 * m) 8)

/-- Claim(told, claimed, count), at place p. -/
def Stage.claim (ρ : Row) (p : ℕ) (x : Stage) (told : Bytes) (claimed count : ℕ) : Step Stage := do
  let s := x.places.length
  need (HoldsBits told (s * ρ.bits)) .malformed
  let o (g k : ℕ) : ℕ :=
    if g = p then (x.o[k]!).1 else if g = (p + 2) % 3 then (x.o[k]!).2 else field told (ρ.bits * k) ρ.bits
  let v (k : ℕ) := (o 0 k + o 1 k + o 2 k + ρ.lo) % ρ.G
  let led := wordOf count fun k => (x.kits[k]!).bits.1.testBit (v k)
  let held := wordOf count fun k => (x.kits[k]!).bits.2.testBit (v k)
  let pc (g : ℕ) := if g = p then led else if g = (p + 2) % 3 then held else led ^^^ held ^^^ claimed
  let os (g : ℕ) : Bytes := (List.range s).flatMap fun k => le 1 (o g k)
  pure { x with d := φ.H .three "claim" [x.d, os 0, os 1, os 2, le 2 count, le 8 claimed, le 8 (pc 0), le 8 (pc 1), le 8 (pc 2)] }

/-- (L4): the pieces of both own groups are true. -/
def Pool.TrueCoin (a : Pool) (d1 coin : Bytes) : Prop := ∀ m < 2,
  let G := (a.p + 2 * m) % 3
  xor (half φ a.links[m]! d1 a.places[G]!) (half φ a.links[m]! d1 a.places[(G + 1) % 3]!) = part coin (32 * G) 32

/-- Steps 4 to 6 of Score: the picks of the next n places, their kits from number kit on, the digest d and the own values o. The
kits below the counter were erased before. -/
def enter [Shake] (g : Group) (a : Pool) (l : Listing) (n kit : ℕ) : Pool × Listing :=
  let found := (List.range' l.done n).filterMap fun k => (l.pick φ g k).map (k, ·)
  let s := found.length
  let value (k m r : ℕ) : ℕ :=
    let x := (l.attempts[(found[k]!).1]!).drawn[m]!
    ((r + g.τ.row.count x.y (found[k]!).2.c a.shares[m]! x.noise) % g.τ.row.G).toNat
  ({ a with kits := a.kits.mapIdx fun m y => if a.counter ≤ m ∧ m < kit + s then ⟨(0, 0), (0, 0)⟩ else y, counter := kit + s },
   { l with
     done := l.done + n
     stage := { l.stage with
       d := φ.H .three "stage" [l.stage.d, le 2 n, le 2 kit, found.flatMap (·.2.ctilde)]
       places := found.map (·.1), picks := found.map (·.2), kits := upTo s fun k => a.kits[kit + k]!
       o := upTo s fun k => (value k 0 (a.kits[kit + k]!).mask.1, value k 1 (a.kits[kit + k]!).mask.2) } })

section
variable (G : Link) (d : Bytes)
/-- e_G[k], for the group of number group. -/
def hidden (group k : ℕ) : ℕ := above k (G.word φ "hide" d k) ||| if group = 0 then 2 ^ k else 0
/-- chi[k]: the bits above k of x[k], and at bit k the xor of the x[k'] for k' below k. -/
def cancelling (k : ℕ) : ℕ :=
  let x (k : ℕ) := above k (G.word φ "cancel" d k)
  x k ||| ((List.range k).foldl (· ^^^ x ·) 0 &&& 2 ^ k)
end
/-- Steps 7 to 10 of Score: the reply, on a stage whose first kit has the number kit. -/
def tables (ρ : Row) (a : Pool) (l : Listing) (kit : ℕ) : Bytes :=
  let x := l.stage; let s := x.places.length; let led := a.links[0]!; let held := a.links[1]!
  let veil (G : Link) (k : ℕ) := number (G.H φ "veil" [l.opened, le 2 x.places[k]!, le 2 (kit + k)] 1) % ρ.G
  let eta (k v : ℕ) := led.word φ "zero" x.d ((ρ.G + 1) * k + v) ^^^ held.word φ "zero" x.d ((ρ.G + 1) * k + v)
  let psi (G : Link) (k y : ℕ) := G.word φ "row" x.d (ρ.G * k + y)
  let row (k y : ℕ) :=
    let v := ((x.o[k]!).1 + (x.o[k]!).2 + y + ρ.lo) % ρ.G
    let e₀ := hidden φ led x.d a.p k; let e₁ := hidden φ held x.d ((a.p + 2) % 3) k
    (if (x.kits[k]!).bits.1.testBit v then e₀ ^^^ e₁ else 0) ^^^ (if (x.kits[k]!).bits.2.testBit v then e₀ else 0) ^^^ eta k v ^^^
      cancelling φ led x.d k ^^^ psi led k y
  let pad (k : ℕ) := psi held k (x.o[k]!).1 ^^^ eta k ρ.G
  bitString (((List.range s).flatMap fun k => lowBits ρ.bits (((x.o[k]!).1 + veil led k) % ρ.G)) ++
    ((List.range s).flatMap fun k => lowBits ρ.bits (veil held k)) ++
    (List.range s).flatMap fun k => (upTo ρ.G (row k) ++ [pad k]).flatMap fun w => lowBits (s - k) (w >>> k))

/-- Step 2 of Score: the test of the coin at the first stage, and a claim of misses at later ones. -/
def Listing.reopen (g : Group) (a : Pool) (l : Listing) (rest : Bytes) : Step Listing :=
  if l.last = .tested then do
    let x ← l.stage.claim φ g.τ.row a.p rest 0 l.stage.places.length
    pure { l with stage := x }
  else do
    need (rest.length = 96) .malformed
    need (a.TrueCoin φ l.d1 rest) .nobody
    let d2 := withCoin φ g l.d1 rest
    pure { l with opened := d2, coin := rest, stage := { l.stage with d := d2 } }

/-- key(owner, ..) under the pair key with party l. -/
def Signer.sealKey (s : Signer) (l owner : ℕ) (lb : Bytes) : Bytes := φ.F (s.key l) SEAL owner lb 32
/-- Steps 4 and 5 of Release, for place k of the stage. -/
def coded (a : Pool) (l : Listing) (k : ℕ) (lb : Bytes) : List ℕ :=
  let z (m : ℕ) := respond ((l.attempts[l.stage.places[k]!]!).drawn[m]!).y (shift (l.stage.picks[k]!).c a.shares[m]!) 699049
  let R := mask (φ.flow .three "blind" [a.common, lb])
  upTo 640 fun i =>
    if a.p = 0 then (subMod (((z 0)[i]! + (z 1)[i]!) % P) (z 1)[i + 640]! P + R[i]!) % P
    else if a.p = 1 then (subMod (((z 1)[i + 640]! + (z 0)[i + 640]!) % P) (z 0)[i]! P + R[i]!) % P
    else subMod (((z 1)[i]! + (z 0)[i + 640]!) % P) R[i]! P

namespace Keeper
variable (K : Keeper) (b : Bytes)
/-- Score(name || n || le(kit) || coin or told). -/
def score [Shake] : Keeper × Step Bytes := K.onList b fun K l => do
  let q ← K.pool l.pool
  let a := K.pools[q]!; let g := K.s.g
  need (19 ≤ b.length) .malformed
  let n := num b 16 1; let kit := num b 17 2
  need (g.τ.form = .three ∧ l.last ≠ .released) .refused
  let l ← l.reopen φ g a (b.drop 19)
  need (1 ≤ n ∧ l.done + n ≤ l.attempts.length ∧ a.counter ≤ kit ∧ kit + n ≤ a.kits.length) .refused
  let y := enter φ g a { l with stage := { l.stage with pb := asked φ l.stage.pb b } } n kit
  pure ({ K with pools := K.pools.set q y.1, lists := K.lists ++ [{ y.2 with last := .tested }] }, tables φ g.τ.row y.1 y.2 kit)
/-- Release(name || k || told). -/
def release : Keeper × Step Bytes := K.onList b fun K l => do
  let q ← K.pool l.pool
  let a := K.pools[q]!; let i := K.s.i
  need (17 ≤ b.length) .malformed
  let k := num b 16 1
  need (K.s.g.τ.form = .three ∧ l.last = .tested ∧ 1 ≤ k ∧ k ≤ l.stage.places.length) .refused
  let x ← l.stage.claim φ K.s.g.τ.row a.p (b.drop 17) (2 ^ (k - 1)) k
  let lb := φ.H .three "call" [x.d, le 2 k]
  let pb := asked φ x.pb b
  let others := partners .three a.p
  let sealed := xor (K.s.sealKey φ a.places[others[0]!]! i lb) (K.s.sealKey φ a.places[others[1]!]! i lb)
  let covered (p : ℕ) := xor (K.s.sealKey φ a.places[p]! a.places[p]! lb)
    ((a.links[if p = (a.p + 1) % 3 then 1 else 0]!).H φ "cover" [lb] 32)
  pure ({ K with lists := K.lists ++
      [{ l with last := .released, stage := { Stage.new pb with d := lb, sealed := sealed, called := x.places[k - 1]! } }] },
    pack 20 (plus P (coded φ a l (k - 1) lb) (sealing φ pb i sealed)) ++ others.flatMap covered)
/-- Reclaim(name || value). -/
def reclaim : Keeper × Step Unit := K.onList b fun K l => do
  need (b.length = 48) .malformed
  need (l.last = .released) .refused
  need (b.drop 16 = l.stage.sealed) .nobody
  pure ({ K with free := K.free ++ l.attempts.drop (l.stage.called + 1) }, ())
end Keeper

open Aeneas Aeneas.Std ogive in
/-- The three calls of a keeper on a list of three signers, on all requests. -/
structure StageClaims [ogive.Ext] (R : keeper.Keeper → Keeper → Prop) : Prop where
  score : ∀ x K (b : Slice U8), R x K → stage.Keeper.score x b ⦃ r x' => Moves R Same (K.score φ (bytes b.val)) r x' ⦄
  release : ∀ x K (b : Slice U8), R x K → stage.Keeper.release x b ⦃ r x' => Moves R Same (K.release φ (bytes b.val)) r x' ⦄
  reclaim : ∀ x K (b : Slice U8), R x K →
    stage.Keeper.reclaim x b ⦃ r x' => Moves R (fun _ _ => True) (K.reclaim (bytes b.val)) r x' ⦄
end Refine.Ogive
