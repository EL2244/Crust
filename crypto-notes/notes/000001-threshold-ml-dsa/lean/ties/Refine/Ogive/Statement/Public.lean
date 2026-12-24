import Refine.Ogive.Statement.State
/-! # Values that parties and the coordinator both compute (sections 8 to 11) -/
noncomputable section
namespace Refine.Ogive
open Classical Finset Common
open Rust (le number fix)
open Fips204 (part)
open Refine.Mldsa (read)
variable (φ : Fns) (g : Group)

/-! ## Blocks -/
/-- hd. -/
def blockHead (pool : Bytes) (a K : ℕ) : Bytes := pool ++ le 2 a ++ le 1 K
/-- Step 3 of Commit, for the seed sd of party l: cm, and the pads unless they run out. -/
def commitment (pid : Bytes) (a K l : ℕ) (sd : Bytes) : Bytes × Option (List (List ℕ)) :=
  let X := φ.flow g.τ.form "commit" [g.gid, pid, le 2 a, le 2 K, le 2 l, sd]
  (read X 0 64, g.τ.row.pads X 64 K)
/-- ct. -/
def content (pid : Bytes) (S a K : ℕ) (cms sum : Bytes) : Bytes := φ.H g.τ.form "content" [g.gid, pid, le 2 S, le 2 a, le 2 K, cms, sum]
/-- The values of 2 K strings of Enc, one after the other. -/
def readSums (b : Bytes) (K : ℕ) : Step (List ℕ) := do
  need (b.length = 2 * K * g.τ.row.h) .malformed
  let x ← must .malformed ((List.range (2 * K)).mapM fun m => g.τ.row.dec (part b (g.τ.row.h * m) g.τ.row.h))
  pure x.flatten
/-- (B2) and step 12: the places are tested in order, each for its cm and then for its pads. A false seed is laid to the coordinator,
which runs this test before it relays. -/
def openedSums (pid : Bytes) (places : List ℕ) (a K : ℕ) (cms : Bytes) (sums : List ℕ) (sds : Bytes) : Step (List (Vec 6 Fq)) := do
  let pads ← (List.range places.length).mapM fun p => do
    let x := commitment φ g pid a K places[p]! (part sds (48 * p) 48)
    need (x.1 = part cms (64 * p) 64) .coordinator
    must .nobody x.2
  pure (upTo K fun j =>
    let y := addHalves g.τ.form g.τ.row.m fun p => (pads[p]!)[j]!
    g.τ.row.opened (minus g.τ.row.m (part sums (1536 * j) 1536) (y.1 ++ y.2)))

/-! ## Lists -/
/-- The decoder of a List request. -/
def readList (b : Bytes) : Step Asked := do
  need (22 ≤ b.length) .malformed
  let a := 22 + 16 * num b 21 1
  let pools := b.take 16 :: upTo (num b 21 1) fun n => part b (22 + 16 * n) 16
  let L := num b a 1
  let e := a + 1 + 3 * L
  need (1 ≤ L ∧ L ≤ 64 ∧ e + 1 + num b e 1 ≤ b.length ∧ ∀ k < L, num b (a + 1 + 3 * k) 1 < pools.length) .malformed
  pure ⟨num b 16 2, num b 18 2, part b (e + 1) (num b e 1), b.drop (e + 1 + num b e 1), b.take 16, num b 20 1,
    upTo L fun k => (pools[num b (a + 1 + 3 * k) 1]!, num b (a + 2 + 3 * k) 2)⟩
/-- d1, on the content ct of each place. -/
def listDigest (pid : Bytes) (x : Asked) (mu : Bytes) (cts : List Bytes) : Bytes :=
  φ.H g.τ.form "list" ([g.gid, pid, le 2 x.set, le 2 x.approvers, le 2 x.slots, mu] ++
    (x.attempts.zip cts).flatMap fun y => [le 2 y.1.2, y.2])
def half (G : Link) (d1 : Bytes) (l : ℕ) : Bytes := G.H φ "half" [d1, le 2 l] 32
def across (form : Form) (link d1 : Bytes) : Bytes := φ.H form "across" [link, d1] 32
/-- The digest of a list and its coin. -/
def withCoin (d1 coin : Bytes) : Bytes := φ.H g.τ.form "opened" [d1, coin]
/-- y+, the first 1,280 values that CoeffFromHalfByte accepts. -/
def lateShift (coin d1 : Bytes) (k : ℕ) : Option (Vec 5 ℤ) :=
  let b := φ.H g.τ.form "shift" [coin, d1, le 2 k] 1536
  let v := (upTo 3072 fun m => field b (4 * m) 4).filter (· < 9)
  if 1280 ≤ v.length then some fun p => 4 - (v[p.val]! : ℤ) else none
/-- Pick(k) for the opened sum w, with its shift. -/
def pick [Shake] (mu : Bytes) (w : Vec 6 Fq) (coin d1 : Bytes) (k : ℕ) : Option (Pick × Vec 5 ℤ) := do
  let y ← lateShift φ g coin d1 k
  let p ← g.steer mu (w + g.A.app (modq y))
  pure (p, y)
/-- The pick of place k of an open list. -/
def Listing.pick [Shake] (l : Listing) (k : ℕ) : Option Pick := (Ogive.pick φ g l.mu (l.attempts[k]!).w l.coin l.d1 k).map (·.1)

/-! ## Three signers -/
/-- The bits of a reply to Score on s places. -/
def Row.replyBits (ρ : Row) (s : ℕ) : ℕ := (ρ.G + 1) * s * (s + 1) / 2 + 2 * s * ρ.bits
/-- pb after a request, and the mask of the seal of party i. -/
def asked (pb request : Bytes) : Bytes := φ.H .three "asked" [pb, request]
def sealing (pb : Bytes) (i : ℕ) (sealed : Bytes) : List ℕ := mask (φ.flow .three "mask" [pb, le 2 i, sealed])

/-! ## Two pairs -/
variable (form : Form)
def chainKey (link d : Bytes) (k x : ℕ) : Bytes := φ.H form "key" [link, d, le 2 k, le 1 x] 32
def chainBegin (d : Bytes) (G : ℕ) (values : Bytes) : Bytes := φ.H form "begin" [d, le 2 G, values]
def chainNext (ch : Bytes) (flag : ℕ) (keys : Bytes) : Bytes := φ.H form "chain" [ch, le 1 flag, keys]
def bodyPad (ch : Bytes) (i : ℕ) (taken : Bytes) : Bytes := φ.H form "body" [ch, le 2 i, taken] 33
def showing (ch keys : Bytes) : Bytes := φ.H form "show" [ch, keys] 32
def slotPad (ch shown : Bytes) (i : ℕ) (taken : Bytes) : Bytes := φ.H form "slot" [ch, shown, le 2 i, taken] 1600
end Refine.Ogive
