import Refine.FrazilLarge.Statement.Commit
import Rust.FrazilLarge.Funs.Dealer
/-! # Keys from a dealer

The last paragraph of section 1 and the stored key of section 7 in specs/frazil-large.md. The dealer has no value if its stream holds too
few good strings. Profiles with few signers are taken here. No claim says that a holder takes the string of a dealer. -/
noncomputable section
namespace Refine.FrazilLarge
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_large Refine.SeedEngine Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.key (Group Vectors)
open large_engine.base (Ring)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (ml65 real expandA)
open Refine.Mldsa (used matrixOf read)

/-- n planes in turn. -/
def drawPlanes (ρ : Ring) (bits count n : ℕ) (s : Source) : Option (List (List ℕ) × Source) :=
  (List.range n).foldlM (init := ([], s)) fun x _ => (drawPlane ρ bits count x.2).map fun y => (x.1 ++ [y.1], y.2)
/-- The points of all holders: drawn for the first f, and for the others on the polynomials through these and the slots g. -/
def shared (ρ : Ring) (p : Profile) (g : Grid) (s : Source) : Option (List Grid × Source) :=
  let (w, f, n) := (coords ρ, p.terms.f.val, p.terms.n.val)
  (drawPlanes ρ (bitsOf ρ) g.count (f * w) s).map fun x =>
    let own := Grid.ofLists g.count x.1
    let rest := (interp ρ ((List.range (g.planes / w)).map (slotAt ρ) ++ (List.range f).map (pointAt p.terms ρ))
      ((List.range' f (n - f)).map (pointAt p.terms ρ))).times ⟨g.planes + f * w, g.count, fun c => if c < g.planes then g.val c else own.val (c - g.planes)⟩
    ((List.range n).map fun j => if j < f then own.rows (j * w) w else rest.rows ((j - f) * w) w, x.2)
/-- n values 4 - b, each from the low half b of the next byte in which it lies under 9. -/
def smalls (t : Tape) : ℕ → ℕ → Option (List ℤ × ℕ)
  | 0, i => some ([], i)
  | n + 1, i => if h : ∃ k, (t (i + k)).val % 16 < 9 then
      (smalls t n (i + Nat.find h + 1)).map fun x => ((4 - ((t (i + Nat.find h)).val % 16 : ℕ)) :: x.1, x.2) else none
/-- Γ_i, and the key test. -/
def gammaAt (s : ℕ → ℤ) (i : ℕ) : ℤ := ∑ a ∈ Finset.range 2816,
  (if a % 256 + i < 256 then 1 else -1) * (if a < 1280 then 1 else 12) * s a * s (a - a % 256 + (a % 256 + i) % 256)
def Passes (s : ℕ → ℤ) : Prop := gammaAt s 0 ≤ 138100 ∧ ∑ i ∈ Finset.Ico 1 128, gammaAt s i ^ 2 ≤ 1912958658
/-- The slots of the stored wires modulo 2^17 and modulo q. -/
def ringSlots (p : Profile) (s : ℕ → ℤ) : Grid := if p.absent then .ofPoints .Small 704 fun w => ∑ b ∈ Finset.range 4, laneIn .Small b * s (4 * w + b)
  else ⟨8 * p.terms.slots.val, 2816, fun c i => if c % 8 = 0 then s i else 0⟩
def turnSlots (p : Profile) (s : ℕ → ℤ) : Grid := if p.absent then ⟨1, 1280, fun _ => s⟩ else ⟨p.terms.slots.val, 1280, fun c k =>
  if c < turnsOf p then (turned (s ·) (k / bundles p) (k % bundles p * turnsOf p + c)).val else 0⟩
/-- The coefficients of t = A s₁ + s₂. -/
def publicOf (ρ : Bytes) (s : ℕ → Fq) : List ℕ := List.ofFn fun i : Fin (6 * 256) =>
  ((Fips204.toMat (matrixOf ml65 real used ρ)).app (fun k => s k) i + s (1280 + i)).val
/-- **The strings** for all holders. -/
def dealt (p : Profile) (setup fresh : Bytes) : Try (List Bytes) := do
  let t := oracle "frazil-large/deal" (fresh ++ profileBytes p ++ setup)
  let x ← drawn (smalls t 2816 0)
  let s (i : ℕ) := x.1.getD i 0
  need (Passes s) .Test
  let ρ := read t x.2 32
  need (expandA ml65 real used ρ).isSome .Test
  let group := profileBytes p ++ setup ++ read t (x.2 + 32) 64 ++ ρ ++ pack 23 (publicOf ρ (s ·))
  let a ← drawn (shared .Small p (ringSlots p s) (t, x.2 + 96))
  let b ← drawn (shared .Wide p ⟨8, 128, fun c i => if c = 0 then gammaAt s i else 0⟩ a.2)
  let c ← drawn (shared .Q p (turnSlots p s) b.2)
  pure ((a.1.zip (b.1.zip c.1)).mapIdx fun j y =>
    ended "frazil-large/string" (group ++ le 1 j ++ y.1.bytes .Small 17 ++ y.2.1.bytes .Wide 64 ++ y.2.2.bytes .Q 23))
/-- **The tests of a holder** on its string, in order, and then the group with its new kid and the vectors. -/
def received (p : Profile) (kems : List Bytes) (k : Keys) (dealer : Bytes) (stored : List Bytes) (b : Bytes) : Except Abort (Group × Vectors) := do
  let x := b.take (b.length - 64)
  test (4645 < b.length ∧ b = ended "frazil-large/string" x) .Malformed
  let g ← if h : ∃ g, FitGroup g ∧ groupBytes g = x.take 4581 then .ok h.choose
    else .error (if ∃ p, Listed p ∧ profileBytes p = x.take 5 then .Malformed else .Order)
  test (g.profile = p ∧ Serves k p ∧ g.setup = k.«name» ∧ Recorded k kems ∧ byteAt x 4581 = k.me.val) .Order
  let kid := digest "frazil-large/dealt" (dealer ++ x.take 4581)
  test (kid ∉ stored ∧ bytes g.tr.val ∉ stored) .Used
  if h : ∃ v, FitVectors p v ∧ vectorBytes v = x.drop 4582 then pure ({ g with kid := arr 64#usize (fix _ kid) }, h.choose) else .error .Malformed

/-- **The dealer.** -/
def Deals : Prop := Words64 → ∀ (p : Profile) terms (setup fresh : Digest), p.terms.f.val < 2 ^ 62 →
  Follows (fun r l => r.val.map (bytes ·.val.val) = l) (dealer.deal p terms setup fresh) do
    need (Listed p ∧ p.terms = terms) .Order
    need (bytes fresh.val ≠ zeros 64) .Malformed
    dealt p (bytes setup.val) (bytes fresh.val)
/-- **A holder** returns on all bytes, and its share is made on its keys. -/
def Receives : Prop := Words64 → ∀ p kems k (sender : Digest) (stored : Slice Digest) (b : Slice U8) (fresh : Array U8 32#usize), LargeEngine.Fit k →
  dealer.take (p, kems, k, sender) stored b fresh ⦃ r => Matches (fun sh x => IsNew x.1 k x.2 (bytes fresh.val) sh ∧ FitShare sh ∧ MadeOn sh k) r
    (received p (owned kems.val) k (bytes sender.val) (stored.val.map (bytes ·.val)) (bytes b.val)) ⦄

end Refine.FrazilLarge
