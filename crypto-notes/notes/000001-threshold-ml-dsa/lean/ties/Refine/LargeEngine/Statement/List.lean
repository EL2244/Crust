import Refine.LargeEngine.Statement.Macs
import Rust.LargeEngineKeys.Funs.List
/-! # Lists of bare points

The paragraph on lists in section 4 of specs/large-engine.md. -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.keys (Keys)
open seed_engine (Abort)
open Common (Bytes)
open large_engine.list (Part)

/-- The bytes of one holder's points of a part, of all parts, and of the points that are handed out. -/
def partBytes (p : Part) : ℕ := coords p.ring * ((p.count.val * bitsOf p.ring + 7) / 8)
def ownBytes (l : List Part) : ℕ := (l.map partBytes).sum
def handedBytes (l : List Part) : ℕ := (l.map fun p => (p.degree.val + 1) * partBytes p).sum
def PartsOk (l : List Part) : Prop := l.length ≤ 64 ∧ ∀ p ∈ l, p.count.val < 2 ^ 35 ∧ p.degree.val < 2 ^ 10
/-- From the points of the first d + 1 holders to the slots, and to the bytes of the points of each holder. -/
def openPart (t : Terms) (p : Part) (b : Bytes) : Except Abort (Vector × (ℕ → Bytes)) :=
  let (ρ, n, e) := (p.ring, t.n.val, p.degree.val + 1); let w := coords ρ
  if n < e + t.f.val then .error .Order else (orElse .Malformed (gridOf ρ (bitsOf ρ) (e * w) p.count.val b)).map fun known =>
    let rest := (interp ρ ((List.range e).map (pointAt t ρ))
      ((List.range' e (n - e)).map (pointAt t ρ) ++ (List.range t.slots.val).map (slotAt ρ))).times known
    (some (ρ, rest.rows ((n - e) * w) (t.slots.val * w)),
      fun j => (if j < e then known.rows (j * w) w else rest.rows ((j - e) * w) w).bytes ρ (bitsOf ρ))
/-- The same for all parts in turn. The first refusal counts. -/
def openParts (t : Terms) : List Part → Bytes → Except Abort (List Vector × (ℕ → Bytes))
  | [], _ => .ok ([], fun _ => [])
  | p :: l, b => do
    let len := (p.degree.val + 1) * partBytes p
    let x ← openPart t p (b.take len)
    let y ← openParts t l (b.drop len)
    pure (x.1 :: y.1, fun j => x.2 j ++ y.2 j)
/-- The MAC under the name ν on the points of rank a toward rank b. -/
def listMac (k : Keys) (ν : Bytes) (a b : ℕ) (points : Bytes) : Bytes :=
  short (pairAt k (a + b - k.me.val)) "large-engine/list" (ν ++ ends k.terms a b ++ digest "large-engine/points" points)
def listSent (k : Keys) (ν : Bytes) (own : List Vector) : Bytes :=
  let points := own.flatMap Vector.bytes
  points ++ (others k.terms.n.val k.me.val).flatMap fun v => listMac k ν k.me.val v points
/-- The slots of each part, if the own points stand and the sum holds. -/
def listTaken (k : Keys) (ν : Bytes) (l : List Part) (own : List Vector) (reply : Bytes) : Except Abort (List Vector) :=
  if reply.length ≠ handedBytes l + 32 then .error .Malformed else (openParts k.terms l (reply.take (handedBytes l))).bind fun x =>
    if own.flatMap Vector.bytes = x.2 k.me.val ∧
      reply.drop (handedBytes l) = xorAll ((others k.terms.n.val k.me.val).map fun j => listMac k ν j k.me.val (x.2 j))
    then .ok x.1 else .error .Test
/-- The points of the first holders, part by part. -/
def handed (n : ℕ) (l : List Part) (m : List Bytes) : Bytes := l.zipIdx.flatMap fun p =>
  (List.range (min n (p.1.degree.val + 1))).flatMap fun j => ((m.getD j []).drop (ownBytes (l.take p.2))).take (partBytes p.1)
/-- The replies, and the slots. -/
def listRelayed (t : Terms) (l : List Part) (m : List Bytes) : Except Abort (List Bytes × List Vector) :=
  if m.length = t.n.val ∧ ∀ x ∈ m, x.length = ownBytes l + 32 * (t.n.val - 1) then
    (openParts t l (handed t.n.val l m)).map fun x =>
      ((List.range t.n.val).map fun v => handed t.n.val l m ++ sumToward m (ownBytes l) v, x.1)
  else .error .Malformed

/-- **Lists.** take returns on all replies, and relay on all messages. relay refuses terms that are not valid. -/
def OnLists : Prop := Words64 →
  (∀ (x : base.Data) v (out : alloc.vec.Vec U8), IsData x v → Light [v] → out.val.length < 2 ^ 59 →
    list.put x out ⦃ r => bytes r.val = bytes out.val ++ v.bytes ⦄) ∧
  (∀ t (l : Slice Part), Valid t → PartsOk l.val →
    list.bytes t l ⦃ a b => a.val = ownBytes l.val + 32 * (t.n.val - 1) ∧ b.val = handedBytes l.val + 32 ⦄ ∧
    ∀ m : Slice (alloc.vec.Vec U8), list.relay t l m ⦃ r =>
      Matches (fun a b => owned a.1.val = b.1 ∧ AreData a.2.val b.2) r (listRelayed t l.val (owned m.val)) ⦄) ∧
  (∀ (t : Terms) l m, t.base.val < 2 ^ 63 → ¬ Valid t → list.relay t l m = .ok (.Err .Order)) ∧
  ∀ k (ν : Digest) (own : Slice base.Data) v (w : U64), Fit k → AreData own.val v → Light v →
    list.send k ν own w ⦃ r => bytes r.val = listSent k (bytes ν.val) v ⦄ ∧ ∀ (l : Slice Part) (reply : Slice U8), PartsOk l.val →
      list.take k ν (l, own) reply w ⦃ r => Matches (fun a b => AreData a.val b) r (listTaken k (bytes ν.val) l.val v (bytes reply.val)) ⦄

end Refine.LargeEngine
