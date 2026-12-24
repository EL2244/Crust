import Refine.MoulinMajorityFull.Proof.Game.Field
import Moulin.Proof.Signer.Whole.Prep
import MoulinMajority.Model.Task
open Moulin Moulin.Proof.Nonce MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof MoulinMajority

structure Wv where (base len step listed : ℕ)
namespace Wv
def get (lists : List ℕ) (v : Wv) (i : ℕ) : ℕ := if v.listed = 0 then v.base + v.step * i else lists.getD (v.base + i) 0
def all (lists : List ℕ) (v : Wv) : List ℕ := (List.range v.len).map (v.get lists)
def run (first len : ℕ) : Wv := ⟨first, len, 1, 0⟩
def rep (w len : ℕ) : Wv := ⟨w, len, 0, 0⟩
def slice (v : Wv) (a b : ℕ) : Wv :=
  ⟨if v.listed ≠ 0 then v.base + a else v.base + v.step * a, b - a, v.step, v.listed⟩
def every (v : Wv) (s : ℕ) : Wv := ⟨v.base, (v.len + s - 1) / s, v.step * s, v.listed⟩
end Wv

inductive By | num (s : Fp) | shown (first : ℕ) | kept (s : Fp) (first : ℕ)
def By.one : By := .num 1
def By.lane (kept : List Fp) (ys : ℕ → Fp) : By → ℕ → Fp
  | .num s, _ => s
  | .shown f, i => ys (f + i)
  | .kept s f, i => s * kept.getD (f + i) 0
def By.reads : By → ℕ → Option ℕ
  | .shown f, n => if 0 < n then some (f + n - 1) else none
  | _, _ => none

inductive Mapping | slots | coefficients | mixer | oneHot
def Mapping.size : Mapping → ℕ | .slots | .coefficients => 256 | .mixer => 11264 | .oneHot => 128
def Mapping.whole (m : Mapping) : (ℕ → Fp) → ℕ → Fp
  | x, g => let n := m.size; let o := n * (g / n); let j := g % n
    match m with
    | .slots => slot (fun i => x (o + i)) 0 j
    | .coefficients => intt (fun k : Fin 256 => x (o + k)) (.ofNat 256 j)
    | .mixer => ∑ h : Fin 11264, (Hd (.ofNat _ j) h : Fp) * x (o + h)
    | .oneHot => ∑ s ∈ range 128 with s &&& j = j, (-1 : Fp) ^ pop (s ^^^ j) 7 * x (o + s)
def Mapping.apply (m : Mapping) (len : ℕ) (x : ℕ → Fp) (g : ℕ) : Fp :=
  if g < len - len % m.size then m.whole x g else x g

structure CW where (pairs : List (ℕ × ℕ)) (add : Option ℕ) (less : Bool) (mask : Option (Bool × ℕ))

structure Prog where
  (follows : Bool) (signs : ℕ) (dealt taken : Bool → ℕ) (wires : ℕ) (val : (ℕ → Fp) → ℕ → Fp) (wait : ℕ → Bool)
  (lists : List ℕ) (kept : List Fp) (claims : List CW) (landed : ℕ) (values : List Fp) (used : Finset ℕ)
namespace Prog
variable (m : Prog)
def count : ℕ := m.claims.length
def products : ℕ := (m.claims.map (·.pairs.length)).sum
def first (b : Bool) : ℕ := if b then m.dealt false else 0
def one : ℕ := m.dealt false + m.dealt true
def dealtVal (d : Bool → ℕ) (pts : Bool → ℕ → Fp) (w : ℕ) : Fp :=
  if w < d false then pts false w else if w < d false + d true then pts true (w - d false) else 1
def start (follows : Bool) (pts : Bool → ℕ → Fp) (signs : ℕ) (d : Bool → ℕ) : Prog :=
  ⟨follows, signs, d, fun b => if b then 0 else signs, d false + d true + 1, fun _ w => dealtVal d pts w, fun _ => false, [], [],
    (List.range signs).map fun k => ⟨[(k, k)], none, false, none⟩, 0, [], ∅⟩
def Waits (v : Wv) : Prop := ∃ i < v.len, m.wait (v.get m.lists i)
def take (b : Bool) (n : ℕ) : Wv × Prog :=
  (Wv.run (m.first b + m.taken b) n, { m with taken := Function.update m.taken b (m.taken b + n) })
def keep (x : List Fp) : ℕ × Prog := (m.kept.length, if m.follows then m else { m with kept := m.kept ++ x })
def list (l : List ℕ) : Wv × Prog := (⟨m.lists.length, l.length, 1, 1⟩, { m with lists := m.lists ++ l })
def concat (l : List Wv) : Wv × Prog := m.list (l.flatMap (·.all m.lists))
def node (len : ℕ) (f : (ℕ → Fp) → ℕ → Fp) (w : Bool) : Wv × Prog :=
  (Wv.run m.wires len, { m with
    wires := m.wires + len
    wait := fun x => if m.wires ≤ x ∧ x < m.wires + len then w else m.wait x
    val := fun ys x => if m.wires ≤ x ∧ x < m.wires + len then f ys (x - m.wires) else m.val ys x })
def sum (t : List (ℕ × Fp)) : ℕ × Prog :=
  let t := t.filter (·.2 ≠ 0)
  let r := m.node 1 (fun ys _ => (t.map fun z => z.2 * m.val ys z.1).sum) (t.any fun z => m.wait z.1)
  (r.1.base, r.2)
def lanes (l : List (Wv × By)) : Wv × Prog :=
  let n := (l.headD (⟨0, 0, 0, 0⟩, .one)).1.len
  m.node n (fun ys i => (l.map fun z => z.2.lane m.kept ys i * m.val ys (z.1.get m.lists i)).sum)
    (l.any fun z => (∃ e ∈ z.2.reads n, m.values.length ≤ e) ∨ decide (m.Waits z.1))
def combine (x : Wv) (a : Fp) (y : Wv) (b : Fp) : Wv × Prog := m.lanes [(x, .num a), (y, .num b)]
def map (x : Wv) (f : Mapping) : Wv × Prog :=
  m.node x.len (fun ys => f.apply x.len fun i => m.val ys (x.get m.lists i)) (decide (m.Waits x))
def claim (x y v : Wv) (len per : ℕ) (less : Bool) (mask : Option (Bool × ℕ)) : (ℕ × ℕ) × Prog :=
  let c := (List.range len).map fun k => (⟨(List.range per).map fun j => (x.get m.lists (per * k + j), y.get m.lists (per * k + j)),
    if v.len = 0 then none else some (v.get m.lists k), less, mask.map fun z => (z.1, z.2 + k)⟩ : CW)
  ((m.count, m.count + len), { m with claims := m.claims ++ c })
def shows (v : Wv) : (ℕ × ℕ) × Prog := m.claim ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ v v.len 0 false none
def showLess (x y : Wv) (v : Option Wv) (masks : Wv) (mk : Option (Bool × ℕ) := none) : (ℕ × ℕ) × Prog :=
  let per := if masks.len = 0 then 0 else x.len / masks.len
  let m := { m with used := m.used ∪ (Finset.range masks.len).image fun i => masks.get m.lists i }
  match v with
  | none => m.claim x y masks masks.len per true mk
  | some v => let c := m.combine v 1 masks (-1); c.2.claim x y c.1 masks.len per false mk
def unmasked (masks : Wv) (r : ℕ × ℕ) : Wv × Prog :=
  m.lanes [(masks, .one), (Wv.rep m.one masks.len, .shown r.1)]
def masked (b : Bool) (n : ℕ) (x y : Wv) (v : Option Wv) : (Wv × (ℕ × ℕ) × (ℕ × ℕ)) × Prog :=
  let t := m.take b n; let s := t.2.showLess x y v t.1 (some (b, m.taken b)); let u := s.2.unmasked t.1 s.1
  ((u.1, (t.2.taken b - n, t.2.taken b), s.1), u.2)
def times (x y : Wv) : Wv × Prog := let r := m.masked false x.len x y none; (r.1.1, r.2)
def tie (x : Wv) : (Wv × (ℕ × ℕ) × (ℕ × ℕ)) × Prog := m.masked true x.len ⟨0, 0, 1, 0⟩ ⟨0, 0, 1, 0⟩ (some x)
def added (ys : ℕ → Fp) (c : CW) : Fp := match c.add with | none => 0 | some w => if c.less then -m.val ys w else m.val ys w
def boarding (ys : ℕ → Fp) : List Fp :=
  (m.claims.drop m.landed).map fun c => (c.pairs.map fun p => m.val ys p.1 * m.val ys p.2).sum + m.added ys c
def waiting : ℕ := m.count - m.values.length
def land (s : List Fp) : Prog := { m with values := m.values ++ s, landed := m.claims.length, wait := fun _ => false }
def path (v : ℕ → Fp) (i : ℕ) : Fp := if i < m.values.length then m.values.getD i 0 else v (i - m.values.length)
end Prog
end Refine.MoulinMajorityFull

namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
namespace Prog
variable (m : Prog)
def SquaresOk : Prop := ∀ n < m.signs, m.values.getD n 0 ≠ 0 ∧ IsSquare (m.values.getD n 0)
def testSquares : Prog :=
  if m.follows then m else { m with kept := (List.range m.signs).map fun n => (sqrtLow (m.values.getD n 0))⁻¹ }
def seen (ys : ℕ → Fp) : List ((List (Fp × Fp) × Fp) × Fp) :=
  (m.claims.zip m.values).map fun z => ((z.1.pairs.map fun p => (m.val ys p.1, m.val ys p.2), m.added ys z.1), z.2)
def Closed : Prop := m.values.length = m.count ∧ m.taken = m.dealt
def weigh (ys : ℕ → Fp) (r : Kp) : (ℕ → Kp) × (ℕ → Fp) × Kp :=
  let p := m.claims.zipIdx.flatMap fun z => z.1.pairs.map (z.2, ·)
  (fun n => p[n]?.elim 0 fun z => m.val ys z.2.1 • r ^ (z.1 + 1), fun n => p[n]?.elim 0 fun z => m.val ys z.2.2,
    ((m.seen ys).zipIdx.map fun z => (z.1.2 - z.1.1.2) • r ^ (z.2 + 1)).sum)
end Prog
end Refine.MoulinMajorityFull

namespace Refine.MoulinMajorityFull
namespace Prog
variable (m : Prog)
def Made (v : Wv) : Prop := ∀ i < v.len, v.get m.lists i < m.wires
def Room : Prop := m.wires < 2 ^ 32 - 1 ∧ m.lists.length < 2 ^ 32 ∧ m.kept.length < 2 ^ 31
def PreTake (b : Bool) (n : ℕ) : Prop := m.taken b + n ≤ m.dealt b
def PreKeep (x : List Fp) : Prop := m.kept.length + x.length < 2 ^ 31
def PreList (l : List ℕ) : Prop := m.lists.length + l.length < 2 ^ 32
def PreNode (len : ℕ) : Prop := m.wires + len < 2 ^ 32 - 1
def PreSum (t : List (ℕ × Fp)) : Prop := m.PreNode 1 ∧ ∀ z ∈ t, z.1 < m.wires
def PreLanes (l : List (Wv × By)) : Prop := l ≠ [] ∧ m.PreNode (l.headD (⟨0, 0, 0, 0⟩, .one)).1.len ∧
  ∀ z ∈ l, z.1.len = (l.headD (⟨0, 0, 0, 0⟩, .one)).1.len ∧ m.Made z.1 ∧ ∀ e ∈ z.2.reads z.1.len, e < m.count
def PreMap (x : Wv) : Prop := m.PreNode x.len ∧ m.Made x
def PreClaim (x y v : Wv) : Prop := m.Made x ∧ m.Made y ∧ m.Made v ∧ ¬ m.Waits x ∧ ¬ m.Waits y ∧ ¬ m.Waits v
def PreShowLess (x y : Wv) (masks : Wv) : Prop :=
  x.len = y.len ∧ x.len = (if masks.len = 0 then 0 else x.len / masks.len) * masks.len ∧
  (∀ i < masks.len, masks.get m.lists i < m.one ∧ masks.get m.lists i ∉ m.used) ∧
  (∀ i < masks.len, ∀ j < masks.len, masks.get m.lists i = masks.get m.lists j → i = j)
def PreLand (s : List Fp) : Prop := m.values.length + s.length = m.count
end Prog
end Refine.MoulinMajorityFull
