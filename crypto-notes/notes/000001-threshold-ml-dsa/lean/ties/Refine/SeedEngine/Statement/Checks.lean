import Refine.SeedEngine.Statement.RingCheck
import Refine.SeedEngine.Statement.Sizes
/-! # The calls of the check, in all six rings -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Rust seed_engine _root_.SeedEngine Classical
open seed_engine.program hiding Ring Unit
open Refine.Mldsa (Gives read)

/-- A claim in K, in F, or in the ring over 2^n, P, p or the large prime, or claims by slot, on which the calls of this file give no value. -/
inductive Claimed
  | k (σ : Side K)
  | f (σ : Side F)
  | two (σ : (n : ℕ) × Wide.Side (Lam n))
  | six (σ : Side Six)
  | p26 (σ : Side P26)
  | large (σ : Side Large.Six)
  | slots (all : List Claimed)
def Claimed.all : Claimed → List Claimed
  | .slots all => all
  | _ => []
variable (P : Plan) (f : Folds) (x : Mem)
/-- The memory as the ring with n bits reads it. A point keeps its coordinates, and a value its number. -/
def seenOf (n : ℕ) : Wide.Seen (Lam n) where
  points w := if w < P.nodes.val.length then match (node P w).ring, x.points w with
    | .Z _, .two h l => l.map fun y => along (zetaL (deg P) n) (deg P) ((coordsZ (deg P) h y)[·]!)
    | .L _, v => v.ls n
    | _, _ => [] else []
  publics u := if u < P.publics.val.length then (x.publics u).ls n else []
def batch (t : Tape) (i : ℕ) : Option (Claimed × ℕ) := match f.ring with
  | .K => (Side.batch checkK P f x t i).map fun a => (.k a.1, a.2)
  | .L n => some (.two ⟨n.val, .batch P f (seenOf P x n.val) t i⟩, i + 32 * n.val * Wide.Side.weights P f)
  | .Six => (Side.batch checkSix P f x t i).map fun a => (.six a.1, a.2)
  | .P26 => (Side.batch checkP P f x t i).map fun a => (.p26 a.1, a.2)
  | .Large6 => (Side.batchWhole checkLarge P f x t i).map fun a => (.large a.1, a.2)
  | _ => (Side.batch checkF P f x t i).map fun a => (.f a.1, a.2)
def values (l : ℕ) : Claimed → Vec
  | .k σ => σ.values checkK f x l
  | .f σ => σ.values checkF f x l
  | .two σ => .two σ.1 (σ.2.values (seenOf P x σ.1) (blocks f l))
  | .six σ => σ.values checkSix f x l
  | .p26 σ => σ.values checkP f x l
  | .large σ => σ.values checkLarge f x l
  | .slots _ => .k []
def foldAt (l : ℕ) (t : Tape) (i : ℕ) : Claimed → Option (Option Claimed × ℕ)
  | .k σ => (σ.fold checkK P f x l t i).map fun a => (a.1.map .k, a.2)
  | .f σ => (σ.fold checkF P f x l t i).map fun a => (a.1.map .f, a.2)
  | .two ⟨n, σ⟩ => let z := (Wide.drawL n t 1 i).getD 0 0
    some (if Meets (nodeL n) z then none else
      some (.two ⟨n, σ.fold (seenOf P x n) (blocks f l) ((keptAt P x (nats f.levels.val)[l]!).ls n) z⟩), i + 32 * n)
  | .six σ => (σ.fold checkSix P f x l t i).map fun a => (a.1.map .six, a.2)
  | .p26 σ => (σ.fold checkP P f x l t i).map fun a => (a.1.map .p26, a.2)
  | .large σ => (σ.fold checkLarge P f x l t i).map fun a => (a.1.map .large, a.2)
  | .slots _ => some (none, i)
def left : Claimed → Vec
  | .k σ => σ.left checkK x
  | .f σ => σ.left checkF x
  | .two σ => .two σ.1 (σ.2.left (seenOf P x σ.1))
  | .six σ => σ.left checkSix x
  | .p26 σ => σ.left checkP x
  | .large σ => σ.left checkLarge x
  | .slots _ => .k []
def tested : Claimed → Vec
  | .k σ => σ.tested checkK P f x
  | .f σ => σ.tested checkF P f x
  | .two σ => .two σ.1 (σ.2.tested P f (seenOf P x σ.1))
  | .six σ => σ.tested checkSix P f x
  | .p26 σ => σ.tested checkP P f x
  | .large σ => σ.tested checkLarge P f x
  | .slots _ => .k []
/-- The number of these values. -/
def testedCount : ℕ := if f.last.isSome then 2 else if order f = [] then 0 else 1 + f.further.val.length
/-- c holds the claim of the ring of f after l levels. -/
def Claims (l : ℕ) : check.Claim → Claimed → Prop
  | .K c, .k σ => f.ring = .K ∧ Sides checkK P f (fun _ => True) elK l c σ
  | .F c, .f σ => f.ring = .F ∧ Sides checkF P f (fun a => Red a.val) elF l c σ
  | .Narrow c, .two σ => (∃ n, f.ring = .L n ∧ n.val = σ.1 ∧ n.val ≤ 32) ∧ Wide.Carries σ.1 P f (·.val) l c σ.2
  | .Wide c, .two σ => (∃ n, f.ring = .L n ∧ n.val = σ.1 ∧ 32 < n.val) ∧ Wide.Carries σ.1 P f (·.val) l c σ.2
  | .Six c, .six σ => f.ring = .Six ∧ Sides checkSix P f (fun a => RedP a.val) elSix l c σ
  | .P c, .p26 σ => f.ring = .P26 ∧ Sides checkP P f (fun a => RedS a.val) elP l c σ
  | .Large c, .large σ => f.ring = .Large6 ∧ Sides checkLarge P f (fun a => Large.RedP a.val) Large.elSix l c σ
  | _, _ => False

/-- After its first level the ring over 2^n takes two to eight blocks a level, until one entry is left. -/
def Fewer : ℕ → List ℕ → Prop
  | n, [] => n ≤ 1
  | n, b :: l => 1 < n ∧ 2 ≤ b ∧ b ≤ min 8 n ∧ Fewer (upto n b) l
/-- The rules for the ring with n bits, whose lines are all those modulo a power of two. -/
structure WideOk (n : ℕ) : Prop where
  ring : Wide.RingOk n P f
  small : nats f.small.val = (List.range P.lines.val.length).filter (fun i => ∃ k, (line P i).ring = .Z k) ∧ f.small.val ≠ [] ∧
    f.whole.val = [] ∧ f.split = false
  lines : ∀ i ∈ order f, (line P i).dot = none ∧ (line P i).parts.val = [] ∧ RowOk (Wide.checkL n) P (line P i)
  counts : let w := ((nats f.small.val).map (starLanes P)).sum
    if P.parties.folds = true ∧ 0 < Wide.groups P f + w then
      ∃ l, nats f.blocks.val = 8 :: l ∧ Fewer (256 * upto (Wide.groups P f) 8 + upto (w + 1) 8) l else f.blocks.val = []
  levels : f.levels.val.length = f.blocks.val.length ∧ f.weighed = P.weighed ∧ ∀ l < f.blocks.val.length,
    Handed (Wide.checkL n) P (nats f.levels.val)[l]! .Kept (2 * blocks f l - 2) P.parties.wide ∧
      (step P (nats f.levels.val)[l]!).round.val = P.weighed.val + 1 + l
  last : ∀ a ∈ f.last, IsWire P a.1.val f.ring 1 ∧ Handed (Wide.checkL n) P a.2.val .Open 1 P.parties.narrow ∧
    P.weighed.val + f.blocks.val.length < (step P a.2.val).round.val
  further : f.further.val.length + 1 = P.terms.slots.val
/-- The rules on lines and levels that Program keeps on one slot or with checks that do not fold. -/
def CheckOk : Prop := (P.parties.folds = true → P.terms.slots.val = 1) ∧ ∀ f ∈ allFolds P, match f.ring with
  | .K => FoldsOk checkK P f
  | .L n => WideOk P f n.val
  | .Six => FoldsOk checkSix P f ∧ f.further.val = []
  | .P26 => FoldsOk checkP P f
  | .Large6 => FoldsOk checkLarge P f ∧ f.further.val = [] ∧ f.whole.val = []
  | _ => FoldsOk checkF P f
/-- A star that was kept is the star of the points. -/
def Fresh (L : Line) : Prop := ∀ e ∈ x.stars, ∀ a ∈ L.form.star, e.1 = (a.1.val, a.2.val) →
  e.2 = starred L.ring L.count.val (x.points a.1.val) (x.points a.2.val)
/-- What the calls read: all vectors of the lines and the last mask, the factors of groups that wait, a kept wire, and the reply of Open. -/
def RowsThere : Prop := (∀ i ∈ order f, (∀ w ∈ reads (line P i).form, (x.points w).There) ∧
  (∀ a ∈ (line P i).wire, (x.points a.val).There) ∧ ∀ u ∈ (line P i).public, (x.publics u.val).There) ∧
  (∀ a ∈ f.last, (x.points a.1.val).There) ∧ (∀ i ∈ order f, Fresh x (line P i)) ∧ ∀ i ∈ order f,
    (∀ a ∈ (line P i).parts.val, (x.points a.val).There) ∧ ∀ d ∈ (line P i).dot, (x.points d.left.wire.val).There ∧ (x.points d.right.wire.val).There
def GroupsThere (l : ℕ) : Prop := Waits f l → ∀ w, Factor P f w → (x.points w).There
def KeptThere (l : ℕ) : Prop := (keptAt P x (nats f.levels.val)[l]!).There
def OpenThere : Prop := ∀ a ∈ f.last, (shownAt P x a.2.val).There

/-- **The calls of check.rs** on a plain plan, for each ring of a batch or of a check. A draw outside K and 2^n returns if the stream holds enough good strings.
At a coin that is a node the claim stays as it was. -/
def Checked : Prop := Words64 → ∀ P, Plain P → CheckOk P → ∀ f ∈ allFolds P, ∀ s x, Stands P s x →
  (∀ st t i without σ j, RowsThere P f x → Gives st t i → batch P f x t i = some (σ, j) →
    check.Claim.batch P f s st without ⦃ c st' => Claims P f 0 c σ ∧ Gives st' t j ⦄) ∧
  (∀ (l : Usize) c σ, l.val < f.blocks.val.length → Claims P f l.val c σ → GroupsThere P f x l.val →
    check.Claim.values c P f s l ⦃ d c' => c' = c ∧ IsVec (deg P) 1 f.ring (2 * blocks f l.val - 2) d (values P f x l.val σ) ⦄ ∧
    ∀ st t i r j, KeptThere P f x l.val → Gives st t i → foldAt P f x l.val t i σ = some (r, j) →
      check.Claim.fold c P f s l st ⦃ b c' st' => Gives st' t j ∧ match r with
        | some σ' => b = true ∧ Claims P f (l.val + 1) c' σ'
        | none => b = false ∧ c' = c ⦄) ∧
  ∀ c σ, Claims P f f.blocks.val.length c σ →
    (f.blocks.val ≠ [] → check.Claim.left c ⦃ d => IsVec (deg P) 1 f.ring 1 d (left P x σ) ⦄) ∧
    (OpenThere P f x → check.Claim.tested c P f s ⦃ d => IsVec (deg P) 1 f.ring (testedCount f) d (tested P f x σ) ⦄)

end Refine.SeedEngine.Batch.Check
