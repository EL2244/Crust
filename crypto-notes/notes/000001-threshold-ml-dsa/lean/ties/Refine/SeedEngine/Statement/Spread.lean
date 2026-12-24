import Refine.SeedEngine.Statement.Build
import Refine.SeedEngine.Statement.Unseen
/-! # The builder on a covering, with parts, and with checks that fold on slots

Section 1 of specs/moulin-on-coverings.md, for the calls of Build. A program may fold on any number of slots, and two calls come in. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Spread
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
open Build hiding Call Built May finish outside check checked closed levelsOf Splits

/-! ## The two calls, and the tests of finish -/
def onCovering (c : Program) : Program := { Build.need c (c.plan.run = false ∧ c.plan.firm = none) with plan.covered := true }
def inParts (c : Program) : Program := { Build.need c (c.plan.run = false ∧ c.plan.parties.outsiders.val = 0 ∧ c.plan.firm = none) with hides := true }
/-- Outside firm programs, folds on slots go with no link and not after follow, and parts go not after follow. The test reads no guards. Statement.Guarded claims this test on all programs. -/
def fitSlots (c : Program) : Program := Build.need c
  ((1 < c.plan.terms.slots.val ∧ c.plan.parties.folds ∧ c.plan.firm = none → c.plan.ties.val = [] ∧ c.follows = false) ∧ ¬ (c.hides ∧ c.follows))
/-- The wire is no value of a set, and if it comes from the call given, no party knows its values. -/
def Taken (x : Node) : Prop := (∀ U, x.op ≠ .OfSet U) ∧ (x.op = .Given → x.known.val = 0)
/-- On a covering all regions take all sets of the family, and no wire is a value of a set or a given wire with known values. -/
def fitCovering (c : Program) : Program :=
  Build.need c (c.plan.covered → (∀ G ∈ c.plan.regions.val, G.family = .All) ∧ ∀ x ∈ c.plan.nodes.val, Taken x)

/-! ## Checks that fold on slots -/
def slotAt (P : Plan) (i : ℕ) : ℕ := ((line P i).slot.getD 0#usize).val
def inSlot (P : Plan) (l : List ℕ) (s : ℕ) : List ℕ := l.filter (slotAt P · = s)
section
variable (P : Plan) (l : List ℕ) (small whole : Ring) (pack : ℕ)
/-- Those of the lines l that lie in a ring, their products in groups of pack lanes, and the lanes of their stars. -/
def linesOf (ring : Ring) : List ℕ := l.filter fun i => (line P i).ring = ring ∨ Binary (line P i).ring ∧ Binary ring
def productsOf (ring : Ring) (pack : ℕ) : ℕ :=
  ((linesOf P l ring).map fun i => upto (line P i).count.val pack * (line P i).form.products.val.length).sum
def starsOf (ring : Ring) : ℕ := ((linesOf P l ring).map fun i => (line P i).form.star.elim 0 fun a => (node P a.2.val).count.val).sum
def groupsOf : ℕ := if small = .Large then 0 else productsOf P l small pack
def singlesOf : ℕ := productsOf P l whole 1 + starsOf P l small + if small = .Large then productsOf P l small pack else 0
/-- The greatest counts of groups and of whole products in a slot. -/
def counts : ℕ × ℕ :=
  let all := List.range P.lines.val.length
  if 1 < P.terms.slots.val then (most ((List.range P.terms.slots.val).map fun s => groupsOf P (inSlot P all s) small pack),
    most ((List.range P.terms.slots.val).map fun s => singlesOf P (inSlot P all s) small whole pack))
  else (groupsOf P all small pack, singlesOf P all small whole pack)
def Splits : Prop := P.parties.folds ∧ whole = .K ∧ 64 ≤ upto (counts P small whole pack).1 8
/-- The block counts of Build, from these counts. -/
def blocks (levels : ℕ) : List ℕ :=
  let n := (counts P small whole pack).1
  let w := (counts P small whole pack).2
  let b := if n = 0 ∧ w < 8 then w + 1 else 8
  if P.parties.folds ∧ 0 < n + w then
    if Splits P small whole pack then b :: 8 :: cuts 64 (levels - 2) (pack * upto (upto n b) 8 + upto (upto (w + 1) b) 8)
    else b :: cuts 64 (levels - 1) (pack * upto n b + upto (w + 1) b)
  else []
/-- Slot 0 and the slots with a line of the check. -/
def claimed : List ℕ := (List.range P.terms.slots.val).filter fun s => s = 0 ∨ inSlot P (linesIn P small ++ linesIn P whole) s ≠ []
end
/-- The mask x_0 and the place of Open in slot s. -/
def opening' (whole : Ring) (round s : ℕ) : Makes (Wire × Place) := fun c =>
  let a := apart .Mask whole 1#usize (word s) none c
  let p := told { bare (word round) .Open whole 1#usize c.plan.parties.narrow with slot := word s } a.2
  ((a.1, p.1.1), p.2)
/-- After the levels: for each slot the mask and Open, then the blinds of the slots, then one blind that these slots hold from the same pieces. -/
def spread (small whole : Ring) (l : List ℕ) (split : Bool) (levels : ℕ) (c : Program) : Program :=
  let P := c.plan
  let places := l.zipIdx.mapM (fun b => level whole b.1 b.2) c
  let slots := claimed P small whole
  let t := word (allTargets P).length
  let a := slots.mapM (m := Makes) (opening' whole (P.weighed.val + levels + 1)) (Build.need places.2 (whole = .K ∨ whole = .F ∨ ∃ n, whole = .L n))
  let b := slots.mapM (m := Makes) (fun s => apart .Blind whole t (word s) none) a.2
  let d := slots.mapM (m := Makes)
    (fun s => apart .Blind whole t (word s) (if 0 < s then some (word b.2.plan.regions.val.length) else none)) b.2
  { d.2 with plan.folds := snoc d.2.plan.folds ⟨whole, vec ((linesIn P small).map word), vec ((linesIn P whole).map word),
      P.weighed, vec (l.map word), vec places.1, split, none, 1#usize, b.1[0]!, vec [], vec (slots.mapIdx fun i s =>
        ⟨vec ((inSlot P (linesIn P small) s).map word), vec ((inSlot P (linesIn P whole) s).map word), a.1[i]!.1, a.1[i]!.2, b.1[i]!, d.1[i]!⟩),
      false⟩ }
/-- A ring with levels and a line outside slot 0 folds on slots. The others run as on one slot. -/
def check (small whole : Ring) (pack levels : ℕ) (c : Program) : Program :=
  let l := blocks c.plan small whole pack (if Binary small then levels else 0)
  let split := decide (Splits c.plan small whole pack)
  if l ≠ [] ∧ ∃ i ∈ linesIn c.plan small ++ linesIn c.plan whole, slotAt c.plan i ≠ 0 then spread small whole l split levels c
  else checkWith small whole l split levels c
def levelsOf (c : Program) : ℕ := max (max (max (blocks c.plan .Bit .K 256 0).length (blocks c.plan .Residue .F 11 0).length)
  (max (blocks c.plan (.Z (Build.bitsOf c)) (.L (Build.bitsOf c)) 256 0).length (blocks c.plan .P .Six 6 0).length))
  (blocks c.plan .Large .Large6 1 0).length
def checked (c : Program) : Program := check .Large .Large6 1 (levelsOf c) (check .P .Six 6 (levelsOf c)
  (check (.Z (Build.bitsOf c)) (.L (Build.bitsOf c)) 256 (levelsOf c) (check .Residue .F 11 (levelsOf c) (check .Bit .K 256 (levelsOf c) c))))

/-! ## Parts -/
/-- A kept place on bits with a form, in one slot, that is no output and whose reply the caller does not read. -/
def MayHide (P : Plan) (p : ℕ) : Prop := let s := step P p
  s.kind = .Kept ∧ s.ring = .Bit ∧ s.read = false ∧ s.also.val = [] ∧ s.form.isSome ∧ ∃ w ∈ s.out, (node P w.val).output = false
/-- The first part with the fewest bytes. -/
def lightest (bytes : List ℕ) : ℕ := (List.range' 1 (bytes.length - 1)).foldl (fun k i => if bytes[i]! < bytes[k]! then i else k) 0
/-- The bytes of the count parts of round r, and the part of each place. Each place in turn joins the lightest part. -/
def picked (P : Plan) (r count : ℕ) : List ℕ × List (ℕ × ℕ) := (places P r).foldl (init := (List.replicate count 0, [])) fun x p =>
  if MayHide P p then (x.1.set (lightest x.1) (x.1[lightest x.1]! + size (step P p)), x.2 ++ [(p, lightest x.1)]) else x
/-- The d preparers from rank first on, in a circle. -/
def arc (all : List ℕ) (first d : ℕ) : ℕ := (List.range d).foldl (fun U i => U ||| 2 ^ all[(first + i) % all.length]!) 0
/-- Round r has no parts if one of them ends with 64 bytes or fewer. -/
def cutRound (c : Program) (r : ℕ) : Program :=
  let all := listed (preparers c.plan)
  let d := c.plan.terms.f.val
  let x := picked c.plan r (all.length / d)
  if 64 < x.1[lightest x.1]! then { c with plan.steps := vec (x.2.foldl (init := c.plan.steps.val) fun l y =>
    l.set y.1 { l[y.1]! with unseen := set (arc all ((r * (all.length / d) + y.2) * d) d), part := word y.2 }) } else c
def cutRounds (c : Program) : Program := if c.hides then (List.range' 1 c.plan.weighed.val).foldl cutRound c else c

/-! ## finish and outside -/
def closed (c : Program) : Program := fitCovering (cutRounds (settle (checked (weigh (linked (opening c))))))
def finish (c : Program) : Option Plan :=
  if (fitSlots c).refused = false ∧ (c.plan.ties.val = [] ↔ c.plan.numbers.val = []) ∧ (closed c).refused = false ∧ ServeOnce c.plan ∧
    Unmixed c.plan then some (closed c).plan else none
def outside (c : Program) : Option Plan := Build.outside (fitCovering c)

/-- The programs that the calls of Build, pack and the two new calls build on valid terms, with a bound on their size under 2^31. -/
inductive Built : Program → ℕ → Prop
  | new t p m : Valid t → m < 2 ^ 31 → Built (new t p) m
  | call {c n m} (x : Build.Call) : Built c n → x.Ok c → n + x.cost c ≤ m → m < 2 ^ 31 → Built (x.next c) m
  | onCovering {c n} : Built c n → Built (onCovering c) n
  | inParts {c n} : Built c n → Built (inParts c) n
  | pack {c n} (on : Bool) : Built c n → Built (packing on c) n

end Refine.SeedEngine.Batch.Spread
