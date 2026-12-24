import Refine.SeedEngineFirm.Statement.Message
import Refine.SeedEngineFirm.Statement.HonestFit
import Refine.SeedEngine.Statement.HonestCheck
/-! # The entries of an honest check cancel

These claims read no code. A memory v holds the value of each wire in the place of its points, and the replies. The check that all senders run
on their points shares the check on v, step by step, and their entries sum to zero if all rows hold on v. -/
noncomputable section
namespace Refine.SeedEngineFirm.Honest
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test)
open Slots (Claims head)

section Ring
variable {R T : Type} [CommRing R] (C : Field R T) (pt slot : ℕ → R) (P : Plan) (t : Test)
/-- The values y j of all senders share v in slot s with degree d, and the same for lists with degree f. -/
abbrev On (s d : ℕ) (y : ℕ → R) (v : R) : Prop := Batch.OnCurve pt (slot s) (preparers P) d y v
abbrev AllOn (s : ℕ) (y : ℕ → List R) (v : List R) : Prop := ListOn pt slot (preparers P) s P.terms.f.val y v
/-- Times c, the lists y j are lists that share v. -/
def Under (c : R) (s : ℕ) (y : ℕ → List R) (v : List R) : Prop :=
  ∃ z, AllOn pt slot P s z v ∧ ∀ j ∈ members (preparers P), (y j).map (c * ·) = (z j).map (c * ·)
/-- The ring as a line reads it, and the lanes that it reads from a vector. -/
def ringOf (L : Line) : Checks R := if L.ring = C.whole then C.toChecks else C.on L
def lanesIn (L : Line) (v : Vec) : List R := if L.ring = C.whole then C.values v else C.lanes v
/-- The factor under which the points of wire w of a line are shared. The sides of dots and, with levels, right factors take none. -/
def scale (L : Line) (w : ℕ) : R := if (∃ d ∈ L.dot, w = d.left.wire.val ∨ w = d.right.wire.val) ∨
  t.blocks.val ≠ [] ∧ ∃ p ∈ L.form.products.val ++ L.form.star.toList, w = p.2.val then 1 else C.shift L.ring
/-- The points now of wire w of a line share its values in slot s. -/
def WireOn (now : ℕ → ℕ → Vec) (v : Mem) (L : Line) (s w : ℕ) : Prop := (lanesIn C L (v.points w)).length = (node P w).count.val ∧
  Under pt slot P (scale C t L w) s (fun j => lanesIn C L (now j w)) (lanesIn C L (v.points w))
/-- The wires of each line share the values of v, all hold the replies of v, and the last masks are shared. A further part that is also the wire of its line, or
that the form of the line reads, lies in the slot of the line. -/
def RowsOn (x : ℕ → Mem) (v : Mem) : Prop :=
  (∀ i ∈ Slots.order t, let L := line P i; let On' := WireOn C pt slot P t (fun j => (x j).points) v L; match L.slot with
    | some s => (∀ w ∈ rowWires L, On' (if w ∈ nats L.parts.val then (node P w).slot.val else s.val) w) ∧
        (∀ w ∈ nats L.parts.val, w ∉ reads L.form ++ nats L.wire.toList ∨ (node P w).slot = s) ∧
        ∀ u ∈ L.public, ∀ j ∈ members (preparers P), (x j).publics u.val = v.publics u.val
    | none => ∀ a ∈ L.form.linear, ∀ s < P.terms.slots.val,
        On pt slot P s P.terms.f.val (fun j => (C.values ((x j).points a.val)).getD s 0) ((C.values (v.points a.val)).getD s 0)) ∧
  ∀ a ∈ t.lasts.val, On pt slot P a.slot.val P.terms.f.val (fun j => head C (x j) a.mask) (head C v a.mask)
/-- All rows hold on v. The parts of a line with no slot add up to zero, and are zero where the line has no part. -/
def RowsHold (v : Mem) : Prop := ∀ i ∈ Slots.order t, let L := line P i; let D := ringOf C L; match L.slot with
  | some _ => ∀ r < L.count.val, C.shift L.ring * (L.dot.elim (row D v L r) (fun d => dotAt D v d r + plain D v L r) +
      (L.parts.val.map fun a => entry D L (v.points a.val) r).sum) = 0
  | none => ∑ s ∈ Finset.range P.terms.slots.val, row D v L s = 0 ∧ ∀ s, ¬ PartIn P L s → row D v L s = 0
/-- The factors of groups that wait at level l are shared. -/
def GroupsOn (l : ℕ) (now : ℕ → ℕ → Vec) (v : Mem) : Prop := Slots.Waits t l → ∀ i ∈ nats t.small.val, let L := line P i
  ∀ p ∈ L.form.products.val, ∀ w ∈ [p.1.val, p.2.val], WireOn C pt slot P t now v L (L.slot.elim 0 (·.val)) w
/-- The degree of Z and of the parts of the rows. -/
def degreeZ : ℕ := if t.blocks.val = [] ∧ ∃ i ∈ Slots.order t, Slots.Multiplies (line P i) then 2 * P.terms.f.val else P.terms.f.val
/-- The claim of slot s on the points now. -/
def inSlot (σ : Claims R) (s : ℕ) (now : ℕ → Vec) : Check.Parts R := σ[s]?.elim ⟨[], [], [], [], 0⟩ (· now)
/-- The claims come from first claims on v by this many levels. -/
inductive Levelled (v : Mem) : ℕ → Claims R → Prop
  | first s i τ j : Slots.first C P t v false s i = some (τ, j) → Levelled v 0 τ
  | next l τ s i τ' j : Levelled v l τ → Slots.fold C P t τ v l s i = some (some τ', j) → Levelled v (l + 1) τ'
/-- After l levels the claims σ j share the claims τ on v slot by slot, and the errors of τ add up to zero. The second wires of stars
have their lengths on v. -/
structure Tracks (l : ℕ) (σ : ℕ → Claims R) (τ : Claims R) (v : Mem) : Prop where
  slots : ∀ j ∈ members (preparers P), (σ j).length = P.terms.slots.val
  shared : ∀ now, GroupsOn C pt slot P t l now v → ∀ s, let p (j : ℕ) := inSlot (σ j) s (now j); let e := inSlot τ s v.points
    AllOn pt slot P s (p · |>.xs) e.xs ∧ AllOn pt slot P s (p · |>.ys) e.ys ∧ AllOn pt slot P s (p · |>.xw) e.xw ∧
      AllOn pt slot P s (p · |>.yw) e.yw ∧ On pt slot P s (degreeZ P t) (p · |>.z) e.z
  levelled : Levelled C P t v l τ
  zero : (τ.map fun p => (p v.points).error C.toChecks).sum = 0
  stars : ∀ i ∈ nats t.small.val, ∀ a ∈ (line P i).form.star, (C.lanes (v.points a.2.val)).length = (node P a.2.val).count.val

/-- The weights on one stream. -/
def FirstIn : Prop := ∀ x v s i, RowsOn C pt slot P t x v → RowsHold C P t v → match Slots.first C P t v false s i with
  | none => ∀ j, Slots.first C P t (x j) false s i = none
  | some a => ∃ σ, (∀ j, Slots.first C P t (x j) false s i = some (σ j, a.2)) ∧ Tracks C pt slot P t 0 σ a.1 v
/-- What the senders hand in at level l adds up, under their weights, to the sum G over the slots. If the kept wire shares G, all read one
coin, and the next claims are tracked unless it is a node. -/
def LevelIn : Prop := ∀ l < t.blocks.val.length, ∀ (x : ℕ → Mem) v σ τ, Tracks C pt slot P t l σ τ v →
  GroupsOn C pt slot P t l (fun j => (x j).points) v → let b := Slots.blocks t l; let U := preparers P
  let G := (List.range (2 * b - 2)).map fun m => (τ.map fun p => ((p v.points).values C.toChecks b).getD m 0).sum
  let kept (y : Mem) := C.values (keptAt P y (nats t.levels.val)[l]!)
  (∀ m, ∑ j ∈ members U, C.weight P.terms U j 0 * (Slots.values C P t (σ j) (x j) l j).getD m 0 = G.getD m 0) ∧
  ∀ s i, kept v = G → AllOn pt slot P 0 (fun j => kept (x j)) G → match Slots.fold C P t τ v l s i with
    | none => ∀ j, Slots.fold C P t (σ j) (x j) l s i = none
    | some (none, n) => ∀ j, Slots.fold C P t (σ j) (x j) l s i = some (none, n)
    | some (some τ', n) => ∃ σ', (∀ j, Slots.fold C P t (σ j) (x j) l s i = some (some (σ' j), n)) ∧ Tracks C pt slot P t (l + 1) σ' τ' v
/-- Each blind is shared, with one value in all its slots. -/
def BlindsOn (x : ℕ → Mem) : Prop := (∀ a ∈ t.lasts.val, ∃ β, On pt slot P a.slot.val P.terms.f.val (fun j => head C (x j) a.blind) β) ∧
  ∀ l ∈ [t.rows.val, t.gap.val], ∃ β, ∀ s a, l[s]? = some (some a) → On pt slot P s P.terms.f.val (fun j => head C (x j) a) β
/-- The parts of the gap of the ties are shared, and add up to zero. -/
def GapOn (gap : ℕ → Vec) : Prop := ∃ Δ : ℕ → R, let slots := (Finset.range P.terms.slots.val).filter fun s => ∃ a, t.gap.val[s]? = some (some a)
  ∑ s ∈ slots, Δ s = 0 ∧ ∀ s ∈ slots, On pt slot P s P.terms.f.val (fun j => (C.values (gap j)).getD s 0) (Δ s)
/-- After the last level each X is shared. If Open shows its value, the rows hold, blinds are shared, the gap is shared and adds up to zero and the words cancel, then the elements of all
entries add up to zero. The senders outnumber the degree of a blind times a part. -/
def EndIn : Prop := ∀ (x : ℕ → Mem) v σ τ, Tracks C pt slot P t t.blocks.val.length σ τ v → let U := preparers P
  (∀ a ∈ t.lasts.val, On pt slot P a.slot.val P.terms.f.val (fun j => Slots.left C (σ j) (x j) a.slot.val) (Slots.left C τ v a.slot.val)) ∧
  ∀ gap word : ℕ → Vec, (∀ a ∈ t.lasts.val, ∀ j ∈ members U, Slots.opened C P (x j) a = Slots.left C τ v a.slot.val) → RowsHold C P t v →
    BlindsOn C pt slot P t x → GapOn C pt slot P t gap → ∑ j ∈ members U, C.weight P.terms U j 0 * (C.values (word j)).getD 0 0 = 0 →
    P.terms.f.val + degreeZ P t < (members U).card → ∑ j ∈ members U, Spread.totalIn P t (x j) C (σ j) j (gap j) (word j) = 0
/-- The words of a commit in round r cancel in this ring, which is ring i of its check. -/
def WordsIn : Prop := ∀ aes setup seed k (x : ℕ → Member) r c i, let U := preparers P
  OneSetup P.terms setup seed U k → commitIn P r = some c → i < (ringsOf P c).length → testAt P c i = t →
  (∀ j ∈ members U, ∀ l ∈ members U, (x j).plan = P ∧ (x j).me = j ∧ (x j).views = (x l).views) →
  ∑ j ∈ members U, C.weight P.terms U j 0 * (C.values ((x j).words aes (k j) r)[(worded P r).length + i]!).getD 0 0 = 0
end Ring

/-- A claim in the ring of each test of a firm plan. -/
def InEach (X : ∀ {R T : Type} [CommRing R], Field R T → (ℕ → R) → (ℕ → R) → Plan → Test → Prop) : Prop :=
  ∀ P, FirmOk P → ∀ c ∈ tallies P, ∀ t ∈ c.tests.val, match t.ring with
    | .K => X fieldK (pointE (deg P)) (slotE P.terms) P t
    | .F => X fieldF pointF slotF P t
    | .L n => X (fieldL (deg P) n.val) (pointZ (deg P) n.val) (slotZ P.terms n.val) P t
    | _ => X fieldP (inP <| pointS ·) (inP <| - ·) P t
/-- **The first claims are tracked if all rows hold.** -/
def FirstTracks : Prop := InEach FirstIn
/-- **A level keeps the claims.** -/
def LevelTracks : Prop := InEach LevelIn
/-- **The entries cancel.** -/
def EndCancels : Prop := InEach EndIn
/-- **The words of a commit cancel.** -/
def CommitWords : Prop := InEach fun C _ _ => WordsIn C

/-! ## The machine -/
section Machine
variable (P : Plan) (c : ℕ) (x y : ℕ → Member) (w : ℕ → List Vec) (i : ℕ)
/-- In ring i of check c the senders x hold claims in work, whose elements add up to zero on the states y after the blinds and the words w. -/
def SumsIn {R T : Type} [CommRing R] (C : Field R T) (mk : Claims R → Spread) : Prop := ∃ σ : ℕ → Claims R,
  (∀ j ∈ members (preparers P), ∃ l, ⟨c, i, l, mk (σ j)⟩ ∈ (x j).works) ∧
    ∑ j ∈ members (preparers P), Spread.totalIn P (testAt P c i) (y j).mem C (σ j) j ((y j).gap c i) (w j)[i]! = 0
def AddUp : Prop := match (testAt P c i).ring with
  | .K => SumsIn P c x y w i fieldK .k
  | .F => SumsIn P c x y w i fieldF .f
  | .L n => SumsIn P c x y w i (fieldL (deg P) n.val) (.l n.val)
  | _ => SumsIn P c x y w i fieldP .p
end Machine
/-- **The entries of a commit cancel.** Let all senders form their elements s for check c, and let these add up to zero in each ring. Then
the entries that they commit read back as these elements, and the tally passes on them. -/
def EntriesCancel : Prop := ∀ aes P (k : ℕ → keys.Keys) c (x y : ℕ → Member) w (s : ℕ → List Vec) label n, FirmOk P → c < (tallies P).length →
  let U := preparers P; let rings := ringsOf P c
  (∀ j ∈ members U, (x j).plan = P ∧ (x j).me = j ∧ (x j).sums aes (k j) c (w j) = .ok (s j, y j)) →
  (∀ i < rings.length, AddUp P c x y w i) →
  (∀ j ∈ members U, ∃ p ∈ ((y j).commit label n rings (s j)).2.tally, entryOf rings p.entry = some (s j)) ∧ Cancel rings ((listed U).map s)

end Refine.SeedEngineFirm.Honest
