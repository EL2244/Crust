import Refine.SeedEngine.Statement.Honest
import Refine.SeedEngine.Statement.Levels
/-! # An honest check passes

These claims read no code, and they cover the plans on fields (OnFields). A memory v of values holds the value of each wire in the place of its points, and the replies. The check
that the holders in S run on their points shares the check on v, step by step, and its tested wires vanish if all rows hold on v. -/
noncomputable section
namespace Refine.SeedEngine.Batch.Check
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open seed_engine.program hiding Ring Unit

section Ring
variable {R : Type} [CommRing R] (C : Checks R) (pt slot : ℕ → R) (P : Plan) (f : Folds) (S : ℕ)
/-- The lists y j have the length of v and share it in slot s, entry by entry. The points of holders are pt. -/
def ListOn (s d : ℕ) (y : ℕ → List R) (v : List R) : Prop :=
  (∀ j ∈ members S, (y j).length = v.length) ∧ ∀ i, OnCurve pt (slot s) S d (fun j => (y j).getD i 0) (v.getD i 0)
def PartsOn (s d : ℕ) (p : ℕ → Parts R) (v : Parts R) : Prop :=
  ListOn pt slot S s d (fun j => (p j).xs) v.xs ∧ ListOn pt slot S s d (fun j => (p j).ys) v.ys ∧ ListOn pt slot S s d (fun j => (p j).xw) v.xw ∧
    ListOn pt slot S s d (fun j => (p j).yw) v.yw ∧ OnCurve pt (slot s) S d (fun j => (p j).z) v.z
/-- The lists y j hold n entries for each of κ slots. Entry i of slot s is shared with degree d, and its values add up to zero over the slots. -/
def Vanish (d κ n : ℕ) (y : ℕ → List R) : Prop := (∀ j ∈ members S, (y j).length = n * κ) ∧ ∃ Δ : ℕ → ℕ → R,
  ∀ i < n, ∑ s ∈ Finset.range κ, Δ s i = 0 ∧ ∀ s < κ, OnCurve pt (slot s) S d (fun j => (y j).getD (n * s + i) 0) (Δ s i)

/-- The wires of each line share the values of v in the slot of the line, all hold the replies of v, and the last mask is shared. -/
def RowsOn (x : ℕ → Mem) (v : Mem) : Prop :=
  (∀ i ∈ order f, let L := line P i; match L.slot with
    | some s => (∀ w ∈ formWires L.form ++ L.wire.toList.map (·.val),
        Shares P L.ring L.count.val s.val S P.terms.f.val (fun j => (x j).points w) (v.points w)) ∧
        ∀ u ∈ L.public, ∀ j ∈ members S, (x j).publics u.val = v.publics u.val
    | none => ∀ a ∈ L.form.linear, ∀ s < P.terms.slots.val, OnCurve pt (slot s) S P.terms.f.val
        (fun j => (C.values ((x j).points a.val)).getD s 0) ((C.values (v.points a.val)).getD s 0)) ∧
  ∀ a ∈ f.last, Shares P C.whole 1 0 S P.terms.f.val (fun j => (x j).points a.1.val) (v.points a.1.val)
/-- All rows hold on v. The parts of a line with no slot add up to zero. -/
def RowsHold (v : Mem) : Prop := ∀ i ∈ order f, match (line P i).slot with
  | some _ => ∀ r < (line P i).count.val, row C v (line P i) r = 0
  | none => ∑ s ∈ Finset.range P.terms.slots.val, row C v (line P i) s = 0
/-- The factors of groups that wait at level l are shared. -/
def GroupsOn (l : ℕ) (now : ℕ → ℕ → Vec) (v : Mem) : Prop := Waits f l → ∀ w, Factor P f w →
  Shares P C.small (node P w).count.val 0 S P.terms.f.val (fun j => now j w) (v.points w)
/-- The claim of slot s. -/
def Side.inSlot (σ : Side R) (now : ℕ → Vec) (s : ℕ) : Parts R := (σ.main now :: σ.others).getD s ⟨[], [], [], [], 0⟩
/-- The claim comes from a first claim by this many levels. -/
inductive Levelled : ℕ → Side R → Prop
  | first x t i τ j : Side.batch C P f x t i = some (τ, j) → Levelled 0 τ
  | next l τ x t i τ' j : Levelled l τ → τ.fold C P f x l t i = some (some τ', j) → Levelled (l + 1) τ'
/-- After l levels the claims σ j share the claim τ on v with degree f in each slot, and the errors of τ add up to zero. -/
structure Tracks (l : ℕ) (σ : ℕ → Side R) (τ : Side R) (v : Mem) : Prop where
  slots : τ.others.length = f.further.val.length ∧ ∀ j ∈ members S, (σ j).others.length = f.further.val.length
  shared : ∀ now, GroupsOn C P f S l now v → ∀ s, PartsOn pt slot S s P.terms.f.val (fun j => (σ j).inSlot (now j) s) (τ.inSlot v.points s)
  levelled : Levelled C P f l τ
  zero : ((τ.main v.points :: τ.others).map (·.error C)).sum = 0

/-- Steps 1 and 2 on one stream. -/
def BatchIn : Prop := ∀ x v t i, RowsOn C pt slot P f S x v → RowsHold C P f v → match Side.batch C P f v t i with
  | none => ∀ j, Side.batch C P f (x j) t i = none
  | some a => ∃ σ, (∀ j, Side.batch C P f (x j) t i = some (σ j, a.2)) ∧ Tracks C pt slot P f S 0 σ a.1 v
/-- The values that are handed in at level l are shared with degree 2f. If the kept wire holds them, all read one coin, and the next
claims are tracked unless it is a node. -/
def LevelIn : Prop := ∀ l < f.blocks.val.length, ∀ (x : ℕ → Mem) v σ τ, Tracks C pt slot P f S l σ τ v →
  GroupsOn C P f S l (fun j => (x j).points) v → let n := 2 * blocks f l - 2
  Shares P C.whole n 0 S (2 * P.terms.f.val) (fun j => (σ j).values C f (x j) l) (τ.values C f v l) ∧
  ∀ t i, keptAt P v (nats f.levels.val)[l]! = τ.values C f v l →
    Shares P C.whole n 0 S P.terms.f.val (fun j => keptAt P (x j) (nats f.levels.val)[l]!) (τ.values C f v l) →
    match τ.fold C P f v l t i with
    | none => ∀ j, (σ j).fold C P f (x j) l t i = none
    | some (none, k) => ∀ j, (σ j).fold C P f (x j) l t i = some (none, k)
    | some (some τ', k) => ∃ σ', (∀ j, (σ j).fold C P f (x j) l t i = some (some (σ' j), k)) ∧ Tracks C pt slot P f S (l + 1) σ' τ' v
/-- After the last level the point of X is shared with degree f. If Open shows its value, the tested wires vanish. Their degree is f on
a plan that folds, and else 2f. -/
def EndIn : Prop := ∀ (x : ℕ → Mem) v σ τ, Tracks C pt slot P f S f.blocks.val.length σ τ v →
  Shares P C.whole 1 0 S P.terms.f.val (fun j => (σ j).left C (x j)) (τ.left C v) ∧
  ((∀ a ∈ f.last, ∀ j ∈ members S, shownAt P (x j) a.2.val = τ.left C v) →
    Vanish pt slot S (if P.parties.folds then P.terms.f.val else 2 * P.terms.f.val) (1 + f.further.val.length)
      (if f.last.isSome then 2 else if order f = [] then 0 else 1) fun j => C.values ((σ j).tested C P f (x j)))
end Ring

/-- The points of holders and slots in F. -/
def pointF (j : ℕ) : F := inF (pointQ j)
def slotF (s : ℕ) : F := inF (slotQ s)
/-- A claim in the ring of each check of a plan on fields, for each set of holders. -/
def InEach (X : ∀ {R : Type} [CommRing R], Checks R → (ℕ → R) → (ℕ → R) → Plan → Folds → ℕ → Prop) : Prop :=
  ∀ P, OnFields P → CheckOk P → ∀ f ∈ P.folds.val, ∀ S,
    if f.ring = .K then X checkK (pointE (deg P)) (slotE P.terms) P f S else X checkF pointF slotF P f S
/-- **The first claims are tracked if all rows hold.** -/
def BatchTracks : Prop := InEach BatchIn
/-- **A level keeps the claim.** -/
def LevelTracks : Prop := InEach LevelIn
/-- **The tested wires vanish.** -/
def EndTracks : Prop := InEach EndIn

/-- **Blinded sums vanish.** Let y j be the state of preparer j with its blinds. In each ring let the blinds hold one value in all slots
with degree f, and let the tested wires of the rows vanish with a degree d under the number of preparers less f, and so the gaps of
the link. Then the blinded sums add up to zero, so Verdict passes. -/
def BlindsSilence : Prop := ∀ aes P (k : ℕ → keys.Keys) (x : ℕ → Party) d, RunOk P → OnFields P →
  let S := preparers P
  let y (j : ℕ) := (x j).withBlinds aes (k j)
  P.terms.f.val + d < (members S).card →
  (∀ j ∈ members S, (x j).plan = P ∧ (x j).me = j ∧ (x j).link.isSome = P.link.isSome) →
  (∀ i (h : i < P.folds.val.length), let f := P.folds.val[i]
    let κ := 1 + f.further.val.length
    let n := if f.last.isSome then 2 else if order f = [] then 0 else 1
    (∃ β, ∀ s < κ, Shares P f.ring (f.tested.val * (allTargets P).length) s S P.terms.f.val
      (fun j => (y j).mem.points (nats (f.blinds :: f.further.val))[s]!) β) ∧
    ∃ c : ℕ → Claimed, (∀ j ∈ members S, (x j).claims[i]? = some (c j)) ∧
      if f.ring = .K then Vanish (pointE (deg P)) (slotE P.terms) S d κ n fun j => (tested P f (y j).mem (c j)).ks
      else Vanish pointF slotF S d κ n (fun j => (tested P f (y j).mem (c j)).fs) ∧
        (P.link.isSome → Vanish pointF slotF S d κ 1 fun j => (x j).link.elim [] fun z => (linkGap P z (y j).mem 0 κ).fs)) →
  Silent aes P k x

/-! ## The machine -/
section Machine
variable (P : Plan) (v : Mem)
/-- The claims c j of the preparers in the ring of f are tracked by τ. -/
def Tracked (f : Folds) (l : ℕ) (c : ℕ → Option Claimed) : Claimed → Prop
  | .k τ => f.ring = .K ∧ ∃ σ, (∀ j ∈ members (preparers P), c j = some (.k (σ j))) ∧
      Tracks checkK (pointE (deg P)) (slotE P.terms) P f (preparers P) l σ τ v
  | .f τ => f.ring ≠ .K ∧ ∃ σ, (∀ j ∈ members (preparers P), c j = some (.f (σ j))) ∧ Tracks checkF pointF slotF P f (preparers P) l σ τ v
  | _ => False
/-- The same in all rings after l levels, or after all levels of a ring with fewer. -/
def AllTracked (l : ℕ) (c : ℕ → List Claimed) (τ : ℕ → Claimed) : Prop :=
  (∀ j ∈ members (preparers P), (c j).length = P.folds.val.length) ∧ ∀ i (h : i < P.folds.val.length),
    Tracked P v P.folds.val[i] (min l P.folds.val[i].blocks.val.length) (fun j => (c j)[i]?) (τ i)
/-- The lines of f are shared and hold, and the factors of groups that wait are shared. -/
def RowsTrue (f : Folds) (x : ℕ → Mem) : Prop :=
  if f.ring = .K then RowsOn checkK (pointE (deg P)) (slotE P.terms) P f (preparers P) x v ∧ RowsHold checkK P f v
  else RowsOn checkF pointF slotF P f (preparers P) x v ∧ RowsHold checkF P f v
def Waiting (f : Folds) (l : ℕ) (x : ℕ → Mem) : Prop :=
  if f.ring = .K then GroupsOn checkK P f (preparers P) l (fun j => (x j).points) v else GroupsOn checkF P f (preparers P) l (fun j => (x j).points) v
end Machine

/-- **Weights.** Preparers with one stream of coins weigh true rows into tracked claims, and read the stream up to one place. -/
def WeighsTrue : Prop := ∀ P v (x x' : ℕ → Party) t i, OnFields P → CheckOk P → (∀ f ∈ P.folds.val, RowsTrue P v f fun j => (x j).mem) →
  (∀ j ∈ members (preparers P), (x j).plan = P ∧ (x j).coins = some (t, i) ∧ (x j).weighRows = .ok (x' j)) →
  ∃ τ n, AllTracked P v 0 (fun j => (x' j).claims) τ ∧ ∀ j ∈ members (preparers P), (x' j).coins = some (t, n)
/-- **Levels.** What preparers hand in at level l shares the values of τ with degree 2f. If the kept wires share these values, all
preparers pass or refuse the coins alike, and the claims stay tracked if they pass. -/
def FoldsTrue : Prop := ∀ P v l (x : ℕ → Party) (c : ℕ → ℕ → Claimed) τ, OnFields P → CheckOk P → AllTracked P v l (fun j => (x j).claims) τ →
  (∀ f ∈ P.folds.val, Waiting P v f l fun j => (x j).mem) →
  (∀ i (h : i < P.folds.val.length), let f := P.folds.val[i]; l < f.blocks.val.length →
    (∀ j ∈ members (preparers P), (x j).claims[i]? = some (c j i)) →
    Shares P f.ring (2 * blocks f l - 2) 0 (preparers P) (2 * P.terms.f.val) (fun j => values P f (x j).mem l (c j i)) (values P f v l (τ i))) ∧
  ∀ t (a : ℕ → Bool × List Claimed × ℕ),
    (∀ i (h : i < P.folds.val.length), let f := P.folds.val[i]; l < f.blocks.val.length →
      keptAt P v (nats f.levels.val)[l]! = values P f v l (τ i) ∧ Shares P f.ring (2 * blocks f l - 2) 0 (preparers P) P.terms.f.val
        (fun j => keptAt P (x j).mem (nats f.levels.val)[l]!) (values P f v l (τ i))) →
    (∀ j ∈ members (preparers P), (x j).plan = P ∧ (x j).done = P.weighed.val + 1 + l ∧ (x j).fold t = .ok (a j)) →
    ∃ b n τ', (∀ j ∈ members (preparers P), (a j).1 = b ∧ (a j).2.2 = n) ∧ (b = true → AllTracked P v (l + 1) (fun j => (a j).2.1) τ')
/-- **Open.** After all levels of a ring, what preparers hand in for Open shares the value of X with degree f. -/
def OpensTrue : Prop := ∀ P v l (x : ℕ → Party) (c : ℕ → Claimed) τ, OnFields P → CheckOk P → AllTracked P v l (fun j => (x j).claims) τ →
  ∀ i (h : i < P.folds.val.length), P.folds.val[i].blocks.val.length ≤ l → (∀ j ∈ members (preparers P), (x j).claims[i]? = some (c j)) →
    Shares P P.folds.val[i].ring 1 0 (preparers P) P.terms.f.val (fun j => left P (x j).mem (c j)) (left P v (τ i))
/-- **The end.** Let the claims be tracked after all levels, Open show the values of X, the blinds hold one value in all slots, and the
gaps of the link vanish. Let a plan that does not fold have more than 3f preparers. Then the blinded sums add up to zero. -/
def EndsTrue : Prop := ∀ aes P v l (k : ℕ → keys.Keys) (x : ℕ → Party) τ, RunOk P → OnFields P →
  let S := preparers P
  let y (j : ℕ) := (x j).withBlinds aes (k j)
  (P.parties.folds = false → 3 * P.terms.f.val < (members S).card) →
  (∀ j ∈ members S, (x j).plan = P ∧ (x j).me = j ∧ (x j).link.isSome = P.link.isSome) → AllTracked P v l (fun j => (x j).claims) τ →
  (∀ i (h : i < P.folds.val.length), let f := P.folds.val[i]
    let κ := 1 + f.further.val.length
    f.blocks.val.length ≤ l ∧ (∀ a ∈ f.last, ∀ j ∈ members S, shownAt P (x j).mem a.2.val = left P v (τ i)) ∧
    (∃ β, ∀ s < κ, Shares P f.ring (f.tested.val * (allTargets P).length) s S P.terms.f.val
      (fun j => (y j).mem.points (nats (f.blinds :: f.further.val))[s]!) β) ∧
    (f.ring ≠ .K → P.link.isSome → Vanish pointF slotF S P.terms.f.val κ 1 fun j => (x j).link.elim [] fun z => (linkGap P z (y j).mem 0 κ).fs)) →
  Silent aes P k x

end Refine.SeedEngine.Batch.Check
