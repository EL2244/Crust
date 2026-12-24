import LargeTables.Proof.Join.Keeps.Defs
import LargeTables.Proof.Join.Values.Defs
import Common.Tools.OracleTable

/-! # Key generation ends sound: tables, true lists, the invariant, and the late draw of masks -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
variable {p : Profile} {F : Frame p} (C C' : Finset p.Party) (N : ℕ) (X : F.Rules) (ν : Shares → PMF Pair) (key : KeyOnly.Key)

variable (F) in
abbrev Tb := Tab (ZV F)
/-- The points of the table for H', the weights and the MACs. -/
abbrev primed (z : F.setting.Hash) : Z F := .inl (.inl (.inl (.inl z)))
abbrev keyed (z : F.Table) : Z F := .inl (.inl (.inr z))
def nameAt (T : Tb F) (x : F.setting.Name) : Option F.Dg := T (primed (.name x))
def chainAt (T : Tb F) (r : ℕ) (d : F.Dg) (e : F.setting.Pub) : Option (F.Dg × F.setting.Coins) := T (primed (.chain r d e))
def weightsAt (T : Tb F) (g : F.Dg) : Option Frame.Weights := T (keyed (.weights g))
def macAt (T : Tb F) (l : F.Label) (i j : p.Party) (y : F.Entries) : Option F.Mac := T (keyed (.mac l i j y))
/-- Calls of H' and of the weights. -/
def Counted : Z F → Prop | .inl (.inl (.inl (.inl _))) | .inl (.inl (.inr (.weights _))) => True | _ => False
def used (T : Tb F) : ℕ∞ := {z | Counted z ∧ T z ≠ none}.encard
/-- The table holds a chain from d to g. -/
inductive Leads (T : Tb F) : F.Dg → F.Dg → Prop
  | refl (d) : Leads T d d
  | step {r d e a g} : chainAt T r d e = some a → Leads T a.1 g → Leads T d g

/-! ## True lists -/
/-- The points of holder i in list k. -/
def trueList (f : F.setting.Func) (T : Tb F) (k : ℕ) (g₁ : F.Dg) (g₂ : Option F.Dg) (i : p.Party) : F.Entries := let g := g₂.getD g₁
  if k = 1 then firstList (f.outs i g₁) else if k = 2 then secondList (f.outs i g₁) (f.outs i g) ((weightsAt T g).getD 0)
  else if k = 3 then thirdList (f.outs i g₁) else fourthList (f.outs i g) key.1.2 i
def trueSlots (f : F.setting.Func) (T : Tb F) (k : ℕ) (g₁ : F.Dg) (g₂ : Option F.Dg) (a : F.σ) : F.Entries := Entries.at (trueList key f T k g₁ g₂) (.inr a)
/-- All that list k reads is fixed. -/
def Ready (f : F.setting.Func) (T : Tb F) (k : ℕ) (g₁ : F.Dg) (g₂ : Option F.Dg) : Prop :=
  (f.made g₁).isSome ∧ (k ≠ 1 → ∃ g, g₂ = some g ∧ (f.made g).isSome ∧ (weightsAt T g).isSome)
/-- The number of the list that a holder may still test. -/
def level : F.Stage → ℕ | .idle | .joined => 0 | .listed l .. => l.number | .opened .. | .second .. => 2 | .stopped | .stored _ => 5
/-- The label of a stage. -/
def labelOf : F.Stage → Option F.Label | .listed l .. | .opened l .. | .second l _ => some l | _ => none

/-! ## The tie -/
/-- The copy modulo q less the key, and the sums of the masks m in both rings, from the first batch. -/
def gapOf (f : F.setting.Func) (g : F.Dg) (e : Entry) : Fq := let a := F.keyAt e
  ((trueOpened f g).value a.1 a.2.1 a.2.2 : Fq) - 4 - F.toQ (slotsAt f g .res (.r a.1 a.2.2) a.2.1) - coefficient key.2 e
def maskLong (f : F.setting.Func) (g : F.Dg) (k : Fin 12) : ℕ := (F.long.out (slotsAt f g .long (.m k) F.base) (F.lane F.first .long)).val
def maskRes (f : F.setting.Func) (g : F.Dg) (k : Fin 12) : Fq := F.toQ (slotsAt f g .res (.m k) F.base)
/-- The copies differ, and all twelve tests can hold. -/
def Lucky (f : F.setting.Func) (g : F.Dg) (c : Frame.Weights) : Prop := gapOf key f g ≠ 0 ∧ ∀ k,
  ∑ e, c k e * gapOf key f g e = maskLong f g k - maskRes f g k ∨ ∑ e, c k e * gapOf key f g e = maskLong f g k - 2 ^ 64 - maskRes f g k
/-- Names on the true slots, and chains from them, avoid the digests that were inputs before the first pass, and later weights are not lucky. -/
structure Clear (f : F.setting.Func) (T : Tb F) (g : F.Dg) (Old : Finset F.Dg) : Prop where
  name : ∀ g' x d, nameAt T (.inl (.second g' (trueOpened f g), x)) = some d → d ∉ Old
  chain : ∀ r d e a, d ∉ Old → chainAt T r d e = some a → a.1 ∉ Old
  weights : ∀ d c, d ∉ Old → weightsAt T d = some c → ¬ Lucky key f g c

/-- The invariant, for at most c counted calls in all. -/
structure Inv (c : ℕ) (s : F.Home) (f : F.setting.Func) (T : Tb F) : Prop where
  reach : Reach C C' X (star C' false key) (shownKey key) (s, f)
  named : ∀ rid B, f.records rid = some B → nameAt T B.x = some rid
  leads : ∀ rid B g, f.records rid = some B → B.first = some g → Leads T rid g
  macs : ∀ l i j y, macAt T l i j y ≠ none → l.number < level (s.stage j) ∨ (Ready f T l.number l.first l.second ∧ y = trueList key f T l.number l.first l.second i)
  own : ∀ j l o₁ o₂ y, s.stage j = .listed l o₁ o₂ y → Ready f T l.number l.first l.second ∧ y = trueList key f T l.number l.first l.second j
  shown : ∀ j l, labelOf (s.stage j) = some l → ∀ k v, l.shown[k]? = some v → Ready f T (k + 1) l.first l.second ∧ v = trueSlots key f T (k + 1) l.first l.second
  below : ∀ j l o₁ o, s.stage j = .opened l o₁ o → ∀ i, o.number i ≠ 2 ^ 64 - 1
  top : ∀ rid B g o x, f.records rid = some B → B.x = .inl (.second g o, x) → ∀ i, o.number i ≠ 2 ^ 64 - 1
  clear : ∀ g, Passed f .first g → ∃ Old, #Old ≤ c ∧ Clear key f T g Old
  sound : Sound key false f s

/-! ## Masks of dealers outside C', drawn again before each turn -/
variable (F) in
abbrev Raw := (F.Keys × F.σ × F.bits.Lane → Fin (2 ^ 33)) × (Fin 12 → Fin (2 ^ 56))
def conv (y : Raw F) : F.setting.Priv := ((fun i => (y.1 i).val, fun k => (y.2 k).val), (fun i => (y.1 i).val, fun k => (y.2 k).val))
variable (F) in
abbrev Cells := F.Dg × p.Party → Raw F
/-- The record asks for a first batch that has not passed. -/
def Hides (B : F.setting.Record) : Prop := B.first = none ∧ ∃ x, B.x = .inl (.first, x)
def fillF (c : Cells F) (f : F.setting.Func) : F.setting.Func := { f with
  records := fun rid => (f.records rid).map fun B =>
    if Hides B then { B with priv := fun j => if j ∈ C' then B.priv j else (B.priv j).map fun _ => conv (c (rid, j)) } else B }
def fill (c : Cells F) (s : Mid F) : Mid F := (s.1, fillF C' c s.2.1, s.2.2)
def late (x : Move' F) (s : Mid F) : O F (x.Ans × Mid F) := sample (unif (Cells F)) >>= fun c => middle C C' N X ν false key x (fill C' c s)

/-- The weight of a call in counted calls, for passes with at most l replies. -/
def weight (l : ℕ) : Move' F → ℕ
  | .engine (.hash _) | .engine (.pass ..) => l + 1 | .collect .. | .start .. | .weights _ => 1 | _ => 0
end LargeTables.Run.Over.Bad
