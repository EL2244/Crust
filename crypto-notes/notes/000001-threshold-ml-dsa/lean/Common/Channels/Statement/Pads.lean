import Common.Oracle
/-! # Pads show the honest sum and nothing else

The honest parties `H` share a uniform value for each pair. Party `i` fixes a value `x`, adds the values of its pairs with
greater parties and subtracts those with lesser ones, and later shows the result. This is all that happens at one view:
parties with another view read other values, so they are parties that never show here. -/
noncomputable section
namespace Common.Channels.Pads
open Classical Finset Function
variable {Id M : Type} [LinearOrder Id] [AddCommGroup M] [Fintype M]

inductive Call (Id M : Type) | fix (i : Id) (x : M) | reveal (i : Id)
/-- The signed sum of the values that `i` shares with the parties of the list, drawn as they are first read. -/
def share (i : Id) : List Id → (Id × Id → Option M) → PMF (M × (Id × Id → Option M))
  | [], T => .pure (0, T)
  | j :: l, T => (match T (min i j, max i j) with | some y => PMF.pure y | none => unif M).bind fun y =>
    (share i l (update T (min i j, max i j) (some y))).map (Prod.map ((if i < j then y else -y) + ·) id)
variable (H : Finset Id)
/-- The real pads. The state holds the values of pairs and the padded messages. -/
def real : Call Id M → (Id × Id → Option M) × (Id → Option M) → PMF (M × (Id × Id → Option M) × (Id → Option M))
  | .fix i x, s => if i ∈ H ∧ s.2 i = none then
      (share i ((H.erase i).sort (· ≤ ·)) s.1).map fun r => (0, r.2, update s.2 i (some (x + r.1))) else .pure (0, s)
  | .reveal i, s => .pure ((s.2 i).getD 0, s)
/-- The ideal pads. The state holds the fixed values and the messages shown. A message is uniform, but for the last one,
which makes up the sum of the values. -/
def ideal : Call Id M → (Id → Option M) × (Id → Option M) → PMF (M × (Id → Option M) × (Id → Option M))
  | .fix i x, s => .pure (0, if i ∈ H ∧ s.1 i = none then update s.1 i (some x) else s.1, s.2)
  | .reveal i, s => if s.1 i = none ∨ (s.2 i).isSome then .pure ((s.2 i).getD 0, s) else
      (if ∀ j ∈ H.erase i, (s.2 j).isSome then PMF.pure (∑ j ∈ H, (s.1 j).getD 0 - ∑ j ∈ H.erase i, (s.2 j).getD 0)
        else unif M).map fun m => (m, s.1, update s.2 i (some m))
/-- **Pads.** No program tells the two apart. -/
def Claim : Prop := ∀ (Id M α : Type) [LinearOrder Id] [AddCommGroup M] [Fintype M] (H : Finset Id)
  (A : Prog (Call Id M) (fun _ => M) α), (lawWith (real H) A (fun _ => none, fun _ => none)).map Prod.fst =
    (lawWith (ideal H) A (fun _ => none, fun _ => none)).map Prod.fst
end Common.Channels.Pads
