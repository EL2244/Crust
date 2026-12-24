import RobustTables.Statement.Run.Game
import SeedEngine.Proof.ChainTable

/-! # The run for `u`: the check on values

The steps of the check, read on the values under the points, and what an observer of the opened values can compute of them. -/
noncomputable section
namespace RobustTables.Run
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open RobustTools (Wording Tallying Committing holding room extend)
open Firm Firm.Course
open scoped ENNReal
variable {p : Profile} {X : Firm p} {Y : X.Course} [Fintype X.R.Slot] [Fintype X.R.R₁]

/-- The values `e_u = u - r`. -/
def reply (v : Under) : Name → Fin 256 → Short := fun a => (fun i => (product (v.x a) v.s i : Short)) - v.r a
/-- The values of the simulator: a nonce and a key of zero, and `r = -e_u`. -/
def blank (v : Under) : Under := ⟨0, 0, -reply v⟩
/-- The entry for a level and a node. -/
def maskAt (μ : Y.Masks) (n m : ℕ) : Y.Λ := if h : n < Y.deep ∧ m < 15 then μ.1 (⟨n, h.1⟩, ⟨m, h.2⟩) else 0
/-- The block counts of a batch, empty if its check has no fold. -/
def levels (Y : X.Course) (b : Name) : List ℕ := (Y.blocks b).getD []
variable (u : Y.Sight) (v : Under) (μ : Y.Masks) (b : Name)
/-- The first claim on values. -/
def startV : Triple X.R.Slot Y.Λ where
  X s k := (List.ofFn (u.joined b (fun a i => ((v.x a).1 i : X.R.R₁)) s) ++ List.ofFn (u.joined b (fun a i => Y.twice ((v.x a).2 i : X.R.R₂)) s) ++
    [if s ∈ Y.zone b then μ.2 s else 0]).getD k 0
  Y _ k := (List.ofFn (fun i => Y.emb (v.s.1 i : X.R.R₁)) ++ List.ofFn fun i => Y.emb (v.s.2 i : X.R.R₁)).getD k 0
  Z s := ∑ a ∈ (X.attempts b).toFinset with Y.slotOf a = s, ∑ c, u.weight a c * Y.emb (X.R.up₁ (v.r a c) + X.R.up₁ (u.first.1 a c))
/-- The claim on values after `n` levels. -/
def foldedV (l : List ℕ) : ℕ → Triple X.R.Slot Y.Λ
  | 0 => startV u v μ b
  | n + 1 => (foldedV l n).next Y.node (l.getD n 0) (l.drop (n + 1)).prod default (fun m => maskAt μ n m + u.kept n m) (u.coin n)
/-- The values of the parts of the tested wires. -/
def testedV : Option X.R.Slot → X.R.Slot → Y.Λ := match Y.blocks b with
  | some l => (foldedV u v μ b l l.length).tested (u.opened b)
  | none => let c := startV u v μ b; fun | none, s => SeedEngine.inner 2816 (c.X s) (c.Y s) - c.Z s | some _, _ => 0
/-- The values of the tested wires. -/
def wires (i : Option X.R.Slot) : Y.Λ := ∑ s, testedV u v μ b i s
/-- The values that the levels and Open show on this view: the inner products less their masks, and the last left factors. -/
def opens : Y.Masks := let l := levels Y b
  (fun x => ∑ s, (foldedV u v μ b l x.1).part Y.node (l.getD x.1 0) (l.drop (x.1 + 1)).prod (Y.node x.2) s - μ.1 x,
    fun s => if s ∈ Y.zone b then (foldedV u v μ b l l.length).X s 0 else μ.2 s)
/-- The masks of one level, or those of Open. -/
def part (Y : X.Course) : Option ℕ → Y.Masks →+ Y.Masks
  | some n => ⟨⟨fun μ => (fun x => if x.1.val = n then μ.1 x else 0, 0), by ext <;> simp⟩, fun _ _ => by ext x <;> simp [ite_add_ite]⟩
  | none => ⟨⟨fun μ => (0, μ.2), rfl⟩, fun _ _ => by simp⟩
/-- The masks that serve in the round after the replies so far. -/
def cell : Option ℕ := if u.said.length ≤ (levels Y b).length then some (u.said.length - 1) else none
/-- The value in a slot of an element of round 1. -/
def slotted (Y : X.Course) (e : Name → Fin 256 → Short) (b : Name) (x : Fin Y.most × Fin 256) (s : X.R.Slot) : X.R.R₁ :=
  ∑ a ∈ (X.attempts b).toFinset with Y.group a = x.1 ∧ Y.slotOf a = s, X.R.up₁ (e a x.2)
variable (e : Name → Fin 256 → Short) (o : Y.Masks)
/-- The error of the claim after `n` levels, from the true `e_u` and the values `o` that the levels have shown. -/
def errorAt : ℕ → Y.Λ
  | 0 => ∑ a ∈ (X.attempts b).toFinset, ∑ c, u.weight a c * Y.emb (X.R.up₁ (e a c - u.first.1 a c))
  | n + 1 => let δ m := maskAt o n m - u.kept n m; let k := (levels Y b).getD n 0
    lag Y.node (2 * k - 1) 0 (u.coin n) * (errorAt n - ∑ m ∈ Ico 1 k, δ m) + ∑ m ∈ Ico 1 (2 * k - 1), lag Y.node (2 * k - 1) m (u.coin n) * δ m
/-- Generators of the ideal of the tested wires, from the same data. -/
def gens : Option X.R.Slot → Y.Λ
  | none => errorAt u b e o (levels Y b).length
  | some s => if Y.blocks b ≠ none ∧ s ∈ Y.zone b then o.2 s - u.opened b s else 0
/-- No coin of a level meets a node. -/
def Fair : Prop := ∀ i < (levels Y b).length, i + 1 < u.said.length → ¬ SeedEngine.Meets Y.node (u.coin i)
/-- The first view is an earlier state of the second. -/
def Before (u u' : Y.Sight) : Prop := u.name = u'.name ∧ u.said <+: u'.said

/-! ## Masks that serve once -/
section Cells
variable {B K D M : Type} [AddCommGroup M] [Fintype M] (part : K → M →+ M) (fn : D → M → M)
/-- New masks for a batch, or a look at a value under one part of them. -/
inductive Cell (B K D : Type) | fresh (b : B) | read (b : B) (k : K) (d : D)
abbrev Cell.Val (M : Type) : Cell B K D → Type | .fresh _ => Unit | .read .. => M
/-- The part `k` of the masks hides the part `k` of the value. -/
def Hides (k : K) (f : M → M) : Prop := ∀ μ, (unif M).map (fun δ => part k (f (μ + part k δ))) = (unif M).map (part k)
/-- Masks are drawn at once, and a part is struck out when it has served. The set holds the parts that may serve. -/
def eager : (x : Cell B K D) → (B → M) × Set (B × K) → PMF (x.Val M × (B → M) × Set (B × K))
  | .fresh b, s => (unif M).map fun μ => ((), update s.1 b μ, s.2 ∪ {y | y.1 = b})
  | .read b k d, s => if (b, k) ∈ s.2 ∧ Hides part k (fn d) then
      .pure (part k (fn d (s.1 b)), update s.1 b (s.1 b - part k (s.1 b)), s.2 \ {(b, k)}) else (unif M).map fun δ => (part k δ, s)
/-- Each look gives a uniform value. -/
def late : (x : Cell B K D) → Unit → PMF (x.Val M × Unit)
  | .fresh _, _ => .pure ((), ())
  | .read _ k _, _ => (unif M).map fun δ => (part k δ, ())
end Cells

end RobustTables.Run
