import Refine.LargeEngine.Statement.Dealing
import Refine.LargeEngine.Statement.Places
/-! # The claims on supply.rs, wedge.rs and places.rs, in four groups -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.points (Terms)
open large_engine.program (Shape Code)
open large_engine.supply (Kind)
open seed_engine (Abort)
open Common (Bytes)

/-- What the planes g put into slot s in lane i, as factors of these unknowns. -/
def inSlot (ρ : Ring) (l : List (Unknown ρ)) (g : Grid) (s i : ℕ) : Pt ρ :=
  ∑ u ∈ range l.length, (g.val u i : Pt ρ) * ((l.getD u []).map fun y => if y.1 = s then y.2 else 0).sum
/-- **The word lies on one polynomial,** whose degree is under the count of slots and free holders. It has the points of x at the free holders,
and its slots hold the given values plus the unknowns. -/
def Completes : Prop := ∀ (F : Frame) ρ x values count i, F.Ok ρ → let z := F.complete ρ x values count
  ∃ P : Polynomial (Pt ρ), P.degree < (slotsOf F.t F.κ + F.free : ℕ) ∧
    (∀ s < slotsOf F.t F.κ, P.eval (slotAt ρ s) = (values.map (inSlot ρ (F.given ρ) · s i)).getD 0 + inSlot ρ (F.unknown ρ) z.2 s i) ∧
    (∀ k < F.free, P.eval (pointAt F.t ρ (F.holder k)) = (x.map (·.point ρ (F.holder k) i)).getD 0) ∧
    ∀ r < F.others, P.eval (pointAt F.t ρ (F.holder (F.free + r))) = z.1.point ρ r i
/-- **Two forms, read beside sections 2 and 6 of specs/large-engine.md.** The number of turns is the least up to 16 and n with the greatest ⌊ℓ τ / n⌋ / τ. Off
the widest ring and on disjoint spans in order, the values of extend are
the sums, under the given weights, of the points that it gives the first holders. In a span whose dealer is one of these and has a unit weight in the first sum,
only its point moves, and this sum meets the next holder. -/
def Meant : Prop := (∀ n idle, 1 ≤ n → let τ := turnsOf n idle; 1 ≤ τ ∧ τ ≤ min n 16 ∧ ∀ k, 1 ≤ k → k ≤ min n 16 →
    idle * k / n * τ ≤ idle * τ / n * k ∧ (k < τ → idle * k / n * τ < idle * τ / n * k)) ∧
  ∀ ρ x y nodes spans, ρ ≠ .Huge → spans.Pairwise (fun a b => a.1 + a.2.1 ≤ b.1) → let z := extend ρ x y nodes spans
    (∀ r i, z.1.point ρ r i = ∑ k ∈ range nodes, y.getD (r * nodes + k) 0 * z.2.point ρ k i) ∧
    ∀ s ∈ spans, s.2.2 < nodes → IsUnit (y.getD s.2.2 0) → ∀ i, s.1 ≤ i → i < s.1 + s.2.1 →
      z.1.point ρ 0 i = x.point ρ nodes i ∧ ∀ k ≠ s.2.2, z.2.point ρ k i = x.point ρ k i
def OnFrames : Prop := Weighs ∧ Framed ∧ Fitted ∧ Meeting ∧ Completes ∧ Informs
def OnSupply : Prop := Pooled ∧ Piled ∧ Listed ∧ Chose ∧ Handed ∧ Gathered
def OnDeal : Prop := Trios ∧ Wedged ∧ Unwedged ∧ Dealing ∧ Merged ∧ Meant
def OnPlaces : Prop := Ordered ∧ Carried ∧ Computed
/-- After each place of the stream a string under q follows. -/
def Rich (s : Source) : Prop := ∀ i, (belowQ s.1 i).isSome
/-- **The premises can be met.** Draws have a value off residues, and on rich streams, which exist. On the list of 25 holders a pool is in
shape, the wedge serves lanes and gates, and it leaves zero covers to pair keys. -/
def SupplyMet : Prop := (∀ t me (s : Taps) ρ, (ρ = .Q → ∀ x ∈ s.out ++ s.inn ++ s.trio, Rich x) →
    (∀ code count first, ringOf code = ρ → CodeOk t.slots.val code → (deal t me code count first s).isSome) ∧
    ∀ shape runs values, (choose t ρ me shape runs values s).isSome) ∧
  Rich (fun _ => 0, 0) ∧ ∀ t, IsList t 25 8 5 → let p : Pool := ⟨t, .Bit, 1, 0⟩
    p.Ok ∧ Sound t ∧ Serves t (.Wire .Lanes) p.words ∧ Serves t .Gate p.words ∧ ¬ Serves t (.Zero true) p.words ∧ p.Deals 8 ∧ ¬ p.Deals 9

end Refine.LargeEngine
