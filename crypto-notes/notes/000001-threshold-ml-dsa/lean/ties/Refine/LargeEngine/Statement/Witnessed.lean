import Refine.LargeEngine.Statement.Setup
import Refine.LargeEngine.Statement.List
import Refine.LargeEngine.Statement.Program
/-! # The premises on keys, set-ups, lists and programs can be met -/
noncomputable section
namespace Refine.LargeEngine
open Aeneas Aeneas.Std Rust large_engine Refine.SeedEngine
open large_engine.points (Terms)
open Common (Bytes)

/-- One holder runs the set-up of pair keys on the terms t to its end k, on replies that may be made from its own state, and the code has a state for
each round. -/
def PairsReach (κ : Kem) (t : Terms) (k : Ring3) : Prop := ∃ (kems : List Bytes) (d s : Bytes) (x : ℕ → Pairing × Bytes) (b : ℕ → Bytes),
  pairStart κ t 0 kems d s = .ok (x 0) ∧ (∀ i < 2, (x i).1.step κ (b i) = .ok (x (i + 1))) ∧ (x 2).1.finish (b 2) = .ok k ∧
  ∀ i < 3, ∃ c, IsPairing c (x i).1
/-- The same for keys of three, from k to k'. -/
def GroupsReach (k k' : Ring3) : Prop := ∃ (s : Bytes) (x : ℕ → Grouping × Bytes) (b : ℕ → Bytes),
  grouping k s = .ok (x 0) ∧ (∀ i < 2, (x i).1.step (b i) = .ok (x (i + 1))) ∧ (x 2).1.finish (b 2) = .ok k' ∧
  ∀ i < 3, ∃ c, IsGrouping c (x i).1

/-- **The premises can be met together,** on seven holders with two corrupt ones and two slots, and on a part with five holders. Some outside
calls have the lengths of ML-KEM, and one holder, on replies made from its own state, reaches in both set-ups keys that the code holds, with no keys of three and then with fifteen, and these give keys
on the part. Each ring has a list with one part and its points, and pads for them outside the residues. A program with a product is not refused,
and finish gives a plan with all rules. Nor is a program refused that keeps the product of a lift with m < n under a weight. -/
def KeysCanHold : Prop := Words64 → ∃ t p : Terms, IsList t 7 2 2 ∧ Valid t ∧ PartOf t p ∧ p.n.val = 5 ∧ ¬ Whole p ∧
  (∃ (_ : Ext) (κ : Kem) (k k' : Ring3), Encapsulates κ ∧ PairsReach κ t k ∧ GroupsReach k k' ∧ k.groups = [] ∧ k'.groups.length = 15 ∧
    ∀ z ∈ [k, k'], ∃ c c', Stores c z ∧ c.terms = t ∧ Among c p c') ∧
  (∀ ρ, ∃ (a : list.Part) (d : base.Data) (g : Grid), a.ring = ρ ∧ a.count.val = 8 ∧ g.count = 8 ∧ g.planes = coords ρ ∧ PartsOk [a] ∧
    AreData [d] [some (ρ, g)] ∧ Light [some (ρ, g)] ∧ (ρ ≠ .Q → ∀ j s, (underPads ρ j s g).isSome)) ∧
  (∃ c n P, Build.Built c n ∧ c.refused = false ∧ Build.finish c = some P ∧ Formed P ∧ P.terms = t ∧ ∃ s ∈ P.steps.val, s.form.products.val ≠ []) ∧
  ∃ (m : Usize) (a : U64), m.val < 17 ∧ a.val = 2 ^ (17 - m.val) ∧
    ((Build.lift .Small m none 1 >>= (Build.weighed · a) >>= fun y => Build.keep ⟨vec [y], none, none⟩) (Build.new t)).2.refused = false

end Refine.LargeEngine
