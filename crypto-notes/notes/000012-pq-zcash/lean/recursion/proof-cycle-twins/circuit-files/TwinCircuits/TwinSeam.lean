import TwinCircuits.CheckOnBytes
import TwinCircuits.TwinAgainstFixed
/-! g is the twin of the files P, and the main theorem (log form) holds for it. -/
namespace RecursiveGate.Gt
open TowerProofs RecursiveVerifier RecursiveVerifier.ProductDecider RecursiveVerifier.WholeMessageStep TwinCircuits.FileTests
variable (g : Gt) (kg : Bool) (P : ℕ → ByteArray) (ν : ℕ → ℕ → ℕ)
/-- the glue rows are P's, read through ν; M = the moved words: with true blocks, any outputs that meet P's glue have a table; P's tables are those whose extra words hold what the blocks give -/
def Twin : Prop := ∀ i ∈ g.R.ids, let s := (GenericNodeText.txt (TwinCircuits.tvT kg) g.R g.X i).2; let M := mvs (if g.wd i then g.xb i else fun _ => false) s (g.a i s).var; let W := RowsW (g.R.s i) (g.R.kl i)
  (∀ n v, Gl n (g.R.C i) v ↔ Gl n (P i) (v ∘ ν i)) ∧ (∀ G x v z, W G x v → Gl (2 ^ ((g.R.s i).nb + 2)) (P i) z → (∀ c ∉ M.map (·.1), z c = v c) → ∃ y, W (Gm (g.R.C i)) x y ∧ (∀ m ∈ M, y m.1 = v m.1 ∧ y m.2 = z m.1) ∧ ∀ c ∉ M.map (·.2), y c = v c) ∧
  (∀ y, (∀ p ∈ g.prs kg i (g.nar i y), p.u = p.r) ↔ ∀ m ∈ M, y m.2 = y m.1) ∧ ∀ x y, W (Gm (g.R.C i)) x y → (∀ m ∈ M, y m.2 = y m.1) → W (Gm (P i)) x y
variable {g kg P ν}
theorem twinEnd {J} (t : g.okT kg = true) (f : g.twinOf kg P ν J = true) : g.Twin kg P ν ∧ (∀ Q, type_of% (twinB t Q)) ∧ type_of% (@Rg.stay g.R) :=
  ⟨fun _ m => have ⟨⟨a, b⟩, c⟩ := spTwin t f m; ⟨fun n _ => twin_iff a n, fun _ _ _ _ => free_set a b, c, fun _ _ => back a b⟩, twinB t, @Rg.stay g.R⟩
#print axioms twinEnd
end RecursiveGate.Gt
