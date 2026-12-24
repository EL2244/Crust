import RecursiveNode.JoinedDerivation
/-! The tie that Good, GoodFrame leave to the caller. The objects are bound by for all; on objects of the pinned kinds (the frame check reads the constants ka, kt, t0, t1 and the lengths from its
    arguments) Lost, LostHeader are a collision on two headers that differ in a word that both hashes read, or a preimage of the one public string. -/
namespace CompiledCircuits.FrameRows
open Leaf TowerField
variable (ka kt t0 t1 : Dg)
def Pre (x : Ob) : Prop := realC 0 (n64 (33 + 2 ^ 32 * 27)) (d4 (x.σ 0) 308) kt ⟨255, 0, 0, 0⟩ = (t0, t1)
def Pin (x : Ob) : Prop := x.1.g.kt = kt ∧ x.1.g.t0 = t0 ∧ x.1.g.t1 = t1
variable {ka kt t0 t1}
theorem Pin.pre {x : Ob} (p : Pin kt t0 t1 x) (h : x.Hit) : Pre kt t0 t1 x := by obtain ⟨rfl, rfl, rfl⟩ := p; exact h
theorem read_ne {a b : Nat → K} (h : d4 a 6 ≠ d4 b 6) : ∃ i < 10, a i ≠ b i := Classical.byContradiction fun n => h <| by
  have e : ∀ i < 10, a i = b i := fun i l => Classical.byContradiction fun w => n ⟨i, l, w⟩
  simp [d4, e]
theorem lost2_pin {m l} (p : ∀ x ∈ l, Pin kt t0 t1 x.1) (n : ∀ a ∈ m :: heads2 l, 10 ≤ a.1) (h : LostHeader ka m l) :
    (∃ a ∈ m :: heads2 l, ∃ b ∈ m :: heads2 l, kx (fV realC) 0 a.1 a.2 ka = kx (fV realC) 0 b.1 b.2 ka ∧ ∃ i, i < a.1 ∧ i < b.1 ∧ a.2 i ≠ b.2 i) ∨ ∃ x ∈ l, Pre kt t0 t1 x.1 :=
  h.imp (fun ⟨a, u, b, v, e, d⟩ => let ⟨i, j, w⟩ := read_ne d; ⟨a, u, b, v, e, i, Nat.lt_of_lt_of_le j (n a u), Nat.lt_of_lt_of_le j (n b v), w⟩) fun ⟨x, u, h⟩ => ⟨x, u, (p x u).pre h⟩
theorem lost_pin {n m l} (p : ∀ x ∈ l, Pin kt t0 t1 x) (g : 10 ≤ n) (h : Lost n ka m l) :
    (∃ a ∈ m :: heads l, ∃ b ∈ m :: heads l, kh (fV realC) 0 n a ka = kh (fV realC) 0 n b ka ∧ ∃ i < n, a i ≠ b i) ∨ ∃ x ∈ l, Pre kt t0 t1 x :=
  h.imp (fun ⟨a, u, b, v, e, d⟩ => let ⟨i, j, w⟩ := read_ne d; ⟨a, u, b, v, e, i, Nat.lt_of_lt_of_le j g, w⟩) fun ⟨x, u, h⟩ => ⟨x, u, (p x u).pre h⟩
end CompiledCircuits.FrameRows
#print axioms CompiledCircuits.FrameRows.lost2_pin
#print axioms CompiledCircuits.FrameRows.lost_pin
