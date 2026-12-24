import TCB.Means
/-! # Contracts that leave no choice -/
namespace PQ
open Spec.Keccak (little)

/-- A call that has results may not fail, and its inputs determine the results. -/
def Meaning.Determined (μ : Meaning) : Prop :=
  ∀ i o o', μ.pre i → o.map (·.length) = μ.sig.outSizes → o'.map (·.length) = μ.sig.outSizes → μ.post i o →
    ¬μ.fails i ∧ (μ.post i o' → o = o')

/-- The return value 1. -/
def one : Bytes := [1, 0, 0, 0, 0, 0, 0, 0]

theorem little_inj : ∀ {a b : Bytes}, a.length = b.length → little a = little b → a = b
  | [], [], _, _ => rfl
  | x :: a, y :: b, l, e => by
    have := x.isLt
    have := y.isLt
    simp only [little, List.foldr_cons] at e
    rw [BitVec.eq_of_toNat_eq (show x.toNat = y.toNat by omega), little_inj (a := a) (b := b) (by simpa using l) (by unfold little; omega)]

theorem same_word {a b : Bytes} {n} (h : a.length = 8) (k : b.length = 8) (e : little a = n) (f : little b = n) : a = b :=
  little_inj (h.trans k.symm) (e.trans f.symm)

theorem lengths2 {o : List Bytes} {m n} (h : o.map (·.length) = [m, n]) : ∃ a b, o = [a, b] ∧ a.length = m ∧ b.length = n :=
  match o, h with
  | [a, b], h => ⟨a, b, rfl, by simpa using h⟩

theorem lengths3 {o : List Bytes} {l m n} (h : o.map (·.length) = [l, m, n]) :
    ∃ a b c, o = [a, b, c] ∧ a.length = l ∧ b.length = m ∧ c.length = n :=
  match o, h with
  | [a, b, c], h => ⟨a, b, c, rfl, by simpa using h⟩

theorem lengths1 {o : List Bytes} {n} (h : o.map (·.length) = [n]) : ∃ a, o = [a] ∧ a.length = n :=
  match o, h with
  | [a], h => ⟨a, rfl, by simpa using h⟩

/-- Nothing is seen of inputs that are all secret. -/
theorem hidden {i : List Bytes} {l : List Bool} (h : ∀ b ∈ l, b = false) : ((i.zip l).filter (·.2)).map (·.1) = [] := by
  rw [List.map_eq_nil_iff, List.filter_eq_nil_iff]
  exact fun x hx => by simp [h _ (List.of_mem_zip hx).2]

/-- On the inputs `i`, at most `n` hashes may leak, each of the kind `p`. -/
def Meaning.Lists (μ : Meaning) (i : List Bytes) (n : Nat) (p : Hash → Prop) : Prop :=
  ∃ l, μ.hashes (μ.seen i) = some l ∧ l.length ≤ n ∧ ∀ h ∈ l, p h

theorem length_grid {α : Type} (a b : Nat) (f : Nat → Nat → α) : ((List.range a).flatMap fun i => (List.range b).map (f i)).length = a * b := by
  simp [List.length_flatMap, List.map_const']

end PQ
