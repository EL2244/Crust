import OracleKit.Model
/-! Flip densities, collisions, slots and walks. Definitions only. Thin J q says that J has density at most q, In J v that a cell holds a value in J, and Off A Γ₀ Γ that Γ equals Γ₀ outside A. -/
open Finset Classical Matrix DepthBound
open scoped BigOperators
noncomputable section
namespace OracleKit

variable {X Y Dg : Type} [Fintype X] [Fintype Y]

/-- The values y for which adding (x, y) changes whether B holds. -/
def Flips (B : DB X Y → Prop) (Γ : DB X Y) (x : X) (y : Y) : Prop :=
  ¬ (B (Function.update Γ x (some y)) ↔ B (Function.update Γ x none))
/-- The entries outside A and the inputs A number at most T. -/
def Room (T : ℕ) (A : Finset X) (Γ : DB X Y) : Prop := #{x | x ∉ A ∧ Γ x ≠ none} + #A ≤ T
/-- B reads only the cells in R. -/
def Reads (B : DB X Y → Prop) (R : X → Prop) : Prop := ∀ Γ Γ', (∀ x, R x → Γ x = Γ' x) → B Γ → B Γ'
/-- Each digest has density at most p. -/
def Flat (dig : Y → Dg) (p : ℝ) : Prop := ∀ v, Thin (dig · = v) p
/-- Two cells x and x' with R x x' hold values with the same digest. -/
def Collide (dig : Y → Dg) (R : X → X → Prop) (Γ : DB X Y) : Prop :=
  ∃ x x' y y', x ≠ x' ∧ R x x' ∧ Γ x = some y ∧ Γ x' = some y' ∧ dig y = dig y'

/-- Slot b seeks the digest v b, and the cells El b are eligible for it. -/
structure Slots (X Y Dg ι : Type) where
  dig : Y → Dg
  v : ι → Dg
  El : ι → Finset X
namespace Slots
variable {ι : Type} (s : Slots X Y Dg ι)
def Fills (Γ : DB X Y) (b : ι) (x : X) : Prop := x ∈ s.El b ∧ In (s.dig · = s.v b) (Γ x)
/-- At most one eligible cell has the digest of each slot. -/
def Q (Γ : DB X Y) : Prop := ∀ b x x', s.Fills Γ b x → s.Fills Γ b x' → x = x'
/-- The same cells fill the same slots. -/
def SameCells (Γ Γ' : DB X Y) : Prop := ∀ b x, s.Fills Γ b x ↔ s.Fills Γ' b x
/-- The same pattern: the same cells, with the same full values. -/
def Same (Γ Γ' : DB X Y) : Prop := s.SameCells Γ Γ' ∧ ∀ b x, s.Fills Γ b x → Γ x = Γ' x
end Slots

/-- From the inputs found so far, latest first, a walk names a digest and the eligible inputs, or stops as complete. -/
structure Walk (X Y Dg : Type) where
  dig : Y → Dg
  nxt : List X → Option (Dg × Finset X)
namespace Walk
variable (k : Walk X Y Dg)
/-- The walk finds the entries l in Γ. -/
inductive Finds (Γ : DB X Y) : List X → Prop
  | nil : Finds Γ []
  | cons {l v El x} : Finds Γ l → k.nxt l = some (v, El) → x ∈ El → In (k.dig · = v) (Γ x) → Finds Γ (x :: l)
/-- On every database the walk stays in the link cells, names at most L digests, and any one input is
eligible for at most m of them. -/
structure Bounded (Link : X → Prop) (L m : ℕ) : Prop where
  link : ∀ l v El, k.nxt l = some (v, El) → ∀ x ∈ El, Link x
  len : ∀ Γ l, k.Finds Γ l → k.nxt l ≠ none → l.length < L
  few : ∀ Γ l x, k.Finds Γ l → (l.tails.countP fun l' => ∃ v El, k.nxt l' = some (v, El) ∧ x ∈ El) ≤ m
end Walk

/-- Each input names links, each with a digest and the eligible inputs, which lie in lower classes. -/
structure Links (X Y Dg : Type) (h : ℕ) where
  dig : Y → Dg
  cls : X → Fin h
  lnk : X → Finset (Dg × Finset X)
  low : ∀ x, ∀ l ∈ lnk x, ∀ x' ∈ l.2, cls x' < cls x
namespace Links
variable {h : ℕ} (k : Links X Y Dg h)
/-- The inputs that links reach from z. -/
inductive Reach (Γ : DB X Y) (z : X) : X → Prop
  | top : Reach Γ z z
  | down {x' l x} : Reach Γ z x' → l ∈ k.lnk x' → x ∈ l.2 → In (k.dig · = l.1) (Γ x) → Reach Γ z x
/-- The links of the inputs reached. -/
def met (Γ : DB X Y) (z : X) : Finset (Dg × Finset X) := (univ.filter (k.Reach Γ z)).biUnion k.lnk
/-- R covers inputs that are eligible for one link. Outside collisions, at most m links lead into any one class, and any one
input is eligible for at most μ links. -/
structure Bounded (R : X → X → Prop) (m μ : ℕ) : Prop where
  cover : ∀ x, ∀ l ∈ k.lnk x, ∀ a ∈ l.2, ∀ b ∈ l.2, R a b
  slots : ∀ Γ z j, ¬ Collide k.dig R Γ → #{l ∈ k.met Γ z | ∃ x ∈ l.2, k.cls x = j} ≤ m
  share : ∀ Γ z x, ¬ Collide k.dig R Γ → #{l ∈ k.met Γ z | x ∈ l.2} ≤ μ
/-- g z needs an entry at z, and reads only the entries reached. -/
structure Local (g : X → DB X Y → Prop) : Prop where
  entry : ∀ z Γ, g z Γ → Γ z ≠ none
  reads : ∀ z Γ Γ', (∀ x, k.Reach Γ z x ∨ k.Reach Γ' z x → Γ x = Γ' x) → g z Γ → g z Γ'
/-- g z needs every link to be filled, and reads only the entry at z and which inputs fill the links. -/
structure Full (g : X → DB X Y → Prop) : Prop where
  entry : ∀ z Γ, g z Γ → Γ z ≠ none
  reads : ∀ z Γ Γ', Γ z = Γ' z → (∀ l ∈ k.met Γ z, ∀ x ∈ l.2, In (k.dig · = l.1) (Γ x) ↔ In (k.dig · = l.1) (Γ' x)) →
    g z Γ → g z Γ'
  full : ∀ z Γ, g z Γ → ∀ l ∈ k.met Γ z, ∃ x ∈ l.2, In (k.dig · = l.1) (Γ x)
end Links

end OracleKit
