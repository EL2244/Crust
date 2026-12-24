import Common.Channels.Statement
/-! # From a PRF under many keys to a PRF under one

The advantage under many keys is the sum of the advantages of one solver for each key that the distinguisher uses. Keys
are counted in the order of their first use, so the count is that of the keys in use and not of the calls. -/
noncomputable section
namespace Common.Channels
open Classical Function Suite
variable {O H K X Y : Type} {RO : O → Type} [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y]

/-- On each path the handles in `s` and those that the program calls are `n` at most. -/
def Handles (n : ℕ) : Prog (O ⊕ H × X) (Two RO fun _ => Y) Prop → Finset H → Prop
  | .ret _, _ => True
  | .draw _ k, s => ∀ b, Handles n (k b) s
  | .ask (.inl _) k, s => ∀ r, Handles n (k r) s
  | .ask (.inr y) k, s => (insert y.1 s).card ≤ n ∧ ∀ r, Handles n (k r) (insert y.1 s)
/-- The handles in the order of first use, the keys, and the table of a random function. -/
abbrev Mixed (H K X Y : Type) := List H × (H → Option K) × (H × X → Option Y)
/-- The list with `h` at its end, if it is new. -/
def seen (L : List H) (h : H) : List H := if h ∈ L then L else L ++ [h]
/-- Handles before number `m` get a random function, number `m` gets the challenge, and later ones get `F`. -/
def around1 (F : K → X → Y) (m : ℕ) :
    (c : O ⊕ H × X) → Mixed H K X Y → Prog (O ⊕ X) (Two RO fun _ => Y) (Two RO (fun _ => Y) c × Mixed H K X Y)
  | .inl y, s => .ask (.inl y) fun r => .ret (r, s)
  | .inr y, s => let L := seen s.1 y.1; let j := L.idxOf y.1
    if j < m then (fun r => (r.1, L, s.2.1, r.2)) <$> lookup s.2.2 y
    else if j = m then .ask (.inr y.2) fun r => .ret (r, L, s.2)
    else (fun r => (F r.1 y.2, L, r.2, s.2.2)) <$> lookup s.2.1 y.1
/-- The solver for the key that is used as number `m`. -/
def toOneKey (F : K → X → Y) (m : ℕ) (D : Prog (O ⊕ H × X) (Two RO fun _ => Y) Prop) : Prog (O ⊕ X) (Two RO fun _ => Y) Prop :=
  Prod.fst <$> D.serve (around1 F m) ([], fun _ => none, fun _ => none)
/-- **Many keys.** -/
def ManyKeys : Prop := ∀ (O H K X Y : Type) (RO : O → Type) [Fintype K] [Nonempty K] [Fintype Y] [Nonempty Y] (E : Env O RO)
  (F : K → X → Y) (D : Prog (O ⊕ H × X) (Two RO fun _ => Y) Prop) (n : ℕ), Handles n D ∅ →
  prfMany E F D = ∑ m ∈ Finset.range n, prf E (fun k x => pure (F k x)) (toOneKey F m D)
end Common.Channels
