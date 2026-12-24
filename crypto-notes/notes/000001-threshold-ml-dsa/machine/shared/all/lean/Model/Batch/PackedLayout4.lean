import Model.Batch.PackedLayout3
set_option linter.unusedSectionVars false
namespace MM.Packed
open Lean.Grind MM Sys MM.Index

variable {F E : Type} [Field F] [Field E] {ι : Type} [DecidableEq ι]

def evalF (ev : Atom → F) (φ : Form F) : F := lsum φ.1 (fun t => t.1 * ev t.2) + φ.2
def evalS (σ : Nat → F) (ev : Atom → F) (s : RelSpec F) : F :=
  lsum s.sg (fun t => t.1 * σ t.2) + lsum s.pr (fun t => evalF ev t.1 * evalF ev t.2) + evalF ev s.lin

def ideal (c : Nat) (msk mxd : Nat → RelSpec F) (σ : Nat → Nat → F) : Nat → Atom → Nat → F
  | 0, _, _ => 0
  | r + 1, .res i, g => evalS (fun z => σ z g) (fun a => ideal c msk mxd σ r a g) (msk i)
  | r + 1, .mres p, g => mix 8 1 (fun e => evalS (fun z => σ z (e / c)) (fun a => ideal c msk mxd σ r a (e / c))
      (mxd (c * (p / c) + e % c))) (c * g + p % c)

namespace Layout
open Lay
variable {T : Task} {L : Layout F E ι T}

def last (L : Layout F E ι T) (σ : Nat → Nat → F) (j g : Nat) : F :=
  evalS (fun z => σ (isrc T z) g) (fun a => ideal T.c L.msk L.mxd (fun z => σ (isrc T z)) 11 a g) (L.fin j)

theorem AtomOk.mono {r r' : Nat} (h : r ≤ r') {a : Atom} (ha : L.AtomOk r a) : L.AtomOk r' a := by
  cases a <;> exact ⟨ha.1, Nat.lt_of_lt_of_le ha.2 h⟩

theorem evalS_congr {r : Nat} {s : RelSpec F} (hs : L.SpecOk r s) {σ σ' : Nat → F} {ev ev' : Atom → F}
    (e0 : ∀ t ∈ s.sg, σ t.2 = σ' t.2) (e : ∀ a, L.AtomOk r a → ev a = ev' a) : evalS σ ev s = evalS σ' ev' s := by
  have f : ∀ φ, L.FormOk r φ → evalF ev φ = evalF ev' φ := fun φ hφ => by
    unfold evalF; rw [lsum_congr fun t ht => by rw [e _ (hφ t ht)]]
  unfold evalS
  rw [f _ hs.2.2, lsum_congr (l := s.sg) fun t ht => by rw [e0 t ht],
    lsum_congr (l := s.pr) fun t ht => by rw [f _ (hs.2.1 t ht).1, f _ (hs.2.1 t ht).2]]

end Layout
end MM.Packed
