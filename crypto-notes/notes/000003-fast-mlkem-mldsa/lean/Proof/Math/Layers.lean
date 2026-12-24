/-! # A loop over layers with a counter of roots -/
namespace PQ.Math

/-- The counter of roots is `a len` before the layer of `len` and `b len` after it. -/
def chain (a b : Nat → Nat) : Nat → List Nat → Bool
  | _, [] => true
  | m, l :: ls => m == a l && chain a b (b l) ls

theorem fold_layers {P : Type} (F : P × Nat → Nat → P × Nat) (L : P → Nat → P) (I : P → Prop) (a b : Nat → Nat) (ls : List Nat)
    (h : ∀ w l, l ∈ ls → I w → F (w, a l) l = (L w l, b l) ∧ I (L w l)) (w : P) (m : Nat) (hc : chain a b m ls = true) (hw : I w) :
    (ls.foldl F (w, m)).1 = ls.foldl L w := by
  induction ls generalizing w m with
  | nil => rfl
  | cons l ls ih =>
    simp only [chain, Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨e, i⟩ := h w l (.head _) hw
    rw [List.foldl_cons, List.foldl_cons, hc.1, e]
    exact ih (fun w l hl => h w l (.tail _ hl)) _ _ hc.2 i

end PQ.Math
