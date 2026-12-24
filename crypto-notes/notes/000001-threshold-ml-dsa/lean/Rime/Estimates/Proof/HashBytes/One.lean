import Rime.Estimates.Proof.HashBytes.Base
noncomputable section
namespace Rime.Estimates.Encoding
open Function Shared.Games
variable {G : Setting} {w : Wire G} {ρ : Row} {W' : World ρ.n}
def noFlags : Masked.Point ρ W' → ℕ
  | .handle .. => 26 | .token .. => 27 | .nonce .. => 28 | .coin .. => 29 | .mask .. => 30 | .commit .. => 31 | .session .. => 32 | .challenges .. => 33
  | .estimate .. => 34
theorem name_inj (f : w.Fits) {x y : DrawName G} (hx : ∀ j k, x = .m j k → j < 2 ^ 16) (hy : ∀ j k, y = .m j k → j < 2 ^ 16)
    (e : nameParts w x = nameParts w y) : x = y := by
  cases x <;> cases y <;> simp only [nameParts, List.cons.injEq, and_true, reduceCtorEq, and_false] at e <;>
    first | rfl | exact absurd e (by decide) | skip
  rw [le16_inj (hx _ _ rfl) (hy _ _ rfl) e.2.1, f.ek e.2.2]
theorem deal_inj (hn : G.n ≤ 10) {x y : Deal G} (e : dealParts x = dealParts y) : x = y := by
  cases x <;> cases y <;> simp only [dealParts, List.cons.injEq, and_true, true_and] at e <;>
    first | rfl | exact absurd e (by decide) | exact absurd e.1 (by decide) | skip
  · rw [Subtype.ext (setNo_inj hn e)]
  · rw [bytes_inj.1 e]
theorem box_inj {b b' : Box} (e : boxBytes b = boxBytes b') : b = b' := by
  obtain ⟨u, v⟩ := List.append_inj' e (by simp); exact Prod.ext u (bytes_inj.1 v)
theorem byte_inj {r r' : Fin 64} (e : (Fin.ofNat 256 r.val) = Fin.ofNat 256 r'.val) : r = r' := by
  simp only [Fin.ext_iff, Fin.val_ofNat] at e ⊢; omega
theorem index_inj {K : ℕ} (hK : K < 1000) {k k' : Fin K} (e : le16 k = le16 k') : k = k' :=
  Fin.ext (le16_inj (by have := k.2; omega) (by have := k'.2; omega) e)
end Rime.Estimates.Encoding
