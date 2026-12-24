import Rime.Mldsa87.Proof.HashBytes.WideHide
import Rime.Mldsa87.Proof.HashBytes.WideMath
import Rime.Mldsa87.Proof.HashBytes.WidePatch
import Rime.Mldsa87.Proof.HashBytes.WideShape
import Rime.Mldsa87.Proof.HashBytes.WideSlot
import Rime.Mldsa87.Proof.HashBytes.WideTurn
noncomputable section
namespace Rime.Mldsa87.Wide
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.Keygen
theorem hidden_of {v : Gains} {n : ℕ} {a b x : ℝ} (ha : 0 ≤ a)
    (h : Near a b (v.hideX 1 n (1 / 2 ^ 1400)) (v.hideE 1 n (1 / 2 ^ 1400))) (l : b ≤ x) : a ≤ hidden v n x :=
  chains.2.2.2 _ _ _ _ ha (chains.2.2.1 _ _ _ _ _ _ _ (by linarith) le_rfl h)
theorem joins (tl : Tools) (key : Keygen.Claims) (steps : Whole.Steps) : Joins := by
  intro G T C whole l c C' ld w A v N rest more s f e p b n B D hl hr
  obtain ⟨n₁, b₁, -⟩ := (passing tl G T).1 C whole A v (.counted 0) N n
  obtain ⟨n₂, b₂⟩ := (passing tl G T).2.1 B (v.under (weight whole) 0) N n₁
  have p₂ : Pos (typedGains whole v) := fun _ _ => p _ _
  have b₃ : (typedGains whole v).Bounds Call.isOra D := b₂ (b₁ b)
  have u := steps G T C whole l C' ld w ((narrow _ Whole.Ask.Reply _ (Bare C) (.hash <| .a ·) fun _ A => A).run A)
    (typedGains whole v) N s f e
  simp only [commutes G T C whole A] at u
  have k : (game T c).chance D ≤ solvers.terms T c C' ld w D (typedGains whole v) N fun r => rest ((planted T C' ld r).run B) := by
    refine (key.1 G T c C' ld w _ _ N f p₂ b₃ n₂).trans (key.2.1 G T c C' ld w _ _ N _ _ p₂ fun r _ => ?_)
    change (dealtGame T c C').chance ((toDealt T C' ld r).run _) ≤ _
    rw [Patched.plants tl G T c C' ld r B f.count]
    exact hr r
  obtain ⟨σ, sl⟩ := Slot.slotting tl G T C' ld w l f e C whole
  exact hidden_of ENNReal.toReal_nonneg (Hid.hides tl facts.2.2 _ _ _ _ _ _ _ _ _ _ _ _ A sl v N b n)
    ((Swap.exact tl _ _ _ _ _ _ _ _ _ _ _ _ A sl).trans_le ((u p₂ b₃ n₂).trans (add_le_add (hl.trans (add_le_add k le_rfl)) le_rfl)))
end Rime.Mldsa87.Wide
