import Sylvanite.Spec.Math.Quantum.MultiLocal
/-!
Initial state of `Reg.listed` via `listE`; `onLeft (listE κ n) A` equals `onList (onHeld A)`; a program commuting with
`A` still commutes after `MProg.onList`.
-/
open Matrix
set_option linter.unusedSectionVars false
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure

variable {Q₁ Q₂ Y β α : Type} {R₁ : Q₁ → Type} {R₂ : Q₂ → Type} {RY : Y → Type} {k : ℕ} {D₂ : Finset Q₂}
  {M : Reg Q₁}
variable [DecidableEq Q₂] [∀ q, Fintype (R₂ q)] [∀ q, Nonempty (R₂ q)] [DecidableEq Q₁]
  [∀ q, Fintype (R₁ q)] [∀ q, Nonempty (R₁ q)] {K : Type} [LinearOrder K] (κ : M.D ↪ K) (n : ℕ)
  {A : Matrix M.W M.W ℂ}

theorem init_listE [DecidableEq (Held R₂ D₂ k × SDb (M := M.held R₂ D₂ k) R₁ κ n)] (w) :
    (Reg.listed κ R₁ R₂ D₂ k n).init.1 w =
      if (listE κ n w).2 = listZ κ n then M.init.1 (listE κ n w).1 else 0 := by
  classical
  obtain ⟨⟨w, a⟩, s⟩ := w
  have : (s.db = fun _ => none) ↔ s = (listZ κ n).2 :=
    ⟨fun h => SDb.db_injective (h.trans rfl), fun h => h ▸ rfl⟩
  split_ifs with e
  · obtain ⟨e₁, e₂⟩ := Prod.ext_iff.1 e
    exact (if_pos (this.2 e₂)).trans (if_pos e₁)
  · by_cases h : s.db = fun _ => none
    · exact (if_pos h).trans (if_neg fun h' => e (Prod.ext h' (this.1 h)))
    · exact if_neg h

theorem onLeft_listE [i : DecidableEq (Held R₂ D₂ k × SDb (M := M.held R₂ D₂ k) R₁ κ n)] :
    onLeft (listE (R₁ := R₁) (R₂ := R₂) (D₂ := D₂) (k := k) κ n) A =
      onList (M := M.held R₂ D₂ k) R₁ κ n (onHeld A) := by
  ext ⟨⟨v, a⟩, s⟩ ⟨⟨w, b⟩, t⟩
  by_cases h : s = t
  · refine Eq.trans ?_ (onList_pos (by exact h)).symm
    by_cases h' : a = b
    · exact (if_pos (Prod.ext h' h)).trans (if_pos h').symm
    · exact (if_neg fun e => h' (congrArg Prod.fst e)).trans (if_neg h').symm
  · exact (if_neg fun e => h (congrArg Prod.snd e)).trans (onList_neg (by exact h)).symm

theorem onList_commutes [DecidableEq (Held R₂ D₂ k × SDb (M := M.held R₂ D₂ k) R₁ κ n)]
    {c : MProg β R₁ R₂ M D₂ k Y RY α} (h : c.Commutes A) (L) :
    (c.onList κ n L).Commutes (onLeft (listE κ n) A) := by
  rw [onLeft_listE, MProg.onList]
  induction h generalizing L with
  | pure a => exact .pure _
  | sample p c _ ih => exact .sample p _ fun b => ih b L
  | query x c h _ ih =>
    erw [Comp.simE, CProg.runS_bind]
    exact (compileM_commutes κ n h L).bind fun o => by cases o; exacts [.pure _, ih _ _]

end Sylvanite.Quantum
