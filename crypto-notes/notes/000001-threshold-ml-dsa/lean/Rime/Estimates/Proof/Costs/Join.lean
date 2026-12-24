import Rime.Estimates.Proof.Costs.Box
import Rime.Proof.Tools.All
noncomputable section
namespace Rime.Estimates.Costs
open Classical Function Shared.Games Shared.GamesRime Common Rime.Estimates.Keygen
variable {I Q α I' Q' α' I'' Q'' α'' D : Type} {R : Q → Type} {R' : Q' → Type} {R'' : Q'' → Type}
theorem profile_of {L : Layer I R α I' R' α'} {o o'} {data : L.σ → D} {ans c} (h : L.Reads o o' data ans c) : L.Profile o o' c :=
  (tools.solves _ _ _ _ _ _ _ _ _ L o o' data ans c h).1
theorem profile_comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' o'' c c'} (h : L.Profile o o' c)
    (h' : L'.Profile o' o'' c') : (L.comp L').Profile o o'' fun k => c (c' k) :=
  (tools.passes _ _ _ _ _ _ _ _ L o o' c h).2.2 _ _ _ _ L' o'' c' h'
def Covered (L : Layer I R α I' R' α') (o : Q → Bool) (o' : Q' → Bool) (c : ℕ → ℕ) (n : ℕ) : Prop :=
  L.Profile o o' c ∧ Free L o (every o') n
theorem Covered.comp {L : Layer I R α I' R' α'} {L' : Layer I' R' α' I'' R'' α''} {o o' o'' c c' n n'} (h : Covered L o o' c n)
    (h' : Covered L' o' o'' c' n') (one : c' 1 ≤ 1) : Covered (L.comp L') o o'' (fun k => c (c' k)) (n + n') :=
  ⟨profile_comp h.1 h'.1, (free_comp h.2 (rate_of h'.1 one le_rfl) (by rw [low_every]; exact h'.2)).mono (by omega)⟩
theorem paid_grid (F : Rest.Core.Frame) (w) :
    Covered (Rest.Core.toGrid F w) Rest.Core.Call.isOra (fun _ => false) (fun _ => 1) (9 * ((F.tries + 1) * F.na) + 16) :=
  ⟨profile_of (Rest.Core.profiles F w).1, (boxFree.2 F).1 w⟩
theorem paid_sis (F : Rest.Core.Frame) : Covered (Rest.Core.toSis F) Rest.Core.Call.isOra (fun _ => true) id (16 * ((F.tries + 1) * F.na) + 16) :=
  ⟨profile_of (Rest.Core.profiles F .unset).2.2.1, (boxFree.2 F).2⟩
end Rime.Estimates.Costs
