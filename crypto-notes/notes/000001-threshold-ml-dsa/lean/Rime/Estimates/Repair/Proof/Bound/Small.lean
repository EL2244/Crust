import Rime.Estimates.Proof.Bound.Small
import Rime.Estimates.Repair.Proof.Bound.Fit
import Rime.Estimates.Repair.Proof.Bound.SmallKey
import Rime.Estimates.Repair.Proof.CoverTop
noncomputable section
set_option exponentiation.threshold 600
namespace Rime.Estimates.Repair.Bound
open Rime.Estimates.Bound
variable [Caps]
open Classical Real Finset Shared.Games Shared.GamesRime Common Rime.Estimates.Repair.Keygen
export Rime.Estimates.Bound (row_caps work_small masked_small chosen_ok)
theorem cover_small {ρ : Row} (hl : ρ ∈ rows) {W : World ρ.n} {C' : PieceSet (Masked.setting ρ W)} {ld} (f : Fit C' ld) :
    #(cover C') ≤ 56 := by
  obtain ⟨n10, -, -, -⟩ := row_caps ρ hl
  have e := (covered (Masked.setting ρ W) C' (row_sizes ρ hl).2.1 f.sub).2.2.1
  have : ρ.n * (ρ.n + 1) ≤ 10 * 11 := Nat.mul_le_mul n10 (by omega)
  exact e.trans (by change ρ.n * (ρ.n + 1) / 2 + 1 ≤ 56; omega)
theorem sized {p : Route} (hp : ∀ G, Few G → p.width G ≤ 8) (toll : Cheap p.S) (Q : Quantum p) : Sized p := fun _ hδ => by
  obtain ⟨κ, hκ, rfl⟩ := Bound.exists_scale hδ
  rw [show κ * (1 / 2 ^ 73) / 2 ^ 29 = κ * (1 / 2 ^ 102) by ring]
  intro ρ hl W C' ld A q d h N f cap mv ⟨w, a, s⟩ c H
  obtain ⟨n10, t8, parts, k⟩ := row_caps ρ hl
  have hN := w.2.2.2.2
  have l := few hl f
  have g : Few (Masked.setting ρ W) := ⟨n10, show #W.C ≤ 7 by omega, parts⟩
  have u := Q ρ hl W C' ld chosen f chosen_ok A q d h N a s
  have b : termsFlags p C' chosen c ld A.shadow (Gains.quantum q d h) N ≤ κ * (302 / 2 ^ 76) :=
    whole_small hκ (low_quantum w (by norm_num)) (low_quantum w (by norm_num)) (exact_quantum w) g (hp _ g) toll cap mv
      (cover_small hl f) (work_small hl) hN H.1 fun r hr v' L =>
      masked_small hκ (L.under (fun _ h => max_le h (by norm_num)) (by omega)) hl cap l (by omega) (H.2 r hr)
  have z := search_le w (n := (16 * ρ.K + 12) * (N + 2))
    ((Nat.mul_le_mul (show 16 * ρ.K + 12 ≤ 2 ^ 14 by omega) (show N + 2 ≤ 2 ^ 94 by omega)).trans (by norm_num))
  exact ⟨(u.1 c).trans (b.trans (by linarith only [hκ])), fun e => by
    subst e; exact u.2.trans ((add_le_add b (max_le (by norm_num) z)).trans (by linarith only [hκ]))⟩
end Rime.Estimates.Repair.Bound
