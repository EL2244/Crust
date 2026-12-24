import Quantum.Proof.RangeGameRule
import Common.Prog
import Common.Oracle
/-! # Lazy tables as uniform tables on finitely many named cells -/
noncomputable section
namespace Quantum.Range
open Classical Common
open scoped ENNReal
variable {Z C α : Type} {V : Z → Type}

/-- Let the calls of p lie in the image of a one-to-one map e from a finite type. If the mean on fixed oracles reads
them through e alone, the lazy mean is the mean over uniform values at the cells e c. -/
theorem tables_named (hT : Tables) [∀ z, Fintype (V z)] [∀ z, Nonempty (V z)] [Fintype C] (e : C → Z) [Fintype ((c : C) → V (e c))]
    (he : Function.Injective e) (p : Prog Z V α) (hp : ∀ F : Finset Z, (∀ c, e c ∈ F) → Within (fun _ => Set.univ) F p)
    (φ : α → ℝ≥0∞) (G : ((c : C) → V (e c)) → ℝ≥0∞) (hG : ∀ u, G u ≠ ⊤)
    (h : ∀ v : (z : Z) → V z, ∑' a, fixed v p a * φ a = G fun c => v (e c)) :
    (∑' a, lazy (fun z => unif (V z)) p (fun _ => none) a * φ a).toReal = avg fun u => (G u).toReal := by
  let F : Finset Z := Finset.univ.image e
  have mem (c : C) : e c ∈ F := Finset.mem_image_of_mem e (Finset.mem_univ c)
  let ε : C ≃ F := Equiv.ofBijective (fun c => ⟨e c, mem c⟩) ⟨fun c c' hc => he (congrArg Subtype.val hc), fun z => by
    obtain ⟨c, _, hc⟩ := Finset.mem_image.1 z.2
    exact ⟨c, Subtype.ext hc⟩⟩
  let Φ : ((z : F) → V z) ≃ ((c : C) → V (e c)) := (Equiv.piCongrLeft (fun z : F => V z) ε).symm
  rw [hT Z α V F p (fun _ => Classical.arbitrary _) φ (hp F mem)]
  have each (u : (z : F) → V z) : ∑' a, fixed (fun z => if h : z ∈ F then u ⟨z, h⟩ else Classical.arbitrary _) p a * φ a =
      G (Φ u) := by
    rw [h]
    exact congrArg G (funext fun c => dif_pos (mem c))
  simp only [each]
  rw [Equiv.sum_comp Φ G, Fintype.card_congr Φ, ENNReal.toReal_div, ENNReal.toReal_sum fun u _ => hG u, avg]
  simp
theorem avg_move {A B : Type} [Fintype A] [Fintype B] (e : A ≃ B) (f : B → ℝ) : avg (fun a => f (e a)) = avg f := by
  rw [avg, avg, Equiv.sum_comp e f, Fintype.card_congr e]
end Quantum.Range
