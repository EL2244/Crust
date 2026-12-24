import Ml87.Glaze.Moulin.Proof.Engine.FormAskVia
import Ml87.Glaze.Moulin.Proof.Engine.FormNum
-- A copy of `Moulin.Proof.Engine.FormAskHop`, cut to what is used here, with no constant changed.
noncomputable section
namespace Moulin.Engine.Hiding
open Classical Finset
open scoped ENNReal
variable {G : Setup} {α ι : Type}

theorem hop (hH : Hints) [Fintype ι] (d : ι → ℕ) (a : ℕ) (l : Dist) (μ : List ℝ) (m : ℕ) (hd : ∀ i, d i ∣ 16384)
    (hf : Fit a l μ) (p : (ι → O) → AskM G ι α) (P : (ι → O) × Hint (Steps G) ι → Steps G α)
    (hon : ∀ x, hintsOn x (p x).run = P (x, hintOn x)) (hfrom : ∀ (h : Hidden d) x, hintsFrom h (p x).run = P (x, hintFrom h))
    (hp : ∀ x, Proper d a μ (p x).run [] m) :
    Dom (cost d a l μ m) 0 (source false d a l μ >>= P) (source true d a l μ >>= P) ∧
      Dom (cost d a l μ m) 0 (source true d a l μ >>= P) (source false d a l μ >>= P) := by
  obtain ⟨ha, hl2, hl1, hμl, hμ, hv1, hv2⟩ := hf
  have key := hH G ι α d a l μ m (fun x => (p x).run) hd ha hl2 hl1 hμl hμ hv1 hv2 hp
  have e1 : source false d a l μ >>= P =
      (do let x : ι → O ← family fun i => elt (d i) (draw (G := G) l); hintsOn x (p x).run) := by
    simp only [source, Bool.false_eq_true, ↓reduceIte, bind_assoc, pure_bind, hon]
  have e2 : source true d a l μ >>= P = (do
      let h ← hidden d a l μ; let x : ι → O ← family fun i => hard (G := G) (d i)
      hintsFrom h (p (h.known + (a : ℤ) • x)).run) := by
    simp only [source, ↓reduceIte, bind_assoc, pure_bind, hfrom]
  rw [e1, e2]
  exact key

end Moulin.Engine.Hiding
