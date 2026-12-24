import Sylvanite.Spec.Lemmas.Math.Nizk.Inst
import Sylvanite.Spec.Nizk.Inst
import Sylvanite.Proof.Math.Nizk.Prob
import Sylvanite.Proof.Math.Nizk.TailBAlg
import Sylvanite.Proof.Math.Sampler.Positions
import Sylvanite.Proof.Math.Privacy.Defs
import Sylvanite.Proof.Math.Ntt
/-!
Laws of the challenge streams: samplers on the two streams are independent, the projection matrices have independent
`Bin_1` entries, and `Raw.mat` rarely fails.
-/
open ENNReal
namespace Sylvanite.Nizk
open Privacy Sampler

variable {B : ℕ}

/-- Samplers run on the two streams are independent. -/
theorem Raw.law_pair {α β : Type} {p : Sampler α} {p' : Sampler β} {n n' : ℕ} (h : Reads p n)
    (h' : Reads p' n') (hB : n ≤ 17 * B) (hB' : n' ≤ 17 * B) :
    (U (Raw B)).map (fun x => ((p.run (x.stream 0)).1, (p'.run (x.stream 1)).1)) =
      p.dist.bind fun a => p'.dist.map fun b => (a, b) := by
  rw [← h.uniform_run_blocks hB, ← h'.uniform_run_blocks hB']
  have e : (fun x : Raw B => ((p.run (x.stream 0)).1, (p'.run (x.stream 1)).1)) =
      (fun y : (Fin B → Block) × (Fin B → Block) =>
        ((p.run (Hash.flat (extend y.1))).1, (p'.run (Hash.flat (extend y.2))).1)) ∘
        finTwoArrowEquiv _ := rfl
  rw [e, ← PMF.map_comp, uniform_map_equiv, uniform_prod, PMF.map_bind, PMF.bind_map]
  simp only [PMF.map_comp]
  rfl

/-- The integer `Bin_1` matrix on stream `sid`. -/
def Raw.binZ (x : Raw B) (sid : Fin 2) (J c : ℕ) : Matrix (Fin J) (Fin c) ℤ :=
  Matrix.of fun i j => bin1Entry (x.stream sid) c i j

theorem Raw.bin_eq (q : ℕ) (x : Raw B) (sid : Fin 2) {J c : ℕ} (i : Fin J) (j : Fin c) :
    x.bin q c sid i j = (x.binZ sid J c i j : ℤ) := rfl

/-- The two projection matrices are independent with independent `Bin_1` entries. -/
theorem Raw.law_bin {J₀ c₀ J₁ c₁ : ℕ} (hJ₀ : 4 ∣ J₀) (hc₀ : 8 ∣ c₀) (hJ₁ : 4 ∣ J₁) (hc₁ : 8 ∣ c₁)
    (hB₀ : J₀ / 4 * (c₀ / 8) ≤ 17 * B) (hB₁ : J₁ / 4 * (c₁ / 8) ≤ 17 * B) :
    (U (Raw B)).map (fun x => (x.binZ 0 J₀ c₀, x.binZ 1 J₁ c₁)) =
      (binMat pairDiff (Fin J₀) (Fin c₀)).bind fun R₀ =>
        (binMat pairDiff (Fin J₁) (Fin c₁)).map fun R₁ => (R₀, R₁) := by
  have := Raw.law_pair (reads_bin1Matrix J₀ c₀) (reads_bin1Matrix J₁ c₁) hB₀ hB₁
  simp only [run_bin1Matrix hJ₀ hc₀, run_bin1Matrix hJ₁ hc₁, dist_bin1Matrix hJ₀ hc₀,
    dist_bin1Matrix hJ₁ hc₁] at this
  exact this

section
variable {q bits : ℕ} [NeZero q]

omit [NeZero q] in
theorem Raw.mat_none (hb : bits ≤ 64) (h2 : 2 ^ bits ≤ 2 * q) {r n : ℕ} {ι : Type}
    (ix : ι ≃ Fin n) (hB : r * n * 256 ≤ 17 * B) :
    Pr (U (Raw B)) (fun x => x.mat q bits r ix = none) ≤ (r * n : ℕ) * (2 ^ 256)⁻¹ :=
  (Pr_mono' _ fun _ hx => Option.map_eq_none_iff.1 hx).trans (Raw.unif_none hb h2 hB)
end

end Sylvanite.Nizk
