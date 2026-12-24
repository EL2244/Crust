import Block.Engine.Proof.HopRk
open Common Common.Subgaussian Moulin.Base
noncomputable section
namespace MoulinBlock.Engine
export Moulin.Engine (Hop.In_any Hop.Q_pos Hop.even_affine Hop.mean_pi_eval Hop.mean_pi_split QK_dvd_Q coprime_q)
end MoulinBlock.Engine
namespace MoulinBlock.Engine.Hop
open Classical Finset Function
open Common.Subgaussian (pi)
open Moulin.Engine.Hint (upto)
open scoped ENNReal
variable {G : Setup} {Ψ : (Field G → O) → ℝ≥0∞}

def ukOn (s : Crs G) (b : Fin 1 → O) (sk : O) (e0 : Fin 1 → O) (nz : Fin 656 → O) : Field G → O
  | .ka r => s.ka r * sk + e0 r | .kb r => b r + Γ • sk | .ct k => s.a k * sk + (P : ℤ) • nz k | _ => 0
def ukMean (φ : O → (Fin 1 → O) → (Fin 656 → O) → (Field G → O) → ℝ≥0∞) : ℝ≥0∞ :=
  mean (bell 1) fun sk => mean (Subgaussian.pi fun _ => bell 1) fun e0 => mean (Subgaussian.pi fun _ => bell 1) fun nz => mean flatLaw (φ sk e0 nz)
def skOn (b : Fin 657 → O) (u : Field G → O) : Field G → O
  | .ka r => b (r.castAdd 656) | .kb r => u (.kb r) | .ct k => (P : ℤ) • b (k.natAdd 1) | _ => 0
def twoOn (s : Crs G) (sk : O) (e0 : Fin 1 → O) (nz : Fin 656 → O) (u : Field G → O) : Field G → O
  | .ka r => s.ka r * sk + e0 r | .kb r => u (.kb r) | .ct k => s.a k * sk + (P : ℤ) • nz k | _ => 0
def threeOn (u : Field G → O) : Field G → O | .ka r => u (.ka r) | .kb r => u (.kb r) | .ct k => u (.ct k) | _ => 0
theorem stageMean_two (s : Crs G) (j : Party G) :
    stageMean 2 s j Ψ = ukMean fun sk e0 nz u => Ψ (blank j u (twoOn s sk e0 nz u)) := by
  have h (rk sk uk e2 e3 e0 e1 nz u) : stage 2 s j rk sk uk e2 e3 e0 e1 nz u = blank j u (twoOn s sk e0 nz u) := by
    funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> simp [stage, blank, twoOn]
  simp only [stageMean, ukMean, h, Base.mean_const]
theorem stageMean_three (s : Crs G) (j : Party G) : stageMean 3 s j Ψ = mean flatLaw fun u => Ψ (blank j u (threeOn u)) := by
  have h (rk sk uk e2 e3 e0 e1 nz u) : stage 3 s j rk sk uk e2 e3 e0 e1 nz u = blank j u (threeOn u) := by
    funext f; rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | _ | _ | _ | _ | _ <;> simp [stage, blank, threeOn]
  simp only [stageMean, h, Base.mean_const]
theorem flat_split {κ : Type} [Fintype κ] {e : κ → Field G} (he : Injective e) (hk : ∀ k f, f.merged = (e k).merged → f = e k)
    (hs : ∀ k, (e k).merged.stride = 1)
    {N : ℕ} (hN : N ∣ Q) (hm : ∀ k, modOf (e k).merged = N) {a : ℤ} (ha : IsCoprime a N) (c : κ → O) (φ : (Field G → O) → ℝ≥0∞) :
    mean flatLaw φ = mean (Subgaussian.pi fun _ : κ => even 1 Q) fun b => mean flatLaw fun u =>
      φ (Function.extend e (fun k => pos N (a • b k + c k)) u) := by
  have he' : Injective fun k => (e k).merged := fun _ _ h => he (hk _ _ h)
  have ext (b : κ → O) (x : Field oneSeat → O) : Function.extend e b (fun f => x f.merged) =
      fun f => Function.extend (fun k => (e k).merged) b x f.merged := funext fun f => by
    by_cases h : ∃ k, e k = f
    · obtain ⟨k, rfl⟩ := h
      rw [he.extend_apply, he'.extend_apply]
    · rw [extend_apply' _ _ _ h, extend_apply' _ _ _ fun ⟨k, h'⟩ => h ⟨k, (hk k f h'.symm).symm⟩]
  rw [flatLaw, Base.mean_map, mean_pi_split _ he']
  simp only [hs, hm, Base.mean_map, ext]
  exact (mean_pi_map _ (fun k x => pos N (a • x + c k))
    (fun k => even_affine (one_dvd _) Q_pos hN ha (In_any _)) _).symm
theorem ka_inj : Injective (Field.ka (G := G)) := fun _ _ h => by simpa using h
theorem kb_inj : Injective (Field.kb (G := G)) := fun _ _ h => by simpa using h
theorem ct_inj : Injective (Field.ct (G := G)) := fun _ _ h => by simpa using h
theorem ka_own (r) (f : Field G) (h : f.merged = (Field.ka (G := G) r).merged) : f = .ka r := by
  cases f <;> simp_all [Field.merged]
theorem kb_own (r) (f : Field G) (h : f.merged = (Field.kb (G := G) r).merged) : f = .kb r := by
  cases f <;> simp_all [Field.merged]
theorem ct_own (k) (f : Field G) (h : f.merged = (Field.ct (G := G) k).merged) : f = .ct k := by
  cases f <;> simp_all [Field.merged]
variable (hΨ : Fair Ψ) (j : Party G)
include hΨ
theorem uk_real (A : Fin 1 → Fin 1 → O) {s : Crs G} (hk : s.ka = fun r => pos Q (-A r 0)) :
    mean (Subgaussian.pi fun _ : Fin 1 => bell 1) (fun k => mean (Subgaussian.pi fun _ : Fin 1 => bell 1) fun e => ukMean fun sk e0 nz u =>
      Ψ (blank j u (ukOn s (fun i => pos Q (∑ c, A i c * k c + e i)) sk e0 nz))) = stageMean 1 s j Ψ := by
  simp only [stageMean_one, ukMean, Fin.sum_univ_one]
  refine (mean_pi_eval _ 0 fun uk => mean (Subgaussian.pi fun _ => bell 1) fun e1 => mean (bell 1) fun sk =>
    mean (Subgaussian.pi fun _ => bell 1) fun e0 => mean (Subgaussian.pi fun _ => bell 1) fun nz => mean flatLaw fun u =>
      Ψ (blank j u (ukOn s (fun i => pos Q (A i 0 * uk + e1 i)) sk e0 nz))).trans ?_
  refine (mean_ext _ fun uk => Base.mean_comm _ _ _).trans ((Base.mean_comm _ _ _).trans (mean_ext _ fun sk => mean_ext _ fun uk =>
    (Base.mean_comm _ _ _).trans (mean_ext _ fun e0 => mean_ext _ fun e1 => mean_ext _ fun nz => mean_ext _ fun u =>
      hΨ _ _ fun f => ?_)))
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | r | _ | _ | _ | _ <;> simp only [blank, ukOn, sampleOn, modOf, Cong.refl]
  generalize Γ • sk = c
  rw [hk]
  refine Cong.of_dvd QK_dvd_Q (((cong_pos _ _).add (.refl _ _)).trans (.symm ?_))
  rw [show A r 0 * uk + e1 r + c = c - -A r 0 * uk + e1 r by ring]
  exact ((Cong.refl _ _).sub ((cong_pos _ _).mul (.refl _ _))).add (.refl _ _)
theorem uk_flat (s : Crs G) : mean (Subgaussian.pi fun _ : Fin 1 => even 1 Q) (fun b => ukMean fun sk e0 nz u =>
    Ψ (blank j u (ukOn s b sk e0 nz))) = stageMean 2 s j Ψ := by
  simp only [stageMean_two, ukMean]
  refine (Base.mean_comm _ _ _).trans (mean_ext _ fun sk => (Base.mean_comm _ _ _).trans (mean_ext _ fun e0 =>
    (Base.mean_comm _ _ _).trans (mean_ext _ fun nz => ?_)))
  rw [flat_split kb_inj kb_own (fun _ => rfl) QK_dvd_Q (fun _ => rfl) isCoprime_one_left fun r => Γ • sk]
  refine mean_ext _ fun b => mean_ext _ fun u => hΨ _ _ fun f => ?_
  rcases f with (_ | _ | _ | _ | _ | _) | _ | _ | r | _ | _ | _ | _ <;>
    simp [blank, ukOn, twoOn, modOf, Cong.refl, kb_inj.extend_apply, Function.extend_apply', (cong_pos _ _).symm]
theorem sk_real (A : Fin 657 → Fin 1 → O) {s : Crs G} (hk : s.ka = fun r => A (r.castAdd 656) 0)
    (ha : s.a = fun k => pos Q ((P : ℤ) • A (k.natAdd 1) 0)) :
    mean (Subgaussian.pi fun _ : Fin 1 => bell 1) (fun k => mean (Subgaussian.pi fun _ : Fin 657 => bell 1) fun e => mean flatLaw fun u =>
      Ψ (blank j u (skOn (fun i => pos Q (∑ c, A i c * k c + e i)) u))) = stageMean 2 s j Ψ := by
  simp only [stageMean_two, ukMean, Fin.sum_univ_one]
  refine (mean_pi_eval _ 0 fun sk => mean (Subgaussian.pi fun _ => bell 1) fun e => mean flatLaw fun u =>
    Ψ (blank j u (skOn (fun i => pos Q (A i 0 * sk + e i)) u))).trans (mean_ext _ fun sk => ?_)
  rw [← mean_pi_append (m := 1) (n := 656)]
  refine mean_ext _ fun e => mean_ext _ fun u => hΨ _ _ fun f => ?_
  rcases f with (_ | _ | _ | _ | _ | _) | k | r | _ | _ | _ | _ | _ <;>
    simp only [blank, skOn, twoOn, modOf, Cong.refl, hk, ha, (cong_pos _ _).of_dvd QK_dvd_Q]
  refine ((cong_pos _ _).smul _).trans (.symm ?_)
  rw [smul_add, ← smul_mul_assoc]
  exact ((cong_pos _ _).mul (.refl _ _)).add (.refl _ _)
theorem sk_flat (s : Crs G) : mean (Subgaussian.pi fun _ : Fin 657 => even 1 Q) (fun b => mean flatLaw fun u =>
    Ψ (blank j u (skOn b u))) = stageMean 3 s j Ψ := by
  rw [stageMean_three, flat_split ka_inj ka_own (fun _ => rfl) QK_dvd_Q (fun _ => rfl) isCoprime_one_left 0]
  refine .trans ?_ (mean_ext _ fun a => (flat_split ct_inj ct_own (fun _ => rfl) dvd_rfl (fun _ => rfl) coprime_q 0 _).symm)
  rw [← mean_pi_append (m := 1) (n := 656)]
  refine mean_ext _ fun b => mean_ext _ fun u => hΨ _ _ fun f => ?_
  rcases f with (_ | _ | _ | _ | _ | _) | k | r | _ | _ | _ | _ | _ <;>
    simp [-zsmul_eq_mul, blank, skOn, threeOn, modOf, Cong.refl, ka_inj.extend_apply, ct_inj.extend_apply,
      Function.extend_apply', (cong_pos _ _).symm]
end MoulinBlock.Engine.Hop
