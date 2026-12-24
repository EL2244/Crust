import Model.PF2.TopNum
import Model.PF.Prod
namespace E2E.PF2
open Lean.Grind MM Fields Classical Skel Skel.Dist Skel.Prog Skel.U
attribute [local irreducible] unifT draws keyLaw matLaw xaLaw tab

theorem univY_ne : univ Y ≠ [] := fun h => by have := mem_univ (α := Y) fun _ => 0; rw [h] at this; cases this
theorem succF2_eq (E : Env) (n : Nat) (A : Adv2) : succF2 E n A = fkey.E fun k => if k.pass then win (game2 E k n A) [] else 0 := by
  unfold succF2
  refine E_congr _ fun k => ?_
  split
  · simp only [Dist.Pr, Prog.out, sysH, E_map, E_bind, E_pure, id]; rfl
  · rfl
theorem ar1 {a b c d u v : Rat} (h1 : a ≤ b) (h2 : b ≤ c + u) (h3 : c ≤ d + v) {w : Rat} (h4 : u ≤ w) : a ≤ d + (w + v) := by grind
theorem front (h1 : StLazy) (h2 : StChalIx) (h3 : StPool) (h4 : StGood) (h5 : StCount) (h6 : StBlocks) (hp : StmtPool)
    (E : Env) (n qH qM : Nat) (A : Adv2) (a : Budget Q2.isHash A qH) (b : Budget Q2.isMsg A qM) :
    succF2 E n A ≤ (fkey.E fun k => if k.pass then winF E k n A else 0) + δ2 n qH qM := by
  have L0 : 0 ≤ δ2 n qH qM := Rat.add_nonneg (Rat.le_trans (poolLoss_nonneg n qH qM) (pool_le n qH qM))
    (div_nonneg' (Rat.pow_nonneg (Rat.add_nonneg (Rat.add_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)) (by decide)))
      (Rat.pow_nonneg (by decide)))
  rw [succF2_eq]
  refine Rat.le_trans (E_mono _ (g := fun k => (if k.pass then winF E k n A else 0) + δ2 n qH qM) fun k => ?_) ?_
  · split
    · obtain ⟨c1, c2, -⟩ := h5 E k n A qH qM a b
      have s1 : win (game2 E k n A) [] ≤ win ((pool n).realGame (prog3 E k n A)) [] :=
        lazy_le_of_under univY_ne _ _ _ ind ind fun O _ => Rat.le_trans (h1 E k n A O) (h3 h2 E k n A O)
      have s2 := hp _ _ _ _ _ (pool n) (univ Y) _ _ _ nodup_univ mem_univ ⟨[]⟩ ⟨fun _ => 0⟩ (h4 n) (prog3 E k n A) _ _ c1 c2
        [] ind fun x => ⟨ind_nonneg x, ind_le_one x⟩
      exact ar1 s1 s2 (h6 E k n A qH qM a b) (pool_le n qH qM)
    · rw [Rat.zero_add]; exact L0
  · rw [E_add, E_const]
    have := Rat.mul_le_mul_of_nonneg_right fkey.mass_le_one L0
    rw [Rat.one_mul] at this
    exact Rat.add_le_add_left.2 this
theorem ar2 {s x d e : Rat} (h1 : s ≤ x + e) (h2 : d + e ≤ s) : d ≤ x ∧ 0 ≤ s - (d + e) ∧ s - (d + e) ≤ x - d := by grind
theorem hopG_of (s1 : StLazy) (s2 : StChalIx) (s3 : StPool) (s4 : StGood) (s5 : StCount) (s6 : StBlocks) (s7 : StLow) (s9 : StmtPool) :
    StmtG ko2 := by
  intro H hH n qH qM A h1 h2 hδ
  have L0 : 0 ≤ δ2 n qH qM := Rat.add_nonneg (Rat.le_trans (poolLoss_nonneg n qH qM) (pool_le n qH qM))
    (div_nonneg' (Rat.pow_nonneg (Rat.add_nonneg (Rat.add_nonneg Rat.natCast_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)) (by decide)))
      (Rat.pow_nonneg (by decide)))
  have a : envLaw.E (fun E => succF2 E n (A E)) ≤
      (envLaw.E fun E => fkey.E fun k => if k.pass then winF E k n (A E) else 0) + δ2 n qH qM := by
    refine Rat.le_trans (E_mono _ fun E => front s1 s2 s3 s4 s5 s6 s9 E n qH qM (A E) (h1 E) (h2 E)) ?_
    rw [E_add, E_const]
    have := Rat.mul_le_mul_of_nonneg_right envLaw.mass_le_one L0
    rw [Rat.one_mul] at this
    exact Rat.add_le_add_left.2 this
  obtain ⟨b1, b2, b3⟩ := ar2 a hδ
  exact Rat.le_trans (pow_le_pow_left b2 b3 _) (s7 H hH n _ A
    (fun E ρ t => (s5 E ⟨fun _ => 0, fun _ => 0⟩ n (A E) qH qM (h1 E) (h2 E)).2.2 ρ t) b1)

end E2E.PF2
