import Model.AK.CcaC
import Model.AK.Stmt
namespace E2E.AK.Cca
open MM Fields Classical Skel Skel.Dist E2E E2E.RO
attribute [local irreducible] unifT
variable {K : Kem1} {nk cm u t : Nat} {ek : K.EK} {ct : K.CT}

theorem ar2 {a p n n' w : Rat} {b : Rat} (h : a ≤ b + p) (h1 : b ≤ n' * w) (h2 : p ≤ w) (e : n = n' + 1) : a ≤ n * w := by subst e; grind
/-- On a fresh key each test hits by chance only. -/
theorem rand (dk : K.DK) (D) : ∀ (n : Nat) (c : CS K), Prog.Budget OQ.isTest D n →
    ((unifT Ky).E fun k => Z dk ct (play nk cm u t ek ct k D c)) ≤ n * (1 / 2 ^ (8 * 32)) := by
  have nn := fun n : Nat => SB.D.cast_nn n (SB.w_nonneg (8 * 32))
  induction D with
  | ret y => intro n c _; exact E_le_const _ (nn n) fun _ _ => by simp only [Z, play, Prog.run, E_pure]; exact nn n
  | coin e f ih =>
    intro n c h; simp only [Z, play, Prog.run, E_bind]; rw [E_comm]
    exact E_le_const _ (nn n) fun b hb => ih b n c (h b hb)
  | ask q f ih =>
    intro n c h
    have a : ((unifT Ky).E fun k => Z dk ct ((serve nk cm u t ek ct c q).bind fun r => play nk cm u t ek ct k (f r.1) r.2)) ≤
        (n - q.isTest : Nat) * (1 / 2 ^ (8 * 32)) := by
      simp only [Z, Prog.E_run_bind]; rw [E_comm]
      exact E_le_const _ (nn _) fun r _ => ih _ _ _ (h.2 _)
    by_cases e : ∃ c' v, q = .test c' v
    · obtain ⟨c', v, rfl⟩ := e
      have h1 : 1 ≤ n := h.1
      refine ar2 (QK.E_le_off (fun k => decide (bytesOf k = v)) (fun _ => E_le_const _ (by decide) fun _ _ => ind_le_one _)
        (fun _ => E_nonneg _ fun _ => ind_nonneg _) fun k z => ?_) a ?_ ?_
      · have z := of_decide_eq_false z
        rw [play, if_neg (show ¬ Names k (OQ.test c' v) from z)]; exact Rat.le_refl
      · exact Rat.le_trans (le_of_eq' (E_congr _ fun k => (SB.I_eq _).symm)) (SB.bytes_point 32 v)
      · rw [show (1 : Rat) = (1 : Nat) from rfl, ← Rat.natCast_add]; congr 1; exact (Nat.sub_add_cancel h1).symm
    · refine Rat.le_trans (E_mono _ fun k => ?_) (Rat.le_trans a (SB.D.cast_le (Nat.sub_le ..) (SB.w_nonneg _)))
      rw [play, if_neg fun z => by cases q <;> first | exact z | exact e ⟨_, _, rfl⟩]; exact Rat.le_refl
theorem play_bud (k : Ky) (D) : ∀ (n : Nat) (c : CS K), Prog.Budget OQ.isUse D n → (play nk cm u t ek ct k D c).Budget (fun _ => 1) n := by
  induction D with
  | ret y => intro _ _ _; trivial
  | coin e f ih => intro n c h b hb; exact ih b n c (h b hb)
  | ask q f ih =>
    intro n c h
    have a := fun y c => (ih y _ c (h.2 y)).mono (Nat.sub_le ..)
    unfold play; split
    · trivial
    cases q <;> dsimp only [serve, Prog.bind]
    case test => exact a ..
    all_goals intro y _; dsimp only
    · exact a ..
    · split
      · exact fun b _ => b.elim
      · split
        · exact a ..
        · exact fun _ _ => a ..
    · split
      · exact a ..
      · split
        · exact ⟨h.1, fun _ => ih _ _ _ (h.2 _)⟩
        · exact a ..
    · exact a ..
theorem ar3 {w a r f δ g x : Rat} (h : w ≤ a + f + g) (h1 : f ≤ δ) (h2 : r ≤ x) (h3 : 0 ≤ g) : w ≤ a - r + (δ + (g + g) + x) := by grind
theorem slot {δ γ : Rat} (G : K.toKem.Good δ γ) (hγ : 0 ≤ γ) {nd q} {D : Prog (OQ K) (OA K) Unit} (h1 : D.Budget OQ.isUse nd) (h2 : D.Budget OQ.isTest q) :
    W (one K.gen (unifT Ky) none nk cm u t) D (hs {} none none) ≤ advCCA K.toKem (ccaA nk cm D u t) + (δ + (nd * γ + nd * γ) + q * (1 / 2 ^ (8 * 32))) := by
  have nn := SB.D.cast_nn nd hγ
  refine ar3 ?_ G.correct (E_le_const _ (SB.D.cast_nn q (SB.w_nonneg _)) fun x _ => E_le_const _ (SB.D.cast_nn q (SB.w_nonneg _)) fun r _ =>
    rand x.2 D q {} h2) nn
  rw [plant_key G.gen_mass D rfl, ccaWin, ← E_add]
  refine SB.D.E_le_add _ nn fun x hx => Rat.le_trans (plant_coins (fun m => (K.encI x.1 m).1) hγ (fun c => ?_) D nd _ h1) (Rat.add_le_add_right.2 ?_)
  · have := G.spread x hx c
    rwa [K.enc_eq, Dist.Pr, E_map] at this
  · rw [K.enc_eq, Dist.Pr, E_map, E_map]
    refine QK.E_le_off (fun m => decide (K.dec x.2 (K.encI x.1 m).1 ≠ (K.encI x.1 m).2)) (fun _ => W_le ..)
      (fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => ind_nonneg _) fun m z => ?_
    simp only [if_true]; rw [PF.E_one PF.unifT_mass]
    exact real G.gen_mass (Classical.not_not.1 (of_decide_eq_false z)) D _ {} ⟨⟨rfl, rfl, rfl, fun _ => by rw [if_neg nofun]; rfl⟩, rfl, nofun, .inl ⟨rfl, rfl, rfl⟩⟩
theorem has_supp {α : Type} {d : Dist α} (h : d.mass = 1) : ∃ x, d.Supp x := Classical.byContradiction fun c => by
  have : d.mass = d.E fun _ => 0 := E_congr_supp fun x hx => absurd ⟨x, hx⟩ c
  rw [E_zero, h] at this; exact absurd this (by decide)
theorem ar4 (a b δ n g q w : Rat) : a * (b * (δ + (n * g + n * g) + q * (1 * w))) = a * b * (δ + 2 * n * g + q * w) := by grind
end E2E.AK.Cca

namespace E2E.AK
open Skel Skel.Dist E2E E2E.RO Cca
theorem hopCcaA (K : Kem1) : StmtCca K ccaA := fun δ γ G nk cm nd q D h1 h2 => by
  refine ⟨?_, fun u t e c k => play_bud k D nd {} h1⟩
  have hγ : 0 ≤ γ := by
    obtain ⟨x, hx⟩ := has_supp G.gen_mass
    exact Rat.le_trans (E_nonneg _ fun _ => ind_nonneg _) (G.spread x hx (K.encI x.1 fun _ => 0).1)
  refine Rat.le_trans (first_won D {} rfl) (Rat.le_trans (union D {} (fun _ => none) (fun _ _ => none) ⟨fun _ h => absurd rfl h, fun _ _ => rfl⟩ nofun)
    (Rat.le_trans (S2_le fun u t => slot G hγ h1 h2) (le_of_eq' ?_)))
  simp only [S2, lsum_add, lsum_const, List.length_range, Rat.div_def]
  rw [← ar4]; simp only [Rat.mul_add]
end E2E.AK
