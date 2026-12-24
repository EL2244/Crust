import ByRun.Two
import ByRun.Static
import ByRun.Red
import Model.SG.TopQ
import Moulin.QTop
/-! From refinement to security against superposition queries, counted by run. -/
namespace Threshold.Moulin.ByRun
open Skel Skel.Dist Skel.Q E2E E2E.RO Spec Classical
set_option exponentiation.threshold 600
variable {code : Entry → Lang.Proc} {room : Setup → E2E.Head → Nat → Nat → Prop}
  {Rep : (Num → Com) → Setup → Ops → Option SP → Lang.Store → Prop}

attribute [local irreducible] E2E.QM.forgerQ in
theorem secureQ_of (hR : Refines code room Rep) : SecureQ code (reduceQ code room) := by
  intro m G W A q n k r g γ hW hm hγ hq hn hA h0 h1 h2 h3 h4
  have hN : q + 2 ^ 31 * n + 2 ^ 15 * (2 * n) ≤ q + 2 ^ 32 * (n + 1) := by omega
  obtain ⟨δ, Gd⟩ := kem_good hγ
  have e : setupOf W = setup W hW := dif_pos hW
  have b := advQ_within (room := room) (W := W) (setup W hW) _ hR.cost A q n h0 h1
  have s1 := S2.Sp.ByRun.forgeT (reg2 G) true codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) (Lim.cap ⟨n, k, r, g / m⟩) m
    ⟨hm.1, e ▸ stays_setup hW hm.2⟩ rfl ⟨n, k, r⟩ Gd
    (by simp only [Lim.cap]; omega) (by dsimp only; omega) (by omega) (by omega) b (few_adv code room W _ A h0)
  have s3 := S2.calls K (reg2 G) codec (setup W hW) (Lim.cap ⟨n, k, r, g⟩) ⟨n, k, r⟩ _ _ _ _ _ false (Borne (setup W hW)) _ _
    (rforged (SG.Spent (setup W hW) g)) (SK.onlyH_forged _) b
  simp only [reduceQ, e, QRed.adv]
  refine ⟨?_, fun t t' E M u => ?_, (budget_two s3.1 s3.2).mono (by omega)⟩
  case refine_2 =>
    have s2 := S2.Sp.callsE K (reg2 G) codec (setup W hW) (Lim.cap ⟨n, k, r, g / m⟩) ⟨n, k, r⟩ Fig.a1025 _ _ _ _ _ t t' false _ b E M u
    exact ⟨⟨s2.1.mono (by omega), s2.2.mono (by omega)⟩, few_solvers (few_forger _ _ _ _
      (few_sim _ _ _ _ t t' false (few_adv code room W (setup W hW) A h0)) _) E M u⟩
  obtain ⟨z₀, s1⟩ := s1
  refine ⟨z₀, fun z zn zs => ?_⟩
  obtain ⟨z₁, s1⟩ := s1 z zn zs
  refine ⟨z₁, fun z' zn' zs' => ?_⟩
  have a0 : 0 < q + 2 ^ 32 * (n + 1) := by omega
  have p1 : (0 : Rat) < (128 * (q + 2 ^ 32 * (n + 1) : Nat) : Rat)⁻¹ := Rat.inv_pos.2 (Rat.mul_pos (by decide) (Rat.natCast_pos.2 a0))
  have p2 : (0 : Rat) < (2 ^ 15 * (n + 1 : Nat) : Rat)⁻¹ := Rat.inv_pos.2 (Rat.mul_pos (by decide) (Rat.natCast_pos.2 (by omega)))
  have s1 := s1 z' zn' zs' _ _ _ p1 p2 p1
  have fD := facD_le (q := q) (N := q + 2 ^ 31 * n + 2 ^ 15 * (2 * n)) a0 (Nat.le_add_right ..) hN
  have fB := facB_le (q := q) (N := q + 2 ^ 31 * n + 2 ^ 15 * (2 * n)) (n := n) a0 (Nat.le_add_right ..) hN
  have sm := smallQ_le (SK.γ_nonneg Gd) q n (k * r) (g / m)
  have sq : ∀ x : Rat, 0 ≤ x ^ 2 := fun x => by rw [Rat.pow_succ, Rat.pow_succ, Rat.pow_zero, Rat.one_mul]; exact sq_nn x
  have t0 : (0 : Rat) ≤ (1 + (1 / 64 : Rat)⁻¹) * (((q + 2 ^ 31 * n + 2 ^ 10 : Nat) : Rat) / 2 ^ 142) ^ 2 :=
    Rat.mul_nonneg (by decide +kernel) (sq _)
  have t3 := mean_le envLaw t0 fun E hE => mean_le Orc.goodPads t0 fun pad hp =>
    Rat.le_trans (tilt_le _ (gameE_budget (W := W) _ hR.cost_le A q n h0 h1 E pad) (show (0 : Rat) < 1 / 64 by decide +kernel))
      (Rat.add_le_add_right.2 (Rat.mul_le_mul_of_nonneg_left (Rat.le_trans (gameE_le hW A hA E pad)
        (game_leQ (hW := hW) (L := ⟨n, k, r, g⟩) hR hE hp A h1 h2 h3 h4)) (by decide +kernel)))
  have t4 := Rat.le_trans (two_le (code := code) (room := room) (W := W) (setup W hW) ⟨n, k, r, g⟩ A hA) (two_split _ _ A b)
  have nn : ∀ (x : Nat) (i j : Nat), (0 : Rat) ≤ 4 * (x : Rat) ^ i / 2 ^ j := fun x i j => Rat.div_def .. ▸ Rat.mul_nonneg
    (Rat.mul_nonneg (by decide) (Rat.pow_nonneg Rat.natCast_nonneg)) (inv_nonneg' (Rat.pow_nonneg (by decide)))
  have adv : 0 ≤ S2.spare (reg2 G) z fun t => S2.Sp.spare₂ z' fun t' => QM.hardQ (QM.forgerQ (wide (setup W hW) (Lim.cap ⟨n, k, r, g / m⟩))
      (Lim.cap ⟨n, k, r, g / m⟩) Fig.a1025 false (S2.Sp.simE codec (setup W hW) (Lim.cap ⟨n, k, r, g / m⟩) ⟨n, k, r⟩ t t' false
        (advQ code room W (setup W hW) A)) (forged (Signed (wide (setup W hW) (Lim.cap ⟨n, k, r, g / m⟩))))) :=
    E_nonneg _ fun _ => E_nonneg _ fun _ => Rat.le_trans (QM.succKLq_nonneg _) (QM.hardq _ _)
  beta_goal
  rw [Rat.mul_assoc (21 / 20) ((g / m : Nat) : Rat)]
  refine finalQ (strict_leQ _ hR.cost_le A q n h0 h1) (env_leQ A hA) t3 t4 (qsucc_nonneg ..)
    (Rat.le_trans s1 (le_of_eq' ?_)) fD.1 fD.2 fB.1 fB.2 ?_ (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (nn ..) (by decide +kernel))
      (Rat.mul_nonneg (by decide +kernel) (nn ..))) t0) sm
  · rw [total_eq, S2.kemQ, if_pos rfl, spare_eq]
    rfl
  · rw [spare_eq] at adv
    exact key_nonneg adv (QM.coll_nonneg ..) (S2.collP_nn ..) (S2.errS_nn (SK.γ_nonneg Gd) p1 p2 p1 ..)
end Threshold.Moulin.ByRun
