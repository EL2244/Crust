import Leaky.Hard
import Leaky.Seeds
import Leaky.Embed
import Signer.Run
/-! The bound for one key, and for all keys. -/
namespace MlDsa.Signer.Leaky.J
open Skel Skel.Q Skel.Dist Classical Spec Join
open Problems (Y)
variable {G : Reg XQ Y} {T : AdvQ G} {q s k n c : Nat}

theorem mu_le (h : Bud T q s k n) (hc : q + 2 ^ 16 * (n + 1) ≤ c) (strong : Bool) :
    0 ≤ (hardQ T).den.adv strong + (c : Rat) / 2 ^ 424 + (c : Rat) ^ 2 / 2 ^ 540 ∧ ∀ e η : Rat, 0 < e → 0 < η → val uY [] (gameMu strong T) ≤
      1 / 2 ^ 279 + (1 + e⁻¹) * (4 * (s : Rat) ^ 2 / 2 ^ 256) + (1 + e) * ((c : Rat) / 2 ^ 256 + (c : Rat) ^ 2 / 2 ^ 512 +
        (1 + η⁻¹) * (4 * (s : Rat) ^ 2 * c / 2 ^ 512) + (1 + η) * ((c : Rat) ^ 2 / 2 ^ 512 +
          ((hardQ T).den.adv strong + (c : Rat) / 2 ^ 424 + (c : Rat) ^ 2 / 2 ^ 540))) := by
  have r := Rat.le_trans (H.real_le strong T h.xof h.sign)
    (add_le (Rat.add_le_add_left.2 (frac (cast_le (b := c) (by omega)) 424)) (frac (Join.sq_le Rat.natCast_nonneg (cast_le (a := q + 2 ^ 10 * (n + 1)) (b := c)
      (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (by decide)) _) hc))) 540))
  refine ⟨Rat.le_trans (overKeys_nonneg fun _ _ _ _ => val_nonneg _ _) r,
    fun e η he hη => Rat.le_trans (S.seeds_le strong T h.plain (Quant.budget_le (fun _ => Nat.le_refl _) (Nat.zero_le _) h.xof)
      h.sup h.sign he hη) ?_⟩
  have n1 : (n : Rat) + 1 ≤ c := by
    have := cast_le (a := n + 1) (b := c) (by omega)
    rwa [Rat.natCast_add] at this
  have n0 : (0 : Rat) ≤ n + 1 := Rat.add_nonneg Rat.natCast_nonneg (by decide)
  have a := frac (cast_le hc) 256
  have b := frac (sq_le n0 n1) 512
  have d := scale (Rat.add_nonneg (by decide) (inv_nonneg' (Rat.le_of_lt hη)) : 0 ≤ 1 + η⁻¹)
    (frac (scale (Rat.mul_nonneg (by decide) (Rat.pow_nonneg (n := 2) Rat.natCast_nonneg) : (0 : Rat) ≤ 4 * (s : Rat) ^ 2) n1) 512)
  have f : ((q + 2 ^ 16 * (n + 1) : Nat) : Rat) * (n + 1) ≤ (c : Rat) ^ 2 := by
    rw [Rat.pow_succ, Rat.pow_one]; exact mul_le_mul' (cast_le hc) n1 Rat.natCast_nonneg n0
  have g := scale (by grind : 0 ≤ 1 + η) (add_le (frac f 512) r)
  exact Rat.add_le_add_left.2 (scale (by grind) (add_le (add_le (add_le a b) d) g))
theorem key_classical {P : Adv} (h : Bud (QP.ofProg P : AdvQ unit) q 0 k n) (hc : q + 2 ^ 16 * (k + n + 1) + n ≤ c) (strong : Bool) :
    Processor.wins step1 {} (won strong) P ≤ (hard P).adv strong + (c : Rat) / 2 ^ 255 + (c : Rat) ^ 2 / 2 ^ 510 := by
  obtain ⟨y, m⟩ := mu_le h (c := c) (by omega) strong
  rw [adv_ofProg] at y m
  have c0 : (0 : Rat) ≤ c := Rat.natCast_nonneg
  have c2 := frac_nonneg (Rat.pow_nonneg (n := 2) c0) 512
  refine Rat.le_trans (split strong P) (num_classical (one_le (by omega)) ?_ ?_ ?_)
  · refine limit (Rat.add_nonneg (frac_nonneg c0 _) c2) (Rat.add_nonneg c2 y) fun e η he hη => ?_
    have := m e η he hη
    rwa [gameMu, game_ofProg P fun r => wonMu strong r.1 r.2, no_sup] at this
  · have b := Orc.none_le ((P.via step1 {}).map tested) _ (Orc.budget_map (Prog.Budget.via step1_budget (of_ofProg h.work) _) _)
    rw [Orc.map_bind'] at b
    exact Rat.le_trans b (frac (cast_le (by omega)) 400)
  · have b := game_budget twins 2 twins_budget _ (h.work.add h.sign) {}
    rw [QP.via_ofProg, ← QP.ofProg_bind] at b
    have l := coll_le _ (of_ofProg b)
    rw [Orc.bind_bind] at l
    exact Rat.le_trans l (frac (Join.sq_le Rat.natCast_nonneg (cast_le (by simp only [List.length_nil]; omega))) 512)
theorem key_quantum (h : Bud T q s k n) (hs : s ≤ c) (hc : q + 2 ^ 16 * (k + n + 1) + n ≤ c) (strong : Bool) {e : Rat} (he : 0 < e) :
    Processor.wins step1 {} (won strong) (T.den lift) ≤ (1 + e) * ((1 + 1 / 2 ^ 60) * (hardQ T).den.adv strong + (c : Rat) / 2 ^ 255 +
      (c : Rat) ^ 2 / 2 ^ 396 + (c : Rat) ^ 3 / 2 ^ 448) + (1 + 1 / e) * (s : Rat) ^ 2 / 2 ^ 254 := by
  have c0 : (0 : Rat) ≤ c := Rat.natCast_nonneg
  refine Rat.le_trans (split strong _) (num_quantum (one_le (by omega)) he ?_ ?_ ?_)
  · have m := (mu_le h (c := c) (by omega) strong).2 e (1 / 2 ^ 60) he (by decide +kernel)
    rw [wins_eq, game_den T fun r => wonMu strong r.1 r.2]
    exact Rat.le_trans m (Rat.add_le_add_left.2 (scale (by grind) (Rat.add_le_add_right.2 (Rat.add_le_add_left.2
      (num_sup Rat.natCast_nonneg (cast_le hs))))))
  · rw [game_den]
    refine Rat.le_trans (Quant.none_leQ _ tested _ (h.work.via _ step1_budget _)) (num_out Rat.natCast_nonneg ?_)
    have := cast_le (a := q + 2 ^ 16 * (k + n) + 17) (b := c) (by omega)
    rwa [Rat.natCast_add] at this
  · rw [game_den]
    have b := collφ id full_uY y_point _ _ (game_budget twins 2 twins_budget _ (h.work.add h.sign) {})
    rw [QP.bind_assoc] at b
    simp only [← QP.ofProg_bind] at b
    exact Rat.le_trans b (num_coll Rat.natCast_nonneg (cast_le (by simp only [List.length_nil]; omega)))
theorem prog_le (strong : Bool) (P : Adv) (hq : P.Budget Cmd.isXof q) (hk : P.Budget Cmd.isMake k) (hn : P.Budget Cmd.isSign n) :
    Processor.wins (step exec) {} (won strong) P ≤ lsum (List.range k) (fun g => (hard (one P g)).adv strong +
      (all q k n : Rat) / 2 ^ 255 + (all q k n : Rat) ^ 2 / 2 ^ 510) ∧
    ∀ g sb M t, Prog.Budget (fun _ => 1) ((hard (one P g)).solve sb M t) (all q k n) := by
  have b := fun g => one_ofProg P g ▸ bud_one (bud_ofProg (G := unit) hq hk hn) g
  exact ⟨Rat.le_trans (to_one strong P hk) (lsum_le fun g _ => key_classical (b g) (by unfold all; omega) strong), fun g sb M t =>
    (solve_budget _ (fun sb M t => ((H.hard_budget (b g).xof (b g).sign M).2 t).2 sb) sb M t).mono (by unfold all; omega)⟩
theorem prog_leQ (strong : Bool) (h : Bud T q q k n) {e : Rat} (he : 0 < e) :
    Processor.wins (step exec) {} (won strong) (T.den lift) ≤ lsum (List.range k) (fun g =>
      (1 + e) * ((1 + 1 / 2 ^ 60) * (hardQ (oneQ T g)).den.adv strong + (all q k n : Rat) / 2 ^ 255 + (all q k n : Rat) ^ 2 / 2 ^ 396 +
        (all q k n : Rat) ^ 3 / 2 ^ 448) + (1 + 1 / e) * (q : Rat) ^ 2 / 2 ^ 254) ∧
    ∀ g M, ((hardQ (oneQ T g)).short M).Budget (fun _ => 1) 1 (all q k n) ∧ ∀ t,
      ((hardQ (oneQ T g)).dist M t).Budget (fun _ => 1) 1 (all q k n) ∧
      ∀ sb, ((hardQ (oneQ T g)).solve sb M t).Budget (fun _ => 1) 1 (all q k n) := by
  refine ⟨Rat.le_trans (to_one strong _ (den_budget _ (Join.lift_free fun _ => rfl) h.make)) (lsum_le fun g _ => ?_), fun g M => ?_⟩
  · show Processor.wins step1 {} _ (one _ g) ≤ _
    rw [one_den]
    exact key_quantum (bud_one h g) (by unfold all; omega) (by unfold all; omega) strong he
  · have b := H.hard_budget (bud_one h g).xof (bud_one h g).sign M
    have l : q + 2 ^ 16 * (k + n) + n + 3 ≤ all q k n := by unfold all; omega
    exact ⟨b.1.mono l, fun t => ⟨(b.2 t).1.mono l, fun sb => ((b.2 t).2 sb).mono l⟩⟩
theorem wins_unit (s : Bool) (A : Prog (Cmd × Unit) Ans Forgery) :
    succ (fun _ : Unit => exec) s A = Processor.wins (step exec) {} (won s) (A.mapQ (·.1)) := by
  rw [succ, wins_eq, wins_eq, via_mapQ]
end MlDsa.Signer.Leaky.J
