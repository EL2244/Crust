import MoulinUnaided.Proof.EngineWitness.SmallNull
open Shared.Games.Engine Moulin.Engine Moulin.Sampler
noncomputable section
namespace MoulinUnaided.Engine.Witness.Small
open Classical Finset
open Moulin.Sampler (c m r weights)
open Shared.Games.Engine (sizeOf signed one_le_Z draw_apply c_succ c_anti size_low size_high)
variable {G : Setup}

theorem mem_draw {s : ℝ} {K n k : ℕ} (h1 : 1 ≤ k) (hK : k ≤ K) (hm : Moulin.Sampler.Z s K ≤ 256 ^ n * r s k) :
    (k : ℤ) ∈ (Moulin.Sampler.draw s K n).support := by
  have hm1 : 1 ≤ m s K n k := by
    unfold m; rw [Nat.one_le_floor_iff, le_div_iff₀ (by linarith [one_le_Z (s := s) (K := K)])]; linarith
  have hc : c s K n k = m s K n k + c s K n (k + 1) := c_succ hK
  have hlt : 2 * c s K n (k + 1) < 256 ^ n := by
    have := Table.two_c_lt (s := s) (K := K) (n := n)
    have := c_anti (s := s) (K := K) (n := n) (show 1 ≤ k + 1 by omega); omega
  have hsz : Shared.Games.Engine.sizeOf s K n (c s K n (k + 1)) = k := by
    have lo := size_low (s := s) (K := K) (n := n) (c s K n (k + 1))
    rcases lt_trichotomy (Shared.Games.Engine.sizeOf s K n (c s K n (k + 1))) k with h | h | h
    · have := c_anti (s := s) (K := K) (n := n) (show Shared.Games.Engine.sizeOf s K n (c s K n (k + 1)) + 1 ≤ k by omega); omega
    · exact h
    · have a := size_high (s := s) (K := K) (n := n) (c s K n (k + 1)) (by omega)
      have := c_anti (s := s) (K := K) (n := n) (show k + 1 ≤ Shared.Games.Engine.sizeOf s K n (c s K n (k + 1)) by omega); omega
  rw [PMF.mem_support_iff, draw_apply, ne_eq, ENNReal.ofReal_eq_zero, not_le]
  have : 0 < #{x ∈ range (256 ^ n) | signed s K n x = k} := by
    refine card_pos.2 ⟨2 * c s K n (k + 1), mem_filter.2 ⟨mem_range.2 hlt, ?_⟩⟩
    unfold signed; rw [if_neg (by omega), Nat.mul_div_cancel_left _ two_pos, hsz]
  have h : (0 : ℝ) < (#{x ∈ range (256 ^ n) | signed s K n x = k} : ℝ) := by exact_mod_cast this
  positivity
theorem far_mem_wide : (96 : ℤ) ∈ (Moulin.Sampler.draw 13.2 155 16).support := by
  refine mem_draw (k := 96) (by norm_num) (by norm_num) ?_
  have hr (k : ℕ) : r 13.2 k ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
  have hZ : Moulin.Sampler.Z 13.2 155 ≤ 311 := by
    have := sum_le_sum (s := Icc 1 155) fun k _ => hr k
    simp only [sum_const, Nat.card_Icc, nsmul_eq_mul] at this
    unfold Moulin.Sampler.Z; norm_num at this ⊢; linarith
  have h1 : ((1 : ℝ) / 3) ^ 27 ≤ r 13.2 96 := by
    have e : Real.exp (-1) ^ 27 ≤ r 13.2 96 := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.2 (by norm_num)
    refine le_trans (pow_le_pow_left₀ (by norm_num) ?_ 27) e
    rw [Real.exp_neg, one_div]; exact inv_anti₀ (Real.exp_pos 1) (Real.exp_one_lt_d9.le.trans (by norm_num))
  nlinarith [show (311 : ℝ) ≤ 256 ^ 16 * (1 / 3) ^ 27 by norm_num]
theorem mem_value {p : PMF ℤ} {k : ℤ} (hp : k ∈ p.support) (ws : List ℕ) :
    (ws.sum : ℕ) * k ∈ (value p ws).support := by
  suffices h : ∀ (acc : PMF ℤ) a, a ∈ acc.support →
      a + (ws.sum : ℕ) * k ∈ (ws.foldl (fun acc (w : ℕ) => do let v ← acc; let x ← p; pure (v + w * x)) acc).support by
    have := h (pure 0) 0 (by simp [show (pure 0 : PMF ℤ) = PMF.pure 0 from rfl])
    rwa [zero_add] at this
  induction ws with
  | nil => exact fun _ a h => by simpa using h
  | cons w ws ih =>
    intro acc a h
    have := ih (do let v ← acc; let x ← p; pure (v + w * x)) (a + w * k) ((PMF.mem_support_bind_iff _ _ _).2
      ⟨a, h, (PMF.mem_support_bind_iff _ _ _).2 ⟨k, hp, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩)
    rwa [List.sum_cons, Nat.cast_add, add_mul, ← add_assoc]
theorem can_far (i : ℕ) : Can (portLaw false) (Moulin.Engine.draw (G := G) (.wide i 0)) ((weights i 0).sum * 96) := by
  rw [Can, ← lawD_eq, lawD_draw, Dist.pmf_wide]; exact mem_value far_mem_wide _
attribute [local irreducible] poly co In elt family
def farTape (a b : ℤ) : Tape G :=
  ⟨⟨0, 0, 0, 0, 0, ![0, 0, fun _ => a], 0, 0, 0⟩, 0, 0, 0, fun | .ck => b | _ => 0, 0, 0, 0, 0⟩
theorem can_farTape (j : Party G) {a b : ℤ} (ha : Can (portLaw false) (Moulin.Engine.draw (G := G) (.wide 6 0)) a)
    (hb : Can (portLaw false) (Moulin.Engine.draw (G := G) (.wide 3 0)) b) : farTape a b ∈ (lawD false (taped j)).support := by
  rw [lawD_eq]
  have six {p : PartyProg G ℤ} (h : Can (portLaw false) p 0) :
      Can (portLaw false) (family fun _ : Fin 2 => family fun _ : Fin 1 => elt 1 p) 0 := Can.family fun _ => can_ones h
  have hx : Can (portLaw false) (drawn j) (farTape a b).x := by
    refine Can.bind _ (can_secrets j _ (can_draw_zero _)) (Can.bind _ (can_ones (can_draw_zero _))
      (Can.bind _ (can_ones (can_draw_zero _)) (Can.bind _ (can_ones (can_draw_zero _))
      (Can.bind (![0, 0, fun _ => a] : Fin 3 → Fin 256 → ℤ) (Can.family fun i => Can.family fun _ => ?_)
      (Can.bind 0 (Can.family fun _ => Can.family fun _ => can_cube_zero (by norm_num))
      (Can.bind 0 (Can.family fun _ => Can.family fun _ => can_draw_zero _)
      (Can.bind 0 (Can.family fun _ => Can.elt_zero (by norm_num) (Can.below ⟨le_rfl, by norm_num⟩))
      (Can.bind 0 (can_loose rfl) (Can.of_eq ?_)))))))))
    · fin_cases i
      exacts [can_draw_zero _, can_draw_zero _, ha]
    have h (c : ℕ) : nth (nth (fun _ : Fin 3 => (moved 0 0 : Fin 8 → ℤ)) ((c - 12) / 8)) ((c - 12) % 8) = 0 := by
      rw [funext moved_zero]
      unfold nth
      split_ifs <;> rfl
    simp only [farTape, FirstDraws.mk.injEq, true_and, and_true]
    refine ⟨funext fun x => by cases x <;> simp, funext fun c => ?_⟩
    simp [h, co_zero]
  have hm : Can (portLaw false) (secrets j (.wide 3 0)) ((farTape (G := G) a b).mw, 0) := by
    refine Can.bind _ (Can.family fun x => ?_) (Can.bind _ (Can.family fun x => can_if (stride_dvd_line x) _ _) (Can.pure _))
    cases x with
    | ck =>
      refine can_pos trivial (Can.elt one_pos (In_all _) fun i _ => ?_)
      change Can _ _ (co (b : O) i)
      rw [co_intCast]
      split_ifs
      · exact hb
      · exact can_draw_zero _
    | _ => exact can_if (stride_dvd_part _) _ _
  exact Can.bind _ hx (Can.bind _ (six (can_draw_zero _)) (Can.bind 0 (Can.unif _) (Can.bind _ (can_ones (can_draw_zero _))
    (Can.bind _ hm (Can.bind _ (six (can_cube_zero (by norm_num))) (Can.bind _ (six (can_draw_zero _)) (Can.pure _)))))))
theorem _root_.MoulinUnaided.Engine.Witness.ownNeeded : OwnNeeded := fun G j => by
  refine ⟨⟨_, can_farTape j (can_far 6) (can_draw_zero _), fun D h => ?_⟩,
    _, can_farTape j (can_draw_zero _) (can_far 3), fun D c => ⟨fun r n _ => ?_, fun h => ?_⟩⟩
  · have e (r : Fin 256) : (farTape (G := G) ((weights 6 0).sum * 96) 0).pr D 2 r = 15456 * 96 := by
      have : D.proj ((farTape (G := G) ((weights 6 0).sum * 96) 0).v D) 2 r = 0 := by
        refine sum_eq_zero fun s hs => sum_eq_zero fun n _ => ?_
        have h1 := (mem_filter.1 hs).2
        have h0 : (farTape (G := G) ((weights 6 0).sum * 96) 0).v D s = 0 := by
          cases s
          case ph => exact absurd h1.1 (by norm_num)
          all_goals rfl
        rw [h0, co_zero, mul_zero]
      rw [Tape.pr, Pi.add_apply, Pi.add_apply, this, add_zero]
      rfl
    have := h 2
    simp only [e, sum_const, card_univ, Fintype.card_fin] at this
    exact absurd this (by decide)
  · simp [farTape, Tape.os, Tape.on, co_zero, Moulin.Engine.Inner]
  · have h1 : size ((farTape (G := G) 0 ((weights 3 0).sum * 96)).z (challenge c) .ck) ≤ 4600 * 1 := h.1.2.2.2.1
    have e : (farTape (G := G) 0 ((weights 3 0).sum * 96)).z (challenge c) .ck = ((4608 : ℤ) : O) := by
      show (((weights 3 0).sum * 96 : ℤ) : O) + challenge c • (0 : O) = _
      rw [smul_zero, add_zero]; rfl
    have := natAbs_le_size ((4608 : ℤ) : O) 0
    rw [co_intCast, if_pos rfl] at this
    rw [e] at h1
    omega
end MoulinUnaided.Engine.Witness.Small
