import Quantum.Proof.ReprogramCoreTwo
import Common.Oracle
import Common.Prog
/-! # The bounds on joint states

The degree of a joint state bounds off by the masses, and the bounds between runs then give Core. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Reset
open Classical Common Joint
open scoped ENNReal
variable {C D Y α : Type} {S : Regs} [Fintype C] [Fintype Y] [Nonempty Y] {T : Tr S C D Y α} {r : ℕ}

theorem offw_le (hN : Norms) (p : PMF (List C × D)) {Ψ : State C Y S} {s : ℕ} (h : Deg s Ψ) : offw p Ψ ≤ s * (top p * N Ψ) := by
  have pos (c : C) : 0 ≤ rough {c} Ψ := nrm_pos _
  calc offw p Ψ ≤ ∑' z, p z * ∑ c, (if c ∈ z.1 then 1 else 0) * .ofReal (rough {c} Ψ) := wsum_le fun z _ => by
        refine (ENNReal.ofReal_le_ofReal (hN C Y S Ψ Ψ z.1.toFinset).2.2.2.2.2.2.1).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_sum_of_nonneg fun c _ => pos c]
        simp only [ite_mul, one_mul, zero_mul, ← List.mem_toFinset, Finset.sum_ite_mem, Finset.univ_inter]
    _ = ∑ c, (p.map fun z => c ∈ z.1) True * .ofReal (rough {c} Ψ) := by
        simp only [Finset.mul_sum]
        rw [Summable.tsum_finsetSum fun _ _ => ENNReal.summable]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [PMF.map_apply, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun z => ?_
        by_cases e : c ∈ z.1 <;> simp [e]
    _ ≤ ∑ c, top p * .ofReal (rough {c} Ψ) :=
        Finset.sum_le_sum fun c _ => mul_le_mul_left (le_iSup (fun x => (p.map fun z => x ∈ z.1) True) c) _
    _ ≤ _ := by
        rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun c _ => pos c, mul_left_comm, N, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact mul_le_mul_right (ENNReal.ofReal_le_ofReal ((hN C Y S Ψ Ψ ∅).2.2.2.2.2.2.2 s h)) _
theorem off_le_weight (hN : Norms) (s : ℕ) (g : Good T r) : ∀ s₀ Ψ, Deg s₀ Ψ → s₀ + r ≤ s → off .keep T Ψ ≤ s * weight T Ψ := by
  induction g with
  | ret a r => exact fun _ Ψ _ _ => (zero_mul _).le.trans zero_le
  | node T ι w k L c r' r e n hd hr _ _ _ ih =>
    intro s₀ Ψ h hs
    simp only [off, weight, e, ← wsum_mul]
    exact wsum_le fun i hi => ih i hi _ _ (hd i _ _ h) (by omega)
  | set p k r _ ih =>
    intro s₀ Ψ h hs
    simp only [off, weight, run_keep, mul_add, ← wsum_mul]
    refine add_le_add ((offw_le hN p h).trans ?_) (wsum_le fun z _ => ih z _ _ h hs)
    exact mul_le_mul_left (Nat.cast_le.2 (by omega)) _
theorem off_le_sets (hD : Degrees) (hN : Norms) (s : ℕ) (ε : ℝ≥0∞) (md : Mode) (hm : md ≠ .new) (g : Good T r) :
    ∀ s₀ Ψ (m : ℕ), Deg s₀ Ψ → s₀ + r ≤ s → ReprogramMany.Sets ε T.skel m → off md T Ψ ≤ s * m * ε * N Ψ := by
  induction g with
  | ret a r => exact fun _ Ψ _ _ _ _ => (zero_mul _).le.trans zero_le
  | node T ι w k L c r' r e n hd hr _ hs' _ ih =>
    intro s₀ Ψ m h hs hm
    simp only [off, e]
    rw [← n Ψ, ← wsum_mul]
    exact wsum_le fun i hi => ih i hi _ _ m (hd i _ _ h) (by omega) (hs' ε m hm i hi)
  | set p k r _ ih =>
    intro s₀ Ψ m h hs hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ m from hk.1)
    have first : offw p Ψ ≤ s * (ε * N Ψ) := (offw_le hN p h).trans
      (mul_le_mul' (Nat.cast_le.2 (by omega)) (mul_le_mul_left (iSup_le hk.2.1) _))
    have e : (s : ℝ≥0∞) * (m + 1 : ℕ) * ε * N Ψ = s * (ε * N Ψ) + ∑' z, p z * (s * m * ε * N Ψ) := by
      rw [psum_const]; push_cast; ring
    rw [e]
    cases md with
    | new => exact (hm rfl).elim
    | keep => exact add_le_add first (wsum_le fun z hz => ih z _ _ m h hs (hk.2.2 z hz))
    | proj =>
      refine add_le_add first (wsum_le fun z hz => (ih z _ _ m ?_ hs (hk.2.2 z hz)).trans (mul_le_mul_right (N_avg_le hN _ _) _))
      exact (hD C Y Empty (fun _ => Unit) S Ψ s₀ h).2.2.2.1 _
/-- A bound for the complement of an event gives the other direction. -/
theorem flip {a a' b b' u K : ℝ≥0∞} (hu : u ≠ ∞) (ha : a + a' = u) (hb : b + b' = u) (h : a' ≤ b' + K) : b ≤ a + K := by
  have fin : b' ≠ ∞ := ne_top_of_le_ne_top hu (hb ▸ le_add_self)
  refine (ENNReal.add_le_add_iff_right fin).1 ?_
  calc b + b' = a + a' := hb.trans ha.symm
    _ ≤ a + (b' + K) := add_le_add_right h _
    _ = _ := by ring
theorem plain_runs (hN : Norms) (E : α → Bool) {t : ℝ} (ht : 0 < t) (g : Good T r) (Ψ : State C Y S) (h1 : N Ψ = 1) :
    ev .keep (ind E) T Ψ ≤ ev .new (ind E) T Ψ + (.ofReal t + off .keep T Ψ * .ofReal (1 / (4 * t) + 2)) := by
  refine half (N_ne_top Ψ) ((quad_run hN E g .keep nofun).total Ψ) ((quad_run hN E g .new nofun).total Ψ) ?_
  have z : N (Ψ - Ψ) = 0 := by simp [N, nrm]
  have a := signed_runs hN E ht g Ψ Ψ
  have b := (new_runs hN (fun a => !E a) g Ψ).2
  have c := loss_runs hN g Ψ Ψ
  have d := (new_runs hN E g Ψ).1
  rw [z, h1, zero_add] at a; rw [z, mul_zero, zero_add] at c
  have e : ENNReal.ofReal (1 / (2 * t)) + 4 = 2 * .ofReal (1 / (4 * t) + 2) := by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_add (by positivity) (by norm_num), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul zero_le_two]
    congr 1; field_simp; ring
  calc _ ≤ ev .keep (ind E) T Ψ + (ev .proj (ind fun a => !E a) T Ψ + 4 * off .keep T Ψ) :=
        add_le_add_right (b.trans (add_le_add_right c _)) _
    _ = ev .keep (ind E) T Ψ + ev .proj (ind fun a => !E a) T Ψ + 4 * off .keep T Ψ := (add_assoc ..).symm
    _ ≤ ev .new (ind E) T Ψ + ev .keep (ind fun a => !E a) T Ψ +
        (.ofReal t * (1 + 1) + .ofReal (1 / (2 * t)) * off .keep T Ψ) + 4 * off .keep T Ψ :=
        add_le_add_left (a.trans (add_le_add_left (add_le_add_left d _) _)) _
    _ = ev .new (ind E) T Ψ + ev .keep (ind fun a => !E a) T Ψ +
        (2 * .ofReal t + (.ofReal (1 / (2 * t)) + 4) * off .keep T Ψ) := by ring
    _ = _ := by rw [e]; ring

theorem core_of (hD : Degrees) (hN : Norms) : Core := by
  intro C D Y α _ _ _ S T ψ E J q d n hψ hc b t ht
  have g := good hD hN J T q d n hc
  set Ψ : State C Y S := fun _ => ψ
  have h1 : N Ψ = 1 := by rw [N, (hN C Y S Ψ Ψ ∅).1 ψ, hψ, ENNReal.ofReal_one]
  have d0 : Deg 0 Ψ := .junta ∅ _ le_rfl fun _ _ _ => rfl
  have w := off_le_weight hN _ g 0 Ψ d0 (zero_add _).le
  have both {K : ℝ≥0∞} (h : ∀ E : α → Bool, ev .keep (ind E) T Ψ ≤ ev .new (ind E) T Ψ + K) :
      chance b E T Ψ ≤ chance (!b) E T Ψ + K := by
    cases b
    · exact h E
    · exact flip (N_ne_top Ψ) ((quad_run hN E g .keep nofun).total Ψ) ((quad_run hN E g .new nofun).total Ψ) (h _)
  refine ⟨fun m hm => ?_, ?_, fun m ε hm => ?_⟩
  · rw [add_assoc]
    refine both fun E => (many_runs hN E ht g m Ψ hm).trans (add_le_add_right (add_le_add (le_of_eq ?_) ?_) _)
    · rw [h1, mul_one, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_div_assoc]
    · rw [mul_comm]; exact mul_le_mul_left w _
  · rw [add_assoc]
    exact both fun E => (plain_runs hN E ht g Ψ h1).trans (add_le_add_right (add_le_add_right (mul_le_mul_left w _) _) _)
  · have z : N (Ψ - Ψ) = 0 := by simp [N, nrm]
    have a := near_runs hN E ht g Ψ Ψ
    have c := new_runs hN E g Ψ
    have k := off_le_sets hD hN _ ε .keep nofun g 0 Ψ m d0 (zero_add _).le hm
    have k' := off_le_sets hD hN _ ε .proj nofun g 0 Ψ m d0 (zero_add _).le hm
    rw [z, zero_add] at a; rw [h1, mul_one] at k k'
    cases b
    · exact a.1.trans (add_le_add (mul_le_mul_right (c.1.trans le_self_add) _) (mul_le_mul_right k _))
    · have one : 1 ≤ ENNReal.ofReal (1 + t) := ENNReal.one_le_ofReal.2 (by linarith)
      refine c.2.trans ((add_le_add (a.2.trans (add_le_add_right (mul_le_mul_right k _) _)) k').trans ?_)
      rw [mul_add, add_right_comm]
      exact add_le_add_left (add_le_add_right (le_mul_of_one_le_left' one) _) _
end Quantum.Reset
