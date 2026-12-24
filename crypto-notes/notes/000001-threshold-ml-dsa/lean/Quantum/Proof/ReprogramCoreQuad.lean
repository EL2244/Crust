import Quantum.Proof.ReprogramCoreBase
import Common.Oracle
/-! # One world: chances are quadratic forms

The chances of an event and of its complement in world false or in world true are forms that sum to the norm. This gives
the cost of one call of set. -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Quantum.Reset
open Classical Common Joint
open scoped ENNReal
variable {C D Y α ι : Type} {S : Regs} [Fintype C] [Fintype Y] [Nonempty Y]

/-- The run with no weight on calls of set. -/
abbrev ev (m : Mode) (φ : α → ℝ≥0∞) : Tr S C D Y α → State C Y S → ℝ≥0∞ := run m φ fun _ _ => 0
/-- One over the number of tables. -/
def kap (C Y : Type) [Fintype C] [Fintype Y] : ℝ≥0∞ := (Fintype.card (C → Y) : ℝ≥0∞)⁻¹
theorem card_ne : (Fintype.card (C → Y) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
theorem kap_card : kap C Y * Fintype.card (C → Y) = 1 := ENNReal.inv_mul_cancel card_ne (ENNReal.natCast_ne_top _)
omit [Nonempty Y] in
theorem kap_sum (F : (C → Y) → ℝ≥0∞) : ∑' u, kap C Y * F u = (∑ u, F u) / Fintype.card (C → Y) := by
  rw [ENNReal.tsum_mul_left, tsum_fintype, div_eq_mul_inv, mul_comm, kap]
theorem kap_N (F : (C → Y) → State C Y S) :
    ∑' u, kap C Y * N (F u) = .ofReal ((∑ u, nrm (F u)) / Fintype.card (C → Y)) := by
  rw [kap_sum, ENNReal.ofReal_div_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg fun _ _ => nrm_pos _]; rfl
variable {φ φ' : α → ℝ≥0∞} {ω : PMF (List C × D) → State C Y S → ℝ≥0∞} {p : PMF (List C × D)} {k : List C × D → Tr S C D Y α}
theorem run_keep (Ψ) : run .keep φ ω (.ask (.set p) k) Ψ = ω p Ψ + ∑' z, p z * run .keep φ ω (k z) Ψ := rfl
theorem run_proj (Ψ) : run .proj φ ω (.ask (.set p) k) Ψ = ω p Ψ + ∑' z, p z * run .proj φ ω (k z) (Joint.avg z.1.toFinset Ψ) := rfl
theorem run_new (Ψ) : run .new φ ω (.ask (.set p) k) Ψ =
    ω p Ψ + ∑' z, p z * ∑' u, kap C Y * run .new φ ω (k z) (resetHom z.1.toFinset u Ψ) := by
  simp only [kap_sum]; rfl

/-- Two forms that sum to the norm. -/
structure Quad (Q Q' : State C Y S → ℝ≥0∞) : Prop where
  total : ∀ Ψ, Q Ψ + Q' Ψ = N Ψ
  mean : ∀ a (r : (C → Y) → State C Y S), ∑ u, r u = 0 → ∑' u, kap C Y * Q (a + r u) = Q a + ∑' u, kap C Y * Q (r u)
  signed : ∀ t : ℝ, 0 < t → ∀ Ψ Φ,
    Q Ψ + Q' Φ ≤ Q Φ + Q' Ψ + (.ofReal t * (N Ψ + N Φ) + .ofReal (1 / (2 * t)) * N (Ψ - Φ))
theorem N_signed (Ψ Φ : State C Y S) {t : ℝ} (ht : 0 < t) :
    N Ψ ≤ N Φ + (.ofReal t * (N Ψ + N Φ) + .ofReal (1 / (2 * t)) * N (Ψ - Φ)) := by
  have a := nrm_pos Ψ; have b := nrm_pos Φ; have c := nrm_pos (Ψ - Φ)
  unfold N
  rw [← ENNReal.ofReal_add a b, ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add b (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by linarith [nrm_signed Ψ Φ ht])
theorem N_comm (Ψ Φ : State C Y S) : N (Ψ - Φ) = N (Φ - Ψ) := congrArg ENNReal.ofReal (nrm_comm _ _)
theorem N_mean (a : State C Y S) (r : (C → Y) → State C Y S) (h : ∑ u, r u = 0) :
    ∑' u, kap C Y * N (a + r u) = N a + ∑' u, kap C Y * N (r u) := by
  have c : (0 : ℝ) < Fintype.card (C → Y) := Nat.cast_pos.2 Fintype.card_pos
  rw [kap_N, kap_N, nrm_mean a r h, N, ← ENNReal.ofReal_add (nrm_pos _)
    (div_nonneg (Finset.sum_nonneg fun _ _ => nrm_pos _) c.le), add_div, mul_div_cancel_left₀ _ c.ne']
/-- The indicator of an event. -/
abbrev ind (E : α → Bool) : α → ℝ≥0∞ := fun a => if E a then 1 else 0
theorem leaf_signed (b : Bool) (Ψ Φ : State C Y S) {t : ℝ} (ht : 0 < t) :
    (if b then 1 else 0) * N Ψ + (if !b then 1 else 0) * N Φ ≤ (if b then 1 else 0) * N Φ + (if !b then 1 else 0) * N Ψ +
      (.ofReal t * (N Ψ + N Φ) + .ofReal (1 / (2 * t)) * N (Ψ - Φ)) := by
  cases b
  · simpa [N_comm Ψ, add_comm (N Ψ)] using N_signed Φ Ψ ht
  · simpa using N_signed Ψ Φ ht
theorem quad_leaf (b : Bool) : Quad (S := S) (C := C) (Y := Y) (fun Ψ => (if b then 1 else 0) * N Ψ)
    fun Ψ => (if !b then 1 else 0) * N Ψ where
  total Ψ := by cases b <;> simp
  mean a r h := by rw [wsum_mul, wsum_mul, N_mean a r h, mul_add]
  signed t ht Ψ Φ := leaf_signed b Ψ Φ ht
theorem Quad.mix {w : ι → ℝ≥0∞} {Q Q' : ι → State C Y S → ℝ≥0∞} (L : ι → State C Y S →+ State C Y S)
    (hL : ∀ Ψ, ∑' i, w i * N (L i Ψ) = N Ψ) (h : ∀ i, w i ≠ 0 → Quad (Q i) (Q' i)) :
    Quad (fun Ψ => ∑' i, w i * Q i (L i Ψ)) fun Ψ => ∑' i, w i * Q' i (L i Ψ) where
  total Ψ := by
    rw [← wsum_add, ← hL Ψ]
    exact le_antisymm (wsum_le fun i e => ((h i e).total _).le) (wsum_le fun i e => ((h i e).total _).ge)
  mean a r e := by
    have swap (F : ι → (C → Y) → ℝ≥0∞) : ∑' u, kap C Y * ∑' i, w i * F i u = ∑' i, w i * ∑' u, kap C Y * F i u := by
      simp only [← ENNReal.tsum_mul_left, mul_left_comm (kap C Y)]; exact ENNReal.tsum_comm
    rw [swap fun i u => Q i (L i (a + r u)), swap fun i u => Q i (L i (r u)), ← wsum_add]
    have k (i) (hi : w i ≠ 0) : ∑' u, kap C Y * Q i (L i (a + r u)) = Q i (L i a) + ∑' u, kap C Y * Q i (L i (r u)) := by
      simp only [map_add]; exact (h i hi).mean _ _ (by rw [← map_sum, e, map_zero])
    exact le_antisymm (wsum_le fun i hi => (k i hi).le) (wsum_le fun i hi => (k i hi).ge)
  signed t ht Ψ Φ := by
    rw [← hL Ψ, ← hL Φ, ← hL (Ψ - Φ), ← wsum_add, ← wsum_add, ← wsum_add, ← wsum_mul, ← wsum_mul, ← wsum_add, ← wsum_add]
    exact wsum_le fun i hi => by rw [map_sub]; exact (h i hi).signed t ht _ _
theorem reset_N (hN : Norms) (L : Finset C) (Ψ : State C Y S) : ∑' u, kap C Y * N (resetHom L u Ψ) = N Ψ := by
  rw [kap_N]; exact congrArg _ (hN C Y S Ψ Ψ L).2.2.2.1
theorem quad_run (hN : Norms) (E : α → Bool) {T : Tr S C D Y α} {r} (g : Good T r) (m : Mode) (hm : m ≠ .proj) :
    Quad (ev m (ind E) T) (ev m (ind fun a => !E a) T) := by
  induction g with
  | ret a r => exact quad_leaf (E a)
  | node T ι w k L c r' r e n _ _ _ _ _ ih =>
    have := Quad.mix L n ih
    simpa only [← e] using this
  | set p k r _ ih =>
    cases m with
    | proj => exact (hm rfl).elim
    | keep =>
      have := Quad.mix (w := p) (fun _ => .id _) (fun Ψ => psum_const p _) fun z _ => ih z
      convert this using 2 <;> simp only [ev, run_keep, zero_add] <;> rfl
    | new =>
      have := Quad.mix (w := p) (fun _ => .id _) (fun Ψ => psum_const p _) fun z _ =>
        Quad.mix (w := fun _ => kap C Y) (resetHom z.1.toFinset) (reset_N hN _) fun _ _ => ih z
      convert this using 2 <;> simp only [ev, run_new, zero_add] <;> rfl

/-- The part of the norm that reads the cells of L. -/
def rg (L : Finset C) (Ψ : State C Y S) : ℝ≥0∞ := N (Ψ - Joint.avg L Ψ)
theorem nrm_split (hN : Norms) (L : Finset C) (Ψ Φ : State C Y S) : nrm (Ψ - Joint.avg L Φ) = nrm (Joint.avg L (Ψ - Φ)) + rough L Ψ := by
  rw [← (hN C Y S Ψ (Ψ - Φ) L).2.2.2.2.2.1]
  congr 1
  have : Joint.avg L (Ψ - Φ) = Joint.avg L Ψ - Joint.avg L Φ := map_sub (avgHom L) Ψ Φ
  rw [this]; abel
theorem nrm_parts (hN : Norms) (L : Finset C) (Ψ : State C Y S) : nrm Ψ = nrm (Joint.avg L Ψ) + rough L Ψ := by
  rw [← (hN C Y S Ψ Ψ L).2.2.2.2.2.1, add_sub_cancel]
theorem N_avg_le (hN : Norms) (L : Finset C) (Ψ : State C Y S) : N (Joint.avg L Ψ) ≤ N Ψ :=
  ENNReal.ofReal_le_ofReal (by have := nrm_parts hN L Ψ; have := nrm_pos (Ψ - Joint.avg L Ψ); unfold rough at *; linarith)
theorem N_split (hN : Norms) (L : Finset C) (Ψ Φ : State C Y S) : N (Ψ - Joint.avg L Φ) ≤ N (Ψ - Φ) + rg L Ψ := by
  rw [N, nrm_split hN, rough, ENNReal.ofReal_add (nrm_pos _) (nrm_pos _)]
  exact add_le_add_left (N_avg_le hN L _) _
theorem sum_rest (L : Finset C) (Ψ : State C Y S) : ∑ u, (resetHom L u Ψ - Joint.avg L Ψ) = 0 := by
  funext h z
  have c : (Fintype.card (C → Y) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [Finset.sum_apply, Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Joint.avg,
    Pi.zero_apply]
  rw [mul_div_cancel₀ _ c]; exact sub_self _
variable {Q Q' : State C Y S → ℝ≥0∞}
theorem Quad.fresh (h : Quad Q Q') (L : Finset C) (Ψ) : ∑' u, kap C Y * Q (resetHom L u Ψ) =
    Q (Joint.avg L Ψ) + ∑' u, kap C Y * Q (resetHom L u Ψ - Joint.avg L Ψ) := by
  rw [← h.mean _ _ (sum_rest L Ψ)]; simp only [add_sub_cancel]
theorem Quad.rest (hN : Norms) (h : Quad Q Q') (L : Finset C) (Ψ) :
    ∑' u, kap C Y * Q (resetHom L u Ψ - Joint.avg L Ψ) ≤ rg L Ψ := by
  refine (wsum_le fun u _ => le_self_add.trans (h.total _).le).trans (le_of_eq ?_)
  rw [kap_N]; exact congrArg _ (hN C Y S Ψ Ψ L).2.2.2.2.1
theorem half {a b K : ℝ≥0∞} {a' b' u : ℝ≥0∞} (hu : u ≠ ∞) (ha : a + a' = u) (hb : b + b' = u) (h : a + b' ≤ b + a' + 2 * K) :
    a ≤ b + K := by
  have fin : a' + b' ≠ ∞ := ENNReal.add_ne_top.2 ⟨ne_top_of_le_ne_top hu (ha ▸ le_add_self), ne_top_of_le_ne_top hu (hb ▸ le_add_self)⟩
  have : 2 * a + (a' + b') ≤ 2 * (b + K) + (a' + b') := calc
    2 * a + (a' + b') = (a + b') + (a + a') := by ring
    _ ≤ (b + a' + 2 * K) + (b + b') := add_le_add h (ha.trans hb.symm).le
    _ = _ := by ring
  exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).1 ((ENNReal.add_le_add_iff_right fin).1 this)
/-- The cost of one call of set. -/
theorem one_set (hN : Norms) (h : Quad Q Q') (h' : Quad Q' Q) (L : Finset C) (Ψ) {t : ℝ} (ht : 0 < t) :
    Q Ψ ≤ ∑' u, kap C Y * Q (resetHom L u Ψ) + (.ofReal (t / 2) * N Ψ + .ofReal (1 / (2 * t) + 1 / 2) * rg L Ψ) := by
  refine half (a' := Q' Ψ) (b' := ∑' u, kap C Y * Q' (resetHom L u Ψ)) (N_ne_top Ψ) (h.total Ψ) ?_ ?_
  · rw [← wsum_add, ← reset_N hN L Ψ]; simp only [h.total]
  · have s := h.signed (t / 2) (half_pos ht) Ψ (Joint.avg L Ψ)
    have c : ENNReal.ofReal (1 / (2 * (t / 2))) + 1 = 2 * .ofReal (1 / (2 * t) + 1 / 2) := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one, ← ENNReal.ofReal_ofNat,
        ← ENNReal.ofReal_mul zero_le_two]
      congr 1; field_simp
    calc _ = Q Ψ + Q' (Joint.avg L Ψ) + ∑' u, kap C Y * Q' (resetHom L u Ψ - Joint.avg L Ψ) := by rw [h'.fresh, add_assoc]
      _ ≤ Q (Joint.avg L Ψ) + Q' Ψ + (.ofReal (t / 2) * (N Ψ + N Ψ) + .ofReal (1 / (2 * (t / 2))) * rg L Ψ) + rg L Ψ := by
        refine add_le_add (s.trans ?_) (h'.rest hN L Ψ)
        have := N_avg_le hN L Ψ
        unfold rg; gcongr
      _ = Q (Joint.avg L Ψ) + Q' Ψ + (2 * (.ofReal (t / 2) * N Ψ) + (.ofReal (1 / (2 * (t / 2))) + 1) * rg L Ψ) := by ring
      _ ≤ _ := by
        rw [c, h.fresh, mul_add, mul_assoc]; gcongr; exact le_self_add
end Quantum.Reset
