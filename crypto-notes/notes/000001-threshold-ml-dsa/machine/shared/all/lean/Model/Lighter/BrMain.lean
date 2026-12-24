import Model.Lighter.BrPush
import Model.Lighter.BrNum
/-! From the bound on the grid to the bound for the laws. -/
set_option exponentiation.threshold 600
namespace Lighter.Br
open Lean.Grind Sig Sig.Exp Sig.Nonce Sm Rej
open Sig.RealForm (sqrt sqrt_spec sqrt_le)
open Sig.Real (ofRat)
open Sig.Noise (mul_le_left mul_le_right mul_nonneg' mul_pos')
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo Sm.prodTo expPow vecE sumVec sumSub
open Skel (Close RenyiLe)
open Rej.Br (k2 one_le_k2 div_facts div_le_of ratio_le diff_sum)
attribute [local instance low] Classical.propDecidable
attribute [local irreducible] Row.Ex Row.EA
variable {R : Row} {f : Nat} {p0 : Rat} {s : Nat → Int} {c : Nat → NP Int × NP Int}

theorem F2_le (h : R.Ok) : 1 ≤ F2 R ∧ F2 R ≤ 1 + 1 / 2 ^ 493 := by
  unfold F2
  rw [← Semiring.pow_add]
  exact k2_pow (by have := (Part.n_range h.p1).2; have := (Part.n_range h.p2).2; omega)
theorem F3_le (h : R.Ok) : 1 ≤ F3 R ∧ F3 R ≤ 1 + 1 / 2 ^ 162 := by
  unfold F3
  rw [← Noise.pow_mul']
  refine ⟨Noise.one_le_pow' one_le_k3 _, k3_pow ?_⟩
  have a := (Part.n_range h.p1).2; have b := (Part.n_range h.p2).2
  unfold Part.n at a b; rw [e1 h] at a; rw [e2 h] at b; unfold Level.d; omega
theorem C_le (h : R.Ok) : F1 * (F2 R * F3 R) ≤ 1 + 98 / 2 ^ 83 := C_of (F2_le h) (F3_le h)
theorem Epat_split (N : Nat) (A B : Dens) : Epat (R.pv p0) (fun v b => R.EA N (A v b))
    = Epat (R.pv p0) (fun v b => R.EA N fun k => A v b k - B v b k) + Epat (R.pv p0) fun v b => R.EA N (B v b) := by
  rw [Epat_eq, Epat_eq, Epat_eq, ← AV_add]; congr 1; funext v b
  rw [(mean_REA N).sub]; grind

theorem at_grid (H : Deg R (1 + 3 / 2 ^ 83) f) (hp : PR R p0) (hi : R.Input s c) {δ : ℝ} {ρ : Nat → ℝ} {N : Nat} (hN : Fine R N)
    (hG : R.OnGrid (R.nu s c) (R.pv p0) (R.acc s c) δ ρ N)
    (hM : ∀ b x, XB R x → 1 - 1 / 2 ^ 382 ≤ R.EA N (KK R N b (cc R s c x))) (e : Nat) (he : e ≤ 4096) {δ' ρ' : Rat} (hδ0 : 0 ≤ δ)
    (hδ : (1 + 1 / 2 ^ 76) * δ + 1 / 2 ^ 380 ≤ ofRat δ') (hρ : (1 + ((e : ℝ) + 2) / 2 ^ 76) * ρ e ≤ ofRat ρ') :
    ∃ cut, Close δ' (R.rej s f c) cut ∧ RenyiLe (e + 1) cut (R.sim p0 f) ρ' := by
  obtain ⟨Lg, g0, g1, g2, g3⟩ := hG
  have f1 := F1_le
  have f2 := F2_le H.ok
  have f3 := F3_le H.ok
  have mass := real_mass H.ok hp N hM
  rw [Epat_split N _ Lg] at mass
  have sG := (push_sum H hp N g0).mul_right (c := (F2 R)⁻¹) (Noise.inv_nonneg' (Std.le_of_lt (pos_of f2.1)))
  have G0 : ∀ z, Valid R.d 32 z → 0 ≤ push R p0 f N Lg z := fun z hz => push_nonneg H hp hz N (fun k => g0 _ _ k)
  have GD : ∀ z, Valid R.d 32 z → push R p0 f N Lg z * (F2 R)⁻¹ ≤ D0 R s c f z := fun z hz => by
    rw [← Field.div_eq_mul_inv]
    exact div_le_of (pos_of f2.1) (Std.le_trans (push_mono H hp hz N (fun k => g1 _ _ k (range_vOf hz))) (real_le H hp hN hz))
  obtain ⟨m1, sB⟩ := diff_sum (D0_sum H) sG GD
  have sH := push_sum H hp N (Φ := fun v b k => Lg v b k ^ (e + 2) / R.L0 N b (R.pt N k) ^ (e + 1))
    (fun v b k => by
      rw [Field.div_eq_mul_inv]
      exact mul_nonneg' (pow_nonneg' (g0 v b k) _) (Noise.inv_nonneg' (pow_nonneg' (Std.le_of_lt (L0_pos H.ok N b _)) _)))
  have Q0 : ∀ z, Valid R.d 32 z → 0 < push R p0 f N (fun _ b k => R.L0 N b (R.pt N k)) z :=
    fun z hz => push_pos H hp hz N (fun k => L0_pos H.ok N _ _)
  have f23 : 0 < F2 R * F3 R := mul_pos' (pos_of f2.1) (pos_of f3.1)
  have p1 := Std.le_of_lt (pos_of f1.1)
  have sv : ∀ z, (R.rej s f c).Supp z → Valid R.d 32 z := fun z hz => (core_supp H hi hz).1
  refine bridge (good := fun z => if Valid R.d 32 z then F1 * (push R p0 f N Lg z / F2 R) else 0)
    (bad := fun z => if Valid R.d 32 z then F1 * (D0 R s c f z - push R p0 f N Lg z * (F2 R)⁻¹) else 0)
    (q := fun z => push R p0 f N (fun _ b k => R.L0 N b (R.pt N k)) z / (F2 R * F3 R))
    (δ₀ := F1 * (1 - Epat (R.pv p0) (fun v b => R.EA N (Lg v b)) * (F2 R)⁻¹))
    (fun z => ?_) (fun z => ?_) (fun z => ?_) ?_ ?_ (fun z hz => ?_) ?_
  · split
    · next hz => exact mul_nonneg' p1 (div_facts f2.1 (G0 z hz)).1
    · exact Std.le_refl _
  · split
    · next hz => exact mul_nonneg' p1 (sub_nn (GD z hz))
    · exact Std.le_refl _
  · by_cases hz : Valid R.d 32 z
    · rw [if_pos hz, if_pos hz, Field.div_eq_mul_inv]
      exact add_back (core_le H hz)
    · rw [if_neg hz, if_neg hz, pm_eq_zero (fun hs => hz (sv z hs)), Semiring.add_zero]; exact Std.le_refl _
  · refine (sB.mul_left (c := F1) p1).mono sv (fun z hz => ?_)
    rw [if_pos (sv z hz)]; exact Std.le_refl _
  · exact del_lt (Field.mul_inv_cancel (ne_of f2.1)) f2 sG.nonneg m1 mass g2 hδ0 hδ
  · obtain ⟨hv, hb⟩ := core_supp H hi hz
    refine ⟨kn_div_pos (Q0 z hv) f23, div_le_of f23 (Std.le_trans (sim_le H hp hN hv) ?_)⟩
    rw [Semiring.mul_assoc]
    exact mul_le_left (Std.le_of_lt (pos_of f2.1)) (sim_ge H hp hv hb)
  · have c0 := c_nn (e + 2)
    refine ((sH.ub.mul_left c0).trans ?_).mono sv (fun z hz => ?_)
    · exact Std.le_trans (Noise.mul_le_mul4 c0 (C_pow e he) sH.nonneg (g3 e)) hρ
    · have hv := sv z hz
      rw [if_pos hv]
      exact ratio_le (G0 z hv) (Q0 z hv) (sH.nn z hv)
        (push_holder H hp hv N (e + 1) g0 (fun _ b k => L0_pos H.ok N b _)) f1.1 f2.1 f3.1 (C_le H.ok)

theorem block_of_grid (h : R.Ok) (hw : R.Wide (1 + 3 / 2 ^ 83)) {δ : ℝ} {ρ : Nat → ℝ} (hp : PR R p0)
    (hg : ∀ s c, R.Input s c → Ev (R.OnGrid (R.nu s c) (R.pv p0) (R.acc s c) δ ρ)) (e : Nat) (he : e ≤ 4096) {δ' ρ' : Rat} (hδ0 : 0 ≤ δ)
    (hδ : (1 + 1 / 2 ^ 76) * δ + 1 / 2 ^ 380 ≤ ofRat δ') (hρ : (1 + ((e : ℝ) + 2) / 2 ^ 76) * ρ e ≤ ofRat ρ') :
    R.Block (e + 1) δ' ρ' (R.sim p0) := by
  intro s hs hk f h1 h2 c hc
  have hi : R.Input s c := ⟨hs, hk, hc⟩
  obtain ⟨N, ⟨hG, hM⟩, hN⟩ := (((hg s c hi).and (ev_mass h s c (ε := 1 / 2 ^ 382) (by grind) (by grind))).and
    ((ev_step h.p1).and (ev_step h.p2))).exists
  exact at_grid (deg_of h hw (by decide +kernel) h1 h2) hp hi hN hG hM e he hδ0 hδ hρ
end Lighter.Br
