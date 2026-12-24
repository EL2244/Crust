import QuantumRewinding.GfillEpoch
import QuantumRewinding.EpochChain
/-! gfill, the variant of Fill that quantum-kilian-rewinding uses, for every set of earlier outcomes. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

namespace Supply
open Classical
variable {Ω Pl Vv : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] (S : Supply E F Ω Pl Vv)
  (H : E →ₗ[ℂ] E) (ν c : ℝ)
  (dp : (Reg (Bx Pl Vv) E →ₗ[ℂ] Reg (Bx Pl Vv) E) → Prog (Reg (Bx Pl Vv) E) (Reg (Bx Pl Vv) E) ℝ)
  (Tst : ℝ → (Tri E F Pl Vv →ₗ[ℂ] Tri E F Pl Vv) → (Tri E F Pl Vv →ₗ[ℂ] Tri E F Pl Vv))
/-- Fill with the energy gH = H + 1 − V̂: at most k epochs from the penalty μ. -/
def gfill (k : ℕ) (μ : ℝ) (tb : Bx Pl Vv) : Prog E E (Bx Pl Vv) := S.fill (S.gH H) (ν - 6 / 7) dp k μ tb
/-- μ(rej′ − rej) in epoch number j (from 0), on the input x. -/
def ggap : ℕ → ℝ → Bx Pl Vv → E → ℝ
  | 0, μ, tb, x => if μ < 1 then μ * S.gups H ν c dp Tst μ tb x else 0
  | j + 1, μ, tb, x =>
    if μ < 1 then (S.epoch (S.gH H) (ν - 6 / 7) dp μ tb).ex (fun t y => ggap j (5 / 4 * μ) t y) x else 0

variable {H ν c dp Tst} {δ ε : ℝ} (hH : Pos H) (hν : 0 ≤ ν) (hle : ∀ x, ev H x ≤ ν * ‖x‖ ^ 2) (hd : DpOk dp δ ε)
  (hε : 0 ≤ ε) (hεc : 2 * (ν + 8 / 7) * ε ≤ c / 7)
include hH hν hle hd hε hεc
theorem gdeph {μ : ℝ} (hμ : 0 < μ) (tb : Bx Pl Vv) : DephH (S.Hp (S.gH H) μ tb) (ν - 6 / 7 + 2) δ (c / 7)
    (dp (scale (ν - 6 / 7 + 2) (S.Hp (S.gH H) μ tb))) := by
  have r := S.gHp_range hH hle hμ.le tb
  have n0 : 0 < ν - 6 / 7 + 2 := by linarith
  have s := scale_range n0 r.1 r.2
  have d := (hd _ s.1 s.2).toH n0 r.1 r.2
  exact ⟨d.wt_le, d.stop, d.energy, fun x => (d.res x).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by positivity) (by linarith) 2) (sq_nonneg _)), d.inv⟩
theorem gepoch_wt {μ : ℝ} (hμ : 0 < μ) (tb : Bx Pl Vv) (x : E) :
    (S.epoch (S.gH H) (ν - 6 / 7) dp μ tb).wt x ≤ ‖x‖ ^ 2 := by
  rw [epoch_wt, ← emb_norm (Pl := Pl) (Vv := Vv)]; exact (S.gdeph hH hν hle hd hε hεc hμ tb).wt_le _
theorem gepoch (c0 : 0 < c) {μ : ℝ} (hc : c ≤ μ) (h1 : μ ≤ 1) (hT : TstAll Tst) (tb : Bx Pl Vv) (x : E) :
    (‖x‖ ^ 2 - (S.epoch (S.gH H) (ν - 6 / 7) dp μ tb).wt x)
      + (S.epoch (S.gH H) (ν - 6 / 7) dp μ tb).ex (fun t y => ev (S.gH H + S.Pen (5 / 4 * μ) t) y) x
      ≤ ev (S.gH H + S.Pen μ tb) x + δ * ‖x‖ ^ 2
        + (1.133 * (c * S.pl.card) * ‖x‖ ^ 2 + 0.461 * (μ * S.gups H ν c dp Tst μ tb x)) ∧
    0 ≤ 1.133 * (c * S.pl.card) * ‖x‖ ^ 2 + 0.461 * (μ * S.gups H ν c dp Tst μ tb x) := by
  have d := S.gdeph hH hν hle hd hε hεc (c0.trans_le hc) tb
  have t := Prog.ex_mono_on (dp (scale (ν - 6 / 7 + 2) (S.Hp (S.gH H) μ tb))) (emb x) ⊤ (fun _ => trivial)
    fun e Ξ _ => (S.ghist hH hν hle c0 hc h1 hT tb e Ξ rfl).1
  have t0 := Prog.ex_nonneg (dp (scale (ν - 6 / 7 + 2) (S.Hp (S.gH H) μ tb))) (emb x)
    fun e Ξ => (S.ghist hH hν hle c0 hc h1 hT tb e Ξ rfl).2
  simp only [Prog.ex_plus, Prog.ex_cmul] at t t0
  have d1 := d.wt_le (emb x)
  have d2 := d.stop (emb x)
  have d3 := d.energy (emb x)
  have d4 := d.res (emb x)
  rw [emb_norm] at d1 d2 d4
  rw [ev_Hp_emb] at d3
  have N0 : (0 : ℝ) ≤ S.pl.card := Nat.cast_nonneg _
  have m1 := mul_le_mul_of_nonneg_left d1 (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.672) N0) c0.le)
  have m2 := mul_le_mul_of_nonneg_left d4
    (div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 0.461) N0) (by norm_num : (0:ℝ) ≤ 49)) c0.le)
  have e : 0.461 * S.pl.card * 49 / c * ((c / 7) ^ 2 * ‖x‖ ^ 2) = 0.461 * (c * S.pl.card * ‖x‖ ^ 2) := by
    field_simp; ring
  rw [epoch_wt, epoch_ex, gups]
  rw [e] at m2
  simp only [Prog.wt] at *
  constructor <;> linarith
theorem gfill_inv {𝒦 : Submodule ℂ E} (h1 : ∀ v ∈ 𝒦, H v ∈ 𝒦) (h2 : ∀ ω ∈ S.s, ∀ v ∈ 𝒦, S.Vc ω v ∈ 𝒦) (k : ℕ) :
    ∀ μ tb, 0 < μ → ∀ h, ∀ v ∈ 𝒦, (S.gfill H ν dp k μ tb).K h v ∈ 𝒦 ∧
      (S.ent tb → (S.gfill H ν dp k μ tb).K h v ≠ 0 → S.ent ((S.gfill H ν dp k μ tb).out h)) := by
  have h1' : ∀ v ∈ 𝒦, S.gH H v ∈ 𝒦 := fun v hv => by
    rw [gH, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.sum_apply]
    exact 𝒦.add_mem (h1 v hv) (𝒦.sub_mem hv (𝒦.sum_mem fun ω hω => h2 ω hω v hv))
  unfold gfill
  induction k with
  | zero => exact fun _ _ _ _ v hv => ⟨hv, fun e _ => e⟩
  | succ k ih =>
    intro μ tb hμ
    rw [fill]
    by_cases l : μ < 1
    · rw [if_pos l]
      rintro ⟨⟨⟨_, a⟩, β⟩, b⟩ v hv
      have m := (S.gdeph hH hν hle hd hε hεc hμ tb).inv _ (S.Hp_lift h1' h2 μ tb) a _ (S.emb_lift hv) β
      have i := ih (5 / 4 * μ) (merge tb β) (by positivity) b _ m.1
      refine ⟨i.1, fun e ne => i.2 (fun p x hx => ?_) ne⟩
      have eβ : S.ent β := by
        by_contra n
        exact ne ((congrArg ((S.fill (S.gH H) (ν - 6 / 7) dp k (5 / 4 * μ) (merge tb β)).K b) (m.2 n)).trans
          (map_zero _))
      rcases Option.or_eq_some_iff.1 hx with hx | hx
      exacts [e p x hx, eβ p x hx.2]
    · rw [if_neg l]; exact fun _ v hv => ⟨hv, fun e _ => e⟩
theorem gfill_wt (k : ℕ) : ∀ μ tb x, 0 < μ → (S.gfill H ν dp k μ tb).wt x ≤ ‖x‖ ^ 2 := by
  unfold gfill
  induction k with
  | zero => intro μ tb x _; simp [fill, Prog.wt]
  | succ k ih =>
    intro μ tb x hμ
    rw [fill]
    split_ifs
    · rw [Prog.wt, Prog.ex_bind]
      exact le_trans (Prog.ex_mono _ _ fun a => ih _ _ _ (by positivity)) (S.gepoch_wt hH hν hle hd hε hεc hμ tb x)
    · simp [Prog.wt]
theorem gfill_bound (c0 : 0 < c) (hδ : 0 ≤ δ) (hT : TstAll Tst) (k : ℕ) :
    ∀ μ tb x, c ≤ μ → 1 ≤ (5 / 4) ^ k * μ →
    (‖x‖ ^ 2 - (S.gfill H ν dp k μ tb).wt x) + (S.gfill H ν dp k μ tb).ex
      (fun t y => ev (S.gH H + ∑ ω ∈ S.s, S.Vc ω - ∑ ω ∈ S.s.filter (S.full t), S.Vc ω) y) x
      ≤ ev (S.gH H + S.Pen μ tb) x + (k * (δ + 1.133 * (c * S.pl.card)) * ‖x‖ ^ 2
        + 0.461 * ∑ j ∈ range k, S.ggap H ν c dp Tst j μ tb x) ∧
    0 ≤ k * (δ + 1.133 * (c * S.pl.card)) * ‖x‖ ^ 2 + 0.461 * ∑ j ∈ range k, S.ggap H ν c dp Tst j μ tb x := by
  have κ0 : 0 ≤ δ + 1.133 * (c * S.pl.card) := by positivity
  unfold gfill
  induction k with
  | zero =>
    intro μ tb x _ h
    simp [fill, Prog.wt, S.pen_top μ tb (by simpa using h), add_sub_assoc]
  | succ k ih =>
    intro μ tb x hμ h
    have μ0 : 0 < μ := c0.trans_le hμ
    rw [fill]
    split_ifs with l
    · have e := S.gepoch hH hν hle hd hε hεc c0 hμ l.le hT tb x
      have w := S.gepoch_wt hH hν hle hd hε hεc μ0 tb x
      have i := fun t y => ih (5 / 4 * μ) t y (by linarith) (by rw [← mul_assoc, ← pow_succ]; exact h)
      have t := Prog.ex_mono_on (S.epoch (S.gH H) (ν - 6 / 7) dp μ tb) x ⊤ (fun _ => trivial) fun t y _ => (i t y).1
      have t0 := Prog.ex_nonneg (S.epoch (S.gH H) (ν - 6 / 7) dp μ tb) x fun t y => (i t y).2
      simp only [Prog.ex_plus, Prog.ex_minus, Prog.ex_cmul, Prog.ex_sum, Prog.wt] at t t0 e w
      simp only [Prog.wt, Prog.ex_bind, Finset.sum_range_succ', ggap, if_pos l]
      push_cast
      have m := mul_le_mul_of_nonneg_left w (mul_nonneg (Nat.cast_nonneg k) κ0)
      have z := mul_nonneg hδ (sq_nonneg ‖x‖)
      constructor <;> linarith [e.1, e.2]
    · have z : ∀ j, S.ggap H ν c dp Tst j μ tb x = 0 := fun j => by cases j <;> simp [ggap, l]
      simp only [Prog.wt, Prog.ex_one, S.pen_top μ tb (not_lt.1 l), z, add_sub_assoc, Module.End.one_apply]
      have : 0 ≤ ((k + 1 : ℕ) : ℝ) * (δ + 1.133 * (c * S.pl.card)) * ‖x‖ ^ 2 :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) κ0) (sq_nonneg _)
      simp only [Finset.sum_const_zero]; constructor <;> linarith

/-- The bound for gfill, pointwise, with c = μϑ = ζ/3JN.  The cost is nonnegative on every input. -/
theorem gfill_spec {ζ N t : ℝ} {J : ℕ} (hζ : 0 < ζ) (hN : (S.pl.card : ℝ) ≤ N) (t0 : 0 < t) (tN : t ≤ N)
    (hop : ∀ ω ∈ S.s, ((S.opens ω).card : ℝ) ≤ t) (J0 : 0 < J) (hJ : 1 ≤ (5 / 4) ^ J * (ζ / (2 * t)))
    (hc : c = ζ / (3 * J * N)) (hδ : 0 ≤ δ) (hδ' : δ ≤ ζ / (9 * J)) (hT : TstAll Tst) (x : E) :
    (‖x‖ ^ 2 - (S.gfill H ν dp J (ζ / (2 * t)) fun _ => none).wt x)
      + (S.gfill H ν dp J (ζ / (2 * t)) fun _ => none).ex
        (fun tb y => ev (H + (1 - ∑ ω ∈ S.s.filter (S.full tb), S.Vc ω)) y) x
      ≤ ev (H + (1 - ∑ ω ∈ S.s, S.Vc ω)) x
        + (ζ * ‖x‖ ^ 2 + 0.461 * ∑ j ∈ range J, S.ggap H ν c dp Tst j (ζ / (2 * t)) (fun _ => none) x) ∧
    0 ≤ ζ * ‖x‖ ^ 2 + 0.461 * ∑ j ∈ range J, S.ggap H ν c dp Tst j (ζ / (2 * t)) (fun _ => none) x := by
  have N0 : 0 < N := t0.trans_le tN
  have m0 : 0 < ζ / (2 * t) := by positivity
  have J1 : (1 : ℝ) ≤ J := by exact_mod_cast J0
  have c0 : 0 < c := by rw [hc]; positivity
  have cm : c ≤ ζ / (2 * t) := by rw [hc]; exact div_le_div_of_nonneg_left hζ.le (by positivity) (by nlinarith)
  have b := S.gfill_bound hH hν hle hd hε hεc c0 hδ hT J _ (fun _ => none) x cm hJ
  have p := S.pen_le (ζ / (2 * t)) (fun _ => none) (c := ζ / 2) (by positivity) (fun ω hω => (min_le_right _ _).trans (by
    calc _ ≤ ζ / (2 * t) * t := mul_le_mul_of_nonneg_left
          (le_trans (by exact_mod_cast Finset.card_filter_le _ _) (hop ω hω)) m0.le
      _ = _ := by field_simp)) x
  have k : J * (δ + 1.133 * (c * S.pl.card)) ≤ ζ / 2 := by
    calc _ ≤ J * (ζ / (9 * J) + 1.133 * (c * N)) := by gcongr
      _ = (1 / 9 + 1.133 / 3) * ζ := by rw [hc]; field_simp
      _ ≤ _ := by linarith
  have e : ∀ X : E →ₗ[ℂ] E, S.gH H + ∑ ω ∈ S.s, S.Vc ω - X = H + (1 - X) := fun X => by rw [gH]; abel
  simp only [e] at b
  rw [ev_add (S.gH H), gH] at b
  have m := mul_le_mul_of_nonneg_right k (sq_nonneg ‖x‖)
  have z := mul_nonneg hζ.le (sq_nonneg ‖x‖)
  constructor <;> linarith [b.1, b.2]
end Supply

end QuantumRewinding
