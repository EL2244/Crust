import QuantumRewinding.FillEpoch
/-! The chain of epochs. -/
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
/-- At most k epochs, with penalties μ, 5μ/4, …, while μ < 1. -/
def fill : ℕ → ℝ → Bx Pl Vv → Prog E E (Bx Pl Vv)
  | 0, _, tb => Prog.one tb 1
  | k + 1, μ, tb => if μ < 1 then (S.epoch H ν dp μ tb).bind fun t => fill k (5 / 4 * μ) t else Prog.one tb 1
/-- The advantage μυ of the games of epoch number j (from 0), on the input x. -/
def gap : ℕ → ℝ → Bx Pl Vv → E → ℝ
  | 0, μ, tb, x => if μ < 1 then μ * S.ups H ν c dp Tst μ tb x else 0
  | j + 1, μ, tb, x => if μ < 1 then (S.epoch H ν dp μ tb).ex (fun t y => gap j (5 / 4 * μ) t y) x else 0
/-- Every entry is a value ω[p] of the supply. -/
def ent (tb : Bx Pl Vv) : Prop := ∀ p m, tb p = some m → ∃ ω ∈ S.s, p ∈ S.opens ω ∧ S.val ω p = m
/-- Vectors with components in 𝒦, and none at boxes with foreign values. -/
def lift (𝒦 : Submodule ℂ E) : Submodule ℂ (Reg (Bx Pl Vv) E) where
  carrier := {Ξ | ∀ β, Ξ β ∈ 𝒦 ∧ (¬ S.ent β → Ξ β = 0)}
  add_mem' := fun h k β => ⟨𝒦.add_mem (h β).1 (k β).1, fun n => by simp [(h β).2 n, (k β).2 n]⟩
  zero_mem' := fun _ => ⟨𝒦.zero_mem, fun _ => rfl⟩
  smul_mem' := fun a _ h β => ⟨𝒦.smul_mem a (h β).1, fun n => by simp [(h β).2 n]⟩

variable {H ν c dp Tst}
theorem ent_update {β : Bx Pl Vv} {p : Pl} {a : Option Vv} (h : S.ent (Function.update β p a))
    (k : ∀ m, β p = some m → ∃ ω ∈ S.s, p ∈ S.opens ω ∧ S.val ω p = m) : S.ent β := fun p' m e => by
  by_cases c : p' = p
  · subst c; exact k m e
  · exact h p' m (by rwa [Function.update_of_ne c])
theorem Hp_lift {𝒦 : Submodule ℂ E} (h1 : ∀ v ∈ 𝒦, H v ∈ 𝒦) (h2 : ∀ ω ∈ S.s, ∀ v ∈ 𝒦, S.Vc ω v ∈ 𝒦)
    (μ : ℝ) (tb : Bx Pl Vv) : ∀ Ξ ∈ S.lift 𝒦, S.Hp H μ tb Ξ ∈ S.lift 𝒦 := by
  intro Ξ hΞ
  rw [Hp, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply]
  refine Submodule.add_mem _ (fun β => ⟨?_, fun n => by rw [amp_ap, (hΞ β).2 n, map_zero]⟩)
    (Submodule.smul_mem _ _ (Submodule.sum_mem _ fun p _ => ?_))
  · rw [amp_ap, LinearMap.add_apply, Pen, LinearMap.sum_apply]
    exact 𝒦.add_mem (h1 _ (hΞ β).1) (𝒦.sum_mem fun ω hω => 𝒦.smul_mem _ (h2 ω hω _ (hΞ β).1))
  · rw [cpl, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun m _ β => ?_
    simp only [Module.End.mul_apply, amp_ap, LinearMap.add_apply, PiLp.add_apply, mv_ap, Th, comp_apply,
      LinearMap.sum_apply, map_sum]
    refine ⟨𝒦.sum_mem fun ω hω => h2 ω (mem_filter.1 (mem_filter.1 (mem_filter.1 hω).1).1).1 _ (𝒦.add_mem ?_ ?_),
      fun n => Finset.sum_eq_zero fun ω hω => ?_⟩
    · split_ifs; exacts [(hΞ _).1, 𝒦.zero_mem]
    · split_ifs; exacts [(hΞ _).1, 𝒦.zero_mem]
    · simp only [mem_filter, emp] at hω
      have z1 : (if β p = some m then Ξ (Function.update β p none) else 0) = 0 := by
        split_ifs with e
        · exact (hΞ _).2 fun k => n (S.ent_update k fun m' e' =>
            ⟨ω, hω.1.1.1, hω.1.2.1, by rw [hω.2]; exact Option.some.inj (e.symm.trans e')⟩)
        · rfl
      have z2 : (if β p = none then Ξ (Function.update β p (some m)) else 0) = 0 := by
        split_ifs with e
        · exact (hΞ _).2 fun k => n (S.ent_update k fun m' e' => by simp [e] at e')
        · rfl
      rw [z1, z2]; simp
theorem emb_lift {𝒦 : Submodule ℂ E} {v : E} (hv : v ∈ 𝒦) : emb v ∈ S.lift 𝒦 := fun β => by
  rw [emb_ap]; split_ifs with e
  · exact ⟨hv, fun n => absurd (fun p m k => by simp [e] at k) n⟩
  · exact ⟨𝒦.zero_mem, fun _ => rfl⟩

/-- Dephase is correct on every operator between 1/4 and 3/4. -/
def DpOk (dp : (G →ₗ[ℂ] G) → Prog G G ℝ) (δ ε : ℝ) : Prop :=
  ∀ X : G →ₗ[ℂ] G, X.IsSymmetric → (∀ x, 1 / 4 * ‖x‖ ^ 2 ≤ ev X x ∧ ev X x ≤ 3 / 4 * ‖x‖ ^ 2) → Deph X δ ε (dp X)

section main
variable {δ ε : ℝ} (hH : Pos H) (hν : 0 ≤ ν) (hle : ∀ x, ev H x ≤ ν * ‖x‖ ^ 2) (hd : DpOk dp δ ε)
  (hε : 0 ≤ ε) (hεc : 2 * (ν + 2) * ε ≤ c / 7)
include hH hν hle hd hε hεc
theorem dephH {μ : ℝ} (hμ : 0 < μ) (tb : Bx Pl Vv) :
    DephH (S.Hp H μ tb) (ν + 2) δ (c / 7) (dp (scale (ν + 2) (S.Hp H μ tb))) := by
  have r := S.Hp_range μ tb H hH hle hμ.le
  have s := scale_range (by positivity) r.1 r.2
  have d := (hd _ s.1 s.2).toH (by positivity) r.1 r.2
  exact ⟨d.wt_le, d.stop, d.energy, fun x => (d.res x).trans (by gcongr), d.inv⟩
theorem fill_inv {𝒦 : Submodule ℂ E} (h1 : ∀ v ∈ 𝒦, H v ∈ 𝒦) (h2 : ∀ ω ∈ S.s, ∀ v ∈ 𝒦, S.Vc ω v ∈ 𝒦) (k : ℕ) :
    ∀ μ tb, 0 < μ → ∀ h, ∀ v ∈ 𝒦, (S.fill H ν dp k μ tb).K h v ∈ 𝒦 ∧
      (S.ent tb → (S.fill H ν dp k μ tb).K h v ≠ 0 → S.ent ((S.fill H ν dp k μ tb).out h)) := by
  induction k with
  | zero => exact fun _ _ _ _ v hv => ⟨hv, fun e _ => e⟩
  | succ k ih =>
    intro μ tb hμ
    by_cases l : μ < 1
    · rw [fill, if_pos l]
      rintro ⟨⟨⟨_, a⟩, β⟩, b⟩ v hv
      have m := (S.dephH hH hν hle hd hε hεc hμ tb).inv _ (S.Hp_lift h1 h2 μ tb) a _ (S.emb_lift hv) β
      have i := ih (5 / 4 * μ) (merge tb β) (by positivity) b _ m.1
      refine ⟨i.1, fun e ne => i.2 (fun p x hx => ?_) ne⟩
      have eβ : S.ent β := by
        by_contra n
        exact ne ((congrArg ((S.fill H ν dp k (5 / 4 * μ) (merge tb β)).K b) (m.2 n)).trans (map_zero _))
      rcases Option.or_eq_some_iff.1 hx with hx | hx
      exacts [e p x hx, eβ p x hx.2]
    · rw [fill, if_neg l]
      exact fun _ v hv => ⟨hv, fun e _ => e⟩
theorem fill_wt (k : ℕ) : ∀ μ tb x, 0 < μ → (S.fill H ν dp k μ tb).wt x ≤ ‖x‖ ^ 2 := by
  induction k with
  | zero => intro μ tb x _; simp [fill, Prog.wt]
  | succ k ih =>
    intro μ tb x hμ
    rw [fill]
    split_ifs
    · rw [Prog.wt, Prog.ex_bind, ← emb_norm (Pl := Pl) (Vv := Vv)]
      refine le_trans ?_ ((S.dephH hH hν hle hd hε hεc hμ tb).wt_le _)
      rw [← epoch_wt]
      exact Prog.ex_mono _ _ fun a => ih _ _ _ (by positivity)
    · simp [Prog.wt]
theorem fill_bound (hc : 0 < c) (hδ : 0 ≤ δ) {μ0 : ℝ} (h0 : 0 < μ0)
    (hT : ∀ μ, μ0 ≤ μ → μ < 1 → S.TstOk H ν c Tst μ) (k : ℕ) :
    ∀ μ tb x, μ0 ≤ μ → 1 ≤ (5 / 4) ^ k * μ →
    (‖x‖ ^ 2 - (S.fill H ν dp k μ tb).wt x) + (S.fill H ν dp k μ tb).ex
      (fun t y => ev (H + ∑ ω ∈ S.s, S.Vc ω - ∑ ω ∈ S.s.filter (S.full t), S.Vc ω) y) x
      ≤ ev (H + S.Pen μ tb) x + k * (δ + 4 / 3 * (c * S.pl.card)) * ‖x‖ ^ 2
        + 6 / 14.21 * ∑ j ∈ range k, S.gap H ν c dp Tst j μ tb x := by
  have κ0 : 0 ≤ δ + 4 / 3 * (c * S.pl.card) := by positivity
  induction k with
  | zero =>
    intro μ tb x _ h
    simp [fill, Prog.wt, S.pen_top μ tb (by simpa using h), add_sub_assoc]
  | succ k ih =>
    intro μ tb x hμ h
    have μ0' : 0 < μ := h0.trans_le hμ
    rw [fill]
    split_ifs with l
    · have d := S.dephH hH hν hle hd hε hεc μ0' tb
      have e := S.epoch_bound tb hH hν hc μ0' (hT μ hμ l) d x
      have w : (S.epoch H ν dp μ tb).wt x ≤ ‖x‖ ^ 2 := by
        rw [epoch_wt, ← emb_norm (Pl := Pl) (Vv := Vv)]; exact d.wt_le _
      have t := Prog.ex_mono_on (S.epoch H ν dp μ tb) x ⊤ (fun _ => trivial) fun t y _ =>
        ih (5 / 4 * μ) t y (by linarith) (by rw [← mul_assoc, ← pow_succ]; exact h)
      simp only [Prog.ex_plus, Prog.ex_minus, Prog.ex_cmul, Prog.ex_sum, Prog.wt] at t e w
      simp only [Prog.wt, Prog.ex_bind, Finset.sum_range_succ', gap, if_pos l]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left w (mul_nonneg (Nat.cast_nonneg k) κ0)]
    · have z : ∀ j, S.gap H ν c dp Tst j μ tb x = 0 := fun j => by cases j <;> simp [gap, l]
      simp only [Prog.wt, Prog.ex_one, S.pen_top μ tb (not_lt.1 l), z, add_sub_assoc, Module.End.one_apply]
      have : 0 ≤ ((k + 1 : ℕ) : ℝ) * (δ + 4 / 3 * (c * S.pl.card)) * ‖x‖ ^ 2 := by positivity
      simp only [Finset.sum_const_zero]; linarith

/-- The bound for fill, with c = μϑ = ζ/4JN. -/
theorem fill_spec {ζ N N' : ℝ} {J : ℕ} (hζ : 0 < ζ) (hN : (S.pl.card : ℝ) ≤ N) (N0 : 0 < N) (N1 : 0 < N')
    (hop : ∀ ω ∈ S.s, ((S.opens ω).card : ℝ) ≤ N') (J0 : 0 < J) (hJ : 1 ≤ (5 / 4) ^ J * (ζ / (2 * N')))
    (hc : c = ζ / (4 * J * N)) (hδ : 0 ≤ δ) (hδ' : δ ≤ ζ / (6 * J))
    (hT : ∀ μ, ζ / (2 * N') ≤ μ → μ < 1 → S.TstOk H ν c Tst μ) :
    FillSpec H S.Vc S.s S.full ζ (S.fill H ν dp J (ζ / (2 * N')) fun _ => none)
      fun x => 6 / 14.21 * ∑ j ∈ range J, S.gap H ν c dp Tst j (ζ / (2 * N')) (fun _ => none) x := by
  have m0 : 0 < ζ / (2 * N') := by positivity
  have Jr : (0 : ℝ) < J := by positivity
  have c0 : 0 < c := by rw [hc]; positivity
  refine ⟨fun x => ?_, fun x => S.fill_wt hH hν hle hd hε hεc J _ _ x m0,
    fun 𝒦 h1 h2 h v hv => (S.fill_inv hH hν hle hd hε hεc h1 h2 J _ _ m0 h v hv).1⟩
  have b := S.fill_bound hH hν hle hd hε hεc c0 hδ m0 hT J _ (fun _ => none) x le_rfl hJ
  have p := S.pen_le (ζ / (2 * N')) (fun _ => none) (c := ζ / 2) (by positivity) (fun ω hω => (min_le_right _ _).trans (by
    calc _ ≤ ζ / (2 * N') * N' := mul_le_mul_of_nonneg_left
          (le_trans (by exact_mod_cast Finset.card_filter_le _ _) (hop ω hω)) m0.le
      _ = _ := by field_simp)) x
  have k : J * (δ + 4 / 3 * (c * S.pl.card)) ≤ ζ / 2 := by
    calc _ ≤ J * (ζ / (6 * J) + 4 / 3 * (c * N)) := by gcongr
      _ = _ := by rw [hc]; field_simp; ring
  rw [ev_add] at b
  nlinarith [mul_le_mul_of_nonneg_right k (sq_nonneg ‖x‖)]
end main
end Supply

end QuantumRewinding
