import Aggregate.Outer.Proof.Quantum.Cell
import Aggregate.Outer.Proof.Quantum.Program
import Quantum.Proof.Compressed.LiftFlow
open Compressed

open Classical Finset
open scoped ComplexConjugate

namespace Aggregate.Iop.Oracle.Flow

variable {C V B B' W L : Type} [Fintype C] [Fintype V] [Fintype B] [Fintype B'] [Fintype W] {K : ℕ}

theorem phase_layer [Nonempty V] (om : DB C V → ℝ) (Rc : DB C V) (i U k s : ℕ) (G ρ : ℝ)
    (h0 : ∀ D, 0 ≤ om D) (hG : 0 ≤ G) (hρ : 0 ≤ ρ) (hR : Rate om Rc s G ρ) (hi : Rc.AtMost i)
    (hs : i + U + k ≤ s) (ph : B → C → V → ℂ) (h1 : ∀ b c u, ‖ph b c u‖ = 1)
    (hbal : ∀ b c, (∀ u, ph b c u = 1) ∨ ∑ u, ph b c u = 0)
    (hk : ∀ b, (univ.filter fun c => ¬ ∀ u, ph b c u = 1).card ≤ k)
    (Ψ : B → (C → V) → ℂ) (hΨ : Thin Rc U Ψ) :
    LayerOut om Rc Ψ (phase ph Ψ) U k (G * √(2 * k) + Real.pi * ρ * k) := by
  let T : B → Finset C := fun b => univ.filter fun c => Rc c = none ∧ ¬ ∀ u, ph b c u = 1
  have hT : ∀ b, ∀ j ∈ T b, Rc j = none := fun b j hj => (mem_filter.mp hj).2.1
  have hTk : ∀ b, (T b).card ≤ k := fun b =>
    (card_le_card (monotone_filter_right _ fun c _ hc => hc.2)).trans (hk b)
  have top : ∀ b, turn (angle Rc) (T b) (Real.pi / 2) = angle Rc := fun b => funext fun c => by
    by_cases hc : c ∈ T b
    · simp [turn, hc, angle, hT b c hc]
    · simp [turn, hc]
  have mid : ∀ b D, ‖comp (turn (angle Rc) (T b) 0) (phase ph Ψ b) D‖ =
      ‖comp (turn (angle Rc) (T b) 0) (Ψ b) D‖ := fun b D =>
    comp_phase _ (Ψ b) (ph b) (h1 b) (fun c hc => by
      by_contra hn
      by_cases hR : Rc c = none
      · exact hc (by simp [turn, T, hR, hn])
      · exact hc (by simp [turn, angle, hR])) D
  have l1 : ∀ t b D, comp (turn (angle Rc) (T b) t) (Ψ b) D ≠ 0 →
      ∃ D0, Loose Rc D0 U ∧ ∀ c ∉ T b, D0 c = D c := fun t b D hD => by
    obtain ⟨D0, a1, a2⟩ := comp_support (angle Rc) _ (T b) (fun c hc => by simp [turn, hc]) _ D hD
    exact ⟨D0, hΨ.at b D0 a1, a2⟩
  have l2 : ∀ t b D, comp (turn (angle Rc) (T b) t) (phase ph Ψ b) D ≠ 0 → Loose Rc D (U + k) :=
    fun t b D hD => by
      obtain ⟨D1, a1, a2⟩ := comp_support (turn (angle Rc) (T b) 0) _ (T b)
        (fun c hc => by simp [turn, hc]) _ D hD
      obtain ⟨D0, a3, a4⟩ := l1 0 b D1 (by rw [← norm_ne_zero_iff, ← mid]; simpa using a1)
      exact loose_of_near a3 (hTk b) fun c hc => (a4 c hc).trans (a2 c hc)
  have n1 : ∀ b, ∑ h, ‖phase ph Ψ b h‖ ^ 2 = ∑ h, ‖Ψ b h‖ ^ 2 := fun b => by
    simp [phase, h1]
  have hn : nrm (phase ph Ψ) = nrm Ψ := sum_congr rfl fun b _ => n1 b
  have hn0 : 0 ≤ nrm Ψ := by unfold nrm; positivity
  refine ⟨hn, ?_, ?_, fun D hD => ?_⟩
  · have q1 := quarter_turn om Rc s k G ρ h0 hG hρ hR (angle Rc) T hT hTk Ψ fun t b D hD => by
      obtain ⟨D0, a1, a2⟩ := l1 t b D hD
      exact atMost_of_loose hi (loose_of_near a1 (hTk b) a2) (by omega)
    have q2 := quarter_turn om Rc s k G ρ h0 hG hρ hR (angle Rc) T hT hTk (phase ph Ψ)
      fun t b D hD => atMost_of_loose hi (l2 t b D hD) (by omega)
    have pe : ∀ Ψ : B → (C → V) → ℂ,
        ∑ b, ∑ D, om D * ‖comp (angle Rc) (Ψ b) D‖ ^ 2 = pot om Rc Ψ := fun Ψ => by
      rw [sum_comm]; simp only [pot, rho, mul_sum]
    simp only [top, mid, pe, hn] at q1 q2
    set x := ∑ b, ∑ j ∈ T b, flat j (Ψ b) with hx
    set y := ∑ b, ∑ j ∈ T b, flat j (phase ph Ψ b) with hy
    have x0 : 0 ≤ x := sum_nonneg fun b _ => sum_nonneg fun j _ => by unfold flat; positivity
    have y0 : 0 ≤ y := sum_nonneg fun b _ => sum_nonneg fun j _ => by unfold flat; positivity
    have xy : x + y ≤ k * nrm Ψ := by
      rw [hx, hy, ← sum_add_distrib, nrm, mul_sum]
      refine sum_le_sum fun b _ => ?_
      rw [← sum_add_distrib]
      refine (sum_le_card_nsmul _ _ (∑ h, ‖Ψ b h‖ ^ 2) fun j hj => flat_add_flat (Ψ b) (ph b) (h1 b)
        j ((hbal b j).resolve_left (mem_filter.mp hj).2.2)).trans ?_
      rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hTk b) (by positivity)
    have s2 : √x + √y ≤ √(2 * k) * √(nrm Ψ) := by
      rw [← Real.sqrt_mul (by positivity)]
      refine Real.le_sqrt_of_sq_le ?_
      nlinarith [Real.sq_sqrt x0, Real.sq_sqrt y0, sq_nonneg (√x - √y)]
    have s3 := mul_le_mul_of_nonneg_left s2 hG
    rw [abs_le] at q1 q2
    nlinarith [q1.1, q2.2]
  · simp only [occ, nrm, mul_sum (s := (univ : Finset B)), ← sum_add_distrib]
    refine sum_le_sum fun b _ => ?_
    have : ∀ c, (if Rc c = none then rough c (phase ph Ψ b) else 0) ≤
        (if Rc c = none then rough c (Ψ b) else 0) + if c ∈ T b then ∑ h, ‖Ψ b h‖ ^ 2 else 0 := by
      intro c
      by_cases hR : Rc c = none
      · by_cases hp : ∀ u, ph b c u = 1
        · have : c ∉ T b := by simp [T, hp]
          simp only [hR, this, if_true, if_false, add_zero]
          exact (rough_phase (Ψ b) (ph b) (h1 b) c hp).le
        · have : c ∈ T b := mem_filter.mpr ⟨mem_univ c, hR, hp⟩
          simp only [hR, this, if_true]
          exact le_add_of_nonneg_of_le (by unfold rough; positivity)
            ((rough_le _ c).trans (n1 b).le)
      · simp only [hR, if_false, zero_add]; split_ifs <;> positivity
    refine (sum_le_sum fun c _ => this c).trans ?_
    rw [sum_add_distrib, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul]
    gcongr
    exact_mod_cast hTk b
  · obtain ⟨b, _, hb⟩ := exists_ne_zero_of_sum_ne_zero hD
    exact l2 (Real.pi / 2) b D (by rw [top]; exact fun e => hb (by simp [e]))

noncomputable def fourier (C V W : Type) (K : ℕ) [Fintype V] [AddCommGroup V] :
    Matrix ((Fin K → C) × AddChar (Fin K → V) ℂ × W) (Reg C V W K) ℂ :=
  fun b z => if b.1 = z.1 ∧ b.2.2 = z.2.2 then
    b.2.1 z.2.1 / (√(Fintype.card (Fin K → V)) : ℝ) else 0

theorem fourier_iso [AddCommGroup V] : (fourier C V W K).conjTranspose * fourier C V W K = 1 := by
  have hM : (0 : ℝ) < Fintype.card (Fin K → V) := by exact_mod_cast Fintype.card_pos
  have hS : ((√(Fintype.card (Fin K → V)) : ℝ) : ℂ) * (√(Fintype.card (Fin K → V)) : ℝ) =
      Fintype.card (Fin K → V) := by exact_mod_cast Real.mul_self_sqrt hM.le
  have hM' : (Fintype.card (Fin K → V) : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  ext ⟨x, y, w⟩ ⟨x', y', w'⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourier, Fintype.sum_prod_type,
    Matrix.one_apply, Prod.mk.injEq]
  rw [sum_eq_single x (fun _ _ h => by simp [h]) (by simp)]
  rw [sum_comm, sum_eq_single w (fun _ _ h => by simp [h]) (by simp)]
  by_cases h : x = x' ∧ w = w'
  · have e : ∀ η : AddChar (Fin K → V) ℂ,
        star (η y / (√(Fintype.card (Fin K → V)) : ℝ)) *
          (η y' / (√(Fintype.card (Fin K → V)) : ℝ)) =
          η (-y + y') / Fintype.card (Fin K → V) := by
      intro η
      rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_div_comm, hS,
        AddChar.map_add_eq_mul, AddChar.map_neg_eq_conj]
    simp only [h, and_self, if_true, e, ← sum_div, AddChar.sum_apply_eq_ite, neg_add_eq_zero,
      true_and, and_true]
    split_ifs <;> simp
  · have : ¬ (x = x' ∧ y = y' ∧ w = w') := fun h' => h ⟨h'.1, h'.2.2⟩
    simp [h, this]

noncomputable def onCell [AddCommGroup V] (slots : Finset (Fin K)) (x : Fin K → C) (c : C) :
    V →+ (Fin K → V) where
  toFun u i := if i ∈ slots ∧ x i = c then u else 0
  map_zero' := by funext i; simp
  map_add' u v := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp

theorem fourier_shift [AddCommGroup V] (slots : Finset (Fin K))
    (Ψ : Reg C V W K → (C → V) → ℂ) :
    app (fourier C V W K) (shift slots Ψ) =
      phase (fun b c u => b.2.1 (onCell slots b.1 c u)) (app (fourier C V W K) Ψ) := by
  funext ⟨x, η, w⟩ h
  have e : ∀ Φ : Reg C V W K → ℂ, (fourier C V W K).mulVec Φ (x, η, w) =
      ∑ y, η y / (√(Fintype.card (Fin K → V)) : ℝ) * Φ (x, y, w) := by
    intro Φ
    simp only [Matrix.mulVec, dotProduct, fourier, Fintype.sum_prod_type]
    rw [sum_eq_single x (fun _ _ h => by simp [Ne.symm h]) (by simp)]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_eq_single w (fun _ _ h => by simp [Ne.symm h]) (by simp)]
    simp
  have p : ∏ c, η (onCell slots x c (h c)) = η (∑ c, onCell slots x c (h c)) := by
    induction (univ : Finset C) using Finset.induction_on with
    | empty => simp
    | insert c s hc ih => rw [prod_insert hc, sum_insert hc, AddChar.map_add_eq_mul, ih]
  simp only [app, phase, e, shift, p, mul_sum]
  set σ := ∑ c, onCell slots x c (h c) with hσ
  have hs : ∀ y : Fin K → V, (fun i => if i ∈ slots then y i - h (x i) else y i) = y - σ := by
    intro y
    funext i
    by_cases hi : i ∈ slots <;> simp [hσ, onCell, hi]
  simp only [hs]
  refine Fintype.sum_equiv (Equiv.subRight σ) _ _ fun y => ?_
  have : η y = η σ * η (y - σ) := by rw [← AddChar.map_add_eq_mul]; simp
  simp only [Equiv.subRight_apply, this]
  ring

theorem shift_layer [AddCommGroup V] (om : DB C V → ℝ) (Rc : DB C V) (i U s : ℕ) (G ρ : ℝ)
    (h0 : ∀ D, 0 ≤ om D) (hG : 0 ≤ G) (hρ : 0 ≤ ρ) (hR : Rate om Rc s G ρ) (hi : Rc.AtMost i)
    (slots : Finset (Fin K)) (hs : i + U + slots.card ≤ s)
    (Ψ : Reg C V W K → (C → V) → ℂ) (hΨ : Thin Rc U Ψ) :
    LayerOut om Rc Ψ (shift slots Ψ) U slots.card
      (G * √(2 * slots.card) + Real.pi * ρ * slots.card) := by
  have : Nonempty V := ⟨0⟩
  have same := fun Φ : Reg C V W K → (C → V) → ℂ =>
    app_sums (fun _ : Unit => fourier C V W K) (by simpa using fourier_iso) Φ Rc
  simp only [univ_unique, sum_singleton] at same
  have out := phase_layer om Rc i U slots.card s G ρ h0 hG hρ hR hi hs
    (fun (b : (Fin K → C) × AddChar (Fin K → V) ℂ × W) c u => b.2.1 (onCell slots b.1 c u))
    (fun b c u => AddChar.norm_apply _ _)
    (fun b c => by
      by_cases h : b.2.1.compAddMonoidHom (onCell slots b.1 c) = 1
      · exact Or.inl fun u => DFunLike.congr_fun h u
      · exact Or.inr (AddChar.sum_eq_zero_of_ne_one h))
    (fun b => by
      refine (card_le_card (t := slots.image b.1) fun c hc => ?_).trans card_image_le
      by_contra hn
      refine (mem_filter.mp hc).2 fun u => ?_
      have : onCell slots b.1 c u = 0 := by
        funext i
        have : ¬ (i ∈ slots ∧ b.1 i = c) := fun h => hn (mem_image.mpr ⟨i, h⟩)
        simp [onCell, this]
      rw [this, AddChar.map_zero_eq_one])
    (app (fourier C V W K) Ψ) (fun D hD => hΨ D (by rwa [(same Ψ).2.2] at hD))
  rw [← fourier_shift] at out
  obtain ⟨o1, o2, o3, o4⟩ := out
  simp only [pot, (same _).1, (same _).2.1, (same _).2.2] at o1 o2 o3
  exact ⟨o1, o2, o3, fun D hD => o4 D (by rwa [(same _).2.2])⟩

end Aggregate.Iop.Oracle.Flow
