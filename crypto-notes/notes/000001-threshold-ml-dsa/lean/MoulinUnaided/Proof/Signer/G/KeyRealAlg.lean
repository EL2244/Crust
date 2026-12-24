import MoulinUnaided.Proof.Box.BaseRows
import MoulinUnaided.Proof.Signer.G.KeyTable
open Moulin Moulin.Proof
noncomputable section
namespace MoulinUnaided.Box.KeyReal
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {G : Setup} {F ι : Type} {ρ : ℕ}

def pts (k : ι → F) (x : Party G → ι → F) (p : ι) : Option (Party G) → F := fun o => o.elim (k p) (x · p)
def fitted (G : Setup) (F : Type) [CommRing F] (ρ : ℕ) : Submodule F (Option (Party G) → F) where
  carrier := {v | ∃ f : Polynomial F, f.degree < G.t ρ ∧ f.eval 0 = v none ∧
    ∀ j ∈ G.on ρ \ G.C, f.eval (node F (some j)) = v (some j)}
  zero_mem' := ⟨0, WithBot.bot_lt_coe _, by simp, by simp⟩
  add_mem' := fun ⟨f, h1, h2, h3⟩ ⟨f', h1', h2', h3'⟩ => ⟨f + f', (Polynomial.degree_add_le _ _).trans_lt (max_lt h1 h1'),
    by simp [h2, h2'], fun j hj => by simp only [Polynomial.eval_add, h3 j hj, h3' j hj, Pi.add_apply]⟩
  smul_mem' := fun c _ ⟨f, h1, h2, h3⟩ => ⟨c • f, (Polynomial.degree_smul_le _ _).trans_lt h1,
    by simp [h2], fun j hj => by simp [h3 j hj]⟩
theorem fitted_of [CommRing F] {k : ι → F} {x : Party G → ι → F} (h : OnCurve ρ k x) (p : ι) : pts k x p ∈ fitted G F ρ := h p
theorem exists_check [Field F] {k : ι → F} {x : Party G → ι → F} (h : ¬ OnCurve ρ k x) :
    ∃ (φ : (Option (Party G) → F) →ₗ[F] F) (p : ι), φ (pts k x p) ≠ 0 ∧ ∀ v ∈ fitted G F ρ, φ v = 0 := by
  obtain ⟨p, hp⟩ := not_forall.1 h
  obtain ⟨φ, h0, hφ⟩ := (fitted G F ρ).exists_dual_map_eq_bot_of_notMem (x := pts k x p) hp inferInstance
  exact ⟨φ, p, h0, fun v hv => (Submodule.mem_bot _).1 (hφ ▸ Submodule.mem_map_of_mem hv)⟩

theorem coin_linear (p : ℕ) [Fact p.Prime] [Fintype ι] [Fintype (ι → ZMod p)] {c : ι → ZMod p} {i : ι} (hc : c i ≠ 0)
    (w : Fin 6 → ZMod p) : avg (unif (Fin 6 → ι → ZMod p)) (fun g => if (fun l => ∑ k, g l k * c k) = w then 1 else 0) ≤
      ((p : ℝ≥0∞) ^ 6)⁻¹ := by
  have := mean_unif_onto (AddMonoidHom.mk' (fun (g : Fin 6 → ι → ZMod p) l => ∑ k, g l k * c k) fun g g' =>
    funext fun l => by simp only [Pi.add_apply, add_mul, sum_add_distrib])
    (fun y => ⟨fun l k => if k = i then y l / c i else 0, funext fun l => by simp [hc]⟩) fun a => if a = w then 1 else 0
  refine this.trans_le ((mean_once fun _ _ a b => a.trans b.symm).trans_eq ?_)
  rw [Fintype.card_fun, ZMod.card, Fintype.card_fin, Nat.cast_pow]
def Hid (ρ : ℕ) (v : Points G) (g : Toss) : Prop :=
  ¬ OnCurve ρ (fun p => v none (.inl p)) (fun j p => v (some j) (.inl p)) ∧
    OnCurve ρ (said g (v none)) fun j => said g (v (some j))
theorem coin_six (ρ : ℕ) (v : Points G) :
    avg (unif Toss) (fun g => if Hid ρ v g then 1 else 0) ≤ ((Moulin.P : ℝ≥0∞) ^ 6)⁻¹ := by
  by_cases hv : OnCurve ρ (fun p => v none (.inl p)) fun j p => v (some j) (.inl p)
  · exact mean_le _ fun g _ => (if_neg fun h => h.1 hv).le.trans zero_le
  obtain ⟨φ, p, h0, hφ⟩ := exists_check hv
  have e (p) : pts (fun p => v none (.inl p)) (fun j p => v (some j) (.inl p)) p = fun o => v o (.inl p) :=
    funext fun o => by cases o <;> rfl
  rw [e] at h0
  refine le_trans (mean_mono _ fun g _ => ?_)
    (coin_linear Moulin.P (c := fun p => φ fun o => v o (.inl p)) h0 fun l => -φ fun o => v o (.inr l))
  split_ifs with h1 h2
  · exact le_rfl
  · refine absurd (funext fun l => ?_) h2
    have h3 : φ (fun o => said g (v o) l) = 0 := hφ _ (h1.2 l)
    have h4 : (fun o => said g (v o) l) = (fun o => v o (.inr l)) + ∑ p, g l p • fun o => v o (.inl p) := by
      funext o; simp only [said, Pi.add_apply, Finset.sum_apply, Pi.smul_apply]
    rw [h4, map_add, map_sum] at h3
    simp only [map_smul, smul_eq_mul] at h3
    exact eq_neg_of_add_eq_zero_right h3
  all_goals exact zero_le
theorem coin_chance (ρ : ℕ) (v : Points G) : avg (unif Toss) (fun g => if Hid ρ v g then 1 else 0) ≤ unit :=
  (coin_six ρ v).trans (ENNReal.inv_le_inv.2 (pow_le_pow_right₀ (by norm_num [Moulin.P]) (by norm_num)))

theorem weighed_int [CommRing F] (g : Weights) (s : Vec 5 ℤ) (l : Fin 21) :
    weighed g (fun i => (s i : F)) l = (weigh g s l : F) := by
  simp only [weighed, weigh, Int.cast_sum, Int.cast_mul]
theorem row_small {n : ℕ} (g : Fin n → Fin 256) {s : Fin n → ℤ} (h : size s ≤ 15) :
    |∑ i, ((g i).val - 128 : ℤ) * s i| ≤ n * 1920 := by
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ 1920 fun i _ => ?_).trans (by simp))
  have a : (s i).natAbs ≤ 15 := (le_sup (f := fun i => (s i).natAbs) (mem_univ i)).trans h
  have b := (g i).2
  rw [abs_mul]
  have x : |((g i).val - 128 : ℤ)| ≤ 128 := abs_le.2 ⟨by omega, by omega⟩
  have y : |s i| ≤ 15 := by rw [← Int.natCast_natAbs]; omega
  exact (mul_le_mul x y (abs_nonneg _) (by norm_num)).trans (by norm_num)
theorem wraps {w : ℤ} (hw : |w| ≤ 1280 * 1920) (c : Fp) : w - ((w : Fp) + c).valMinAbs = -c.valMinAbs ∨
    w - ((w : Fp) + c).valMinAbs = -c.valMinAbs + if 0 ≤ c.valMinAbs then 16476570255361 else -16476570255361 := by
  have d : ((Moulin.P : ℕ) : ℤ) ∣ ((w : Fp) + c).valMinAbs - w - c.valMinAbs := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simp only [Int.cast_sub, ZMod.coe_valMinAbs]
    ring
  have y := ZMod.valMinAbs_mem_Ioc ((w : Fp) + c)
  have b := ZMod.valMinAbs_mem_Ioc c
  have p : ((Moulin.P : ℕ) : ℤ) = 16476570255361 := rfl
  rw [p] at d y b
  generalize ((w : Fp) + c).valMinAbs = Y at d y ⊢
  generalize c.valMinAbs = B at d b ⊢
  rw [Set.mem_Ioc] at y b
  rw [abs_le] at hw
  split_ifs <;> omega
theorem fools_rare {O : Table} (ok : G.Ok) (good : Good O) (rid : Dig) (held : Party G → Held) (b : Vec 5 Fp) (mb : Fin 21 → Fp)
    (d1 : Vec 5 Fp) (a : Mv Fp) :
    avg (unif Omega) (fun ω => if Fools O ρ rid held (b, mb, ω) d1 a then 1 else 0) ≤ 3 / 2 ^ 148 := by
  by_cases x : ∃ ω, Fools O ρ rid held (b, mb, ω) d1 a
  swap
  · exact mean_le _ fun ω _ => (if_neg fun h => x ⟨ω, h⟩).le.trans zero_le
  obtain ⟨ω₀, s1, hs, e, off, -⟩ := x
  have := Fact.mk prime_q
  obtain ⟨φ, p, h0, hφ⟩ := exists_check off
  let aim (z : ℤ) (l : Fin 21) : Fq := φ fun o => o.elim (z : Fq) fun j => -(held j).2.2 l
  let B (l : Fin 21) : ℤ := (mb l - a.2 l).valMinAbs
  refine le_trans (mean_mono _ fun ω _ => ?_) (good rid (fun i => φ (pts (modq s1) (fun j => (held j).2.1 + modq (shifted a.1 d1)) i))
    (fun l => aim (-B l) l) (fun l => aim (-B l + if 0 ≤ B l then 16476570255361 else -16476570255361) l)
    fun z => h0 (congrFun z p))
  split_ifs with h1 h2
  · exact le_rfl
  any_goals exact zero_le
  refine absurd (fun l => ?_) h2
  obtain ⟨_, -, -, -, fit⟩ := h1
  dsimp only at e fit
  generalize O (.tie rid ω) = g at fit ⊢
  generalize shifted a.1 d1 = dq at fit ⊢
  have z := hφ _ (fitted_of fit l)
  have c : φ (fun _ => (weigh g dq l : Fq)) = 0 := hφ _ ⟨.C _, Polynomial.degree_C_le.trans_lt
    (by exact_mod_cast (by have := (ok.2 ρ).2.1; omega : 0 < G.t ρ)), Polynomial.eval_C, fun _ _ => Polynomial.eval_C⟩
  rw [← e] at z
  have main : weighed g (fun i => φ (pts (modq s1) (fun j => (held j).2.1 + modq dq) i)) l =
      aim (weigh g s1 l - ((weigh g s1 l : Fp) + (mb l - a.2 l)).valMinAbs) l := by
    have both := (congrArg₂ (· + ·) c z).trans (add_zero 0)
    rw [← zero_add (aim _ l), ← both]
    simp only [weighed, ← smul_eq_mul, ← map_smul, ← map_sum, aim, ← map_add]
    refine congrArg φ (funext fun o => ?_)
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    cases o with
    | none =>
      refine (weighed_int g s1 l).trans ?_
      simp only [pts, Option.elim]
      rw [show ∑ i, (((g l i).val - 128 : ℤ) : Fp) * (s1 i : Fp) = _ from weighed_int g s1 l, add_sub_assoc]
      push_cast; ring
    | some j =>
      refine (congrFun (weighed_add g (held j).2.1 (modq dq)) l).trans ?_
      rw [Pi.add_apply, show weighed g (modq dq) l = _ from weighed_int g dq l]
      simp only [pts, Option.elim, listed, Pi.add_apply]
      ring
  rw [main]
  exact (wraps (row_small (g l) hs) _).imp (congrArg (aim · l)) (congrArg (aim · l))
end MoulinUnaided.Box.KeyReal
