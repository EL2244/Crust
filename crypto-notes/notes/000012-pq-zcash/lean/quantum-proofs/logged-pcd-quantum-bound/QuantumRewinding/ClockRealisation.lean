import QuantumRewinding.ClockForks
import QuantumRewinding.ClockAmplification
import QuantumRewinding.EffectRealisation
/-! The realisation of X_g and the read bound with the clock. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem hat_proj {a : E →ₗ[ℂ] F} (h : a† ∘ₗ a = 1) (X Y : E →ₗ[ℂ] E) :
    (a ∘ₗ X ∘ₗ a†) * (a ∘ₗ Y ∘ₗ a†) = a ∘ₗ (X * Y) ∘ₗ a† := by
  ext1 y; exact congrArg (fun u => a (X u)) (LinearMap.congr_fun h (Y (a† y)))

theorem amp_comm {ι : Type} [Fintype ι] {X Y : E →ₗ[ℂ] E} (h : X * Y = Y * X) :
    (amp X * amp Y : Reg ι E →ₗ[ℂ] Reg ι E) = amp Y * amp X := by
  ext1 x; ext1 i; exact LinearMap.congr_fun h (x i)
theorem col_inter {ι : Type} [Fintype ι] {K : ι → E →ₗ[ℂ] F} {D : E →ₗ[ℂ] E} {D' : F →ₗ[ℂ] F} (r : ℂ)
    (h : ∀ i x, D' (K i x) = K i (D x)) : amp D' ∘ₗ col (fun i => r • K i) = col (fun i => r • K i) ∘ₗ D := by
  ext1 x; ext1 i; exact (map_smul D' r _).trans (congrArg _ (h i x))
theorem rot_inter {ι : E →ₗ[ℂ] F} {Y D' : F →ₗ[ℂ] F} {D : E →ₗ[ℂ] E} (hD : D.IsSymmetric) (hD' : D'.IsSymmetric)
    (i : D' ∘ₗ ι = ι ∘ₗ D) (c : D' * Y = Y * D') : D' * Rot ι Y = Rot ι Y * D' :=
  rot_comm (hat_comm hD hD' i (Commute.one_right D)) c
theorem tc_step {ι : E →ₗ[ℂ] F} {Y D' : F →ₗ[ℂ] F} {D : E →ₗ[ℂ] E} (hD : D.IsSymmetric) (hD' : D'.IsSymmetric)
    (i : D' ∘ₗ ι = ι ∘ₗ D) (c : D' * Y = Y * D') (μ : ℝ) (n : ℕ) (x : E) :
    amp D' (tc (Rot ι Y) μ n (ι x)) = tc (Rot ι Y) μ n (ι (D x)) :=
  (LinearMap.congr_fun (tc_inter (rot_inter hD hD' i c) μ n) _).trans
    (congrArg (tc (Rot ι Y) μ n) (LinearMap.congr_fun i x))
theorem tc_hat {Y D : F →ₗ[ℂ] F} (hD : D.IsSymmetric) (c : D * Y = Y * D) (μ : ℝ) (n : ℕ) :
    amp D * (tc 1 μ n ∘ₗ Y ∘ₗ (tc (1 : F →ₗ[ℂ] F) μ n)†) = (tc 1 μ n ∘ₗ Y ∘ₗ (tc (1 : F →ₗ[ℂ] F) μ n)†) * amp D :=
  hat_comm hD (amp_sym hD) (tc_inter (Commute.one_right _) μ n) c
theorem pow_inter {ι : E →ₗ[ℂ] F} {Y D' : F →ₗ[ℂ] F} {D : E →ₗ[ℂ] E} (hD : D.IsSymmetric) (hD' : D'.IsSymmetric)
    (i : D' ∘ₗ ι = ι ∘ₗ D) (c : D' * Y = Y * D') (m : ℕ) : D' ∘ₗ (Rot ι Y ^ m) ∘ₗ ι = ((Rot ι Y ^ m) ∘ₗ ι) ∘ₗ D := by
  ext1 x
  exact (LinearMap.congr_fun (Commute.pow_right (rot_inter hD hD' i c) m) _).trans (congrArg _ (LinearMap.congr_fun i x))

namespace Clock
open Classical
variable {T : Type} [Fintype T] (c : Clock T)
/-- The weight of the marks at vertex j. -/
def load (j : Fin (c.n + 1)) : ℝ := ∑ t, if c.v t = j then c.w t else 0
abbrev Ix := (Fin c.n ⊕ Option T) ⊕ (Fin c.n ⊕ Fin (c.n + 1))
/-- ι₀: choose a hop (difference or sum), the end, a mark, or idle. -/
def i0 (g : ℝ) : Reg (Fin (c.n + 1)) F →ₗ[ℂ] Reg c.Ix F :=
  col (Sum.elim (fun x => cmp x ∘ₗ c.B 1 (fun _ => 1) g) (Sum.elim
    (fun j => ((√(1 / 8) : ℝ) : ℂ) • (cmp j.succ + cmp j.castSucc))
    fun j => ((√((if j = 0 then 3 / 4 else 1 / 2) - g * c.load j) : ℝ) : ℂ) • cmp j))
/-- Y = Yc 1 End Marks and Y' = Yc 0 0 Marks. -/
def Yc (h En : F →ₗ[ℂ] F) (Mk : T → F →ₗ[ℂ] F) : Reg c.Ix F →ₗ[ℂ] Reg c.Ix F :=
  blk (Sum.elim (Sum.elim (fun _ => h) fun o => o.elim En Mk) fun _ => 0)
variable {g : ℝ} {h En : F →ₗ[ℂ] F} {Mk : T → F →ₗ[ℂ] F}
theorem i0_norm (hg : 0 ≤ g) (l : ∀ j, g * c.load j ≤ 1 / 2) (ψ : Reg (Fin (c.n + 1)) F) : ‖c.i0 g ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have b := c.B_norm (En := 1) (Mk := fun _ => 1) hg ψ
  have e1 := Fin.sum_univ_succ fun j => ‖ψ j‖ ^ 2
  have e2 := Fin.sum_univ_castSucc fun j => ‖ψ j‖ ^ 2
  have e3 : ∑ j, c.load j * ‖ψ j‖ ^ 2 = ∑ t, c.w t * ‖ψ (c.v t)‖ ^ 2 := by
    simp only [load, Finset.sum_mul]; rw [Finset.sum_comm]; simp
  have e4 : ∑ j : Fin (c.n + 1), (if j = 0 then 3 / 4 else 1 / 2) * ‖ψ j‖ ^ 2
      = 3 / 4 * ‖ψ 0‖ ^ 2 + 1 / 2 * ∑ j : Fin c.n, ‖ψ j.succ‖ ^ 2 := by
    rw [Fin.sum_univ_succ, Finset.mul_sum]; simp [Fin.succ_ne_zero]
  have s : ∀ j : Fin (c.n + 1), 0 ≤ (if j = 0 then 3 / 4 else 1 / 2) - g * c.load j := fun j => by
    have := l j; split_ifs <;> linarith
  rw [reg_norm] at b
  rw [reg_norm, reg_norm ψ, Fintype.sum_sum_type, Fintype.sum_sum_type (α₂ := Fin (c.n + 1))]
  change ∑ x, ‖c.B 1 (fun _ => 1) g ψ x‖ ^ 2 + (∑ j : Fin c.n, ‖((√(1 / 8) : ℝ) : ℂ) • (ψ j.succ + ψ j.castSucc)‖ ^ 2
    + ∑ j, ‖((√((if j = 0 then 3 / 4 else 1 / 2) - g * c.load j) : ℝ) : ℂ) • ψ j‖ ^ 2) = _
  simp only [b, nsmul, Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 8 by norm_num), fun j => Real.sq_sqrt (s j), sub_mul, mul_assoc,
    Finset.sum_sub_distrib, ← Finset.mul_sum, e3, e4, nadd, nsub, Finset.sum_add_distrib, Module.End.one_apply]
  linarith
theorem Yc_norm (hg : 0 ≤ g) (ψ : Reg (Fin (c.n + 1)) F) : ‖c.Yc h En Mk (c.i0 g ψ)‖ ^ 2
    = 1 / 8 * ∑ j : Fin c.n, ‖h (ψ j.succ - ψ j.castSucc)‖ ^ 2 + 1 / 4 * ‖En (ψ (Fin.last c.n))‖ ^ 2
      + g * ∑ t, c.w t * ‖Mk t (ψ (c.v t))‖ ^ 2 := by
  rw [reg_norm, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_option]
  change ∑ j, ‖h (c.B 1 (fun _ => 1) g ψ (.inl j))‖ ^ 2 + (‖En (c.B 1 (fun _ => 1) g ψ (.inr none))‖ ^ 2
    + ∑ t, ‖Mk t (c.B 1 (fun _ => 1) g ψ (.inr (some t)))‖ ^ 2) + ∑ _x, ‖(0 : F)‖ ^ 2 = _
  simp only [B_hop, B_end, B_mark, map_smul, nsmul, Real.sq_sqrt (show (0 : ℝ) ≤ 1 / 8 by norm_num), Module.End.one_apply,
    fun t => Real.sq_sqrt (mul_nonneg hg (c.pos t).le), mul_assoc, ← Finset.mul_sum, norm_zero]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero]
  ring
theorem Yc_proj (a : Proj h) (b : Proj En) (m : ∀ t, Proj (Mk t)) : Proj (c.Yc h En Mk) := blk_proj fun x => by
  rcases x with (_ | _ | t) | _
  exacts [a, b, m t, Proj.zero]
theorem Yc_mul (h' En' : F →ₗ[ℂ] F) (Mk' : T → F →ₗ[ℂ] F) :
    c.Yc h En Mk * c.Yc h' En' Mk' = c.Yc (h * h') (En * En') fun t => Mk t * Mk' t := by
  rw [Yc, Yc, blk_mul, Yc]; congr 1; funext x; rcases x with (_ | _ | t) | _ <;> rfl
/-- X_g = ι₀†Yι₀. -/
theorem realised (hg : 0 ≤ g) (b : Proj En) (m : ∀ t, Proj (Mk t)) : (c.i0 g)† ∘ₗ c.Yc 1 En Mk ∘ₗ c.i0 g = c.X En Mk g :=
  eq_of_ev (X_pos (c.Yc_proj Proj.one b m)).sym (pos_gram' _).sym fun ψ => by
    rw [ev_conj, (c.Yc_proj Proj.one b m).ev_eq, c.Yc_norm hg, X, ev_gram', c.B_norm hg]; rfl
theorem i0_iso (hg : 0 ≤ g) (l : ∀ j, g * c.load j ≤ 1 / 2) : (c.i0 (F := F) g)† ∘ₗ c.i0 g = 1 :=
  gram_eq Proj.one (c.i0_norm hg l)
theorem i0_inter (D : F →ₗ[ℂ] F) : amp D ∘ₗ c.i0 g = c.i0 g ∘ₗ amp D := by
  ext1 ψ; ext1 x
  rcases x with (_ | _ | t) | _ | _
  · exact (map_smul D _ _).trans (congrArg _ (map_sub D _ _))
  · exact map_smul D _ _
  · exact map_smul D _ _
  · exact (map_smul D _ _).trans (congrArg _ (map_add D _ _))
  · exact map_smul D _ _
theorem Yc_comm {D : F →ₗ[ℂ] F} (a : D * h = h * D) (b : D * En = En * D) (m : ∀ t, D * Mk t = Mk t * D) :
    amp D * c.Yc h En Mk = c.Yc h En Mk * amp D := blk_comm (X := fun _ => D) fun x => by
  rcases x with (_ | _ | t) | _
  exacts [a, b, m t, Commute.zero_right D]

variable (ι : E →ₗ[ℂ] F) (Mk g) (η μ : ℝ) (n m k : ℕ)
/-- F̃: Test for X_g, run on 𝒥ιχ. -/
def ft : E →ₗ[ℂ] E := (c.J ∘ₗ ι)† ∘ₗ test (c.i0 g) (c.Yc 1 (1 - ι ∘ₗ ι†) Mk) μ n ∘ₗ (c.J ∘ₗ ι)
abbrev Tg (F : Type) (n k : ℕ) := Reg (Fin k) (Reg (Fin n) (Reg c.Ix F))
/-- A uniform i, then the circuit of Test for X'(g_i) on 𝒥ιχ. -/
def pre : E →ₗ[ℂ] c.Tg F n k := col fun i => (((√k)⁻¹ : ℝ) : ℂ) •
  (tc (Rot (c.i0 (g / (1 + η) ^ ((i : ℕ) + 1))) (c.Yc 1 (1 - ι ∘ₗ ι†) Mk)) μ n
    ∘ₗ c.i0 (g / (1 + η) ^ ((i : ℕ) + 1)) ∘ₗ c.J ∘ₗ ι)
/-- Acceptance of Test and the marks. -/
def V : c.Tg F n k →ₗ[ℂ] c.Tg F n k := amp (tc 1 μ n ∘ₗ c.Yc 0 0 Mk ∘ₗ (tc (1 : Reg c.Ix F →ₗ[ℂ] _) μ n)†)
/-- The isometry of the supply: the preparation, then m rotations. -/
def rd : E →ₗ[ℂ] c.Tg F n k := (Rot (c.pre g Mk ι η μ n k) (c.V Mk μ n k) ^ m) ∘ₗ c.pre g Mk ι η μ n k
/-- D ⊗ 1 on the registers. -/
def a1 (D : F →ₗ[ℂ] F) : Reg c.Ix F →ₗ[ℂ] Reg c.Ix F := amp D
def a2 (D : F →ₗ[ℂ] F) : Reg (Fin n) (Reg c.Ix F) →ₗ[ℂ] Reg (Fin n) (Reg c.Ix F) := amp (c.a1 D)
def a3 (D : F →ₗ[ℂ] F) : c.Tg F n k →ₗ[ℂ] c.Tg F n k := amp (c.a2 n D)
variable {ι Mk g η μ n m k}
theorem a1_sym {D : F →ₗ[ℂ] F} (h : D.IsSymmetric) : (c.a1 D).IsSymmetric := amp_sym h
theorem a2_sym {D : F →ₗ[ℂ] F} (h : D.IsSymmetric) : (c.a2 n D).IsSymmetric := amp_sym (c.a1_sym h)
theorem a3_sym {D : F →ₗ[ℂ] F} (h : D.IsSymmetric) : (c.a3 n k D).IsSymmetric := amp_sym (c.a2_sym h)
theorem ft_bounds (hι : PIso ι) (hM : ∀ t, Proj (Mk t)) (hg : 0 ≤ g) (l : ∀ j, g * c.load j ≤ 1 / 2) {τ : ℝ} (hτ : 0 < τ)
    (p : TestPar τ μ n) (χ : E) :
    ev (c.filt ι Mk g τ) χ ≤ ev (c.ft g Mk ι μ n) χ ∧ ev (c.ft g Mk ι μ n) χ ≤ 1.03 * ev (c.filt ι Mk g τ) χ := by
  rw [ft, ev_conj, ev_filt, ← c.realised hg hι.tgt.compl hM]
  exact test_bounds (piso_of (c.i0_iso hg l) rfl) (c.Yc_proj Proj.one hι.tgt.compl hM) hτ p _
    (LinearMap.congr_fun (c.i0_iso hg l) _)
theorem ft_le (hι : PIso ι) (hM : ∀ t, Proj (Mk t)) (hg : 0 ≤ g) (l : ∀ j, g * c.load j ≤ 1 / 2) (hμ : 0 ≤ μ) (χ : E) :
    ev (c.ft g Mk ι μ n) χ ≤ ‖ι χ‖ ^ 2 := by
  rw [ft, ev_conj, ← c.J_norm]
  exact test_le_one (piso_of (c.i0_iso hg l) rfl) (c.Yc_proj Proj.one hι.tgt.compl hM) hμ n _
theorem V_orth {W : Type} {Q : W → T → F →ₗ[ℂ] F} (m0 : 0 < μ) (hn : 0 < n) (o : ∀ t, Orth fun w => Q w t) :
    Orth fun w => c.V (Q w) μ n k := by
  refine amp_orth ⟨fun w => ?_, fun w w' ne => ?_⟩
  · have := c.Yc_proj Proj.zero Proj.zero fun t => (o t).proj w
    exact ⟨sym_conj' _ this.sym, by rw [hat_proj (tc_iso m0 hn), this.idem]⟩
  · rw [hat_proj (tc_iso m0 hn), Yc_mul, show c.Yc (0 * 0) (0 * 0) (fun t => Q w t * Q w' t) = 0 from
      (congrArg blk (funext fun x => by
        rcases x with (_ | _ | t) | _
        exacts [rfl, rfl, (o t).orth _ _ ne, rfl])).trans blk_zero]
    simp
theorem V_proj (m0 : 0 < μ) (hn : 0 < n) (hM : ∀ t, Proj (Mk t)) : Proj (c.V Mk μ n k) :=
  (c.V_orth (Q := fun _ : Unit => Mk) m0 hn fun t => ⟨fun _ => hM t, fun _ _ ne => absurd rfl ne⟩).proj ()
theorem V_sum {W : Type} (s : Finset W) (Q : W → T → F →ₗ[ℂ] F) :
    ∑ w ∈ s, c.V (Q w) μ n k = c.V (fun t => ∑ w ∈ s, Q w t) μ n k := by
  have e : ∑ w ∈ s, c.Yc 0 0 (Q w) = c.Yc 0 0 fun t => ∑ w ∈ s, Q w t :=
    (blk_sum s _).trans (congrArg blk (funext fun x => by rcases x with (_ | _ | t) | _ <;> simp))
  simp only [V]
  rw [amp_sum, ← e]
  congr 1; ext1 y; simp only [LinearMap.sum_apply, comp_apply, map_sum]
section inter
variable {D : E →ₗ[ℂ] E} {D' : F →ₗ[ℂ] F} (hD : D.IsSymmetric) (hD' : D'.IsSymmetric) (i : D' ∘ₗ ι = ι ∘ₗ D)
  (cm : ∀ t, D' * Mk t = Mk t * D')
include hD' cm in
theorem V_comm : c.a3 n k D' * c.V Mk μ n k = c.V Mk μ n k * c.a3 n k D' :=
  amp_comm (tc_hat (c.a1_sym hD') (c.Yc_comm (Commute.zero_right _) (Commute.zero_right _) cm) μ n)
include i in
theorem J_inter : amp D' ∘ₗ (c.J ∘ₗ ι) = (c.J ∘ₗ ι) ∘ₗ D := by
  ext1 x; exact (c.amp_J D' _).trans (congrArg c.J (LinearMap.congr_fun i x))
include hD hD' i cm
theorem Y_comm : amp D' * c.Yc 1 (1 - ι ∘ₗ ι†) Mk = c.Yc 1 (1 - ι ∘ₗ ι†) Mk * amp D' :=
  c.Yc_comm (Commute.one_right _) ((Commute.one_right _).sub_right (hat_comm hD hD' i (Commute.one_right D))) cm
theorem ft_comm : D * c.ft g Mk ι μ n = c.ft g Mk ι μ n * D :=
  pull_comm hD (amp_sym hD') (c.J_inter i) (test_comm (amp_sym hD') (amp_sym hD') (c.i0_inter D') (c.Y_comm hD hD' i cm))
theorem pre_inter : c.a3 n k D' ∘ₗ c.pre g Mk ι η μ n k = c.pre g Mk ι η μ n k ∘ₗ D :=
  col_inter _ fun j x => (tc_step (amp_sym hD') (c.a1_sym hD') (c.i0_inter D') (c.Y_comm hD hD' i cm) μ n _).trans
    (by rw [comp_apply c.J, amp_J, show D' (ι x) = ι (D x) from LinearMap.congr_fun i x]; rfl)
theorem rd_inter : c.a3 n k D' ∘ₗ c.rd g Mk ι η μ n m k = c.rd g Mk ι η μ n m k ∘ₗ D :=
  pow_inter hD (c.a3_sym hD') (c.pre_inter hD hD' i cm) (c.V_comm hD' cm) m
end inter
variable {τβ : ℝ} (hι : PIso ι) (hM : ∀ t, Proj (Mk t)) (hg : 0 < g) (l : ∀ j, g * c.load j ≤ 1 / 2)
  (p : ReadPar τβ (g * τβ / (c.n + 1)) η μ n m k)
include hg l p in
theorem gi (i : ℕ) : 0 ≤ g / (1 + η) ^ i ∧ ∀ j, g / (1 + η) ^ i * c.load j ≤ 1 / 2 :=
  have η0 := p.η0
  ⟨by positivity, fun j => (mul_le_mul_of_nonneg_right (div_le_self hg.le (one_le_pow₀ (by linarith)))
    (Finset.sum_nonneg fun t _ => by split_ifs; exacts [(c.pos t).le, le_rfl])).trans (l j)⟩
include hι hM hg l p
theorem pre_norm (χ : E) : ‖c.pre g Mk ι η μ n k χ‖ ^ 2 = ‖ι χ‖ ^ 2 := by
  have k0 : (k : ℝ) ≠ 0 := by exact_mod_cast p.k0.ne'
  have a := fun i => c.gi hg l p i
  simp only [pre, col_norm, LinearMap.smul_apply, nsmul, comp_apply, inv_sqrt_sq, fun i => tc_norm p.μ0 p.n0
    (rot_uni (piso_of (c.i0_iso (a i).1 (a i).2) rfl) (c.Yc_proj Proj.one hι.tgt.compl hM)),
    fun i => c.i0_norm (F := F) (a i).1 (a i).2, J_norm, Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp
theorem pre_piso : PIso (c.pre g Mk ι η μ n k) :=
  piso_of (gram_eq hι.src fun x => by rw [c.pre_norm hι hM hg l p, hι.norm]) (by
    ext1 x; ext1 j; simp only [pre, comp_apply, col_ap, LinearMap.smul_apply, hι.ap])
theorem rd_norm (χ : E) : ‖c.rd g Mk ι η μ n m k χ‖ ^ 2 = ‖ι χ‖ ^ 2 := by
  rw [rd, comp_apply, ((rot_uni (c.pre_piso hι hM hg l p) (c.V_proj p.μ0 p.n0 hM)).pow m).norm, c.pre_norm hι hM hg l p]
/-- The read: E ≽ 1 − 6η' − F'. -/
theorem rd_bound (χ : E) : (1 - 6 * η) * ‖ι χ‖ ^ 2 - ev (c.filt ι Mk g (g * τβ / (c.n + 1))) χ
    ≤ ‖c.V Mk μ n k (c.rd g Mk ι η μ n m k χ)‖ ^ 2 := by
  have a := fun i => c.gi hg l p i
  have η0 := p.η0
  have τβ0 := p.τβ0
  have k0 : (0 : ℝ) < k := by exact_mod_cast p.k0
  have hE := hι.tgt.compl
  have st := steps p hg (X := c.X (1 - ι ∘ₗ ι†) Mk) (fun _ => pos_gram' _)
    (fun g hg x => (ev_gram' _ _).trans (c.B_norm hg x)) (ι := fun i => c.i0 (g / (1 + η) ^ (i + 1)))
    (fun i => piso_of (c.i0_iso (a _).1 (a _).2) rfl) (c.Yc_proj Proj.one hE hM) (c.Yc_proj Proj.zero Proj.zero hM)
    (by rw [Yc_mul]; simp only [zero_mul, fun t => (hM t).idem]) (fun i => c.realised (a _).1 hE hM)
    fun i x => by rw [c.Yc_norm (a _).1]; simp
  have e : ∀ x, η * ∑ i ∈ range k, ‖c.Yc 0 0 Mk (testK (Rot (c.i0 (g / (1 + η) ^ (i + 1))) (c.Yc 1 (1 - ι ∘ₗ ι†) Mk)) μ n
      (c.i0 (g / (1 + η) ^ (i + 1)) (c.J (ι x))))‖ ^ 2 = k * η * ‖c.V Mk μ n k (c.pre g Mk ι η μ n k x)‖ ^ 2 := fun x => by
    rw [reg_norm (c.V Mk μ n k _), ← Fin.sum_univ_eq_sum_range fun i => ‖c.Yc 0 0 Mk (testK (Rot (c.i0 (g / (1 + η) ^ (i + 1)))
      (c.Yc 1 (1 - ι ∘ₗ ι†) Mk)) μ n (c.i0 (g / (1 + η) ^ (i + 1)) (c.J (ι x))))‖ ^ 2]
    simp only [V, pre, amp_ap, col_ap, LinearMap.smul_apply, map_smul, nsmul, comp_apply, inv_sqrt_sq,
      tc_norm p.μ0 p.n0 Uni.one, tc_acc p.μ0 p.n0, ← Finset.mul_sum]
    field_simp
  have am := amplify (c.pre_piso hι hM hg l p) (c.V_proj p.μ0 p.n0 hM) m (fun x => by
    have u := (st (c.J (ι x))).1
    rw [e, J_norm] at u
    have := mul_le_mul p.kb.1 (hι.le x) (sq_nonneg _) (by linarith [p.kb.1])
    exact le_of_mul_le_mul_left (by linarith) (mul_pos k0 η0)) χ
  have lo := (st (c.J (ι χ))).2
  have d := ridge_dual (pos_gram' (c.B (1 - ι ∘ₗ ι†) Mk (g / (1 + η) ^ k))) p.τ0 (c.J (ι χ)) (c.J (ι χ))
  have b := div_le_div_of_nonneg_right (c.B_J (En := 1 - ι ∘ₗ ι†) (Mk := Mk) (a k).1 (y := ι χ) (by simp [hι.ap]) (ε := 1)
    fun t => by rw [one_mul]; exact (hM t).le _) p.τ0.le
  have b2 : g / (1 + η) ^ k / (c.n + 1) * (1 * ‖ι χ‖ ^ 2) / (g * τβ / (c.n + 1)) ≤ η * ‖ι χ‖ ^ 2 := by
    refine le_of_eq_of_le (b := 1 / ((1 + η) ^ k * τβ) * ‖ι χ‖ ^ 2) (by field_simp)
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    rw [div_le_iff₀ (by positivity)]; linarith [p.far]
  rw [ev_gram', nsq, J_norm] at d
  rw [e, J_norm] at lo
  have f0 := (c.filt_pos ι Mk (g := g) p.τ0).nonneg χ
  rw [ev_filt] at f0 ⊢
  rw [← X] at d
  change _ ≤ sig0 m * ‖c.V Mk μ n k (c.rd g Mk ι η μ n m k χ)‖ ^ 2 at am
  have a1 := mul_le_mul_of_nonneg_left am (mul_pos k0 η0).le
  have a2 := mul_le_mul_of_nonneg_right p.kb.2 (sq_nonneg ‖c.V Mk μ n k (c.rd g Mk ι η μ n m k χ)‖)
  have a3 := mul_le_mul_of_nonneg_left (((c.V_proj (k := k) p.μ0 p.n0 hM).le _).trans_eq (c.rd_norm hι hM hg l p χ)) η0.le
  linarith
end Clock

end QuantumRewinding
