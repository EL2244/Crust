import QuantumEngine.SingleLayer
/-! Layers of queries. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical Matrix
variable {W X Y : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
variable {Dg : Type} [Fintype Dg] {cut : Y → Dg} {p κ : ℝ} {k : ℕ}
section gen
variable {B : Type} [Fintype B]
theorem pj_pj (q r : B → Prop) (x : Reg B ℂ) : pj q (pj r x) = pj (fun b => q b ∧ r b) x := by
  rw [← Module.End.mul_apply, pj_mul]
theorem rt_le {m : ℕ} {ε : ℝ} (ε0 : 0 ≤ ε) {y z : Reg B ℂ} (k : ‖y‖ ^ 2 ≤ m * ε ^ 2 * ‖z‖ ^ 2) : ‖y‖ ≤ √m * ε * ‖z‖ := by
  rwa [← pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero, mul_pow, mul_pow,
    Real.sq_sqrt (Nat.cast_nonneg m)]
theorem form_le {C : Reg B ℂ →ₗ[ℂ] Reg B ℂ} {ε : ℝ} {u : Reg B ℂ} (q : B → Prop) {r s t : B → Prop} (y : Reg B ℂ)
    (c : Commute (pj s) C) (b : Bd (pj t * C * pj r) ε) (k : ∀ b, u b ≠ 0 → q b → s b ∧ t b) :
    (⟪u, (pj q * C * pj r : Reg B ℂ →ₗ[ℂ] Reg B ℂ) y⟫_ℂ).re ≤ ‖pj q u‖ * (ε * ‖pj s (pj r y)‖) := by
  have e : pj s (pj t (pj q u)) = pj q u := by
    rw [pj_pj s]; exact pj_fix_iff.2 fun b hb => k b (pj_ne hb).2 (pj_ne hb).1
  have b := b (pj s (pj r y))
  rw [Module.End.mul_apply, Module.End.mul_apply, ← Module.End.mul_apply (pj r), pj_comm, Module.End.mul_apply,
    (pj_proj r).ap] at b
  rw [Module.End.mul_apply, Module.End.mul_apply, ← (pj_proj q).sym]
  nth_rw 1 [← e]
  rw [(pj_proj s).sym, (pj_proj t).sym, ← Module.End.mul_apply (pj s), c.eq]
  exact (re_le _ _).trans (mul_le_mul_of_nonneg_left b (norm_nonneg _))
end gen
namespace Stage
variable (cut) (𝒮 : Stage W X Y) (d : Fin k → Dg)
abbrev Bc (δ : Dg) (j : ℕ) : S1 W X Y →ₗ[ℂ] S1 W X Y := 𝒮.PP fun a D => Ct cut D (a j) δ
abbrev Nc (j : ℕ) : S1 W X Y →ₗ[ℂ] S1 W X Y := 𝒮.PP fun a D => ¬ ∃ δ ∈ univ.image d, Ct cut D (a j) δ
/-- The query pinched on the class of its cell. -/
def C1 (t : ℕ) : S1 W X Y →ₗ[ℂ] S1 W X Y :=
  𝒮.Nc cut d t * 𝒮.C t * 𝒮.Nc cut d t + ∑ δ ∈ univ.image d, 𝒮.Bc cut δ t * 𝒮.C t * 𝒮.Bc cut δ t
variable {cut}
theorem Nc_eq (t : ℕ) : 𝒮.Nc cut d t = 1 - ∑ δ ∈ univ.image d, 𝒮.Bc cut δ t := by
  rw [pj_sum _ (p := fun δ (b : B1 W X Y) => Ct cut b.1.2 (𝒮.ads b.1.1 t) δ) fun _ _ _ _ _ => Ct.uq, ← pj_not]
theorem C1_rest (t : ℕ) : 𝒮.C t - 𝒮.C1 cut d t = ∑ δ ∈ univ.image d,
    (𝒮.Bc cut δ t * 𝒮.C t * (1 - 𝒮.Bc cut δ t) + 𝒮.Nc cut d t * 𝒮.C t * 𝒮.Bc cut δ t) := by
  simp only [mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [C1, Nc_eq]; noncomm_ring
variable {𝒮} (l : 𝒮.Lay) (h : 𝒮.Bal κ) (f : Flat cut p)
include h in
theorem C1_bd (t : ℕ) : Bd (𝒮.C1 cut d t) 1 := (bd_sq one_pos.le).2 fun v => by
  set N : Option (univ.image d) → B1 W X Y → Prop := fun c b => c.elim
    (¬ ∃ δ ∈ univ.image d, Ct cut b.1.2 (𝒮.ads b.1.1 t) δ) fun δ => Ct cut b.1.2 (𝒮.ads b.1.1 t) δ with hN
  have o : Orth fun c => pj (N c) := pj_orth fun c c' b a a' => by
    cases c <;> cases c'
    exacts [rfl, absurd ⟨_, Subtype.prop _, a'⟩ a, absurd ⟨_, Subtype.prop _, a⟩ a', congrArg some (Subtype.ext (Ct.uq a a'))]
  have e : 𝒮.C1 cut d t v = ∑ c, pj (N c) (𝒮.C t (pj (N c) v)) := by
    rw [Fintype.sum_option, C1, LinearMap.add_apply, LinearMap.sum_apply, ← Finset.sum_coe_sort]; rfl
  rw [e, o.norm_mix, one_pow, one_mul]
  refine le_trans (Finset.sum_le_sum fun c _ => ((o.proj c).le _).trans ?_) (o.sum_le univ v)
  exact ((bd_sq one_pos.le).1 (h.qry t).cq_bd (pj (N c) v)).trans_eq (by rw [one_pow, one_mul])
include l
theorem Lay.C1_comm (F : (ℕ → X) → (X → Fin k → Prop) → Prop) (t : ℕ) :
    Commute (𝒮.PP fun a D => F a (cfg cut d D)) (𝒮.C1 cut d t) := by
  have c := fun g : Fin k → Prop => l.cC (fun a D => F a fun x i => (x = a t ∧ g i) ∨ (x ≠ a t ∧ cfg cut d D x i)) t
    fun w D v => iff_of_eq (congrArg (F _) (funext fun x => funext fun i => propext
      (or_congr_right (and_congr_right fun ne => Ct_upd ne _ _))))
  have e : ∀ (g : Fin k → Prop) (q : B1 W X Y → Prop), (∀ b, q b → ∀ i, cfg cut d b.1.2 (𝒮.ads b.1.1 t) i ↔ g i) →
      Commute (𝒮.PP fun a D => F a (cfg cut d D)) (pj q * 𝒮.C t * pj q) := fun g q hq =>
    blk_keep (pj_comm _ _) (pj_comm _ _) (c g) (by
      rw [pj_mul, pj_mul]
      refine pj_congr fun b => and_congr_left fun k => iff_of_eq (congrArg (F _) (funext fun x => funext fun i => propext ?_))
      by_cases z : x = 𝒮.ads b.1.1 t <;> simp [z, hq b k])
  exact (e (fun _ => False) _ fun b k i => iff_false_intro fun c => k ⟨_, mem_image_of_mem d (mem_univ i), c⟩).add_right
    (Commute.sum_right _ _ _ fun δ _ => e (fun i => d i = δ) _ fun b k i => ⟨fun c => Ct.uq c k, fun c => by rw [cfg, c]; exact k⟩)
include h f
theorem Lay.lost {m : ℕ} (hm : m < 𝒮.q) (δ : Dg) {x : S1 W X Y} (sx : ∀ b, x b ≠ 0 → ∃ y, ∀ z, Ct cut b.1.2 z δ ↔ z = y) :
    ‖𝒮.PP (fun a D => ¬ ∃ z, z ≠ a m ∧ Ct cut D z δ) (𝒮.PP (fun a D => ¬ Ct cut D (a m) δ) (prd 𝒮.V 𝒮.C m x))‖
      ≤ √m * √((2 * κ ^ 2 + 1) * p) * ‖x‖ := by
  have mv := l.mv h f δ hm.le
  have ne : ∀ b, 𝒮.PP (fun a D => ¬ ∃ z, Ct cut (ers a m D) z δ) x b ≠ 0 →
      (¬ ∃ z, Ct cut (ers (𝒮.ads b.1.1) m b.1.2) z δ) ∧ x b ≠ 0 := fun b hb => pj_ne hb
  have c : 𝒮.PP (fun a D => ¬ ∃ z, Ct cut (ers a m D) z δ) (prd 𝒮.V 𝒮.C m x)
      = prd 𝒮.V 𝒮.C m (𝒮.PP (fun a D => ¬ ∃ z, Ct cut (ers a m D) z δ) x) :=
    LinearMap.congr_fun (l.cE (fun _ D => ¬ ∃ z, Ct cut D z δ) m).eq x
  have le : ‖𝒮.PP (fun a D => ¬ ∃ z, Ct cut (ers a m D) z δ) x‖ ≤ ‖x‖ := (pj_proj _).le' x
  generalize 𝒮.PP (fun a D => ¬ ∃ z, Ct cut (ers a m D) z δ) x = y at ne c le
  have uq : ∀ b, y b ≠ 0 → ∀ j < m, ∀ j' < m, Ct cut b.1.2 (𝒮.ads b.1.1 j) δ → Ct cut b.1.2 (𝒮.ads b.1.1 j') δ → j = j' := by
    intro b hb j hj j' hj' c c'
    obtain ⟨y, e⟩ := sx b (ne b hb).2
    exact l.inj b.1.1 j (hj.trans hm) j' (hj'.trans hm) (((e _).1 c).trans ((e _).1 c').symm)
  have ex : ∀ b, y b ≠ 0 → ∃ j < m, Ct cut b.1.2 (𝒮.ads b.1.1 j) δ := by
    intro b hb
    obtain ⟨y, e⟩ := sx b (ne b hb).2
    exact by_contra fun n => (ne b hb).1 ⟨y, Ct_ers.2 ⟨fun ⟨j, hj, z⟩ => n ⟨j, hj, (e _).2 z⟩, (e y).2 rfl⟩⟩
  have b1 := (rt_le mv.ε0 (missL uq mv.m ex)).trans (mul_le_mul_of_nonneg_left le (by positivity))
  rw [← c, pj_pj] at b1
  rw [pj_pj]
  refine le_trans (pj_mono (fun b k => ?_) _) b1
  have n : ∀ z, ¬ Ct cut b.1.2 z δ := fun z c => k.1 ⟨z, fun e => k.2 (by rw [← e]; exact c), c⟩
  exact ⟨fun j _ => n _, fun ⟨z, c⟩ => n z (Ct_ers.1 c).2⟩
theorem Lay.twin {m : ℕ} (hm : m < 𝒮.q) (δ : Dg) {x : S1 W X Y} (sx : ∀ b, x b ≠ 0 → ∃ y, ∀ z, Ct cut b.1.2 z δ ↔ z = y) :
    ‖𝒮.PP (fun a D => ∃ z, z ≠ a m ∧ Ct cut D z δ) (𝒮.Bc cut δ m (prd 𝒮.V 𝒮.C m x))‖
      ≤ √m * √((2 * κ ^ 2 + 1) * p) * ‖𝒮.Bc cut δ m x‖ := by
  have mv := l.mv h f δ hm.le
  have cB : Commute (𝒮.Bc cut δ m) (prd 𝒮.V 𝒮.C m) := prd_comm' (l.cV fun a D => Ct cut D (a m) δ) m fun j hj =>
    l.cC (fun a D => Ct cut D (a m) δ) j fun w D v => Ct_upd (l.ne hm (by omega) hj.ne w) _ _
  have s2 : ∀ b, 𝒮.Bc cut δ m x b ≠ 0 → ∀ z, Ct cut b.1.2 z δ → z = 𝒮.ads b.1.1 m := fun b hb z c =>
    (sx b (pj_ne hb).2).elim fun y e => ((e _).1 c).trans ((e _).1 (pj_ne hb).1).symm
  have c := LinearMap.congr_fun cB.eq x
  simp only [Module.End.mul_apply] at c
  rw [c]
  generalize 𝒮.Bc cut δ m x = y at *
  have b2 := rt_le mv.ε0 (gainL (v := y) mv.g fun b hb j hj c => l.ne (by omega) hm hj.ne' _ (s2 b hb _ c))
  have fx := LinearMap.congr_fun (l.cE (fun a D => ∀ z, Ct cut D z δ → z = a m) m).eq y
  simp only [Module.End.mul_apply] at fx
  rw [pj_fix_iff.2 (show ∀ b, y b ≠ 0 → ∀ z, Ct cut (ers (𝒮.ads b.1.1) m b.1.2) z δ → z = 𝒮.ads b.1.1 m from
    fun b hb z c => s2 b hb z (Ct_ers.1 c).2)] at fx
  rw [← fx, pj_pj]
  refine le_trans (pj_mono (fun b k => ?_) _) b2
  obtain ⟨⟨z, ne, c⟩, k⟩ := k
  exact by_contra fun n => ne (k z (Ct_ers.2 ⟨fun ⟨j, hj, e⟩ => n ⟨j, hj, by rw [e]; exact c⟩, c⟩))
theorem Lay.step {m : ℕ} (hm : m < 𝒮.q) {u x : S1 W X Y} (hu : pj (fun b => Sole (cfg cut d b.1.2)) u = u)
    (hx : pj (fun b => Sole (cfg cut d b.1.2)) x = x) : (⟪u, (𝒮.C m - 𝒮.C1 cut d m) (prd 𝒮.V 𝒮.C m x)⟫_ℂ).re
      ≤ ∑ δ ∈ univ.image d, (2 * κ ^ 2 + 1) * p * √m * (‖𝒮.Bc cut δ m u‖ * ‖x‖ + ‖u‖ * ‖𝒮.Bc cut δ m x‖) := by
  rw [C1_rest, LinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_le_sum fun δ hδ => ?_
  obtain ⟨i, -, rfl⟩ := mem_image.1 hδ
  have p0 := f.p0
  have ce := l.cell h f (d i) m
  have su := fun b hb => pj_fix_iff.1 hu b hb i
  have b1 := l.lost h f hm (d i) fun b hb => pj_fix_iff.1 hx b hb i
  have b2 := l.twin h f hm (d i) fun b hb => pj_fix_iff.1 hx b hb i
  rw [← Real.sq_sqrt (show 0 ≤ (2 * κ ^ 2 + 1) * p by positivity)]
  have ε0 := Real.sqrt_nonneg ((2 * κ ^ 2 + 1) * p)
  have cU := l.cC (fun a D => ∃ z, z ≠ a m ∧ Ct cut D z (d i)) m fun w D v =>
    exists_congr fun z => and_congr_right fun ne => Ct_upd ne _ _
  have cU' := l.cC (fun a D => ¬ ∃ z, z ≠ a m ∧ Ct cut D z (d i)) m fun w D v =>
    not_congr (exists_congr fun z => and_congr_right fun ne => Ct_upd ne _ _)
  have a1 := form_le (u := u) (fun b => Ct cut b.1.2 (𝒮.ads b.1.1 m) (d i)) (prd 𝒮.V 𝒮.C m x) cU' ce.1 fun b hb c =>
    ⟨fun ⟨z, ne, c'⟩ => (su b hb).elim fun y e => ne (((e _).1 c').trans ((e _).1 c).symm), c⟩
  have a2 := form_le (u := u) (fun b => ¬ ∃ δ ∈ univ.image d, Ct cut b.1.2 (𝒮.ads b.1.1 m) δ) (prd 𝒮.V 𝒮.C m x) cU ce.2
    fun b hb c => ⟨(su b hb).elim fun y e => ⟨y, fun z => c ⟨_, hδ, (e _).2 z.symm⟩, (e y).2 rfl⟩, fun c' => c ⟨_, hδ, c'⟩⟩
  rw [LinearMap.add_apply, inner_add_right, Complex.add_re, ← pj_not]
  refine (add_le_add (a1.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b1 ε0) (norm_nonneg _)))
    (a2.trans (mul_le_mul ((pj_proj _).le' u) (mul_le_mul_of_nonneg_left b2 ε0) (by positivity) (norm_nonneg _)))).trans_eq
    (by ring)
theorem Lay.inI : Bd ((pj fun b => Sole (cfg cut d b.1.2)) * (prd 𝒮.V 𝒮.C 𝒮.q - prd 𝒮.V (𝒮.C1 cut d) 𝒮.q)
    * pj fun b => Sole (cfg cut d b.1.2)) (1.42 * (k * (𝒮.q * ((2 * κ ^ 2 + 1) * p)))) := fun v => by
  have p0 := f.p0
  have pI := pj_proj fun b : B1 W X Y => Sole (cfg cut d b.1.2)
  have hx := pI.ap v
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (pI.le' v) (by positivity))
  simp only [Module.End.mul_apply]
  generalize pj (fun b : B1 W X Y => Sole (cfg cut d b.1.2)) v = x at *
  have hu := pI.ap ((prd 𝒮.V 𝒮.C 𝒮.q - prd 𝒮.V (𝒮.C1 cut d) 𝒮.q) x)
  have b := bil (univ.image d) (B := 𝒮.Bc cut) pI (fun _ _ => pj_proj _) 𝒮.V_bd (C1_bd d h)
    (l.cV fun _ D => Sole (cfg cut d D)) (l.C1_comm d fun _ => Sole) (fun δ j => l.cV _) (fun δ hδ j n => by
      obtain ⟨i, -, rfl⟩ := mem_image.1 hδ
      exact l.C1_comm d (fun a c => c (a j) i) n) (e := fun m => (2 * κ ^ 2 + 1) * p * √m) (fun m => by positivity) x 𝒮.q
    (fun m hm u hu => l.step d h f hm hu hx) _ hu
  rw [← hu, pI.sym, nsq, hu, Finset.sum_comm] at b
  generalize pj (fun b : B1 W X Y => Sole (cfg cut d b.1.2)) ((prd 𝒮.V 𝒮.C 𝒮.q - prd 𝒮.V (𝒮.C1 cut d) 𝒮.q) x) = u at *
  have rs : ∀ δ ∈ univ.image d, ∀ y : S1 W X Y, pj (fun b => Sole (cfg cut d b.1.2)) y = y →
      ∑ m ∈ range 𝒮.q, √(m : ℝ) * ‖𝒮.Bc cut δ m y‖ ≤ 0.71 * 𝒮.q * ‖y‖ := fun δ hδ y hy => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hδ
    exact root_sum _ _ (norm_nonneg _) (uq_sum fun b hb j hj j' hj' c c' => (pj_fix_iff.1 hy b hb i).elim fun z e =>
      l.inj _ j hj j' hj' (((e _).1 c).trans ((e _).1 c').symm))
  have c := b.trans (Finset.sum_le_card_nsmul _ _ ((2 * κ ^ 2 + 1) * p * (0.71 * 𝒮.q * ‖u‖ * ‖x‖ + ‖u‖ * (0.71 * 𝒮.q * ‖x‖)))
    fun δ hδ => by
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_right (rs δ hδ u hu) (norm_nonneg x)) (mul_le_mul_of_nonneg_left (rs δ hδ x hx)
          (norm_nonneg u))) (by positivity))
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun m _ => by ring)
  have ck : ((univ.image d).card : ℝ) ≤ k := by exact_mod_cast Finset.card_image_le.trans (by simp)
  rw [nsmul_eq_mul] at c
  have c2 := c.trans (mul_le_mul_of_nonneg_right ck (by positivity))
  rcases (norm_nonneg u).eq_or_lt with z | z
  · rw [← z]; positivity
  · exact le_of_mul_le_mul_left (by linarith) z
theorem Lay.three {r : ℝ} (r0 : 0 ≤ r) {t : ℝ} (ht : t = 𝒮.q * ((2 * κ ^ 2 + 1) * p))
    (r1 : k * (3.02 * t + 101 * t ^ 2) + (1.42 * (k * t)) ^ 2 ≤ r ^ 2) (r2 : 1.42 * (k * t) ≤ r ^ 2 / 2) :
    Bd ((prd 𝒮.V 𝒮.C 𝒮.q - prd 𝒮.V (𝒮.C1 cut d) 𝒮.q) * pj fun b => Sole (cfg cut d b.1.2)) r ∧
    Bd ((pj fun b => Sole (cfg cut d b.1.2)) * prd 𝒮.V 𝒮.C 𝒮.q * (1 - pj fun b => Sole (cfg cut d b.1.2))) r ∧
    Bd ((pj fun b => Sole (cfg cut d b.1.2)) * (prd 𝒮.V 𝒮.C 𝒮.q - prd 𝒮.V (𝒮.C1 cut d) 𝒮.q)
      * pj fun b => Sole (cfg cut d b.1.2)) (r ^ 2 / 2) := by
  have p0 := f.p0
  have pI := pj_proj fun b : B1 W X Y => Sole (cfg cut d b.1.2)
  have a := l.leave d (fun δ => l.mv h f δ le_rfl) fun q => l.cE (fun _ => q) _
  have a' := (l.leave d (fun δ => (l.mv h f δ le_rfl).adj) fun q =>
    comm_adj (pj_proj _).sym (l.cE (fun _ => q) _).eq).adj (Real.sqrt_nonneg _)
  have b := l.inI d h f
  have c : Commute (pj fun b : B1 W X Y => Sole (cfg cut d b.1.2)) (prd 𝒮.V (𝒮.C1 cut d) 𝒮.q) :=
    prd_comm (l.cV fun _ D => Sole (cfg cut d D)) (l.C1_comm d fun _ => Sole) _
  rw [adj_mul, adj_mul, adjoint_adjoint, sym_adj pI.sym, sym_adj pI.compl.sym, ← mul_assoc] at a'
  rw [Real.sq_sqrt (by positivity), ← ht] at a a'
  rw [← ht] at b
  have t0 : 0 ≤ t := by rw [ht]; positivity
  refine ⟨(bd_sq r0).2 fun v => ?_, a'.mono (Real.sqrt_le_iff.2 ⟨r0, by nlinarith [sq_nonneg (1.42 * (k * t))]⟩), b.mono r2⟩
  have a2 := (bd_sq (Real.sqrt_nonneg _)).1 a v
  have b2 := (bd_sq (by positivity)).1 b v
  rw [Real.sq_sqrt (by positivity)] at a2
  generalize (pj fun b : B1 W X Y => Sole (cfg cut d b.1.2)) = I at *
  rw [← pI.pyth, ← Module.End.mul_apply I, ← Module.End.mul_apply (1 - I), ← mul_assoc, sub_mul (prd _ _ _), mul_sub (1 - I),
    ← c.eq, ← mul_assoc _ I, sub_mul 1 I I, pI.idem, one_mul, sub_self, zero_mul, sub_zero, ← mul_assoc]
  nlinarith [mul_le_mul_of_nonneg_right r1 (sq_nonneg ‖v‖)]
end Stage

/-- A stage of depth q: v 0, then q times a layer and a unitary v (t+1). -/
structure Deep (W X Y : Type) [Fintype W] where
  q : ℕ
  v : ℕ → Matrix W W ℂ
  uv : ∀ t, UniM (v t)
  lay : ℕ → Stage W X Y
  ok : ∀ t, (lay t).Lay
namespace Deep
variable (𝒟 : Deep W X Y) (i : W → ℂ)
def mat (H : X → Y) : ℕ → Matrix W W ℂ
  | 0 => 𝒟.v 0
  | t + 1 => 𝒟.v (t + 1) * ((𝒟.lay t).mat H (𝒟.lay t).q * mat H t)
def out (H : X → Y) : W → ℂ := 𝒟.mat H 𝒟.q *ᵥ i
/-- The width of layer t, the queries before layer t, and σ = Σ √w_j. -/
def wd (t : ℕ) : ℕ := (𝒟.lay t).q
def tot (t : ℕ) : ℕ := ∑ j ∈ range t, 𝒟.wd j
def σ : ℝ := ∑ j ∈ range 𝒟.q, √(𝒟.wd j)
def V (t : ℕ) : S1 W X Y →ₗ[ℂ] S1 W X Y := onW fun _ _ => 𝒟.v t
def L (t : ℕ) : S1 W X Y →ₗ[ℂ] S1 W X Y := prd (𝒟.lay t).V (𝒟.lay t).C (𝒟.lay t).q
def ψ (t : ℕ) : S1 W X Y := prd 𝒟.V 𝒟.L t (start i fun _ => bot)
theorem V_bd (t : ℕ) : Bd (𝒟.V t) 1 := uni_bd (onW_uni fun _ _ => 𝒟.uv t)
theorem pj_V (q : DB X Y → Prop) (t : ℕ) : Commute (pj fun b : B1 W X Y => q b.1.2) (𝒟.V t) :=
  pj_onW fun _ _ _ _ _ => Iff.rfl
theorem exact {x : S1 W X Y} {g : (X → Y) → W → ℂ} (e : Call univ x = lift g) (t : ℕ) :
    Call univ (prd 𝒟.V 𝒟.L t x) = lift fun H => 𝒟.mat H t *ᵥ g H := by
  have cV : ∀ t u, Call univ (𝒟.V t u) = 𝒟.V t (Call univ u) := fun t u =>
    (LinearMap.congr_fun (Call_comm (T := 𝒟.V t) fun x _ => (Cx_onW x fun _ _ => rfl).symm).eq u).symm
  induction t with
  | zero => rw [prd, cV, e]; exact onW_lift (fun _ => 𝒟.v 0) g
  | succ t ih =>
    rw [prd, Module.End.mul_apply, Module.End.mul_apply, cV, L, (𝒟.lay t).exact ih, V, onW_lift fun _ => 𝒟.v (t + 1)]
    simp only [mat, Matrix.mulVec_mulVec]
variable {𝒟 i} (h : ∀ t, (𝒟.lay t).Bal κ) (hi : ∑ w, ‖i w‖ ^ 2 = 1) (f : Flat cut p)
include h
theorem L_bd (t : ℕ) : Bd (𝒟.L t) 1 := prd_bd (𝒟.lay t).V_bd (fun s => ((h t).qry s).cq_bd) _
include hi
theorem ψ_le (t : ℕ) : ‖𝒟.ψ i t‖ ≤ 1 :=
  (prd_bd 𝒟.V_bd (L_bd h) t (start i fun _ => bot)).trans_eq (by rw [start_norm hi fun _ => bot_sum, mul_one])
include f
theorem co_ind (t : ℕ) : pj (fun b => nfill b.1.2 ≤ 𝒟.tot t) (𝒟.ψ i t) = 𝒟.ψ i t ∧
    ‖pj (fun b => Co cut b.1.2) (𝒟.ψ i t)‖ ≤ ∑ j ∈ range t, √((2 * κ ^ 2 + 1) * 𝒟.wd j * (𝒟.tot j + 2 * 𝒟.wd j) * p) := by
  have cV : ∀ t (q : DB X Y → Prop) x, pj (fun b : B1 W X Y => q b.1.2) (𝒟.V t x) = 𝒟.V t (pj (fun b => q b.1.2) x) :=
    fun t q => LinearMap.congr_fun (𝒟.pj_V q t).eq
  induction t with
  | zero => exact Stage.co_ind (𝒮 := { 𝒟.lay 0 with v := 𝒟.v, uv := 𝒟.uv }) (h 0) hi f 0
  | succ t ih =>
    have c := (𝒟.ok t).co (h t) f ih.1
    rw [show 𝒟.ψ i (t + 1) = 𝒟.V (t + 1) (𝒟.L t (𝒟.ψ i t)) from rfl, cV _ fun D => nfill D ≤ 𝒟.tot (t + 1), cV _ (Co cut),
      Finset.sum_range_succ, tot, Finset.sum_range_succ]
    exact ⟨congrArg _ c.1, (𝒟.V_bd _ _).trans ((one_mul _).trans_le (c.2.trans (add_le_add ih.2
      (mul_le_of_le_one_right (Real.sqrt_nonneg _) (ψ_le h hi t)))))⟩
variable {α : ℝ} (hα : ∑ j ∈ range 𝒟.q, √((2 * κ ^ 2 + 1) * 𝒟.wd j * (𝒟.tot j + 2 * 𝒟.wd j) * p) ≤ α)
include hα
theorem col_le (x x' : W → X) : colPr (𝒟.out i) cut x x' ≤ (α + 4 * √(p / 2)) ^ 2 :=
  col_core f (𝒟.exact (start_lift i) _) (ψ_le h hi _) ((co_ind h hi f _).2.trans hα) x x'
theorem clp_le {𝒯 : Deep W X Y} (h' : ∀ t, (𝒯.lay t).Bal κ) (acc : W → Prop) {dg : W → Fin k → Dg} {tup : W → Fin k → X}
    (pre : Pre cut (𝒟.out i) dg tup) (k0 : 0 < k) (p1 : p ≤ 1 / 6) (small : ∀ t < 𝒯.q, 𝒯.wd t * (k * p) ≤ 1 / 2 ^ 16)
    {ρ β u : ℝ} (ρ0 : 0 ≤ ρ) (ρ1 : 3.02 * (2 * κ ^ 2 + 1) + 104 * (2 * κ ^ 2 + 1) ^ 2 / 2 ^ 16 ≤ ρ ^ 2)
    (hβ : β = √(α ^ 2 + 2 * k * p)) (hu : u = ρ * (𝒯.σ + 1) * √(k * p)) :
    |accPr (𝒟.out i) acc (fun H => 𝒯.mat H 𝒯.q) dg - accPr (𝒟.out i) acc (fun H => 𝒯.mat H 𝒯.q) fun w => (dg w, tup w)|
      ≤ β ^ 2 + 6 * β * u + 3 * u ^ 2 := by
  have p0 := f.p0
  have β0 : 0 ≤ β := hβ ▸ Real.sqrt_nonneg _
  have k1 : (1 : ℝ) ≤ k := by exact_mod_cast k0
  have c1 : 1 ≤ 2 * κ ^ 2 + 1 := by nlinarith [sq_nonneg κ]
  have σ0 : 0 ≤ 𝒯.σ := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  have th := fun (d : Fin k → Dg) t (ht : t < 𝒯.q) => (𝒯.ok t).three d (h' t) f (r := √(𝒯.wd t) * (ρ * √(k * p)))
    (by positivity) (t := 𝒯.wd t * ((2 * κ ^ 2 + 1) * p)) rfl (by
      have s := small t ht
      rw [mul_pow √_, mul_pow ρ, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      generalize 2 * κ ^ 2 + 1 = c at *
      have z0 : 0 ≤ 𝒯.wd t * (k * p) := by positivity
      have z1 := mul_le_mul_of_nonneg_right ρ1 z0
      have z2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right s z0) (sq_nonneg c)
      have z3 := mul_le_mul_of_nonneg_right k1 (show 0 ≤ k * (𝒯.wd t * (c * p)) ^ 2 by positivity)
      nlinarith [sq_nonneg (c * (𝒯.wd t * (k * p)))]) (by
      rw [mul_pow √_, mul_pow ρ, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      generalize 2 * κ ^ 2 + 1 = c at *
      have z0 : 0 ≤ 𝒯.wd t * (k * p) := by positivity
      nlinarith [mul_le_mul_of_nonneg_right ρ1 z0, mul_nonneg (sq_nonneg c) z0, mul_nonneg (show 0 ≤ c by linarith) z0])
  have cm := fun (d : Fin k → Dg) (F : (X → Fin k → Prop) → Prop) t => prd_comm ((𝒯.ok t).cV fun _ D => F (cfg cut d D))
    ((𝒯.ok t).C1_comm d fun _ => F) (𝒯.lay t).q
  refine (clp_core acc (𝒟.exact (start_lift i) _) (fun x g e => 𝒯.exact e 𝒯.q) pre f p1 (r := ρ * √(k * p)) (by positivity)
    (by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      exact mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg (2 * κ ^ 2 + 1)]) (by positivity))
    (pow_le_one₀ (norm_nonneg _) (ψ_le h hi 𝒟.q)) (pow_le_pow_left₀ (norm_nonneg _) ((co_ind h hi f _).2.trans hα) 2) β0
    (by rw [hβ, Real.sq_sqrt (by positivity)]; ring) (u := 𝒯.σ * (ρ * √(k * p)))
    (c := (𝒯.σ * (ρ * √(k * p))) ^ 2 / 2) (by positivity) (by positivity) _
    (fun d F => prd_comm (𝒯.pj_V fun D => F (cfg cut d D)) (cm d F) _)
    fun d g hg b => verdictProj 𝒯.V_bd (L_bd h') (fun t => prd_bd (𝒯.lay t).V_bd (Stage.C1_bd d (h' t)) _)
      (fun t => by positivity) (pj_proj _) (𝒯.pj_V fun D => Sole (cfg cut d D)) (cm d Sole) (fun t ht => (th d t ht).1)
      (fun t ht => (th d t ht).2.1) (fun t ht => (th d t ht).2.2) (pj_proj _) (pj_comm _ _) (Finset.sum_mul _ _ _) hg b).trans ?_
  have r0 : 0 ≤ ρ * √(k * p) := by positivity
  rw [hu, mul_right_comm ρ (𝒯.σ + 1)]
  generalize ρ * √(k * p) = r at *
  nlinarith [mul_nonneg r0 β0, mul_nonneg σ0 (sq_nonneg r), sq_nonneg r]
end Deep

end QueryEngine
