import QuantumRewinding.CountedFill
import QuantumRewinding.RunBounds
import QuantumRewinding.ForkBound
/-! The uses of the gates by Fill and its games when the energy is the accepting operator of a test. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding
open Classical

variable {E F G H : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]

variable {P K : Type} {𝒲 : Gates P E} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [FiniteDimensional ℂ K]

variable (𝒲) in
/-- A game with at most a uses of the gates in its first stage and b in its second. -/
def Stages {Str Dg : Type} (a b : ℕ) (g : P → Game F G Str Dg) : Prop :=
  ∃ (β : Type) (p : P → Prog F G β) (dig : β → Dg) (B : β → Str → G →ₗ[ℂ] G) (T : P → β → G →ₗ[ℂ] G),
    PRuns 𝒲 a p ∧
    (∀ x, ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
      (A : P → G →ₗ[ℂ] H), Runs 𝒲 b A ∧ ∀ u, T u x = (A u)† ∘ₗ A u) ∧
    ∀ u, (g u).Same ((p u).bind fun x => Prog.one ⟨dig x, B x, T u x⟩ 1)
theorem Stages.gruns {Str Dg : Type} {a b : ℕ} {g : P → Game F G Str Dg} (h : Stages 𝒲 a b g) : GRuns 𝒲 (a + b) g := by
  obtain ⟨β, p, d, B, T, x, y, z⟩ := h
  exact ⟨β, p, d, B, T, a, b, le_rfl, x, y, z⟩
theorem Stages.more {Str Dg : Type} {a b a' b' : ℕ} {g : P → Game F G Str Dg} (h : Stages 𝒲 a b g) (ha : a ≤ a')
    (hb : b ≤ b') : Stages 𝒲 a' b' g := by
  obtain ⟨β, p, d, B, T, x, y, z⟩ := h
  refine ⟨β, p, d, B, T, x.more ha, fun k => ?_, z⟩
  obtain ⟨H, i1, i2, i3, A, r, e⟩ := y k
  exact ⟨H, i1, i2, i3, A, r.more hb, e⟩
theorem Stages.after {m a b α} {Str Dg : Type} {p : P → Prog H F α} {g : P → α → Game F G Str Dg} (h : PRuns 𝒲 m p)
    (k : ∀ x, Stages 𝒲 a b fun u => g u x) : Stages 𝒲 (m + a) b fun u => (p u).bind (g u) := by
  choose β q dig B T a1 a2 a3 using k
  refine ⟨Σ x, β x, fun u => (p u).bind fun x => (q x u).bind fun y => Prog.one ⟨x, y⟩ 1, fun z => dig z.1 z.2,
    fun z => B z.1 z.2, fun u z => T z.1 u z.2, h.bind fun x => (a1 x).bind fun y =>
      PRuns.one _ (Runs.free 1 fun _ => le_rfl), fun z => a2 z.1 z.2, fun u f f0 ψ => ?_⟩
  simp only [Prog.ex_bind, Prog.ex_one, fun x => a3 x u f f0, Module.End.one_apply]
theorem Stages.stop {a b} {Str Dg : Type} : Stages 𝒲 a b fun _ => (Prog.stop : Game F G Str Dg) :=
  ⟨_, fun _ => (Prog.stop : Prog F G Empty), Empty.elim, Empty.elim, fun _ => Empty.elim,
    (PRuns.free _ _ fun x => by simp).more (Nat.zero_le _), fun x => x.elim, fun u f _ ψ => by simp [Prog.stop]⟩

theorem testK_runs {c} {R : P → F →ₗ[ℂ] F} (h : Runs 𝒲 c R) {μ : ℝ} (hμ : 0 ≤ μ) (n : ℕ) :
    Runs 𝒲 ((n - 1) * c) fun u => testK (R u) μ n := by
  have N0 : 0 ≤ ∑ j ∈ range n, μ ^ j := by positivity
  have s : ∀ j : ℕ, √((∑ j ∈ range n, μ ^ j)⁻¹ * μ ^ j) ^ 2 = (∑ j ∈ range n, μ ^ j)⁻¹ * μ ^ j := fun j =>
    Real.sq_sqrt (by positivity)
  have w := weights (F := F) (fun j : Fin n => √((∑ j ∈ range n, μ ^ j)⁻¹ * μ ^ j.1)) (by
    simp only [s]; rw [← mul_sum, ← sum_range fun j => μ ^ j]; exact inv_mul_le_one)
  refine (((h.pows n).pre _ w).comp (Runs.free _ w).adj).of fun u => ?_
  ext1 x
  simp only [testK, adj_col, sum_range, col_ap, comp_apply, row_ap, blk_ap, LinearMap.smul_apply, LinearMap.sum_apply,
    smul_sum, smul_smul, map_smul, Module.End.one_apply, sym_adj (sym_rsmul sym_one _), ← Complex.ofReal_mul, ← sq]
  simp only [← sum_range fun j => μ ^ j, ← Complex.ofReal_pow, s]
/-- Test for S S† with S = L† T R, on inputs that L maps without a gate. -/
theorem block_test {G' Z : Type} [NormedAddCommGroup G'] [InnerProductSpace ℂ G'] [FiniteDimensional ℂ G']
    [NormedAddCommGroup Z] [InnerProductSpace ℂ Z] [FiniteDimensional ℂ Z]
    {L : P → F →ₗ[ℂ] G} {R : P → H →ₗ[ℂ] G'} (hL : Iso 𝒲 L) (hR : Iso 𝒲 R) (T : G' →ₗ[ℂ] G)
    (hT : ∀ x, ‖T x‖ ^ 2 ≤ ‖x‖ ^ 2) {τ : ℝ} (τ0 : 0 < τ) (i : Z →ₗ[ℂ] F) (i' : Z →ₗ[ℂ] G) (hi : ∀ u, L u ∘ₗ i = i')
    (ci : ∀ x, ‖i' x‖ ^ 2 ≤ ‖x‖ ^ 2) {S : P → H →ₗ[ℂ] F} (hS : ∀ u, S u = (L u)† ∘ₗ T ∘ₗ R u) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
      (A : P → Z →ₗ[ℂ] H), Runs 𝒲 (((tpar τ).2 - 1) * 4) A ∧
      ∀ u, i† ∘ₗ tstStd τ (S u ∘ₗ (S u)†) ∘ₗ i = (A u)† ∘ₗ A u := by
  obtain ⟨a, b, d⟩ := rlz_spec (Pos.gram T) (gram_le_one hT)
  set D := pair ((1 - (rlz (T ∘ₗ T†)).2) ∘ₗ (rlz (T ∘ₗ T†)).1) T†
  have hD : D† ∘ₗ D = 1 := gram_eq Proj.one fun x => by
    have := b.pyth ((rlz (T ∘ₗ T†)).1 x)
    rw [← b.ev_eq, ← ev_conj, d, ev_gram, iso_norm a] at this
    exact (pr_norm _ _).trans ((add_comm _ _).trans this)
  have L' := hL.post hD
  let j : G' →ₗ[ℂ] Pr (Reg Bool G) G' := pair 0 1
  let Y : P → _ := fun u => j ∘ₗ (R u ∘ₗ (R u)†) ∘ₗ j†
  have Yap : ∀ u x, Y u x = pr 0 (R u ((R u)† x.snd)) := fun u x => by
    simp only [Y, j, comp_apply, adj_pair, map_zero, adj_one, LinearMap.zero_apply, zero_add]; rfl
  have hY : ∀ u, Proj (Y u) := fun u => ⟨sym_conj' _ (Pos.gram _).sym, LinearMap.ext fun x => by
    rw [Module.End.mul_apply, Yap, Yap, pr_snd, hR.ap]⟩
  have rY : Runs 𝒲 2 fun u => 1 - 2 * Y u := ((hR.two.post (-1) fun x => by simp).side _).of fun u => by
    ext1 x
    rw [two_mul, two_mul, LinearMap.sub_apply, LinearMap.add_apply, Yap]
    exact pr_ext (by simp [side_ap]) (by simp [side_ap])
  refine ⟨_, _, _, _, _, (testK_runs (L'.rot rY) (tpar_spec τ0).pos.le _).pre (D ∘ₗ i') fun y =>
    (iso_norm hD _).le.trans (ci y), fun u => ?_⟩
  have c : ∀ x, ‖S u x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    have := adj_bound (T := L u) zero_le_one (fun x => by rw [iso_norm (hL.iso u), one_mul]) (T (R u x))
    rw [hS, comp_apply, comp_apply]
    linarith [hT (R u x), iso_norm (hR.iso u) x]
  obtain ⟨a', b', d'⟩ := rlz_spec (Pos.gram _) (gram_le_one c)
  rw [tstStd, test_indep a' b' d' (L'.iso u) (hY u) ?_, test, ← hi u]
  · simp only [adjoint_comp, comp_assoc, Module.End.mul_eq_comp]
  rw [hS]
  ext1 x
  simp only [adjoint_comp, comp_apply, Yap, D, adj_pair, pair_ap, pr_fst, pr_snd, map_zero, zero_add, adjoint_adjoint]

def fstL : Pr F K →ₗ[ℂ] F := { toFun := fun x => x.fst, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
def sndL : Pr F K →ₗ[ℂ] K := { toFun := fun x => x.snd, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
/-- x ↦ (√a J x, √(1 − a) T x). -/
def mix (a : ℝ) (J : G →ₗ[ℂ] F) (T : G →ₗ[ℂ] K) : G →ₗ[ℂ] Pr F K :=
  pair (((√a : ℝ) : ℂ) • J) (((√(1 - a) : ℝ) : ℂ) • T)
theorem mix_ap (a : ℝ) (J : G →ₗ[ℂ] F) (T : G →ₗ[ℂ] K) (x) :
    mix a J T x = pr (((√a : ℝ) : ℂ) • J x) (((√(1 - a) : ℝ) : ℂ) • T x) := rfl
theorem adj_mix (a : ℝ) (J : G →ₗ[ℂ] F) (T : G →ₗ[ℂ] K) (y : Pr F K) :
    (mix a J T)† y = ((√a : ℝ) : ℂ) • J† y.fst + ((√(1 - a) : ℝ) : ℂ) • T† y.snd := by
  simp only [mix, adj_pair, map_smulₛₗ, Complex.conj_ofReal, LinearMap.smul_apply]
theorem Iso.mix_amp {a : ℝ} {J : P → G →ₗ[ℂ] F} {T : P → G →ₗ[ℂ] K} (h : Iso 𝒲 fun u => mix a (J u) (T u))
    (ι : Type) [Fintype ι] : Iso 𝒲 fun u => mix a (QuantumRewinding.amp (J u) : Reg ι G →ₗ[ℂ] _) (QuantumRewinding.amp (T u)) := by
  have := (h.amp ι).post (H := Pr (Reg ι F) (Reg ι K))
    (a := pair (QuantumRewinding.amp fstL) (QuantumRewinding.amp sndL)) (gram_eq Proj.one fun x => by
    rw [pair_ap, pr_norm, Module.End.one_apply, reg_norm, reg_norm, reg_norm x, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => (pr_norm _ _).symm)
  exact this
theorem ev_pmap (A : F →ₗ[ℂ] F) (B : K →ₗ[ℂ] K) (x : Pr F K) : ev (pmap A B) x = ev A x.fst + ev B x.snd := by
  rw [ev, re_symm, pmap_ap, pr_inner, Complex.add_re, re_symm, re_symm (B _)]; rfl

namespace Supply
variable {Ω Pl Vv Str Dg : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  (S : Supply H F Ω Pl Vv)
theorem Hp_add (X : H →ₗ[ℂ] H) (μ : ℝ) (tb : Bx Pl Vv) : S.Hp (S.gH X) μ tb = S.Hp (S.gH 0) μ tb + amp X := by
  ext1 ξ; ext1 β
  simp only [Hp, gH, LinearMap.add_apply, PiLp.add_apply, amp_ap, zero_add]; abel
theorem Del_add (X : H →ₗ[ℂ] H) (ν ν' μ : ℝ) (tb : Bx Pl Vv) (e e' : ℝ) (p : Pl) (ξ) : S.Del (S.gH X) ν μ tb e p ξ
    = S.Del (S.gH 0) ν' μ tb e' p ξ + ((clip (ν + 2) e - clip (ν' + 2) e' : ℝ) : ℂ) • ξ - amp X ξ := by
  ext1 β
  simp only [Del, gH, LinearMap.add_apply, LinearMap.sub_apply, PiLp.add_apply, PiLp.sub_apply, amp_ap, zero_add,
    LinearMap.smul_apply, Module.End.one_apply, PiLp.smul_apply, Complex.ofReal_sub, sub_smul]
  abel
variable {J : P → G →ₗ[ℂ] F} (h : Iso 𝒲 J) {T : P → G →ₗ[ℂ] K} {Y : K →ₗ[ℂ] K} (hY : Proj Y)
  (hT : ∀ u, (T u)† ∘ₗ T u = 1) (hm : ∀ a, 0 ≤ a → a ≤ 1 → Iso 𝒲 fun u => mix a (J u) (T u))
  {ν : ℝ} (ν0 : 0 ≤ ν) {X : P → G →ₗ[ℂ] G} (hX : ∀ u, X u = (ν : ℂ) • (T u)† ∘ₗ Y ∘ₗ T u)
  {n : ℕ} (hn : 2 ≤ n) (C : ℕ) {μ : ℝ} (tb : Bx Pl Vv)
include hY hT hm ν0 hX
omit hm in
theorem energy_ok (u) : Pos (X u) ∧ ∀ x, ev (X u) x ≤ ν * ‖x‖ ^ 2 := by
  rw [hX]
  refine ⟨(hY.pos.conj _).smul ν0, fun x => ?_⟩
  rw [ev_smul, ev_conj, hY.ev_eq, ← iso_norm (hT u) x]
  exact mul_le_mul_of_nonneg_left (hY.le _) ν0
omit hY hT hm ν0 in
theorem ampX (u) (ξ : Reg (Bx Pl Vv) G) : amp (X u) ξ = (ν : ℂ) • (amp (T u))† (amp Y (amp (T u) ξ)) := by
  rw [hX, adj_amp]; rfl
theorem gTX_runs {c : ℝ} (c0 : 0 < c) (hc : c ≤ μ) (h1 : μ ≤ 1) (e : ℝ) {p : Pl} (hp : p ∈ S.pl) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : FiniteDimensional ℂ H)
      (A : P → Reg Bool (Reg (Bx Pl Vv) F) →ₗ[ℂ] H), Runs 𝒲 (((tpar ((c / 7 / (ν + 3 / 2)) ^ 2)).2 - 1) * 4) A ∧
      ∀ u, pin2† ∘ₗ (S.at' h u).gT (X u) ν c tstStd μ tb e p ∘ₗ pin2 = (A u)† ∘ₗ A u := by
  set a : ℝ := 3 / 2 / (ν + 3 / 2) with ha
  have a0 : 0 ≤ a := by positivity
  have a1 : a ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  set s : ℝ := clip (ν - 6 / 7 + 2) e / (ν - 6 / 7 + 2) with hs
  have n0 : 0 < ν - 6 / 7 + 2 := by linarith
  have s0 : 0 ≤ s := div_nonneg (le_max_left _ _) n0.le
  have s1 : s ≤ 1 := div_le_one_of_le₀ (max_le n0.le (min_le_left _ _)) n0.le
  have e1 : clip (0 - 6 / 7 + 2) (1 / 4 + s / 2) = 8 / 7 * s := by
    rw [clip, min_eq_right (by linarith), max_eq_right (by linarith)]; ring
  have e2 : clip (ν - 6 / 7 + 2) e - clip (0 - 6 / 7 + 2) (1 / 4 + s / 2) = ν * s := by
    have : clip (ν - 6 / 7 + 2) e = s * (ν - 6 / 7 + 2) := (div_mul_cancel₀ _ n0.ne').symm
    rw [e1, this]; ring
  have α := (hm a a0 a1).mix_amp (Bx Pl Vv)
  have le := S.top.gS_le (ν := 0) Pos.zero le_rfl (by simp) (c0.trans_le hc) h1 hc tb (1 / 4 + s / 2) hp
  set T0 := S.top.gS 0 0 c μ tb (1 / 4 + s / 2) p with hT0
  have c0' : ∀ x, ‖T0 x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    have := adj_bound (T := T0†) zero_le_one (fun y => by have := le y; rwa [ev_gram, ev_one, ← one_mul (‖y‖ ^ 2)] at this) x
    rwa [adjoint_adjoint, one_mul] at this
  let Z : Reg (Bx Pl Vv) K →ₗ[ℂ] Reg (Bx Pl Vv) K := amp Y - (s : ℂ) • 1
  have cZ : ∀ x, ‖Z x‖ ^ 2 ≤ ‖x‖ ^ 2 := fun x => by
    have q : Proj (amp Y : Reg (Bx Pl Vv) K →ₗ[ℂ] _) := blk_proj fun _ => hY
    have := q.le x
    rw [show Z x = amp Y x - (s : ℂ) • x from rfl, nsub, re_smul_right, nsmul, re_symm, show (⟪x, amp Y x⟫_ℂ).re = _ from q.ev_eq x]
    nlinarith [sq_nonneg ‖amp Y x‖, mul_nonneg s0 (sub_nonneg.2 s1), mul_nonneg (sub_nonneg.2 this) (mul_nonneg (sub_nonneg.2 s1) (by linarith : 0 ≤ 1 + s))]
  let r : ℂ := ((√a : ℝ) : ℂ)
  let TT : Pr (Reg (Bx Pl Vv) F) (Pr (Reg (Bx Pl Vv) F) (Reg (Bx Pl Vv) K)) →ₗ[ℂ]
      Pr (Reg (Bx Pl Vv) F) (Pr (Reg (Bx Pl Vv) F) (Pr (Reg (Bx Pl Vv) F) (Reg (Bx Pl Vv) K))) :=
    let o := T0 ∘ₗ pmap (r • 1) fstL
    pair (r • fstL ∘ₗ o) (pair (r • fstL ∘ₗ sndL ∘ₗ o) (pair (sndL ∘ₗ sndL ∘ₗ o) (Z ∘ₗ sndL ∘ₗ sndL)))
  have Tap : ∀ x, TT x = pr (r • (T0 (pr (r • x.fst) x.snd.fst)).fst) (pr (r • (T0 (pr (r • x.fst) x.snd.fst)).snd.fst)
      (pr (T0 (pr (r • x.fst) x.snd.fst)).snd.snd (Z x.snd.snd))) := fun x => rfl
  let i' : Reg Bool (Reg (Bx Pl Vv) F) →ₗ[ℂ]
      Pr (Reg (Bx Pl Vv) F) (Pr (Reg (Bx Pl Vv) F) (Pr (Reg (Bx Pl Vv) F) (Reg (Bx Pl Vv) K))) := pin2
  refine block_test α.side.side α.side TT (fun x => ?_) (by positivity) pin2 i' (fun u => ?_) (fun y => ?_) fun u => ?_
  · have k := c0' (pr (r • x.fst) x.snd.fst)
    have r2 : √a ^ 2 = a := Real.sq_sqrt a0
    rw [Tap]
    generalize T0 (pr (r • x.fst) x.snd.fst) = o at *
    have o1 : ‖o‖ ^ 2 = _ := pr_norm o.fst o.snd
    have o2 : ‖o.snd‖ ^ 2 = _ := pr_norm o.snd.fst o.snd.snd
    have x1 : ‖x‖ ^ 2 = _ := pr_norm x.fst x.snd
    have x2 : ‖x.snd‖ ^ 2 = _ := pr_norm x.snd.fst x.snd.snd
    simp only [pr_norm, r, nsmul, r2] at k ⊢
    nlinarith [cZ x.snd.snd, mul_le_of_le_one_left (sq_nonneg ‖o.fst‖) a1, mul_le_of_le_one_left (sq_nonneg ‖o.snd.fst‖) a1,
      mul_le_of_le_one_left (sq_nonneg ‖x.fst‖) a1]
  · ext1 y; exact pr_ext rfl (pr_ext rfl (map_zero _))
  · rw [reg_norm y, Fintype.sum_bool]
    exact ((pr_norm _ _).trans (by rw [pr_norm]; simp)).le
  · have g := gS_under S (h.iso u) μ tb c (1 / 4 + s / 2) p
    ext1 ξ
    have g := LinearMap.congr_fun g ξ
    have rr : r * r = (a : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt a0]
    have qq : ((√(1 - a) : ℝ) : ℂ) * ((√(1 - a) : ℝ) : ℂ) = ((1 - a : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (sub_nonneg.2 a1)]
    have sm : pr (r • ξ.fst) (r • amp (J u) ξ.snd) = r • side (amp (J u)) ξ := rfl
    have lhs : (S.at' h u).gS (X u) ν c μ tb e p ξ = (a : ℂ) • (S.at' h u).gS 0 0 c μ tb (1 / 4 + s / 2) p ξ
        + pr 0 (pr 0 (((1 - a : ℝ) : ℂ) • (amp (T u))† (Z (amp (T u) ξ.snd)))) := by
      have t : (amp (T u))† (amp (T u) ξ.snd) = ξ.snd := LinearMap.congr_fun (amp_iso (hT u)) _
      have k1 : (a : ℂ) * (((0 + 3 / 2 : ℝ)⁻¹ : ℝ) : ℂ) = (((ν + 3 / 2)⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ha]; congr 1; field_simp; ring
      have k2 : ((1 - a : ℝ) : ℂ) = (((ν + 3 / 2)⁻¹ : ℝ) : ℂ) * ν := by
        rw [← Complex.ofReal_mul, ha]; congr 1; field_simp; ring
      rw [gS, gS, rateS_ap, rateS_ap, smul_smul, k1, k2, Del_add _ (X u) _ (0 - 6 / 7) μ tb e (1 / 4 + s / 2), e2,
        ampX hX, show Z (amp (T u) ξ.snd) = amp Y (amp (T u) ξ.snd) - (s : ℂ) • amp (T u) ξ.snd from rfl, map_sub, map_smul, t]
      simp only [pr_smul, pr_add, add_zero]
      congr 2
      push_cast
      module
    rw [lhs, g]
    simp only [comp_apply, adj_side, side_ap, Tap, pr_fst, pr_snd, mix_ap, adj_mix, map_smul, smul_smul, qq]
    rw [show pr (r • ξ.fst) (((√a : ℝ) : ℂ) • amp (J u) ξ.snd) = r • pr ξ.fst (amp (J u) ξ.snd) from rfl, map_smul]
    simp only [WithLp.smul_fst, WithLp.smul_snd, map_smul, smul_smul, pr_smul, pr_add, add_zero, ← rr, r, hT0]
include hn
theorem dpX_runs (hμ : 0 < μ) : PRuns 𝒲 (2 * n + 2 * C) fun u => (Prog.one () emb).bind fun _ =>
    dpStd n C (scale (ν - 6 / 7 + 2) ((S.at' h u).Hp ((S.at' h u).gH (X u)) μ tb)) := by
  set a : ℝ := 8 / 7 / (ν + 8 / 7) with ha
  have a0 : 0 ≤ a := by positivity
  have a1 : a ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have α := (hm a a0 a1).mix_amp (Bx Pl Vv)
  have b := S.top.eff tb hμ
  have q : Proj (amp Y : Reg (Bx Pl Vv) K →ₗ[ℂ] _) := blk_proj fun _ => hY
  have b2 := scale_range (ν' := 1) one_pos q.pos fun x => by rw [q.ev_eq, one_mul]; exact q.le x
  have M : Pos (pmap (scale (0 - 6 / 7 + 2) (S.top.Hp (S.top.gH 0) μ tb)) (scale 1 (amp Y : Reg (Bx Pl Vv) K →ₗ[ℂ] _))) ∧
      pmap (scale (0 - 6 / 7 + 2) (S.top.Hp (S.top.gH 0) μ tb)) (scale 1 (amp Y : Reg (Bx Pl Vv) K →ₗ[ℂ] _)) ≼ 1 := by
    refine ⟨⟨sym_of_adj (by rw [adj_pmap, sym_adj b.1.sym, sym_adj b2.1]), fun x => ?_⟩, fun x => ?_⟩
    · rw [ev_pmap]; exact add_nonneg (b.1.nonneg _) (le_trans (by positivity) (b2.2 _).1)
    · have := b.2 x.fst
      rw [ev_pmap, ev_one, show ‖x‖ ^ 2 = _ from pr_norm x.fst x.snd]; rw [ev_one] at this
      nlinarith [(b2.2 x.snd).2, sq_nonneg ‖x.snd‖]
  have c : ∀ u, Pos (scale (ν - 6 / 7 + 2) ((S.at' h u).Hp ((S.at' h u).gH (X u)) μ tb)) ∧
      scale (ν - 6 / 7 + 2) ((S.at' h u).Hp ((S.at' h u).gH (X u)) μ tb) ≼ 1 := fun u => by
    have r := (S.at' h u).gHp_range (energy_ok hY hT ν0 hX u).1 (energy_ok hY hT ν0 hX u).2 hμ.le tb
    have s := scale_range (ν' := ν - 6 / 7 + 2) (by linarith) r.1 r.2
    generalize scale (ν - 6 / 7 + 2) ((S.at' h u).Hp ((S.at' h u).gH (X u)) μ tb) = W at s
    exact ⟨⟨s.1, fun x => le_trans (by positivity) (s.2 x).1⟩, fun x => by
      rw [ev_one]; nlinarith [(s.2 x).2, sq_nonneg ‖x‖]⟩
  have k := Iso.dpStd (X := fun u => scale (ν - 6 / 7 + 2) ((S.at' h u).Hp ((S.at' h u).gH (X u)) μ tb)) α M
  have k := k c
  have k := k (fun u => by
    have e := scale_under S (h.iso u) μ tb (0 - 6 / 7 + 2)
    refine eq_of_ev (c u).1.sym (M.1.conj _).sym fun ξ => ?_
    have t : ‖amp (T u) ξ‖ ^ 2 = ‖ξ‖ ^ 2 := iso_norm (amp_iso (hT u)) ξ
    have x : ev (amp (X u)) ξ = ν * ev (amp Y) (amp (T u) ξ) := by
      rw [ev, ampX hX, re_smul_right, adjoint_inner_right]; rfl
    rw [ev_conj, ev_pmap, mix_ap, pr_fst, pr_snd, ev_vsmul, ev_vsmul, Real.sq_sqrt a0, Real.sq_sqrt (sub_nonneg.2 a1),
      ← ev_conj, ← e, Hp_add]
    simp only [scale, ev_add, ev_smul, ev_one, t, x]
    have : ν + 8 / 7 ≠ 0 := by positivity
    rw [ha, show ν - 6 / 7 + 2 = ν + 8 / 7 by ring]
    generalize hw : ν + 8 / 7 = w at *
    rw [show ν = w - 8 / 7 by linarith]
    field_simp; ring) hn C
  have o : PRuns 𝒲 0 fun _ : P => (Prog.one () emb : Prog G (Reg (Bx Pl Vv) G) Unit) :=
    PRuns.one () (Runs.free (emb : G →ₗ[ℂ] Reg (Bx Pl Vv) G) fun x => (emb_norm (Pl := Pl) (Vv := Vv) x).le)
  exact (PRuns.bind (q := fun u _ => dpStd n C (scale (ν - 6 / 7 + 2) ((S.at' h u).Hp ((S.at' h u).gH (X u)) μ tb))) o
    fun _ => k).more (zero_add _).le
theorem epochX_runs (hμ : 0 < μ) : PRuns 𝒲 (2 * n + 2 * C) fun u =>
    (S.at' h u).epoch ((S.at' h u).gH (X u)) (ν - 6 / 7) (dpStd n C) μ tb :=
  (S.dpX_runs h hY hT hm ν0 hX hn C tb hμ).bind fun _ => PRuns.free _ _ fun x => (reg_norm x).ge
theorem fillX_runs (k : ℕ) : ∀ μ tb, 0 < μ → PRuns 𝒲 (k * (2 * n + 2 * C)) fun u =>
    (S.at' h u).gfill (X u) ν (dpStd n C) k μ tb := by
  induction k with
  | zero => exact fun μ tb _ => (PRuns.one tb (Runs.free 1 fun _ => le_rfl)).more (by omega)
  | succ k ih =>
    intro μ tb hμ
    by_cases c : μ < 1
    · simp only [gfill, fill, if_pos c]
      exact ((S.epochX_runs h hY hT hm ν0 hX hn C tb hμ).bind fun t => ih _ t (by positivity)).more
        (by rw [Nat.succ_mul k]; omega)
    · simp only [gfill, fill, if_neg c]
      exact (PRuns.one tb (Runs.free 1 fun _ => le_rfl)).more (by omega)
theorem ggameX_runs (ch : Chains Pl Vv Str Dg) {c : ℝ} (c0 : 0 < c) (l j : ℕ) : ∀ μ tb, c ≤ μ →
    Stages 𝒲 ((j + 1) * (2 * n + 2 * C) + 1) (((tpar ((c / 7 / (ν + 3 / 2)) ^ 2)).2 - 1) * 4)
      fun u => (S.at' h u).ggame ch (X u) ν c (dpStd n C) l j μ tb := by
  induction j with
  | zero =>
    intro μ tb hμ
    have μ0 := c0.trans_le hμ
    by_cases m : μ < 1
    swap
    · simpa only [ggame, if_neg m] using Stages.stop
    refine ⟨ℝ × Pl × (Fin l → Str), fun u => ((Prog.one () emb).bind fun _ => dpStd n C (scale (ν - 6 / 7 + 2)
      ((S.at' h u).Hp ((S.at' h u).gH (X u)) μ tb))).bind fun e => Prog.meas (fun x => (e, x)) fun x =>
        (S.top.glast ch 0 0 c l μ tb e).K x ∘ₗ amp (J u), fun x => ch.dig x.2.1 l x.2.2,
      fun x a => ∑ m ∈ univ.filter fun m => ch.lk m l = a, amp (amp (S.Th μ tb x.2.1 m)),
      fun u x => if x.2.1 ∈ S.pl then pin2† ∘ₗ (S.at' h u).gT (X u) ν c tstStd μ tb x.1 x.2.1 ∘ₗ pin2 else 0,
      ((S.dpX_runs h hY hT hm ν0 hX hn C tb μ0).bind fun e => PRuns.meas _ (((h.amp _).one.post (col (S.top.glast ch 0 0 c l μ tb e).K)
        fun x => (col_norm _ _).trans_le (endG_wt (fun p => amp_orth (amp_orth (S.top.Th_orth μ tb p))) (gΨ_wt μ0.le tb) x)).of (fun _ => rfl) le_rfl)).more (by omega),
      fun x => ?_, fun u f f0 ψ => ?_⟩
    · by_cases q : x.2.1 ∈ S.pl
      · simpa only [if_pos q] using S.gTX_runs h hY hT hm ν0 hX tb c0 hμ m.le x.1 q
      · exact ⟨ℂ, _, _, _, fun _ => 0, (Runs.free 0 fun x => by simp).more (by omega), fun u => by simp [q]⟩
    · simp only [ggame, if_pos m, Prog.ex_bind, Prog.ex_one, Prog.ex_meas, glast, endG, Module.End.one_apply]
      congr 1; funext e y
      refine sum_congr rfl fun x _ => ?_
      by_cases q : x.1 ∈ S.pl ∧ l < ch.len x.1
      · refine congrArg₂ f (by rw [if_pos q.1]; rfl) ?_
        show (if _ then _ else _ : _ →ₗ[ℂ] _) y = (if _ then _ else _ : _ →ₗ[ℂ] _) (amp (J u) y)
        rw [if_pos q, if_pos q]
        rw [comp_apply, comp_apply]
        refine congrArg _ ?_
        ext1 b; cases b
        · simp only [gΨ_f, psi', mv_amp]; rfl
        · simp only [gΨ_t, psi, mv_amp]; rfl
      · show f _ ((if _ then _ else _ : _ →ₗ[ℂ] _) y) = f _ ((if _ then _ else _ : _ →ₗ[ℂ] _) (amp (J u) y))
        rw [if_neg q, if_neg q, LinearMap.zero_apply, LinearMap.zero_apply, f0, f0]
  | succ j ih =>
    intro μ tb hμ
    have μ0 := c0.trans_le hμ
    by_cases m : μ < 1
    swap
    · simpa only [ggame, if_neg m] using Stages.stop
    simp only [ggame, if_pos m]
    exact (Stages.after (S.epochX_runs h hY hT hm ν0 hX hn C tb μ0) fun t => ih (5 / 4 * μ) t (by linarith)).more
      (by rw [Nat.succ_mul (j + 1)]; omega) le_rfl
end Supply

end QuantumRewinding
