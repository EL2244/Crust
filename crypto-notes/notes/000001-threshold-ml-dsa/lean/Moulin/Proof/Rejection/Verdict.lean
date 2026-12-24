import Moulin.Proof.Chain.GateMain
import Moulin.Proof.Rejection.Game
import Moulin.Statement.Verdict
open Moulin.Proof Moulin.Proof.Nonce
open MeasureTheory Matrix Finset
noncomputable section
namespace Moulin.Verdict.Bridge
open Common Moulin.Rejection Moulin.Rejection.Bridge Moulin.Proof.Renyi Moulin.Proof.Renyi.Ad Moulin.Proof.Window

def old (ρ : Row) : Proof.Row := ⟨ρ.g₁, ρ.g₂, 0, 0, 181888, 3184000000, ρ.lo, ρ.hi, 0, (0, 0), (0, 0)⟩
theorem tilt_eq (ρ : Row) (x s : Pair) (c : Poly) :
    linearForm c (cross ρ x s) (gram ρ s) = logRatio (old ρ) x s c := rfl
theorem scale_eq {n : ℕ} (c : Poly) (v : Vec n ℤ) : Common.scale c v = Common.scale c v := rfl
theorem dot_shift (ρ : Row) (x s : Pair) (c : Poly) : Rejection.dot (real x) (real (shift ρ c s)) =
    ((∑ k, Test.flat x k * (Test.kappa (old ρ) k * Test.cs c s k) : ℤ) : ℝ) := by
  simp only [Fintype.sum_sum_type, Rejection.dot, real, shift, Test.flat, Test.kappa, Test.cs, Sum.elim_inl, Sum.elim_inr, old,
    scale_eq, Int.cast_add, Int.cast_sum, Int.cast_mul]
theorem sq_shift (ρ : Row) (s : Pair) (c : Poly) : Rejection.dot (real (shift ρ c s)) (real (shift ρ c s)) =
    ((∑ k, (Test.kappa (old ρ) k * Test.cs c s k) ^ 2 : ℤ) : ℝ) := by
  simp only [Fintype.sum_sum_type, Rejection.dot, real, shift, Test.kappa, Test.cs, Sum.elim_inl, Sum.elim_inr, old,
    scale_eq, Int.cast_add, Int.cast_sum, Int.cast_mul, pow_two]
theorem linear : Linear := fun ρ x s c => by
  rw [tilt_eq, Test.tilt_eq, theta, dot_shift, sq_shift]
  have := var_pos.ne'
  push_cast
  field_simp
  ring
theorem shift_unif (a : Fp) : (unif Fp).map (a + ·) = unif Fp := by
  ext v
  rw [PMF.map_apply, tsum_eq_single (v - a) fun r hr => by rw [if_neg fun e => hr (by rw [e]; ring)], if_pos (by ring),
    PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply]
theorem masked : Masked := fun ρ y => by
  refine Eq.trans ?_ (PMF.bind_comm _ _ _)
  refine congrArg (PMF.bind _) (funext fun u => ?_)
  conv_rhs => rw [← shift_unif (y + u.E), PMF.bind_map]
  refine congrArg (PMF.bind _) (funext fun r => ?_)
  simp only [Function.comp, add_sub_cancel_left]
theorem passes {ρ : Row} (h0 : ρ.g₁ ≠ 0) (h : ρ.g₂ = 4 * ρ.g₁) {s : Pair} (hs : KeyTest s) : Passes (old ρ) s := by
  have e (k) : gram' (old ρ) s k = paired 1 16 s s k := by
    have : Proof.gram (old ρ) s k = (ρ.g₁ : ℤ) ^ 2 * paired 1 16 s s k := by
      change paired (ρ.g₁ ^ 2) (ρ.g₂ ^ 2) s s k = _
      simp only [paired, h]; push_cast; ring
    rw [gram', this]
    exact Int.mul_ediv_cancel_left _ (by positivity)
  unfold Passes
  simp only [e]
  exact hs
theorem picked (c : Challenge) : Chain.Picked c.1 := c.2
def Room (ρ : Row) : Prop := 4 * (49 * (((old ρ).sc1 : ℝ) ^ 2 * (old ρ).cap0) +
  2 * √(1250 * (((old ρ).sc1 : ℝ) ^ 4 * (old ρ).cap1))) ≤ ρ.B ^ 2 * 472433829120
theorem root : √(1250 * 3184000000 : ℝ) ≤ 1994993.735 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
theorem room_of (ρ : Row) (h : 4 * (ρ.g₁ : ℝ) ^ 2 * (49 * 181888 + 2 * 1994993.735) ≤ ρ.B ^ 2 * 472433829120) : Room ρ := by
  have e : √(1250 * ((ρ.g₁ : ℝ) ^ 4 * (3184000000 : ℕ))) = (ρ.g₁ : ℝ) ^ 2 * √(1250 * 3184000000) := by
    rw [show 1250 * ((ρ.g₁ : ℝ) ^ 4 * (3184000000 : ℕ)) = ((ρ.g₁ : ℝ) ^ 2) ^ 2 * (1250 * 3184000000) by push_cast; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  change 4 * (49 * ((ρ.g₁ : ℝ) ^ 2 * (181888 : ℕ)) + 2 * √(1250 * ((ρ.g₁ : ℝ) ^ 4 * (3184000000 : ℕ)))) ≤ _
  rw [e]
  push_cast
  have := mul_le_mul_of_nonneg_left root (sq_nonneg (ρ.g₁ : ℝ))
  generalize √(1250 * 3184000000 : ℝ) = y at this ⊢
  generalize (ρ.g₁ : ℝ) ^ 2 = a at this h ⊢
  norm_num at this h ⊢
  linarith
theorem room_small : Room .small := room_of _ (by norm_num [Row.small])
theorem room_large : Room .large := room_of _ (by norm_num [Row.large])
theorem bounds : Bounds := fun ρ hρ s hs c => by
  have one {ρ : Row} (h0 : ρ.g₁ ≠ 0) (h : ρ.g₂ = 4 * ρ.g₁) (r : Room ρ) :
      Rejection.dot (real (shift ρ c.1 s)) (real (shift ρ c.1 s)) ≤ ρ.B ^ 2 * variance := by
    rw [sq_shift]
    exact ((Test.shift_le (old ρ) 4 h0 h (passes h0 h hs) (picked c)).trans r).trans_eq (by norm_num [variance])
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl
  exacts [one (by decide) rfl room_small, one (by decide) rfl room_large]

theorem sc_eq : Chain.constants.sc = κ := by
  have := κ_pos
  refine (pow_left_inj₀ (by unfold Cst.sc; positivity) this.le two_ne_zero).1 ?_
  have h := κ_sq
  rw [rho_sq] at h
  rw [Cst.sc, inv_pow, Real.sq_sqrt (by norm_num [Chain.constants])]
  norm_num [Chain.constants, variance] at h ⊢
  linarith
theorem rate_eq (ρ : Row) (v : Fp) : publicChance ρ v = Chain.rate (old ρ) v := by
  have l : Chain.constants.lam = 1 / (6 * variance) := by norm_num [Cst.lam, Cst.nat, Chain.constants, variance]
  have n : Chain.constants.nat = 6 * variance := by norm_num [Cst.nat, Chain.constants, variance]
  rw [Chain.rate, n, Cid, Cdig, fh0, tI, xI, hU]
  simp only [pI, l, Fin.val_zero, pow_zero]
  rfl
theorem fair_core {A V : Type} {T : Rejection.Test A 1} {B : ℝ} {O : Acts Chain.layout V} (f : A → V) (hB : 0 < B)
    (G : Gate rho (B / (1 - 1 / 16476570255361)) (9 * B) (84 / 5 * B) (369 / 500) (989 / 1000) (9 / 2 ^ 45) O)
    (hv : ∀ a, O.v 0 (f a) = place 0 (κ • T.ν a)) (hg : ∀ a, O.g 0 (f a) = T.p₀ a 0)
    (hp : ∀ a x, O.p 0 (f a) (place 0 (κ • real x)) = T.p a 0 x) : T.Fair B := by
  have hS (a x) : O.S rho 0 (f a) (place 0 (κ • real x)) = theta (T.ν a) x := by
    rw [Acts.S, hv]; exact Bridge.S_eq 0 _ _ x (slice_place _ _)
  have one (f : Fin 1 → ℝ) : ∑ j, f j = f 0 := Fin.sum_univ_one f
  have pos (a) : 0 < T.p₀ a 0 := hg a ▸ G.g_pos 0 _
  have cap {θ : ℝ} (h1 : -(16.8 * B) ≤ θ) (h2 : θ ≤ 16.8 * B) : |θ| ≤ 84 / 5 * B := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨fun a => ?_, fun a j => ?_, fun a => ?_, fun a => ?_, fun a => ?_, fun a j x => ?_, fun a x => ?_,
    fun a j x z => ?_, fun a j x h1 h2 => ?_, fun a j x h1 h2 => ?_, fun a x h1 h2 => ?_⟩ <;>
    (try obtain rfl : j = 0 := Subsingleton.elim _ _) <;> (try simp only [one])
  · have h := G.v_le 0 (f a)
    rw [hv, sq_place, dot_smul, ← κ_sq] at h
    have k2 := mul_pos κ_pos κ_pos
    have b : (B / (1 - 1 / 16476570255361)) ^ 2 ≤ (1.0000005 * B) ^ 2 := by
      gcongr; rw [div_le_iff₀ (by norm_num)]; nlinarith
    have := mul_le_mul_of_nonneg_right b (mul_pos k2 var_pos).le
    exact le_of_mul_le_mul_left (by nlinarith) k2
  · exact (pos a).le
  · exact pos a
  · rw [← hg]; exact (G.g_le _ _).trans_eq (by norm_num)
  · rw [← hg]; exact (G.c_le _ _).trans_eq (by norm_num)
  · rw [← hp]; exact G.nonneg _ _ _
  · rw [← hp]; exact G.le_one _ _ _
  · exact absurd z (pos a).ne'
  · have h := G.window 0 (f a) (place 0 (κ • real x))
    rw [hS, hp, hg] at h
    have := mul_pos (pos a) (Real.exp_pos (theta (T.ν a) x))
    exact (h (cap h1 (by linarith)) h2).trans (by nlinarith)
  · have h := G.above_le 0 (f a) (place 0 (κ • real x))
    rw [hS, hp, hg] at h
    have := mul_pos (pos a) (Real.exp_pos (theta (T.ν a) x))
    exact (h (cap (by linarith) h2) h1).trans (by nlinarith)
  · have h := G.above_ge 0 (f a) (place 0 (κ • real x))
    rw [hS, hp, hg] at h
    have := mul_pos (pos a) (Real.exp_pos (9 * B))
    have := h (cap (by linarith) h2) h1
    norm_num at this ⊢
    linarith
theorem shift_place (ρ : Row) (s : Pair) (a : Fp × Challenge) :
    Chain.place 0 (Chain.shift (old ρ) s a.2.1) = place 0 (κ • (test ρ s).ν a) := by
  rw [Chain.shift, if_pos (picked a.2), sc_eq]
  refine congrArg (place 0) (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) <;>
    exact (mul_div_assoc _ _ _).trans (congrArg (κ * ·) (div_eq_inv_mul _ _))
theorem whole_place (x : Pair) (i) : ((⌊place 0 (κ • real x) i / κ⌋ : ℤ) : ℝ) = place 0 (κ • real x) i / κ := by
  have w : ∃ z : ℤ, place 0 (κ • real x) i / κ = z := by
    simp only [place]
    split_ifs
    exacts [⟨_, mul_div_cancel_left₀ _ κ_pos.ne'⟩, ⟨_, mul_div_cancel_left₀ _ κ_pos.ne'⟩, ⟨0, by simp⟩]
  obtain ⟨z, hz⟩ := w
  rw [hz, Int.floor_intCast]
theorem floor_place (x : Pair) : Proof.slice (fun i => ⌊place 0 (κ • real x) i / κ⌋) 0 = x := by
  have f (k) : ⌊place 0 (κ • real x) (spot 0 k) / κ⌋ = Sum.elim x.1 x.2 k := by
    simp only [place_spot]
    cases k <;> exact (congrArg Int.floor (mul_div_cancel_left₀ _ κ_pos.ne')).trans (Int.floor_intCast _)
  exact Prod.ext (funext fun k => f (.inl k)) (funext fun k => f (.inr k))
theorem fair_of {ρ : Row} {s : Pair} (hB : 0 < ρ.B) (G : Gate rho (ρ.B / (1 - 1 / 16476570255361)) (9 * ρ.B)
    (84 / 5 * ρ.B) (369 / 500) (989 / 1000) (9 / 2 ^ 45) (Chain.acts (old ρ) s (9 * ρ.B))) : (test ρ s).Fair ρ.B :=
  fair_core (fun a => (a.1, a.2.1)) hB G (shift_place ρ s) (fun a => (rate_eq ρ a.1).symm) fun a x => by
    simp only [Chain.acts, sc_eq]
    rw [if_neg (not_not.2 (picked a.2)), if_pos (whole_place x), floor_place]
    rfl
theorem small_B : Row.small.B = NumA.bS64 := by norm_num [Row.small, NumA.bS64]
theorem large_B : Row.large.B = NumA.bS128 := by norm_num [Row.large, NumA.bS128]
open Moulin.Proof.Test in
theorem fair : Fair := fun ρ hρ s hs => by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hρ
  rcases hρ with rfl | rfl
  · refine fair_of (by norm_num [Row.small]) ?_
    have r := room_small
    rw [Room, small_B] at r
    rw [small_B]
    refine gate_row _ s (fun c => NumA.gateNumS64 (Test.row _ c s _) (cell_ne _ (by decide) (by decide)))
      (fun c => keyB _ 4 (by decide) rfl (passes (by decide) rfl hs) c r) fun c => ?_
    exact cb_le (Th := 1341888974713) (ThM := 10705314658420) (Test.row _ c s _) (by exact_mod_cast NumA.bThS64.1)
      (by exact_mod_cast NumA.bMS64.2) (by unfold NumA.bS64; exact NumA.bSS64.2) (by norm_num) (by norm_num)
      (by unfold NumA.CIDQ; norm_num)
  · refine fair_of (by norm_num [Row.large]) ?_
    have r := room_large
    rw [Room, large_B] at r
    rw [large_B]
    refine gate_row _ s (fun c => NumA.gateNumS128 (Test.row _ c s _) (cell_ne _ (by decide) (by decide)))
      (fun c => keyB _ 4 (by decide) rfl (passes (by decide) rfl hs) c r) fun c => ?_
    exact cb_le (Th := 1608560234020) (ThM := 10207528307714) (Test.row _ c s _) (by exact_mod_cast NumA.bThS128.1)
      (by exact_mod_cast NumA.bMS128.2) (by unfold NumA.bS128; exact NumA.bSS128.2) (by norm_num) (by norm_num)
      (by unfold NumA.CIDQ; norm_num)
theorem hides : Hides := fun s hs Ω _ n row hr Z t hQ S hS =>
  (Rejection.Bridge.claim 1 le_rfl).2.1 _ Ω n (fun i => test (row i) s) (fun i => (row i).B) (fun i => by
    refine ⟨?_, ?_, fair _ (hr i) s hs⟩ <;> have := hr i <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this <;> rcases this with e | e <;> rw [e] <;>
      norm_num [Row.small, Row.large]) Z t _ le_rfl hQ S hS
end Moulin.Verdict.Bridge
