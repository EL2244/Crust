import Block.Signer.Proof.Ties
import Block.Signer.Proof.Numbers.Gate
import MoulinTracked.Signer.Proof.Kits
import Moulin.IdealSigner.Proof.Released.Rate
/-! # The three parameter sets meet the premises of the chain -/
noncomputable section
namespace BlockSigner
open Common Moulin Classical Finset Function
open Moulin.Proof.Lines (InRange Passes)
open MoulinTracked.Signer (lines18)
open MoulinTracked.Rejection (source18)
open scoped ENNReal
set_option maxRecDepth 4000
set_option linter.unusedSectionVars false

theorem passes_old (k : Params) (s : Pair) : Passes k.old s ↔ KeyTest s := by
  have e (i) : Moulin.Proof.Lines.gram' k.old s i = Moulin.Proof.Lines.paired 1 16 s s i := by
    cases k <;> simp only [Moulin.Proof.Lines.gram', Moulin.Proof.Lines.gram, Moulin.Proof.Lines.paired, Params.old, Params.row] <;>
      push_cast <;> omega
  simp only [Passes, e]; rfl
def Params.bound : Params → ℚ | first => 41594 / 1000000 | second => 51993 / 1000000 | third => 62391 / 1000000
theorem Params.bound_eq (k : Params) : (k.bound : ℝ) = k.row.B := by cases k <;> norm_num [bound, row]
variable [S : Setting]
theorem digits_eq : Moulin.Proof.Lines.Test.digits = Moulin.Proof.Lines.Noise18.cv18 := funext fun i => by fin_cases i <;> rfl
theorem old_fair (k : Params) (s : Pair) (hp : KeyTest s) :
    MoulinTracked.Rejection.Fair source18 (Moulin.Proof.Lines.Chain.test k.old s) k.row.B := by
  rw [← k.bound_eq]
  have hp := (passes_old k s).2 hp
  cases k
  · exact Gate.fair_of (r := Params.first.old) rfl digits_eq rfl Gate.cert_first (t := 3191989975 / 100) (by decide) rfl (by norm_num)
      (by decide +kernel) (by decide +kernel) s hp
  · exact Gate.fair_of (r := Params.second.old) rfl digits_eq rfl Gate.cert_second (t := 4987484336 / 100) (by decide) rfl (by norm_num)
      (by decide +kernel) (by decide +kernel) s hp
  · exact Gate.fair_of (r := Params.third.old) rfl digits_eq rfl Gate.cert_third (t := 7181977444 / 100) (by decide) rfl (by norm_num)
      (by decide +kernel) (by decide +kernel) s hp
theorem old_flat (k : Params) (s : Pair) (hs : InRange s) :
    MoulinTracked.Rejection.Flat (Moulin.Proof.Lines.Chain.test k.old s) (if k = .third then 9409 else 7841) := by
  cases k
  · exact Gate.flat_at (r := Params.first.old) (D := 7841) (by decide) (by decide) (by decide) s hs
  · exact Gate.flat_at (r := Params.second.old) (D := 7841) (by decide) (by decide) (by decide) s hs
  · exact Gate.flat_at (r := Params.third.old) (D := 9409) (by decide) (by decide) (by decide) s hs

section
variable {k : Params} {s : Pair}
theorem nu_eq (v : Fp) (c : Challenge) : (Moulin.Proof.Lines.Chain.test k.old s).ν (v, c.1) = (test k s).ν (v, c) := by
  rw [Moulin.Proof.Lines.Chain.test, test]; dsimp only
  refine (if_pos c.2).trans ?_
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
    simp only [Moulin.Rejection.real, shift, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul, Params.old]
theorem p₀_eq (v : Fp) (c c' j) : (Moulin.Proof.Lines.Chain.test k.old s).p₀ (v, c') j = (test k s).p₀ (v, c) j := (rate_eq k v).symm
theorem p_eq (v : Fp) (c : Challenge) (j x) : (Moulin.Proof.Lines.Chain.test k.old s).p (v, c.1) j x = (test k s).p (v, c) j x := by
  rw [Moulin.Proof.Lines.Chain.test, test]; dsimp only
  exact (if_pos c.2).trans rfl
theorem fair_new {B} (h : MoulinTracked.Rejection.Fair source18 (Moulin.Proof.Lines.Chain.test k.old s) B) : MoulinTracked.Rejection.Fair source18 (test k s) B where
  shift_le a := nu_eq a.1 a.2 ▸ h.shift_le _
  p₀_nonneg a j := p₀_eq a.1 a.2 a.2.1 j ▸ h.p₀_nonneg _ j
  p₀_pos a := by simpa only [p₀_eq a.1 a.2] using h.p₀_pos (a.1, a.2.1)
  p₀_le a := by simpa only [p₀_eq a.1 a.2] using h.p₀_le (a.1, a.2.1)
  room a := by simpa only [p₀_eq a.1 a.2] using h.room (a.1, a.2.1)
  p_nonneg a j x := p_eq a.1 a.2 j x ▸ h.p_nonneg _ j x
  p_le a x := by simpa only [p_eq] using h.p_le (a.1, a.2.1) x
  shut a j x := by simpa only [p_eq, p₀_eq a.1 a.2] using h.shut (a.1, a.2.1) j x
  window a j x := by simpa only [p_eq, p₀_eq a.1 a.2, nu_eq] using h.window (a.1, a.2.1) j x
  above_le a j x := by simpa only [p_eq, p₀_eq a.1 a.2, nu_eq] using h.above_le (a.1, a.2.1) j x
  above_ge a x := by simpa only [p_eq, p₀_eq a.1 a.2, nu_eq] using h.above_ge (a.1, a.2.1) x
end
/-- One setting, for the claims that read none. -/
@[reducible] def anySetting : Setting := ⟨.four, ⟨fun _ _ _ => 0, fun _ => 0, fun _ => 0⟩, ⟨0, 0, fun _ => 0⟩⟩
omit S in
theorem fair : Fair := fun k s hs hp => letI := anySetting
  ⟨fair_new (old_fair k s hp), fun a => nu_eq (k := k) (s := s) a.1 a.2 ▸ old_flat k s hs (a.1, a.2.1)⟩
theorem tested (L : Moulin.Proof.Lines.Chain.Constants)
    (h : L.B0 = (if S.D = .six then 0.0627 else 0.0546) ∧ L.D = if S.D = .six then 9409 else 7841) : Chain.Tested caps L := by
  intro b _ s hs hp
  have m := setAt_mem S.D S.C b
  refine ⟨(setAt S.D S.C b).row.B, ?_, ?_, old_fair _ s ((@MoulinTracked.Signer.passes_iff lines18 (widths S.D) s).1 hp), ?_⟩
  · cases setAt S.D S.C b <;> norm_num [Params.row]
  · rw [h.1]; revert m
    cases setAt S.D S.C b <;> cases S.D <;> simp [KeySet.sets] <;> norm_num [Params.row]
  · have f := old_flat (setAt S.D S.C b) s hs
    have e : L.D = if setAt S.D S.C b = .third then 9409 else 7841 := by
      rw [h.2]; revert m
      cases setAt S.D S.C b <;> cases S.D <;> simp [KeySet.sets]
    rw [e]; exact f

theorem fitted_of {r : Moulin.Proof.Lines.Row} {f : ℕ × ℕ} (e : S.D.floors = f)
    (l : q * r.lift1 * (2 * r.sc1) + 1 = Moulin.P ∧ q * r.lift2 * (2 * r.sc2) + 1 = Moulin.P)
    (h₁ : 0 < f.1 ∧ 0 < r.lift1 ∧ 4000 * 165 * (f.1 * Moulin.P) ^ 2 + 4000 * 477308375200 * (q * r.lift1) ^ 2 ≤
      165 * 160 * 66 ^ 2 * Moulin.Proof.Lines.Chain.Dither.squares r.d1 ∧ (1 ≤ r.d1.1 ∧ r.d1.2 ≤ Sampler.w (r.d1.1 + 1)) ∧
      (Sampler.weights r.d1.1 r.d1.2).length ≤ 21)
    (h₂ : 0 < f.2 ∧ 0 < r.lift2 ∧ 4000 * 165 * (f.2 * Moulin.P) ^ 2 + 4000 * 477308375200 * (q * r.lift2) ^ 2 ≤
      165 * 160 * 66 ^ 2 * Moulin.Proof.Lines.Chain.Dither.squares r.d2 ∧ (1 ≤ r.d2.1 ∧ r.d2.2 ≤ Sampler.w (r.d2.1 + 1)) ∧
      (Sampler.weights r.d2.1 r.d2.2).length ≤ 21) : Chain.Fitted r := by
  subst e
  have a := Moulin.Proof.Lines.Chain.Dither.fit_of (v := 477308375200) (s := 165) rfl rfl h₁
  have b := Moulin.Proof.Lines.Chain.Dither.fit_of (v := 477308375200) (s := 165) rfl rfl h₂
  exact ⟨l, ⟨a.floor_pos, a.room, a.chain.1, a.chain.2, a.short⟩, b.floor_pos, b.room, b.chain.1, b.chain.2, b.short⟩
theorem fitted {k : Params} (h : k ∈ S.D.sets) : Chain.Fitted k.old := by
  by_cases six : S.D = .six
  · obtain rfl : k = .third := by simpa [six, KeySet.sets] using h
    exact fitted_of (if_pos six) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · have : k = .first ∨ k = .second := by revert h six; cases S.D <;> cases k <;> simp [KeySet.sets]
    rcases this with rfl | rfl <;> exact fitted_of (if_neg six) (by decide +kernel) (by decide +kernel) (by decide +kernel)
theorem fits : Chain.Fits := fun b => fitted (setAt_mem S.D S.C b)

theorem placed : Chain.Placed caps := by
  obtain ⟨D, R, C⟩ := S
  intro a b ha e
  change place D C a < C.blocks D at ha
  change place D C a = place D C b at e
  have hb := e ▸ ha
  have k := (setAt_place D C a).symm.trans ((congrArg _ e).trans (setAt_place D C b))
  rw [place, place, if_pos ((place_lt D C a).1 ha), if_pos ((place_lt D C b).1 hb), k] at e
  exact D.name_injective (Prod.ext (Nat.add_left_cancel e) k)

theorem rejects_of {a p1 r1 p2 r2 p3 r3 : ℕ} {B0 : ℝ} {D : ℝ≥0∞} (a2 : 2 ≤ a)
    (hB : MoulinTracked.Rejection.General source18 B0 D a (p1 / 2 ^ r1) (p2 / 2 ^ r2) (p3 / 2 ^ r3)) :
    Moulin.Proof.Lines.Chain.Rejects ⟨a, 1 + p1 / 2 ^ r1, 1 + p2 / 2 ^ r2, p3 / 2 ^ r3, B0, D, fun n _ => n⟩ := by
  have one (p r : ℕ) : ENNReal.ofReal (1 + (p : ℝ) / 2 ^ r) = 1 + p / 2 ^ r := by
    rw [ENNReal.ofReal_add zero_le_one (by positivity), MoulinTracked.Signer.frac, ENNReal.ofReal_one]
  have e (n Q : ℕ) : ENNReal.ofReal ((1 + (p1 : ℝ) / 2 ^ r1) ^ n * (1 + (p2 : ℝ) / 2 ^ r2) ^ Q) =
      (1 + p1 / 2 ^ r1) ^ n * (1 + p2 / 2 ^ r2) ^ Q := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity), one, one]
  refine ⟨le_add_of_nonneg_right (by positivity), le_add_of_nonneg_right (by positivity), by positivity, a2, fun _ _ => le_rfl, ?_⟩
  unfold Moulin.Proof.Lines.Chain.Constants.bound
  simp only [e, MoulinTracked.Signer.frac]; exact hB
/-- The constants of a row at a key set. -/
def Rate.constants (ρ : Rate) (D : KeySet) : Moulin.Proof.Lines.Chain.Constants :=
  ⟨ρ.a, 1 + ρ.κ₀, 1 + ρ.κ₁, ρ.κ₂, if D = .six then 0.0627 else 0.0546, if D = .six then 9409 else 7841, fun n _ => n⟩
theorem rejects {ρ : Rate} (h : ρ ∈ S.D.rates) : Moulin.Proof.Lines.Chain.Rejects (ρ.constants S.D) := by
  have a := rejects_of (a := 1680) (p1 := 197) (r1 := 54) (p2 := 395) (r2 := 65) (p3 := 59) (r3 := 188) (B0 := 0.0546) (D := 7841)
    (by norm_num) (by simp only [Nat.cast_ofNat]; exact MoulinTracked.rejection18.1.1)
  have b := rejects_of (a := 672) (p1 := 45) (r1 := 55) (p2 := 275) (r2 := 67) (p3 := 29) (r3 := 192) (B0 := 0.0546) (D := 7841)
    (by norm_num) (by simp only [Nat.cast_ofNat]; exact MoulinTracked.rejection18.2.1.1)
  have c := rejects_of (a := 1424) (p1 := 305) (r1 := 54) (p2 := 459) (r2 := 65) (p3 := 119) (r3 := 187) (B0 := 0.0627) (D := 9409)
    (by norm_num) (by simp only [Nat.cast_ofNat]; exact MoulinTracked.rejection18.2.2.2.2.1.1)
  have d := rejects_of (a := 480) (p1 := 217) (r1 := 57) (p2 := 185) (r2 := 67) (p3 := 57) (r3 := 192) (B0 := 0.0627) (D := 9409)
    (by norm_num) (by simp only [Nat.cast_ofNat]; exact MoulinTracked.rejection18.2.2.2.2.2.1)
  simp only [Nat.cast_ofNat] at a b c d
  unfold Rate.constants
  generalize hD : S.D = D at h ⊢
  cases D <;> simp only [KeySet.rates, List.mem_cons, List.not_mem_nil, or_false] at h <;> rcases h with rfl | rfl <;>
    simp only [reduceCtorEq, if_true, if_false] <;> assumption
theorem tested_rate (ρ : Rate) : Chain.Tested caps (ρ.constants S.D) := tested _ ⟨rfl, rfl⟩

/-! ## The public probability of acceptance -/
omit S in
theorem geometric_le {N : ℝ} (s : 0 < N) (a b : ℕ) (h : a ≤ b) :
    ∑ n ∈ Ico a b, Real.exp (-(n : ℝ) / N) ≤ (N + 1) * (Real.exp (-(a : ℝ) / N) - Real.exp (-(b : ℝ) / N)) := by
  induction b, h using Nat.le_induction with
  | base => simp
  | succ b h ih =>
    rw [sum_Ico_succ_top h]
    have e : Real.exp (-(b : ℝ) / N) = Real.exp (-((b + 1 : ℕ) : ℝ) / N) * Real.exp (1 / N) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have l : 1 / N + 1 ≤ Real.exp (1 / N) := Real.add_one_le_exp _
    have p := Real.exp_pos (-((b + 1 : ℕ) : ℝ) / N)
    have k : (N + 1) * Real.exp (-((b + 1 : ℕ) : ℝ) / N) ≤ N * Real.exp (-(b : ℝ) / N) := by
      rw [e, mul_comm (Real.exp _) (Real.exp (1 / N)), ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ p.le
      calc N + 1 = N * (1 / N + 1) := by field_simp; ring
        _ ≤ _ := mul_le_mul_of_nonneg_left l s.le
    nlinarith
open Moulin.Proof.Lines.Noise18 in
theorem rate_le (k : Params) {b η m : ℚ} (C : Gate.Cert k.old.wlo k.old.whi b η) (h : k.row.hi + 2 ^ 37 < Moulin.P)
    (c : cidq * ((2863850251200 + 1) * (1 / tay (lamq * k.row.lo) - 1 / tayU (lamq * k.row.hi / 4) ^ 4)) ≤ m) (v : Fp) :
    publicChance k v ≤ m := by
  have N : (6 : ℝ) * source18.variance = 2863850251200 := by norm_num [source18]
  have d : @MoulinTracked.Signer.density lines18 ≤ cidq := by
    open Moulin.Proof.Window in
    have := cid18 (k := Moulin.Proof.Lines.Chain.constants) (by show 1 / (6 * source18.variance) = _; rw [N]; norm_num [lamq])
    open Moulin.Proof.Window in
    rw [Cid, Cdig, fh0, tI, xI, hU] at this
    open Moulin.Proof.Window in
    simp only [pI, Fin.val_zero, pow_zero] at this
    exact this
  obtain ⟨x, y⟩ := Gate.window C
  have e (n : ℕ) : -((lamq : ℝ) * n) = -(n : ℝ) / 2863850251200 := by norm_num [lamq]; ring
  rw [e] at x y
  have a := (IdealSigner.Released.Rate.sum_val_le (univ.filter fun y : Fp => Accepts k.row v (v - y)) (Ico k.row.lo k.row.hi)
    (fun n => Real.exp (-(n : ℝ) / 2863850251200)) (fun _ => (Real.exp_pos _).le)
    fun y hy => mem_Ico.2 (IdealSigner.Released.Rate.window k.row h v y (mem_filter.1 hy).2)).trans
    ((geometric_le (by norm_num) _ _ (le_self_add.trans C.w1.le)).trans (mul_le_mul_of_nonneg_left (sub_le_sub x y) (by norm_num)))
  have c' := rle c
  push_cast at c'
  rw [publicChance, N]
  exact (mul_le_mul d a (sum_nonneg fun _ _ => (Real.exp_pos _).le) (by norm_num [cidq])).trans c'
omit S in
theorem rates : Rates := by
  have := anySetting
  have a := rate_le .first (m := 674 / 1000) Gate.cert_first (by decide) (by decide +kernel)
  have b := rate_le .second (m := 608 / 1000) Gate.cert_second (by decide) (by decide +kernel)
  have c := rate_le .third (m := 547 / 1000) Gate.cert_third (by decide) (by decide +kernel)
  intro D k h v
  have a := a v; have b := b v; have c := c v
  push_cast at a b c
  cases D <;> cases k <;> simp [KeySet.sets] at h <;> unfold KeySet.most <;> linarith
end BlockSigner
