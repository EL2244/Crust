import Graupel.Proof.GLawGLAsmShell
import Graupel.Proof.Rejection.AdAsm
import Graupel.Proof.Rejection.AdPot
import Graupel.Proof.Rejection.AdPrimA
import Graupel.Proof.Rejection.OneLem
open Graupel.Rejection.Abstract

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal

set_option linter.unusedSectionVars false

namespace Mldsa.LawG.Lb
open Graupel.Rejection.Abstract (Layout)
open Mldsa.LawG.Ad (Acts St Dst init accU rejU nfree nused Estep Tame QQ NQ ell StepC NormC NormOK zOf xiSq)
open Mldsa.LawG.Ad.Asm (Calc calc_of shell_pt bern xiSq_mono)

variable {Ξ : Type} [Fintype Ξ] {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V Λ : Type} [Fintype Λ]

namespace Asm

structure PC {σ : Type} (Pt : (σ → ℝ) → ℝ → Prop) : Prop where
  pconst : ∀ c : ℝ, 0 ≤ c → Pt (fun _ => c) c
  padd : ∀ f f' c c', Pt f c → Pt f' c' → Pt (fun s => f s + f' s) (c + c')
  psmul : ∀ f c (k : ℝ), 0 ≤ k → Pt f c → Pt (fun s => k * f s) (k * c)
  pmono : ∀ f f' c c', (∀ s, f s ≤ f' s) → c' ≤ c → Pt f' c' → Pt f c

variable {σ : Type} {Pt : (σ → ℝ) → ℝ → Prop}

lemma PC.psum (K : PC Pt) {P : Type} (T : Finset P) (f : P → σ → ℝ) (c : P → ℝ)
    (h : ∀ π ∈ T, Pt (f π) (c π)) : Pt (fun s => ∑ π ∈ T, f π s) (∑ π ∈ T, c π) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using K.pconst 0 le_rfl
  | insert k T hk ih =>
    simp only [sum_insert hk]
    exact K.padd _ _ _ _ (h k (mem_insert_self _ _)) (ih fun π hπ => h π (mem_insert_of_mem hπ))

lemma PC.sq_add (K : PC Pt) {f g : σ → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hf : Pt (fun s => f s ^ 2) (a ^ 2)) (hg : Pt (fun s => g s ^ 2) (b ^ 2)) :
    Pt (fun s => (f s + g s) ^ 2) ((a + b) ^ 2) := by
  refine K.pmono _ _ _ _ (fun s => add_sq_le ha hb) (le_of_eq ?_)
    (K.padd _ _ _ _ (K.psmul _ _ ((a + b) / a) (by positivity) hf)
      (K.psmul _ _ ((a + b) / b) (by positivity) hg))
  field_simp

lemma PC.sq_sum (K : PC Pt) {f0 : σ → ℝ} {a0 : ℝ} (h0 : 0 < a0)
    (hf0 : Pt (fun s => f0 s ^ 2) (a0 ^ 2)) (T : Finset ℕ) (f : ℕ → σ → ℝ) (a : ℕ → ℝ)
    (ha : ∀ k ∈ T, 0 < a k) (hf : ∀ k ∈ T, Pt (fun s => f k s ^ 2) (a k ^ 2)) :
    Pt (fun s => (f0 s + ∑ k ∈ T, f k s) ^ 2) ((a0 + ∑ k ∈ T, a k) ^ 2) := by
  induction T using Finset.induction_on with
  | empty => simpa using hf0
  | insert k T hk ih =>
    have i1 := ih (fun k' h => ha k' (mem_insert_of_mem h)) fun k' h => hf k' (mem_insert_of_mem h)
    have hs : 0 ≤ ∑ k ∈ T, a k := sum_nonneg fun k' h => (ha k' (mem_insert_of_mem h)).le
    have i2 := K.sq_add (by linarith) (ha k (mem_insert_self _ _)) i1 (hf k (mem_insert_self _ _))
    simp only [sum_insert hk]
    exact K.pmono _ _ _ _ (fun s => le_of_eq (by ring)) (le_of_eq (by ring)) i2

lemma Dsh_bound' {τ τ' μ η P Q R E : ℝ} (hτ : τ ≤ τ') (h0 : 0 ≤ τ) (h1 : τ' < 1 / 2) (hμ : 0 ≤ μ)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hE : |E - 1| ≤ μ) (hP : |P - E| ≤ τ) (hQ : |Q - 1| ≤ τ)
    (hu : R ≤ (1 + η) * P) (hl : (1 - η) * P ≤ R) : |R / Q - 1| ≤ Dsh τ μ η := by
  obtain ⟨e1, e2⟩ := abs_le.1 hE
  obtain ⟨p1, p2⟩ := abs_le.1 hP
  obtain ⟨q1, q2⟩ := abs_le.1 hQ
  have hτ1 : 0 < 1 - τ := by linarith
  have hQ0 : 0 < Q := by linarith
  set D := (2 * τ + μ) / (1 - τ) with hD
  have hD0 : 0 ≤ D := by positivity
  have hDQ : 2 * τ + μ ≤ D * Q := by
    have : D * (1 - τ) = 2 * τ + μ := by rw [hD]; field_simp
    nlinarith
  have a1 : P ≤ (1 + D) * Q := by nlinarith
  have a2 : (1 - D) * Q ≤ P := by nlinarith
  have b1 : R / Q ≤ (1 + D) * (1 + η) := by
    rw [div_le_iff₀ hQ0]; nlinarith [mul_le_mul_of_nonneg_left a1 (by linarith : 0 ≤ 1 + η)]
  have b2 : (1 - η) * (1 - D) ≤ R / Q := by
    rw [le_div_iff₀ hQ0]; nlinarith [mul_le_mul_of_nonneg_left a2 (by linarith : 0 ≤ 1 - η)]
  unfold Dsh
  rw [← hD, abs_le]
  constructor <;> nlinarith [mul_nonneg hη hD0]

variable {Y : Layout ι J} {A : Tests Y V Λ Ξ}

lemma supG_mono {σ σ' : ℝ} {f : St ι J (V × Λ) → ℝ} (h : SupG A σ f) (h0 : ∀ s, 0 ≤ f s)
    (hσ : σ ≤ σ') : SupG A σ' f :=
  ⟨h.meas, h.int, fun s j a hs => (h.le s j a hs).trans (mul_le_mul_of_nonneg_right hσ (h0 s))⟩

lemma supG_inc {f X : St ι J (V × Λ) → ℝ} {c k Lo sr : ℝ} (hf : Sup A f)
    (hm : ∀ d, Measurable fun y => X (d, y))
    (hi : ∀ s j b, s.1 j = none → Integrable (fun z => X (accU Y s j b z)) (gaussian ι))
    (hX : ∀ s j a, s.1 j = none → EstepL A X s j a ≤ X s + k) (hc : 0 ≤ c) (hsr : 0 ≤ sr)
    (hk : c * k ≤ sr * Lo) (hL : ∀ s, Lo ≤ f s + c * X s) :
    SupG A (1 + sr) fun s => f s + c * X s := by
  refine ⟨fun d => (hf.meas d).add ((hm d).const_mul c),
    fun s j a hs => (hf.int s j a hs).add ((hi s j a hs).const_mul c), fun s j a hs => ?_⟩
  have e : EstepL A (fun s => f s + c * X s) s j a = EstepL A f s j a + c * EstepL A X s j a := by
    unfold EstepL
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun l _ => ?_
    unfold Estep
    rw [integral_add (hf.int s j _ hs) ((hi s j _ hs).const_mul c), integral_const_mul]
    ring
  have h1 := hf.le s j a hs
  have h2 := mul_le_mul_of_nonneg_left (hX s j a hs) hc
  have h3 := mul_le_mul_of_nonneg_left (hL s) hsr
  rw [e]
  nlinarith

lemma supG_used {f : St ι J (V × Λ) → ℝ} {σ σ' : ℝ} (hσ : 0 ≤ σ) (hf : SupG A σ' f) :
    SupG A (σ * σ') fun s => σ ^ nused s.1 * f s := by
  refine ⟨fun d => (hf.meas d).const_mul (σ ^ nused d),
    fun s j a hs => (hf.int s j a hs).const_mul (σ ^ nused (Function.update s.1 j (some (a, true)))),
    fun s j a hs => ?_⟩
  have e : EstepL A (fun s => σ ^ nused s.1 * f s) s j a =
      σ ^ (nused s.1 + 1) * EstepL A f s j a := by
    unfold EstepL
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    unfold Estep
    simp only [accU, rejU, Ad.Upd.nused_upd s.1 j hs, integral_const_mul]
    ring
  rw [e]
  calc _ ≤ σ ^ (nused s.1 + 1) * (σ' * f s) :=
        mul_le_mul_of_nonneg_left (hf.le s j a hs) (by positivity)
    _ = _ := by ring

open Classical in
lemma pot_chi {U : Type} {B : Acts Y U} {Pt : (St ι J U → ℝ) → ℝ → Prop} (K : PC Pt)
    (up : ∀ f c, Ad.Pot B f c → Pt f c) {ρ ω eb μ sW NA W : ℝ} {Wf : J → U → (ι → ℝ) → ℝ}
    (R : Prim ρ ω eb B Wf) (C0 : St ι J U → Prop) (hC : ∀ s, C0 s → 1 ≤ W * ell ρ B s)
    (hW0 : 0 ≤ W) (hW : W ≤ sW ^ 2) (hω : 0 < ω) (hsW : 0 < sW) (hNA : 0 < NA) (hμ : 0 < μ)
    (T : Finset ℕ) (H : ℕ → (ι → ℝ) → ℝ) (ξ : ℕ → ℝ) (hξ : ∀ k ∈ T, 0 < ξ k)
    (hH : ∀ k ∈ T, Pt (fun s => (PP ρ B Wf (H k) s - QQ Y (H k) s) ^ 2) (ξ k ^ 2))
    (Ar : (ι → ℝ) → ℝ) (hAr : Tame Ar) (hA : ∫ y, Ar y ^ 2 ∂(gaussian ι) ≤ NA ^ 2)
    (E Pf Q : St ι J U → ℝ) (hE : Pt (fun s => (E s - 1) ^ 2) (μ ^ 2))
    (hP : ∀ s, Pf s = E s + (PP ρ B Wf Ar s + ∑ k ∈ T, PP ρ B Wf (H k) s))
    (hQ : ∀ s, Q s = 1 + (QQ Y Ar s + ∑ k ∈ T, QQ Y (H k) s)) :
    Pt (fun s => (if C0 s then Pf s - Q s else 0) ^ 2)
      ((μ + ∑ k ∈ T, ξ k + (ω * sW + 1) * NA) ^ 2) := by
  have p0 : Pt (fun s => (if C0 s then E s - 1 else 0) ^ 2) (μ ^ 2) :=
    K.pmono _ _ _ _ (fun s => by
      split
      · exact le_rfl
      · simpa using sq_nonneg _) le_rfl hE
  have p1 := K.sq_sum hμ p0 T (fun k s => if C0 s then PP ρ B Wf (H k) s - QQ Y (H k) s else 0)
    ξ hξ fun k hk => K.pmono _ _ _ _ (fun s => by
      split
      · exact le_rfl
      · simpa using sq_nonneg _) le_rfl (hH k hk)
  have hA' : ∫ y, Ar y ^ (2 * 1) ∂(gaussian ι) ≤ NA ^ (2 * 1) := hA
  have p2 : Pt (fun s => (if C0 s then PP ρ B Wf Ar s else 0) ^ 2) ((ω * sW * NA) ^ 2) := by
    refine K.pmono _ _ _ _ (fun s => ?_) ?_ (K.psmul _ _ W hW0 (up _ _ (R.pa Ar 1 NA hAr le_rfl hA')))
    · obtain ⟨j1, -, j3, -⟩ := R.jen Ar 1 hAr le_rfl s
      have hl := R.ell_pos s
      split
      · have := hC s ‹_›
        have j3' : PP ρ B Wf Ar s ^ 2 ≤ NP ρ B Wf 1 Ar s := j3
        nlinarith
      · have : 0 ≤ W * (ell ρ B s * NP ρ B Wf 1 Ar s) := by positivity
        simpa using this
    · have : 0 ≤ ω ^ 2 * NA ^ 2 := by positivity
      have e : (ω * sW * NA) ^ 2 = sW ^ 2 * (ω ^ (2 * 1) * NA ^ (2 * 1)) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right hW this
  have p3 : Pt (fun s => (if C0 s then -QQ Y Ar s else 0) ^ 2) (NA ^ 2) := by
    refine K.pmono _ _ _ _ (fun s => ?_) le_rfl (up _ _ (R.pc Ar 1 NA hAr le_rfl hA'))
    obtain ⟨-, j2, -, j4⟩ := R.jen Ar 1 hAr le_rfl s
    split
    · rw [neg_sq]; exact j4
    · simpa using j2
  have hs : 0 ≤ ∑ k ∈ T, ξ k := sum_nonneg fun k hk => (hξ k hk).le
  have p4 := K.sq_add (by positivity) hNA (K.sq_add (by linarith) (by positivity) p1 p2) p3
  refine K.pmono _ _ _ _ (fun s => le_of_eq ?_) (le_of_eq (by ring)) p4
  congr 1
  by_cases h : C0 s
  · simp only [h, if_true, hP, hQ, sum_sub_distrib]; ring
  · simp [h]

end Asm

open Mldsa.LawG.Lb.Asm in
set_option maxHeartbeats 1600000 in
theorem specBlock_of (hP : SpecPot Ξ ι J V Λ) (hLin : SpecLin ι J (V × Λ))
    (hPr : SpecPrim ι J (V × Λ)) (hXi : SpecXi ι J (V × Λ)) (hX : SpecX Ξ ι J V Λ) :
    SpecBlock Ξ ι J V Λ := by
  intro Y S ρ cap gb η1 m0 v0 s0 σ eps d U A W e e' c P _ nc n a2 hU hn hG hN C
  classical
  obtain ⟨sβ, sgam, sμ1, s1c, s2c, s1r, s2r, s1t, s2t, smc, sNA, ssW, sμχ, sα1, sα2, sα3⟩ := C.signs
  obtain ⟨hη1, e3, e4⟩ := C.hη1
  obtain ⟨u1, u2, u3, u4, u5⟩ := C.hμ
  obtain ⟨⟨G, hGt, hF, hGN⟩, hn1, hNA⟩ := hN
  have hB := hG.fam
  have h0 := hB.ρ_pos
  have h1 := hB.ρ_lt
  have K0 : Calc A.act :=
    calc_of Ad.specPot (fun j b => (hB.g_pos j b).le) fun j b => (hB.g_lt j b).le
  obtain ⟨-, up, kadd, ksmul, -, k1, k2, k3, k4, -⟩ := hP Y A (fun j b l => (hB.g_pos j (b, l)).le)
    (fun j b l => (hB.g_lt j (b, l)).le) (fun j b l => (hG.P0_pos j b l).le) hG.P0_sum
  have K : PC (Pot A) := ⟨k1, k2, k3, k4⟩
  have hn' : (Fintype.card J : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hω : c.ω1 ^ Fintype.card J ≤ C.ω := (pow_le_pow_right₀ hG.one_le hn).trans C.hω
  have hω1 : 1 ≤ C.ω := (one_le_pow₀ hG.one_le).trans C.hω
  have heb : Real.exp (Fintype.card J * c.β) ≤ C.eb :=
    (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hn' sβ)).trans C.heb
  have heb0 : 0 ≤ C.eb := (Real.exp_pos _).le.trans heb
  have hη0 : 0 ≤ C.η := by have := one_le_pow₀ (n := n) (by linarith : 1 ≤ 1 + η1); linarith
  have hnm : 0 ≤ n * C.mc := by positivity
  have hμ' : (1 + c.μ1) ^ Fintype.card J ≤ 1 + C.μ :=
    (pow_le_pow_right₀ (by linarith) hn).trans u1
  have sμ : 0 ≤ C.μ := by have := one_le_pow₀ (n := n) (by linarith : 1 ≤ 1 + c.μ1); linarith
  have R := prim_of hPr K0 hB sβ hG.vt_le hG.one_le hG.W_l2 hω heb
  have X := hX Y S ρ cap gb η1 m0 v0 C.η C.μ C.ω C.eb C.mc A W e e' c P nc G C.tc C.tt hG hGt hF
    C.q_pos C.N_pos hGN hη1 ((pow_le_pow_right₀ (by linarith) hn).trans e3) (by linarith) sμ1 hμ' hω
    sβ heb u3 u4 s1c s2c s1r s2r s1t s2t C.tc_pos C.tt_pos C.tc_lt smc C.hmc
  dsimp only at X
  obtain ⟨x1, x2, x3, x5, i2, i3, x7, x8, xe, xc, ⟨Xr, Xm, Xi, Xs, Xd, X0⟩, xt⟩ := X
  obtain ⟨-, tF, tS, -⟩ := Ad.specTame Ξ ι J (V × Λ)
  obtain ⟨lin, mP, -, -, hEW⟩ := hLin Y ρ A.act W hB
  have linQ : ∀ {P : Type} (T : Finset P) (G : P → (ι → ℝ) → ℝ), (∀ π ∈ T, Tame (G π)) →
      ∀ s : St ι J (V × Λ), QQ Y (fun y => 1 + ∑ π ∈ T, G π y) s = 1 + ∑ π ∈ T, QQ Y (G π) s :=
    fun T G hG s => Ad.PrimP.QQ_one_add T G hG s
  have mQ : ∀ G, Tame G → ∀ dd : Dst J (V × Λ), Measurable fun y => QQ Y G (dd, y) :=
    fun G hG dd => (Ad.tame_QQ dd hG).1
  have mell : ∀ dd : Dst J (V × Λ), Measurable fun y => ell ρ A.act (dd, y) := fun dd => by
    change Measurable fun y : ι → ℝ =>
      Real.exp (∑ i, y i * Ad.uD ρ A.act dd i - normSq (Ad.uD ρ A.act dd) / 2)
    fun_prop
  set Pf := PP ρ A.act W (S.F ρ) with hPf
  set Rr := RR S ρ A W e e' with hRr
  set Q := Rp S ρ A.simulated with hQ
  let E : St ι J (V × Λ) → ℝ := fun s => EWd W s.1
  have hE : ∀ s, |E s - 1| ≤ C.μ := fun s => (hEW c.μ1 sμ1 hG.W_mean s.1).trans (by linarith)
  have hE2 : ∀ s, E s ≤ 1 + C.μ := fun s => by linarith [(abs_le.1 (hE s)).2]
  have eF : S.F ρ = fun y => 1 + ∑ π ∈ univ, G π y := funext hF
  have dP : ∀ s, Pf s = E s + ∑ π, PP ρ A.act W (G π) s := fun s => by
    rw [hPf, eF]; exact (lin univ G (fun π _ => hGt π) s).1
  have dQ : ∀ s, Q s = 1 + ∑ π, QQ Y (G π) s := fun s => by
    rw [i2, eF]; exact linQ univ G (fun π _ => hGt π) s
  let Cs : ℕ → St ι J (V × Λ) → Prop := fun i => Sh ρ A.act W G (C.t i) (C.Wc i)
  let τ : ℕ → ℝ := fun i => ∑ π, C.t i π
  have hτ0 : ∀ i, 0 ≤ τ i := fun i => sum_nonneg fun π _ => (C.t_pos i π).le
  have hτn : ∀ i ≤ C.ns, τ i ≤ τ C.ns := fun i hi => sum_le_sum fun π _ => C.t_mono π hi
  have hτlt : τ C.ns < 1 / 2 := C.tau_lt
  have hτ00 : τ 0 < 1 / 2 := (hτn 0 (Nat.zero_le _)).trans_lt hτlt
  have hW1 : ∀ i, 1 ≤ C.Wc i := fun i => C.W_one.trans (C.W_mono (Nat.zero_le i))
  have cP : ∀ i s, Cs i s → |Pf s - E s| ≤ τ i := fun i s h => by
    rw [dP, add_sub_cancel_left]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => (h.2 π).1)
  have cQ : ∀ i s, Cs i s → |Q s - 1| ≤ τ i := fun i s h => by
    rw [dQ, add_sub_cancel_left]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun π _ => (h.2 π).2)
  have pind := fun i (hi : i ≤ C.ns) =>
    up _ _ (pot_ind K0 R hGt C.q_pos hGN (C.t_pos i) (hW1 i) heb0 (C.hdel i hi))
  have pcQ := up _ _ (pot_cutQ K0 R hGt C.q_pos hGN (C.t_pos C.ns) (hW1 _) heb0 (C.hdel _ le_rfl) dQ)
  have pcP := up _ _ (pot_cutP K0 R hGt C.q_pos hGN (C.t_pos C.ns) (hW1 _) heb0 (C.hdel _ le_rfl)
    (Pf := Pf) sμ fun s => by rw [dP]; linarith [hE2 s])
  let Rt : St ι J (V × Λ) → ℝ := fun s => Rr s / (1 + C.mc) ^ nused s.1
  have hk : ∀ s : St ι J (V × Λ), (nused s.1 : ℝ) ≤ n := fun s => by
    have := K0.total s.1
    exact_mod_cast (by omega : nused s.1 ≤ n)
  have pk : ∀ s : St ι J (V × Λ), 1 ≤ (1 + C.mc) ^ nused s.1 := fun s => one_le_pow₀ (by linarith)
  have R0 : ∀ s, 0 ≤ Rr s := fun s => (x5 s).1.trans (x5 s).2.1
  have Rt0 : ∀ s, 0 ≤ Rt s := fun s => div_nonneg (R0 s) (by linarith [pk s])
  have RtU : ∀ s, Rt s ≤ Rr s := fun s => div_le_self (R0 s) (pk s)
  have RtL : ∀ s, (1 - n * C.mc) * Rr s ≤ Rt s := fun s => by
    rw [le_div_iff₀ (by linarith [pk s])]
    have b1 := bern smc (nused s.1)
    have b2 : (1 - n * C.mc) * (1 + C.mc) ^ nused s.1 ≤ 1 :=
      (mul_le_mul_of_nonneg_right (by nlinarith [hk s]) (by linarith [pk s])).trans b1
    nlinarith [R0 s]
  let D : ℕ → ℝ := fun i => Dsh (τ i) C.μ (C.η + n * C.mc)
  have hD0 : ∀ i ≤ C.ns, 0 ≤ D i := fun i hi =>
    Dsh_nonneg (hτ0 i) ((hτn i hi).trans_lt hτlt) sμ (by linarith)
  have hD : ∀ s, ∀ i ≤ C.ns, Cs i s → |Rt s / Q s - 1| ≤ D i := fun s i hi h => by
    have p0 := (x1 s).le
    refine Dsh_bound' (hτn i hi) (hτ0 i) hτlt sμ (by linarith) (by linarith) (hE s)
      (cP i s h) (cQ i s h) ?_ ?_
    · have := RtU s; have := (x2 s).2; nlinarith
    · have a1 := RtL s
      have a2 := mul_le_mul_of_nonneg_left (x2 s).1 (by linarith : 0 ≤ 1 - n * C.mc)
      nlinarith [mul_nonneg (mul_nonneg hη0 hnm) p0]
  let Ar : (ι → ℝ) → ℝ := fun y => S.F ρ y - 1 - ∑ k ∈ nc.K1, FrK d U 1 k y
  have tAr : Tame Ar :=
    ((tS S ρ h0.le h1).sub (Tame.const 1)).sub (Tame.sum _ fun k _ => tF d U 1 k hU.orth)
  let Hh : Option ℕ → (ι → ℝ) → ℝ := fun o => o.elim Ar fun k => FrK d U 1 k
  have eF2 : S.F ρ = fun y => 1 + ∑ o ∈ insertNone nc.K1, Hh o y := by
    funext y; rw [sum_insertNone]; simp only [Hh, Ar, Option.elim]; ring
  have tH : ∀ o ∈ insertNone nc.K1, Tame (Hh o) := fun o _ => by
    cases o with
    | none => exact tAr
    | some k => exact tF d U 1 k hU.orth
  have pχ := pot_chi K up R (Cs 0) (fun s h => h.1) (by linarith [hW1 0]) C.hsW (by linarith) ssW sNA sμχ
    nc.K1 (fun k => FrK d U 1 k) C.ξ (fun k hk => (C.hξ k hk).2.2.2.2.1) (fun k hk => by
      obtain ⟨y1, y2, y3, y4, -, y6⟩ := C.hξ k hk
      refine K.pmono _ _ _ _ (fun s => le_rfl) (le_trans (xiSq_mono hn sβ C.gb_nonneg sgam y2
        ((one_le_pow₀ hG.one_le).trans y3)) y6)
        (up _ _ (hXi Y ρ gb c.β c.gam c.ω1 c.ψ1 (C.ch k) (C.la k) (C.lam2 k) (nc.n1 k) A.act W d U k
          hB hU (fun j b => hG.g_le j b.1 b.2) hG.vt_le (fun j b => hG.gam_le j b.1 b.2) sβ sgam
          C.gb_nonneg hG.one_le hG.W_l2 hG.ψ_nonneg hG.ψ_l2 y1 y2 y3 y4 (hn1 k hk)))) Ar tAr hNA E Pf Q
    (K.pmono _ _ _ _ (fun s => le_rfl)
      ((mul_le_mul_of_nonneg_right hn' (by positivity)).trans u5) xe)
    (fun s => by
      have := (lin (insertNone nc.K1) Hh tH s).1
      rw [← eF2, sum_insertNone] at this; exact this)
    (fun s => by
      have := linQ (insertNone nc.K1) Hh tH s
      rw [← eF2, sum_insertNone, ← i2] at this; exact this)
  have hQl : ∀ s, Cs 0 s → 1 - τ 0 ≤ Q s := fun s h => by linarith [(abs_le.1 (cQ 0 s h)).1]
  have hτp : 0 < 1 - τ 0 := by linarith
  have sqd : ∀ (x : ℝ) s, (x / √(Q s)) ^ 2 = x ^ 2 / Q s := fun x s => by
    rw [div_pow, Real.sq_sqrt (i3 s).le]
  have f1 : Pot A (fun s => (if Cs 0 s then (Pf s - Q s) / √(Q s) else 0) ^ 2) (C.α1 ^ 2) := by
    refine K.pmono _ _ _ _ (fun s => ?_) ?_ (K.psmul _ _ (1 / (1 - τ 0)) (by positivity) pχ)
    · by_cases h : Cs 0 s
      · simp only [h, if_true, sqd]
        rw [one_div, ← div_eq_inv_mul]
        exact div_le_div_of_nonneg_left (sq_nonneg _) hτp (hQl s h)
      · simp [h]
    · rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hτp]
      refine le_trans (pow_le_pow_left₀ ?_ C.hχ 2) C.hα1
      have : 0 ≤ ∑ k ∈ nc.K1, C.ξ k := sum_nonneg fun k hk => (C.hξ k hk).2.2.2.2.1.le
      have : 0 < C.ω := by linarith
      positivity
  have z0 : ∀ t : P → ℝ, (∀ π, 0 < t π) → 0 ≤ zOf nc C.ω C.eb t := fun t ht =>
    sum_nonneg fun π _ => by
      have := ht π; have := C.N_pos π; have : 0 < C.ω := by linarith
      positivity
  have zc := z0 _ C.tc_pos
  have zt := z0 _ C.tt_pos
  have τc : 0 ≤ ∑ π, C.tc π := sum_nonneg fun π _ => (C.tc_pos π).le
  have τt : 0 ≤ ∑ π, C.tt π := sum_nonneg fun π _ => (C.tt_pos π).le
  have hD00 : 0 ≤ Dsh (τ 0) C.μ 0 := Dsh_nonneg (hτ0 0) hτ00 sμ le_rfl
  have f2 : ∀ s, Cs 0 s → ((Rr s - Pf s) / √(Q s)) ^ 2 ≤ (1 + Dsh (τ 0) C.μ 0) * Xr s := by
    intro s h
    have hp := x1 s
    have hb := Dsh_bound' (η := 0) (R := Pf s) (hτn 0 (Nat.zero_le _)) (hτ0 0) hτlt sμ le_rfl
      zero_le_one (hE s) (cP 0 s h) (cQ 0 s h) (by simp) (by simp)
    have h3 : Pf s / Q s ≤ 1 + Dsh (τ 0) C.μ 0 := by linarith [(abs_le.1 hb).2]
    have e : (Rr s - Pf s) ^ 2 / Q s = Pf s / Q s * ((Rr s - Pf s) ^ 2 / Pf s) := by
      have := (i3 s).ne'; field_simp
    rw [sqd, e]
    exact mul_le_mul h3 (Xd s) (by positivity) (by linarith)
  have Xn : ∀ s, 0 ≤ Xr s := fun s => le_trans (by have := x1 s; positivity) (Xd s)
  have f3 : Pot A (fun s => (if Cs 0 s then (Rt s - Rr s) / √(Q s) else 0) ^ 2) (C.α3 ^ 2) := by
    refine K.pmono _ _ _ _ (fun s => ?_) le_rfl (K.pconst _ (sq_nonneg _))
    by_cases h : Cs 0 s
    · simp only [h, if_true, sqd]
      rw [div_le_iff₀ (i3 s)]
      refine le_trans ?_ (C.hα3.trans (mul_le_mul_of_nonneg_left (hQl s h) (sq_nonneg _)))
      have a1 : Pf s ≤ 1 + C.μ + τ 0 := by linarith [(abs_le.1 (cP 0 s h)).2, hE2 s]
      have a2 : Rr s ≤ (1 + C.η) * (1 + C.μ + τ 0) :=
        (x2 s).2.trans (mul_le_mul_of_nonneg_left a1 (by linarith))
      have a3 := mul_le_mul_of_nonneg_left a2 hnm
      have a4 := RtL s
      have a5 := RtU s
      rw [← neg_sq]
      exact pow_le_pow_left₀ (by linarith) (by simp only [τ] at a3; nlinarith) 2
    · simpa [h] using sq_nonneg C.α3
  have f13 := K.sq_add sα1 sα3 f1 f3
  set χe := C.α1 + C.α2 + C.α3 with hχe
  have χ0 : 0 < χe := by linarith
  have fχ : ∀ s, (if Cs 0 s then (Rt s - Q s) ^ 2 / Q s else 0) ≤
      χe / (C.α1 + C.α3) * ((if Cs 0 s then (Pf s - Q s) / √(Q s) else 0) +
        (if Cs 0 s then (Rt s - Rr s) / √(Q s) else 0)) ^ 2 +
      χe / C.α2 * ((1 + Dsh (τ 0) C.μ 0) * Xr s) := fun s => by
    by_cases h : Cs 0 s
    · simp only [h, if_true]
      have a1 := add_sq_le (A := (Pf s - Q s) / √(Q s) + (Rt s - Rr s) / √(Q s))
        (B := (Rr s - Pf s) / √(Q s)) (by linarith : 0 < C.α1 + C.α3) sα2
      have e1 : ((Pf s - Q s) / √(Q s) + (Rt s - Rr s) / √(Q s) + (Rr s - Pf s) / √(Q s)) ^ 2 =
          (Rt s - Q s) ^ 2 / Q s := by
        rw [← add_div, ← add_div, sqd]; congr 2; ring
      have e2 : C.α1 + C.α3 + C.α2 = χe := by rw [hχe]; ring
      rw [e1, e2] at a1
      exact a1.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (f2 s h) (by positivity)))
    · simp only [h, if_false]
      have := Xn s
      positivity
  have fsh := K.psum (range C.ns) (fun i s => (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a2 *
      (if Cs i s then 0 else 1)) _ fun i hi =>
    K.psmul _ _ ((1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a2)
      (by have := hD0 (i + 1) (mem_range.1 hi); have := hτ0 (i + 1); positivity)
      (pind i (mem_range.1 hi).le)
  have ha0 : (0 : ℝ) ≤ a2 := Nat.cast_nonneg a2
  have D0n := hD0 0 (Nat.zero_le _)
  obtain ⟨Lm, Λs, -, Λd, Λi⟩ := K.padd _ _ _ _ (pind 0 (Nat.zero_le _)) (K.padd _ _ _ _
    (K.psmul _ _ ((a2 : ℝ) + 2) (by positivity) (K.padd _ _ _ _ xc pcQ))
    (K.psmul _ _ (((a2 : ℝ) + 2) * (a2 + 1) / 2) (by positivity) (K.padd _ _ _ _
      (K.psmul _ _ ((1 + D 0) ^ a2 * (χe / (C.α1 + C.α3))) (by positivity) f13) fsh)))
  let c2 : ℝ := ((a2 : ℝ) + 2) * (a2 + 1) / 2 * (1 + D 0) ^ a2 * (χe / C.α2 * (1 + Dsh (τ 0) C.μ 0))
  have c20 : 0 ≤ c2 := by positivity
  let Ψ0 : St ι J (V × Λ) → ℝ := fun s => (((a2 : ℝ) + 1) * (-Q s) + Lm s) + c2 * Xr s
  have Ψd' : ∀ s, (if Cs C.ns s then Q s * (Rt s / Q s) ^ (a2 + 2) else 0) +
      (if Cs 0 s then 0 else 1) ≤ Ψ0 s := fun s => by
    have p1 := shell_pt a2 (i3 s) (Rt0 s) (fun i => Cs i s) C.ns τ D
      (fun i _ h => by linarith [(abs_le.1 (cQ i s h)).2]) (hD s) hD0 hτ0
    have p2 := mul_le_mul_of_nonneg_left (fχ s)
      (by positivity : 0 ≤ ((a2 : ℝ) + 2) * (a2 + 1) / 2 * (1 + D 0) ^ a2)
    have p3 : (if Cs 0 s then (0 : ℝ) else 1) + (((a2 : ℝ) + 2) * (Rt s + if Cs C.ns s then 0 else Q s) +
        ((a2 : ℝ) + 2) * (a2 + 1) / 2 * ((1 + D 0) ^ a2 * (χe / (C.α1 + C.α3)) *
          ((if Cs 0 s then (Pf s - Q s) / √(Q s) else 0) +
            (if Cs 0 s then (Rt s - Rr s) / √(Q s) else 0)) ^ 2 +
          ∑ i ∈ range C.ns, (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a2 *
            (if Cs i s then 0 else 1))) ≤ Lm s := le_trans (le_of_eq (by congr)) (Λd s)
    have p4 : (if Cs C.ns s then Q s * (Rt s / Q s) ^ (a2 + 2) else 0) ≤
        ((a2 : ℝ) + 1) * (-Q s) + (((a2 : ℝ) + 2) * (Rt s + if Cs C.ns s then 0 else Q s) +
        ((a2 : ℝ) + 2) * (a2 + 1) / 2 * ((1 + D 0) ^ a2 *
          (if Cs 0 s then (Rt s - Q s) ^ 2 / Q s else 0) +
          ∑ i ∈ range C.ns, (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a2 *
            (if Cs i s then 0 else 1))) := by convert p1
    simp only [Ψ0, c2]
    nlinarith
  have Φ0 : ∀ s, 0 ≤ (if Cs C.ns s then Q s * (Rt s / Q s) ^ (a2 + 2) else 0) := fun s => by
    split
    · exact mul_nonneg (i3 s).le (pow_nonneg (div_nonneg (Rt0 s) (i3 s).le) _)
    · exact le_rfl
  have I0 : ∀ s, 0 ≤ (if Cs 0 s then (0 : ℝ) else 1) := fun s => by split <;> norm_num
  have Ψd : ∀ s, (if Cs C.ns s then Q s * (Rt s / Q s) ^ (a2 + 2) else 0) ≤ Ψ0 s := fun s => by
    linarith [Ψd' s, I0 s]
  have Ψ00 : ∀ s, 0 ≤ Ψ0 s := fun s => (Φ0 s).trans (Ψd s)
  obtain ⟨L0, L1, L2⟩ := C.hL
  have L1' : D 0 ≤ 1 := L1
  have L2' : C.Lo ≤ (1 - τ 0) * (1 - D 0) ^ (a2 + 2) := L2
  have ΨL : ∀ s, C.Lo ≤ Ψ0 s := fun s => by
    refine le_trans ?_ (Ψd' s)
    by_cases h : Cs 0 s
    · have hn : Cs C.ns s := ⟨h.1.trans (mul_le_mul_of_nonneg_right (C.W_mono (Nat.zero_le _))
        (R.ell_pos s).le), fun π => ⟨(h.2 π).1.trans (C.t_mono π (Nat.zero_le _)),
          (h.2 π).2.trans (C.t_mono π (Nat.zero_le _))⟩⟩
      simp only [h, hn, if_true, add_zero]
      refine L2'.trans (mul_le_mul (hQl s h) (pow_le_pow_left₀ (by linarith) ?_ _)
        (pow_nonneg (by linarith) _) (i3 s).le)
      linarith [(abs_le.1 (hD s 0 (Nat.zero_le _) h)).1]
    · simp only [h, if_false]
      have : (1 - τ 0) * (1 - D 0) ^ (a2 + 2) ≤ 1 :=
        mul_le_one₀ (by linarith [hτ0 0]) (pow_nonneg (by linarith) _)
          (pow_le_one₀ (by linarith) (by linarith))
      linarith [Φ0 s]
  have Ψs : SupG A (1 + C.sr) Ψ0 :=
    supG_inc (kadd _ _ _ (ksmul _ _ _ (by positivity) x7) Λs) Xm Xi Xs c20 C.hsr.1 C.hsr.2 ΨL
  have mC : ∀ dd : Dst J (V × Λ), MeasurableSet {y | Cs C.ns (dd, y)} := fun dd => by
    simp only [Cs, Sh, Set.ofPred_and, Set.ofPred_forall]
    exact (measurableSet_le measurable_const ((mell dd).const_mul _)).inter
      (MeasurableSet.iInter fun π =>
        (measurableSet_le (mP _ (hGt π) dd).abs measurable_const).inter
          (measurableSet_le (mQ _ (hGt π) dd).abs measurable_const))
  refine ⟨fun s => if Cs C.ns s then Rg S ρ cap A s else 0,
    fun s => ((1 + C.mc) ^ (a2 + 2)) ^ nused s.1 * Ψ0 s, fun dd => ?_, fun s => ?_, fun s => ?_,
    fun s => ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (mC dd) (x3 dd) measurable_const
  · dsimp only; split; exacts [(x5 s).1, le_rfl]
  · dsimp only; split; exacts [(x5 s).2.2, (x5 s).1.trans (x5 s).2.2]
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (Ψd s) (by positivity))
    by_cases h : Cs C.ns s
    · simp only [h, if_true]
      have hq := i3 s
      have e : ((1 + C.mc) ^ (a2 + 2)) ^ nused s.1 * (Q s * (Rt s / Q s) ^ (a2 + 2)) =
          Rr s ^ (a2 + 2) / Q s ^ (a2 + 2 - 1) := by
        have hp : (1 + C.mc) ^ nused s.1 ≠ 0 := by linarith [pk s]
        rw [← pow_mul, mul_comm (a2 + 2), pow_mul, show a2 + 2 - 1 = a2 + 1 from rfl]
        simp only [Rt, div_pow]
        field_simp
        ring
      rw [e]
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (x5 s).1 (x5 s).2.1 _) (by positivity)
    · simp [h]
  · exact supG_mono (supG_used (by positivity) Ψs)
      (fun s => mul_nonneg (by positivity) (Ψ00 s)) C.hσ
  · simp only [K0.uinit, pow_zero, one_mul, Ψ0, x8]
    refine le_trans ?_ C.hs0
    have m1 : (Fintype.card J : ℝ) * (((1 + C.η) * c.m2c + C.mc) * zOf nc C.ω C.eb C.tc) ≤
        n * (((1 + C.η) * c.m2c + C.mc) * zOf nc C.ω C.eb C.tc) :=
      mul_le_mul_of_nonneg_right hn' (by positivity)
    have m2 : ∑ i ∈ range C.ns, (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a2 * C.del i =
        ∑ i ∈ range C.ns, C.del i * (1 + τ (i + 1)) * D (i + 1) ^ 2 * (1 + D (i + 1)) ^ a2 :=
      sum_congr rfl fun i _ => by ring
    rw [m2] at Λi
    have m3 : Xr (init ι J (V × Λ)) ≤
        n * (((1 + C.η) ^ 2 * c.m2r + 4 * C.η * c.m2c) * zOf nc C.ω C.eb C.tc) :=
      X0.trans (mul_le_mul_of_nonneg_right hn' (by positivity))
    have m4 := mul_le_mul_of_nonneg_left m3 c20
    have m5 : (1 + D 0) ^ a2 * (χe / (C.α1 + C.α3)) * (C.α1 + C.α3) ^ 2 =
        χe * (C.α1 + C.α3) * (1 + D 0) ^ a2 := by
      have : C.α1 + C.α3 ≠ 0 := by linarith
      field_simp
    rw [m5] at Λi
    have m6 := mul_le_mul_of_nonneg_left m1 (by positivity : 0 ≤ (a2 : ℝ) + 2)
    simp only [c2] at m4 ⊢
    simp only [τ, D, hχe] at Λi m4 ⊢
    linarith
  · refine K.pmono _ _ _ _ (fun s => ?_) (le_trans ?_ C.heps)
      (K.padd _ _ _ _ (K.psmul _ _ (1 + C.η) (by linarith) pcP) xt)
    · by_cases h : Cs C.ns s
      · have h' : Sh ρ A.act W G (C.t C.ns) (C.Wc C.ns) s := h
        simp [h, h']
      · have h' : ¬ Sh ρ A.act W G (C.t C.ns) (C.Wc C.ns) s := h
        simp only [h, h', if_false]
        linarith [(x5 s).2.1, (x2 s).2]
    · refine add_le_add le_rfl (mul_le_mul_of_nonneg_right hn' ?_)
      have := sμ
      positivity

end Mldsa.LawG.Lb
