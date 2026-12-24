import Sylvanite.Proof.Math.Protocol.ConcreteLaws
import Sylvanite.Proof.Math.Oracle.Bets
import Sylvanite.Proof.Math.Oracle.Sim
import Sylvanite.Proof.Math.Nizk.Prob
import Sylvanite.Proof.Math.Privacy.Short
import Sylvanite.Spec.GamesObserve
/-!
The ciphertext of a dummy session is unpredictable under any key: given everything but `w`, the
compressed `v` confines `w` to a set that is small against the width of its Gaussian.
-/
open ENNReal Matrix
namespace Sylvanite
open _root_.Sylvanite.Neg Privacy Sample Spec.Sample

namespace Params
variable {P : Params}

/-- The compressed `v` part of one ciphertext, when the terms other than `w` add up to `c`. -/
noncomputable def cvOf (c : Fin P.m → P.Rq) (w : Fin P.m → P.Rz) (i : Fin P.m) :
    Fin P.N → Fin (2 ^ P.dv) := P.compressR _ (c i + P.tinv * P.red (w i))

theorem card_cell (c : Fin P.m → P.Rq) (y : Fin P.m → Fin P.N → Fin (2 ^ P.dv)) {b : ℤ}
    (hb : 2 * b < P.q) : ∃ s : Finset (Fin P.m → P.Rz),
      s.card ≤ (2 * P.compErr P.dv + 1) ^ (P.m * P.N) ∧
      ∀ w, (∀ i k, |coeff (w i) k| ≤ b) → cvOf c w = y → w ∈ s := by
  classical
  let I : Finset ℤ := Finset.Icc (-(P.compErr P.dv : ℤ)) (P.compErr P.dv)
  refine ⟨(Fintype.piFinset fun _ : Fin P.m => Fintype.piFinset fun _ : Fin P.N => I).image
    fun ε i => lift (P.tq * (P.decompressR _ (y i) - P.red (ofCoeff (ε i)) - c i)), ?_, ?_⟩
  · refine Finset.card_image_le.trans (le_of_eq ?_)
    have : I.card = 2 * P.compErr P.dv + 1 := by simp only [I, Int.card_Icc]; omega
    simp only [Fintype.card_piFinset, this, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [← pow_mul, mul_comm P.N]
  · rintro w hw rfl
    choose ε h1 h2 using fun i => decompressR_compressR P.dv (c i + P.tinv * P.red (w i))
    refine Finset.mem_image.2 ⟨fun i => coeff (ε i), ?_, ?_⟩
    · simp only [Fintype.mem_piFinset, I, Finset.mem_Icc, ← abs_le]
      exact h1
    · funext i
      have : P.tq * (P.decompressR _ (cvOf c w i) - P.red (ofCoeff (coeff (ε i))) - c i)
          = P.red (w i) := by
        rw [cvOf, h2, ofCoeff_coeff]
        linear_combination P.red (w i) * tq_mul_tinv P
      rw [this]
      exact lift_cast fun k => by have := hw i k; omega

end Params

theorem dGauss_le {s k : ℝ} (hk : 1 ≤ k) (h : 17 * k ^ 2 ≤ s ^ 2) (hs : 0 < s) (x : ℤ) :
    dGauss s 0 x ≤ (ENNReal.ofReal (4 * k))⁻¹ := by
  have h3 : 4.12 * k ≤ s := by
    refine abs_le_of_sq_le_sq' ?_ hs.le |>.2
    nlinarith
  have he := eps1_le_two_pow (η := 2) two_pos (k := 16) (by norm_num) (by norm_num)
  rw [dGauss_apply hs]
  refine (mul_le_mul' (show rho _ ≤ 1 from ?_) (ENNReal.inv_le_inv.2
    ((ENNReal.ofReal_le_ofReal ?_).trans
      (tsum_rho_one_dim (η := 2) two_pos (by nlinarith) 0).1))).trans (one_mul _).le
  · rw [rho, ENNReal.ofReal_le_one, Real.exp_le_one_iff]
    have := Real.pi_pos
    have : 0 ≤ ((x : ℝ) - 0) ^ 2 / s ^ 2 := by positivity
    nlinarith
  · nlinarith

theorem pr_mem_le {α : Type} (p : PMF α) (s : Finset α) {ε : ℝ≥0∞} (h : ∀ a, p a ≤ ε) :
    Pr p (· ∈ s) ≤ s.card * ε := by
  refine le_trans (Pr_mono _ fun a _ ha => ?_)
    (Nizk.Pr_exists_mem_le_card p s (fun b a => a = b) fun b _ => (Pr_eq_apply p b).trans_le (h b))
  exact ⟨a, ha, rfl⟩

namespace Consts
open Params
variable {P : Params} {C : Consts P} {lad : Ladder}

theorem gaussV_dom {r : ℕ} (h : C.GaussFits lad (r * P.N)) :
    Dom 2 (2 ^ 131)⁻¹ (Strm.law C.B (C.gaussV lad r))
      (gaussOn (coordV (Fin r) P.N) fun _ => width lad) := by
  have := ((gaussL_dom h).map fun x p => x (finProdFinEquiv p)).map (coordV (Fin r) P.N).symm
  rw [dGaussVec_reindex _ (width_pos h.lad_ok), PMF.map_comp, PMF.map_comp] at this
  have e : C.gaussV lad r = ((coordV (Fin r) P.N).symm ∘ fun x p => x (finProdFinEquiv p)) ∘
      fun s => toFn (r * P.N) (C.gaussL lad (r * P.N) s) := by
    funext s i
    simp only [gaussV, elt, Function.comp, coordV, toFn, gaussL, AddEquiv.symm_mk, AddEquiv.coe_mk,
      Equiv.coe_fn_symm_mk, finProdFinEquiv_apply_val]
    congr 1; funext j; congr 1; ring
  rw [e]
  refine this.mono ?_ ((overflow_le (Nat.succ_le_succ h.size)).trans (one_div _).le)
  rw [← one_add_one_eq_two]
  refine add_le_add le_rfl (ENNReal.div_le_of_le_mul ?_)
  rw [one_mul]
  exact_mod_cast h.size.trans (by norm_num)

variable (C) in
/-- The numbers: `w` does not wrap, its width is at least four compression cells, and one
ciphertext has at least 256 coefficients of `v`. -/
structure Spreads : Prop where
  fits : C.GaussFits C.ladW (P.m * P.N)
  wrap : 2 * C.ladW.bound < P.q
  wide : 17 * (2 * (P.compErr P.dv : ℤ) + 1) ^ 2 ≤ 2143 * C.ladW.W
  dim : 256 ≤ P.m * P.N
  one : 0 < P.G

theorem cell_mass {k n : ℕ} (hk : 0 < k) (hn : 256 ≤ n) :
    2 * ((k ^ n : ℕ) * (ENNReal.ofReal (4 * k))⁻¹ ^ n) ≤ (2 ^ num(digestBits) : ℝ≥0∞)⁻¹ := by
  have e : (k : ℝ≥0∞) * (ENNReal.ofReal (4 * k))⁻¹ = 4⁻¹ := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat,
      ENNReal.mul_inv (by simp) (by simp), mul_left_comm,
      ENNReal.mul_inv_cancel (by simpa using hk.ne') (by simp), mul_one]
  rw [Nat.cast_pow, ← mul_pow, e]
  refine (mul_le_mul_right (pow_le_pow_right_of_le_one' (by simp) hn) 2).trans ?_
  rw [← ENNReal.inv_pow, ← div_eq_mul_inv, ← one_div, ENNReal.div_le_iff (by simp) (by simp),
    one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp)]
  exact_mod_cast (by decide +kernel : 2 * 2 ^ num(digestBits) ≤ 4 ^ 256)

theorem Spreads.cv (h : C.Spreads) (c : Fin P.m → P.Rq)
    (Y : Finset (Fin P.m → Fin P.N → Fin (2 ^ P.dv))) :
    Pr (PMF.uniformOfFintype (Strm C.B)) (fun s => cvOf c (C.gaussV C.ladW P.m s) ∈ Y) ≤
      Y.card * (2 ^ num(digestBits))⁻¹ + (2 ^ 131)⁻¹ := by
  classical
  choose s hs hm using fun y => card_cell c y h.wrap
  have hl := h.fits.lad_ok
  refine (Pr_mono _ (F := fun t => C.gaussV C.ladW P.m t ∈ Y.biUnion s) fun t _ ht =>
    Finset.mem_biUnion.2 ⟨_, ht, hm _ _ (gaussV_abs hl t) rfl⟩).trans ?_
  refine ((Pr_map _ _ (· ∈ Y.biUnion s)).symm.trans_le (gaussV_dom h.fits _)).trans ?_
  refine add_le_add ?_ le_rfl
  set k := 2 * P.compErr P.dv + 1 with hk
  have mass : ∀ w, gaussOn (coordV (Fin P.m) P.N) (fun _ => width C.ladW) w ≤
      (ENNReal.ofReal (4 * k))⁻¹ ^ (P.m * P.N) := fun w => by
    rw [gaussOn_apply, dGaussVec_apply_prod fun _ => width_pos hl]
    refine (Finset.prod_le_pow_card _ _ _ fun i _ => dGauss_le (k := k) ?_ ?_ (width_pos hl) _).trans
      (by simp)
    · exact_mod_cast Nat.succ_pos _
    · have h1 := (width_sq_bounds hl).1
      have h2 : (17 * (2 * (P.compErr P.dv : ℝ) + 1) ^ 2) ≤ 2143 * C.ladW.W := by
        exact_mod_cast h.wide
      have h3 : (0 : ℝ) ≤ (2 * (P.compErr P.dv : ℝ) + 1) ^ 2 := by positivity
      rw [hk]; push_cast; nlinarith
  refine (mul_le_mul_right (pr_mem_le _ _ mass) 2).trans ?_
  have hc : ((Y.biUnion s).card : ℝ≥0∞) ≤ Y.card * (k ^ (P.m * P.N) : ℕ) := by
    exact_mod_cast Finset.card_biUnion_le_card_mul _ _ _ fun y _ => hs y
  refine (mul_le_mul_right (mul_le_mul_left hc _) 2).trans ?_
  rw [mul_assoc, mul_left_comm]
  exact mul_le_mul_right (cell_mass (Nat.succ_pos _) h.dim) _

end Consts

/-- Whatever answers its queries, `c` returns a value in `E` with probability at most `ε`. -/
def Comp.Rare {Q : Type} {R : Q → Type} {α : Type} (c : Comp Q R α) (E : α → Prop) (ε : ℝ≥0∞) :
    Prop := ∀ (σ : Type) (h : ∀ q, σ → PMF (R q × σ)) (s : σ), Pr (c.run h s) (fun o => E o.1) ≤ ε

namespace Comp.Rare
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β : Type} {c : Comp Q R α}
  {E : α → Prop} {F : β → Prop} {ε δ : ℝ≥0∞}

theorem of_not {a : α} (h : ¬ E a) : Rare (.pure a : Comp Q R α) E ε := fun _ _ _ => by
  simp [h, Pr]

theorem mono (h : c.Rare E ε) (e : ε ≤ δ) : c.Rare E δ := fun _ _ _ => (h _ _ _).trans e

theorem subst (h : c.Rare E ε) (g : ∀ q, Comp Q' R' (R q)) : (c.subst g).Rare E ε :=
  fun _ _ _ => by rw [run_subst]; exact h _ _ _

theorem sim {τ : Type} (h : c.Rare E ε) (g : ∀ q, τ → Comp Q' R' (R q × τ)) (t : τ) :
    (c.sim g t).Rare (fun o => E o.1) ε := fun _ _ _ => by
  rw [run_sim, Pr_map]; exact h _ _ _

theorem eval (h : c.Rare E ε) (H : ∀ q, R q) : Pr (c.eval H) E ≤ ε := by
  have := h Unit (fun q u => PMF.pure (H q, u)) ()
  rwa [eval_eq_run, Pr_map] at this

/-- Either `c` returns a value in `E`, or what follows is rare. -/
theorem bind {f : α → Comp Q R β} (h : c.Rare E ε) (hf : ∀ a, ¬ E a → (f a).Rare F δ) :
    (c >>= f).Rare F (ε + δ) := fun _ g s => by
  rw [run_bind]
  exact Pr_bind_le_add _ _ _ (fun o => E o.1) (h _ _ _) fun o ho => hf _ ho _ _ _

theorem bind_right (c : Comp Q R α) {f : α → Comp Q R β} (hf : ∀ a, (f a).Rare F δ) :
    (c >>= f).Rare F δ := fun _ g s => by
  rw [run_bind]; exact Pr_bind_le _ _ _ fun o _ => hf _ _ _ _

theorem map (h : c.Rare E ε) (f : α → β) (hf : ∀ a, F (f a) → E a) : (f <$> c).Rare F ε :=
  fun _ g s => by
    rw [run_map, Pr_map]; exact (Pr_mono _ fun o _ => hf o.1).trans (h _ _ _)

theorem coin {p : PMF α} (h : Pr p E ≤ ε) : (coin p : Comp Q R α).Rare E ε := fun _ _ _ => by
  rwa [run_coin, Pr_map]

theorem retryN {c : Comp Q R (Option α)} (h : c.Rare (fun o => ∃ a ∈ o, E a) ε) (n : ℕ) :
    (Suite.retryN c n).Rare (fun r => ∃ a ∈ r.2, E a) (n * ε) := by
  induction n with
  | zero => exact of_not (by simp)
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, add_comm _ ε, Suite.retryN]
    refine h.bind fun o ho => ?_
    cases o with
    | some a => exact of_not ho
    | none => exact ih.map _ fun _ => id

end Comp.Rare

namespace Suite
variable (S : Suite)

/-- Under any key, the ciphertext of a dummy attempt falls into a given set `Y` with probability
at most `|Y| ε + δ`. -/
def CtSpread (ε δ : ℝ≥0∞) : Prop :=
  ∀ (K : S.P.FullKey) h (Y : Finset S.P.Ct),
    Pr (S.encCoins h fun _ => none) (fun o => ∃ c ∈ o, Enc.ct c K ∈ Y) ≤ Y.card * ε + δ

variable {S} {ε δ : ℝ≥0∞}

theorem ctSpread_of_w (hw : ∀ (K : S.P.FullKey) r e β (Y : Finset S.P.Ct),
    Pr S.Dw (fun w => Params.encrypt K r e β w ∈ Y) ≤ Y.card * ε + δ) : S.CtSpread ε δ := by
  intro K h Y
  let D (w) : PMF (Option S.Enc) := (S.Dβ fun _ _ => 0).bind fun β => S.Dr.bind fun r =>
    S.De.bind fun e => S.Dmask.bind fun m => PMF.pure (some ⟨w, β, r, e, m⟩)
  refine le_trans (b := Pr (S.Dw.bind D) (fun o => ∃ c ∈ o, Enc.ct c K ∈ Y)) ?_ ?_
  · simp only [encCoins, bind, Pr_bind (p := S.Dw)]
    refine ENNReal.tsum_le_tsum fun w => mul_le_mul_right ?_ _
    split_ifs
    · simp [pure]
    · simp only [muOf, mul_zero]; exact le_rfl
  · simp only [D]
    iterate 4 rw [PMF.bind_comm S.Dw]; refine Pr_bind_le _ _ _ fun _ _ => ?_
    rename_i β _ r _ e _ m _
    refine le_trans (le_of_eq ((Pr_map _ _ _).trans ?_)) (hw K r e β Y)
    simp [Enc.ct]

theorem CtSpread.attempt (h : S.CtSpread ε δ) (ck tag hh) (Y : Finset S.P.Ct) :
    (S.dummyAttempt ck tag hh).Rare (fun o => ∃ a ∈ o, a.1.ct ∈ Y) (Y.card * ε + δ) := by
  rw [← add_zero (_ + δ)]
  refine (Comp.Rare.coin (h ck.K hh Y)).bind fun
    | none, _ => .of_not (by simp)
    | some c, hc => .bind_right _ fun
      | none => .of_not (by simp)
      | some π => by
        dsimp only; split_ifs
        · exact .of_not (by simpa using hc)
        · exact .of_not (by simp)

/-- The request of a dummy session, for any prover and any oracle. -/
theorem CtSpread.blind (h : S.CtSpread ε δ) (ck tag) (Y : Finset S.P.Ct) :
    (S.dummyBlind ck tag).Rare (fun r => ∃ a ∈ r.2, a.1.ct ∈ Y) (S.P.blindTries * (Y.card * ε + δ)) := by
  refine .bind_right _ fun r => ?_
  split
  · exact ((h.attempt ck tag _ Y).retryN _).subst _
  · exact .of_not (by simp)

end Suite

namespace Consts
open Params
variable {P : Params} {C : Consts P} (h : C.Spreads)
include h

theorem Spreads.update (K : P.FullKey) (r e β) (Y : Finset P.Ct) (w : Fin P.G → Fin P.m → P.Rz) :
    Pr (PMF.uniformOfFintype (Strm C.B)) (fun s =>
      encrypt K r e β (Function.update w ⟨0, h.one⟩ (C.gaussV C.ladW P.m s)) ∈ Y) ≤
      Y.card * (2 ^ num(digestBits))⁻¹ + (2 ^ 131)⁻¹ := by
  classical
  refine (Pr_mono _ fun s _ hs => ?_).trans ((h.cv (K.Bᵀ *ᵥ (P.red ∘ r ⟨0, h.one⟩) +
    K.V *ᵥ (P.red ∘ β ⟨0, h.one⟩)) (Y.image fun c => c.cv ⟨0, h.one⟩)).trans ?_)
  · refine Finset.mem_image.2 ⟨_, hs, ?_⟩
    funext i; simp [encrypt, cvOf]
  · gcongr; exact Finset.card_image_le

variable (N : Proofs P C.hashes)

theorem Spreads.ct : (C.suite N).CtSpread (2 ^ num(digestBits))⁻¹ (2 ^ 131)⁻¹ := by
  refine Suite.ctSpread_of_w fun K r e β Y => ?_
  have : (C.suite N).Dw = (PMF.uniformOfFintype (Fin P.G → Strm C.B)).map
      fun t γ => C.gaussV C.ladW P.m (t γ) := by
    rw [← piPMF_uniform]; exact (piPMF_map _ fun _ => C.gaussV C.ladW P.m).symm
  rw [this]
  refine (Pr_map _ _ _).trans_le (Pr_uniform_coord (ι := Fin P.G) ⟨0, h.one⟩ _ fun t => ?_)
  refine (Pr_mono _ fun s _ hs => ?_).trans
    (h.update K r e β Y fun γ => C.gaussV C.ladW P.m (t γ))
  rwa [← funext (Function.apply_update (fun _ => C.gaussV C.ladW P.m) t _ s)]

end Consts
end Sylvanite
