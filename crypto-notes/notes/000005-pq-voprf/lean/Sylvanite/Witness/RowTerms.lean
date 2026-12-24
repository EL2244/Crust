import Sylvanite.Proof.Math.SuiteFacts
import Sylvanite.Proof.Math.Numbers.Table
import Sylvanite.Spec.Claims.Code
/-!
Rows of the table of bounds are terms of the theorems that they name: the distance of one
attempt, the guess of the check slots, the errors of the rounds, the rank term and the norm under the key proof's mask.
-/
open ENNReal
namespace Sylvanite.Witness.Rows
open Privacy Sample Spec.Sample Nizk Numbers Params Consts

variable {P : Params} {C : Sylvanite.Consts P} {lad : Ladder} (N : Proofs P C.hashes)

theorem gaussL {n : ℕ} (h : C.GaussFits lad n) : Close (callErr lad n)
    (Strm.law C.B fun s => toFn n (C.gaussL lad n s)) (dGaussVec (fun _ => width lad) 0) :=
  gaussL_law h ▸ gauss_close h.lad_ok h.size le_rfl

theorem gaussV {r : ℕ} (h : C.GaussFits lad (r * P.N)) : Close (callErr lad (r * P.N))
    (Strm.law C.B (C.gaussV lad r)) (gaussOn (coordV (Fin r) P.N) fun _ => width lad) := by
  have := ((gaussL h).map fun x p => x (finProdFinEquiv p)).map (coordV (Fin r) P.N).symm
  rw [dGaussVec_reindex _ (width_pos h.lad_ok), PMF.map_comp, PMF.map_comp] at this
  refine (Close.of_eq (ε := 0) (congrArg (PMF.map · _) ?_)).trans this |>.mono (zero_add _).le
  funext s i
  simp only [Consts.gaussV, elt, Function.comp, coordV, toFn, Consts.gaussL, AddEquiv.symm_mk, AddEquiv.coe_mk,
    Equiv.coe_fn_symm_mk, finProdFinEquiv_apply_val]
  congr 1; funext j; congr 1; ring

theorem gaussVs {r : ℕ} (h : C.GaussFits lad (r * P.N)) : Close (P.G * callErr lad (r * P.N))
    (piPMF fun _ : Fin P.G => Strm.law C.B (C.gaussV lad r)) (gaussOn (coeffs P (Fin r)) fun _ => width lad) := by
  have e := gaussOn_pi (κ := Fin P.G) (coordV (Fin r) P.N) (s := fun _ _ => width lad)
    fun _ _ => width_pos h.lad_ok
  have := Close.piPMF fun _ : Fin P.G => gaussV h
  rw [← e] at this
  simpa [coeffs] using this

theorem masks (h0 : C.GaussFits C.ladY0 C.J0) (h1 : C.GaussFits C.ladY1 C.J1)
    (y : N.cl.Mask → (Fin C.J0 → ℤ) × (Fin C.J1 → ℤ))
    (hy : ∀ a b, a.length = C.J0 → b.length = C.J1 → y (N.clMask a b) = (toFn _ a, toFn _ b)) :
    Close (callErr C.ladY0 C.J0 + callErr C.ladY1 C.J1) ((C.suite N).Dmask.map y)
      (idealMask (Fin C.J0) (Fin C.J1) (width C.ladY0) (width C.ladY1)) := by
  have := (gaussL h0).bind fun a => (gaussL h1).map (a, ·)
  refine (Close.of_eq (ε := 0) ?_).trans this |>.mono (zero_add _).le
  show PMF.map y (PMF.bind _ _) = _
  simp only [Strm.law, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def]
  congr 1; funext s; congr 1; funext s'
  exact hy _ _ (length_gaussL ..) (length_gaussL ..)

theorem beta (h : cosetOk C.ladβ C.κβ (P.m * P.N) = true)
    (hB : cosetWords C.ladβ (P.m * P.N) ≤ 17 * C.B) (μ : P.Blk → P.Slot → P.F) :
    Close (P.G * (P.e + 1 : ℕ) * (callErr C.ladβ (P.m * P.N) +
        (P.m * P.N : ℕ) * ENNReal.ofReal (cosetErr C.κβ (width C.ladβ) (1 / 2 ^ 128))))
      ((C.suite N).Dβ μ) (idealβ P (width C.ladβ / 2 ^ C.κβ) (P.ctr C.κβ) μ) := by
  have hN : P.m * P.N = P.m * (P.s * P.d) := congrArg _ P.hN
  rw [hN] at h hB ⊢
  simp only [cosetOk, gaussOk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hl, hn⟩, k1⟩, k2⟩, h3⟩, h4⟩ := h
  have hw := width_pos hl
  have hs : 0 < width C.ladβ / 2 ^ C.κβ := by positivity
  have hW0 : (0 : ℝ) < C.ladβ.W := by exact_mod_cast (by omega : 0 < C.ladβ.W)
  have h6 : (6 * 2 ^ C.κβ : ℝ) ≤ width C.ladβ := by
    refine le_of_sq_le_sq (le_trans ?_ (by nlinarith [(width_sq_bounds hl).1] : (2143 * C.ladβ.W : ℝ) ≤ _)) hw.le
    rw [mul_pow, ← pow_mul, mul_comm C.κβ 2, pow_mul]
    norm_num; exact_mod_cast h4
  set c : Idx P P.Col → ℝ := fun x => ((full P).T' (beta0 P μ) x : ℝ) / (full P).p with hc
  have h1 := Close.piPMF fun g : Fin P.G × P.Blk => by
    have := coset_close hl k1 (by omega) hn le_rfl h6 (fracs P (μ g.2) g.1) (centre_close μ g)
    rw [← Strm.law_take hB] at this
    exact this
  have h2 := (h1.map fun k x => k (P.betaPos x).1 (P.betaPos x).2).map
    fun n => (full P).T n + beta0 P μ
  rw [piPMF_nested P.betaPos fun x => cosetIdeal C.κβ (width C.ladβ / 2 ^ C.κβ) (c x)] at h2
  have e1 : (C.suite N).Dβ μ = (PMF.uniformOfFintype _).map (C.beta μ) := rfl
  have e2 : idealβ P (width C.ladβ / 2 ^ C.κβ) (P.ctr C.κβ) μ =
      (piPMF fun x => cosetIdeal C.κβ (width C.ladβ / 2 ^ C.κβ) (c x)).map
        fun n => (full P).T n + beta0 P μ := by
    simp only [idealβ, ctr, PMF.bind_map, Function.comp_def,
      (full P).gauss_eq_map hs _ (pi_beta0 μ), dGaussVec_eq_piPMF fun _ => hs, cosetIdeal]
    rw [← PMF.map_bind, ← piPMF_uniform, piPMF_bind (β := fun _ => ℤ) _
      fun x (i : Fin (2 ^ C.κβ)) =>
        dGauss (width C.ladβ / 2 ^ C.κβ) (1 / 2 - (i : ℕ) / 2 ^ C.κβ - c x)]
  rw [e1, e2, ← piPMF_uniform, funext (C.beta_eq μ)]
  rw [← piPMF_map, PMF.map_comp, PMF.map_comp] at h2
  refine Close.mono h2 (le_of_eq ?_)
  simp [callErr, mul_add]

/-- The distance of one attempt is the sum of the rows `smp` (twice), `smooth`, `d0` and `d1`. -/
theorem view {pc : Privacy.Consts} (hF : pc.Fits P) (hM : Matches C pc) {K : Type} [Field K] [Fintype K]
    [Algebra (ZMod P.q) K] {c : ClientCfg P K} (ok : c.Ok) (k : KeyCfg P) (h0 : c.J₀ = C.J0) (h1 : c.J₁ = C.J1)
    (hε : eps1 (√(budget C pc))⁻¹ ≤ 1) :
    (C.suite (proofs C.hashes c k)).ViewHides (ok.sim (H := C.hashes)) pc.Good
      (2 * epsSmp C + (smooth C pc + (d0 pc + d1 pc P))) := by
  obtain ⟨id, B, qb, logN, ψ, lr, lw, lβ, l0, l1, lg, κ, J0, J1, Jg, reps, pd, a1, a2, a3, a4⟩ := C
  obtain rfl : c.J₀ = J0 := h0
  obtain rfl : c.J₁ = J1 := h1
  set C : Sylvanite.Consts P :=
    ⟨id, B, qb, logN, ψ, lr, lw, lβ, l0, l1, lg, κ, c.J₀, c.J₁, Jg, reps, pd, a1, a2, a3, a4⟩
  let _ : Algebra (ZMod (C.suite (proofs C.hashes c k)).P.q) K := ‹Algebra (ZMod P.q) K›
  have h := hF.ok
  simp only [Privacy.Consts.ok, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, -⟩, -, -, -, -, -, p6, p7⟩, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, -⟩, -⟩, -⟩, -⟩ := h
  obtain ⟨q1, q2, q3, q4, q5⟩ := hM.widths.pos
  have hd' := Nat.even_iff.2 hd
  have cτ : ((pc.τ : ℚ) : ℝ) = (pc.τn : ℝ) / pc.τd := by simp [Privacy.Consts.τ]
  have hτ := hF.τ
  rw [← cτ] at hτ
  have hτ0 : (0 : ℝ) ≤ pc.τ := by rw [cτ]; positivity
  have a0 : √(pc.a1 : ℝ) ^ 2 = pc.a1 := Real.sq_sqrt (by positivity)
  have hG : ∀ w : P.PkWit, pc.Good w → KeyBounds w pc.a1 ((pc.σv + pc.σk) ^ 2) pc.Φ1
      ((pc.v + pc.u) ^ 2) := fun w hw => by
    have := keyBounds_of_K1s (σk := pc.σk) (v := pc.v) (u := pc.u) (Φ₁ := pc.Φ1) hd' hτ hw
      (by positivity) (by simpa using (Rat.cast_le (K := ℝ)).2 h1)
      (h2.imp (fun h => by exact_mod_cast h) fun h => ⟨by positivity, by exact_mod_cast h⟩)
      (by positivity) (by exact_mod_cast h3)
      (h4.imp (fun h => by rw [a0]; exact_mod_cast h) fun h => by exact_mod_cast h)
    rwa [a0] at this
  have b0 : 0 < budget C pc := by rw [budget]; positivity
  intro ck tag h w xs h₁ h₂ h₃ h₄
  refine (viewHides (S := C.suite (proofs C.hashes c k))
    (ok.projForm (S := C.suite (proofs C.hashes c k)) (C.suite (proofs C.hashes c k)).Dmask)
    ⟨gaussVs hM.blind.w, beta _ hM.blind.β hM.blind.βB, gaussVs hM.blind.r, gaussVs hM.blind.r⟩
    (masks (proofs C.hashes c k) hM.y0 hM.y1 _ fun _ _ _ _ => rfl) q1 q2 q3 q4 q5 (by positivity) hε hd' hτ hG
    (u2 := (pc.u1 ^ 2 : ℕ)) (u2' := (pc.u2 ^ 2 : ℕ)) (by positivity) (by positivity) (le_of_eq ?_)
    pc.k1 pc.k2 ck tag h w xs h₁ h₂ h₃ h₄).mono ?_
  · rw [inv_pow, Real.sq_sqrt b0.le, one_div _⁻¹, inv_inv, budget]; push_cast; ring
  rw [thm1Err, Fintype.card_fin, Fintype.card_fin, show c.J₀ = pc.J from hM.J.1, show c.J₁ = pc.J' from hM.J.2]
  refine add_le_add (le_of_eq ?_) (add_le_add (le_of_eq ?_) (add_le_add (ENNReal.ofReal_le_ofReal ?_) (le_of_eq ?_)))
  · dsimp only [Sylvanite.Consts.suite]
    simp only [epsSmp, dim, Nat.cast_mul]; ring
  · simp only [smooth, dim]; push_cast; rfl
  · erw [hF.t2]
    dsimp only [Sylvanite.Consts.suite]
    exact binTail_mono pc.J pc.k1 (by positivity) (by positivity) (by positivity) (by exact_mod_cast h6)
      (by simpa using (Rat.cast_le (K := ℝ)).2 h5) le_rfl
  · simp only [d1]; push_cast; rfl

/-- The same with a column's entries. -/
theorem view_of {pc : Privacy.Consts} {K : Type} [Field K] [Fintype K] [Algebra (ZMod P.q) K] {c : ClientCfg P K}
    {k : KeyCfg P} {i v} (h : Holds C c k pc i v) (ok : c.Ok) (h0 : c.J₀ = C.J0) (h1 : c.J₁ = C.J1) (hd : 0 < dim P)
    (hv : 0 < v.smooth) :
    (C.suite (proofs C.hashes c k)).ViewHides (ok.sim (H := C.hashes)) pc.Good
      (2 * 2 ^ (-(v.smp : ℝ) / 10) + (2 ^ (-(v.smooth : ℝ) / 10) + (2 ^ (-(v.d0 : ℝ) / 10) + 2 ^ (-(v.d1 : ℝ) / 10)))) := by
  have hε : eps1 (√(budget C pc))⁻¹ ≤ 1 := by
    have a := h.smooth.trans (ENNReal.rpow_le_one_of_one_le_of_neg (x := 2) one_le_two (by
      have : (0 : ℝ) < v.smooth := by exact_mod_cast hv
      linarith))
    have b : (1 : ℝ) ≤ dim P := by exact_mod_cast hd
    have := ENNReal.ofReal_le_one.1 a
    nlinarith [eps1_nonneg (√(budget C pc))⁻¹]
  intro ck tag t w xs a b d e
  refine (view h.fits.1 h.fits.2 ok k h0 h1 hε ck tag t w xs a b d e).mono ?_
  gcongr
  exacts [h.smp, h.smooth, h.d0, h.d1]

theorem table (s : SuiteId) : Holds s.C s.cl s.key s.column.privacy s.column.inputs s.column.shown := by
  cases s; exacts [table_P192T, table_V192, table_V192T, table_B192]

theorem view_suite (s : SuiteId) : let v := s.column.shown
    s.suite.ViewHides (s.clOk.sim (H := s.C.hashes)) s.column.privacy.Good
      (2 * 2 ^ (-(v.smp : ℝ) / 10) + (2 ^ (-(v.smooth : ℝ) / 10) + (2 ^ (-(v.d0 : ℝ) / 10) + 2 ^ (-(v.d1 : ℝ) / 10)))) :=
  view_of (table s) s.clOk (by cases s <;> rfl) (by cases s <;> rfl) (by cases s <;> decide) (by cases s <;> decide)

/-- The row `pmax` bounds the guess of the check slots. -/
theorem sel_suite (s : SuiteId) : ∀ t ∈ s.column.shown.pmax, s.suite.SelSound (2 ^ (-(t : ℝ) / 10)) := fun t ht δ a b v => by
  refine le_trans ?_ ((table s).pmax.2 t ht)
  cases s
  · exact absurd ht (Option.not_mem_none t)
  exacts [pMax_V192 δ a b v, pMax_V192T δ a b v, pMax_B192 δ a b v]

/-- The rows of the rounds are the errors of `TailA.bad_le` and `TailB.bad_le`. -/
theorem rounds (s : SuiteId) (H : Hashes s.P) (a p j) :
    (s.cl.tail H).eps a p (j + 3) = epsSum s.cl ∧ (s.key.tail H).eps a p 2 = epsBatch s.key :=
  ⟨(eps_card (cl := s.cl)).1.symm, by simp [TailB.eps, epsBatch]⟩

/-- The row `rank` is the second term of the client's error of zero knowledge. -/
theorem rank (s : SuiteId) (T) : s.cl.epsZk T = s.cl.μ * (s.cl.e * (2 ^ 256)⁻¹ + epsSum s.cl) + epsRank s.cl +
    (T + 1 : ℕ) * (((s.P.q : ℝ≥0∞) ^ s.cl.η)⁻¹ + (2 ^ Par.digestBits)⁻¹) + (T + T + 1 : ℕ) * ((s.P.q : ℝ≥0∞) ^ s.cl.nr)⁻¹ := by
  rw [(eps_card (cl := s.cl)).1, (eps_card (cl := s.cl)).2]; rfl

/-- The row `loss` is for the norm of the keys that pass the test. -/
theorem norm_le (s : SuiteId) {w : s.P.PkWit} (h : s.key.C.Test w) :
    ∑ j, KeyCfg.coefZ w j ^ 2 ≤ fTot s.column.privacy :=
  (KeyCfg.sum_coefZ_le (c := s.key) h).trans (by clear h; cases s <;> decide +kernel)

end Sylvanite.Witness.Rows
