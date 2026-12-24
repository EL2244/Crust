import Sylvanite.Proof.Math.Numbers.Rows
import Sylvanite.Proof.Math.Nizk.NumCheck
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
/-! A finite check that implies the claims of a column. -/
open ENNReal
namespace Sylvanite.Numbers
open Privacy Sample Spec.Sample Math.Renyi Math.Projection Nizk

/-- Witnesses for the check. -/
structure Knobs where
  /-- `y ≤ π es²`; `r` is at most the width of the coset ladder. -/
  y : ℚ
  r : ℕ
  /-- The loss factor. -/
  c : ℚ

variable {P : Params} (C : Consts P) {K : Type} [Field K] [Algebra (ZMod P.q) K]
  (cl : ClientCfg P K) (key : KeyCfg P) (c : Privacy.Consts)

def w2 (l : Ladder) : ℚ := (l.W : ℚ) * (214308 / 100)
def budQ : ℚ := 4 ^ C.κβ / w2 C.ladβ + c.a1 / w2 C.ladR + (c.σv + c.σk) ^ 2 / w2 C.ladW
  + c.u1 ^ 2 / w2 C.ladY0 + c.u2 ^ 2 / w2 C.ladY1
def smoothN (P : Params) (y : ℚ) : ℕ := upQ (4 * dim P * (2 * (expLo y)⁻¹ * (1 + 1 / 10 ^ 8)))
def tailN (n k F s u : ℕ) : ℕ := up (rising n 1 k * rising F s k) ((2 * u) ^ k * rising 1 1 k)
def d0N : ℕ := tailN c.J c.k1 c.FM c.s2 (c.u1 ^ 2)
def d1N (P : Params) : ℕ :=
  tailN c.J' c.k2 (P.G * P.N * (c.v + c.u) ^ 2) ((c.σv + c.σk) ^ 2) (c.u2 ^ 2)
def callN (l : Ladder) (n : ℕ) : ℕ := up (n * (l.length + 1)) (2 ^ 116) +
  up ((n * (l.length + 1) + 1).fast_choose 17 * 549 ^ 17) (2 ^ (31 * 17))
def smpN (r : ℕ) : ℕ :=
  P.G * (callN C.ladW (P.m * P.N) + (P.e + 1) * callN C.ladβ (P.m * P.N)
    + 2 * callN C.ladR (P.n * P.N)) + callN C.ladY0 C.J0 + callN C.ladY1 C.J1
    + dim P * upQ (31416 / 10000 / (4 * r ^ 2) + 4 * (1 / 2 ^ 64 + 2 ^ C.κβ * (1 / 2 ^ 128)) / r
      + 1 / 2 ^ 150)
def rankN : ℕ := up (2 * cl.μ - 2) (P.q ^ cl.e)
def pMaxN : ℕ := if C.reps = 0 then 2 ^ (320 - P.nChk)
  else up ((2 ^ 64 + P.nChk) ^ P.nChk) (2 ^ (64 * P.nChk) * P.nChk.fast_choose C.reps)

structure Checks (i : Inputs) (v : Shown) (k : Knobs) : Prop where
  thr : cl.k + cl.l ≤ i.aCl ∧ key.dq ≤ i.aPk
  lad : [C.ladβ, C.ladR, C.ladW, C.ladY0, C.ladY1, C.ladG].all (·.ok) = true
  pos : 0 < c.u1 ∧ 0 < c.u2 ∧ 0 < k.r ∧ 0 ≤ k.y ∧ cl.l ≤ 2 ^ cl.logN ∧
    key.l ≤ 2 ^ key.logD ∧ C.reps ≤ P.nChk ∧ P.nChk ≤ 320
  clDeg : le2 (up ((2 ^ cl.logN).fast_choose (cl.k + cl.l + 2))
    (max 1 (i.aCl.fast_choose (cl.k + cl.l + 1)) * P.q ^ cl.η)) v.clDeg = true
  clSum : le2 (up 2 (P.q ^ cl.e)) v.clSum = true
  clQry : le2 (up (i.aCl.fast_choose cl.l) (2 ^ cl.g * (2 ^ cl.logN).fast_choose cl.l)) v.clQry = true
  epsCl : v.epsCl ≤ v.clDeg ∧ v.epsCl ≤ v.clSum ∧ v.epsCl ≤ v.clQry ∧ v.epsCl ≤ 10 * v.prj
  pkDeg : le2 (up ((2 ^ key.logD).fast_choose (key.k + key.l + 2))
    (max 1 (i.aPk.fast_choose (key.k + key.l + 1)) * P.q ^ key.η)) v.pkDeg = true
  pkBatch : le2 (up 1 (P.q ^ key.ρ)) v.pkBatch = true
  pkQry : le2 (up (i.aPk.fast_choose key.l) (2 ^ key.g * (2 ^ key.logD).fast_choose key.l))
    v.pkQry = true
  epsPk : v.epsPk ≤ v.pkDeg ∧ v.epsPk ≤ v.pkBatch ∧ v.epsPk ≤ v.pkQry ∧ v.epsPk ≤ 10 * v.prj
  rank : le2 (rankN cl) v.rank = true
  ent : 2 ^ v.entCl ≤ P.q ^ cl.nr ∧ 2 ^ v.entPk ≤ P.q ^ key.nr
  y : k.y * budQ C c ≤ 3141592 / 1000000 ∧ (expLo k.y)⁻¹ ≤ 1 / 1024
  r : (k.r : ℚ) ^ 2 ≤ w2 C.ladβ
  smooth : le2 (smoothN P k.y) v.smooth = true
  d0 : le2 (d0N c) v.d0 = true
  d1 : le2 (d1N c P) v.d1 = true
  smp : le2 (smpN C k.r) v.smp = true
  pmax : (v.pmax = none ↔ P.nChk = 0) ∧ v.pmax.all (le2 (pMaxN C)) = true
  ratio : 1000 * (2 * (P.CL * P.B + P.L * P.W)) ≤ v.ratio * (P.L * P.q)
  loss : lossOk C.Jg v.order num(level) (w2 C.ladG) (fTot c) k.c = true ∧ k.c ^ 100 ≤ 2 ^ v.loss

variable {C cl key c}

theorem w2_le {l : Ladder} (h : l.ok = true) : 0 < (w2 l : ℝ) ∧ (w2 l : ℝ) ≤ width l ^ 2 := by
  refine ⟨?_, width_sq_ge h⟩
  have : (0 : ℝ) < l.W := by exact_mod_cast W_pos (okFrom_of_ok h)
  rw [w2]; push_cast; positivity

theorem callErr_le (l : Ladder) (n : ℕ) : callErr l n ≤ un (callN l n) := by
  rw [callN, un_add]
  exact add_le_add (by
    have := div_le_up (n * (l.length + 1)) (y := 2 ^ 116) (by positivity)
    rwa [Nat.cast_pow 2, Nat.cast_ofNat] at this)
    (overflow_le' _)

theorem pMax_le (h : C.reps ≤ P.nChk) (h' : P.nChk ≤ 320) : pMax C ≤ un (pMaxN C) := by
  unfold pMax pMaxN
  split
  · rw [un, ENNReal.le_div_iff_mul_le (.inl (by simp)) (.inl (by simp)), mul_comm, ← div_eq_mul_inv,
      ENNReal.div_le_iff (by simp) (by simp)]
    push_cast
    rw [← pow_add, Nat.sub_add_cancel h']
  · rw [← Nat.choose_eq_fast_choose]
    refine le_trans (le_of_eq ?_) (div_le_up _ (Nat.mul_pos (by positivity) (Nat.choose_pos h)))
    have e : (1 + (P.nChk : ℝ≥0∞) / 2 ^ 64) = (2 ^ 64 + P.nChk) / 2 ^ 64 := by
      rw [ENNReal.add_div, ENNReal.div_self (by simp) (by simp)]
    rw [e]
    simp only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_add, div_eq_mul_inv, mul_pow,
      pow_mul]
    rw [ENNReal.mul_inv (.inl (by simp)) (.inl (by simp)), ENNReal.inv_pow (n := P.nChk), mul_assoc]

/-- `pMax` bounds the chance of each value of the chunk vector. -/
theorem selSound_pMax (N : Proofs P C.hashes) (hB : P.nChk ≤ 17 * C.B)
    (h : (C.reps = 0 ∧ P.nMain = 1) ∨ (C.reps ≠ 0 ∧ P.f = 1 ∧ P.nMain * C.reps + C.reps ≤ P.nChk))
    (hl : ∀ r, r.Prime → r ∣ P.l → 2 ^ P.f ≤ r) : (C.suite N).SelSound (pMax C) := by
  rcases h with ⟨h0, h1⟩ | ⟨h0, hf, hn⟩
  · rw [pMax, if_pos h0, Nat.cast_pow, Nat.cast_ofNat]
    exact C.selSound_single N h0 (by omega) h1 hl
  · have := C.selSound_shuffle N h0 hB hf (by omega)
    rw [min_eq_left (by omega), ← div_eq_mul_inv] at this
    rwa [pMax, if_neg h0]

/-- The sumcheck and rank errors are over the size of `K`, as in `TailA.eps` and `epsZk`. -/
theorem eps_card [Fintype K] : epsSum cl = 2 / Fintype.card K ∧
    epsRank cl = (2 * cl.μ - 2 : ℕ) / Fintype.card K := by
  rw [NumA.card_K cl.basis]; exact ⟨rfl, rfl⟩

theorem holds_of_checks {i v k} (h : Checks C cl key c i v k) (fits : c.Fits P ∧ Matches C c)
    (prj : Sound cl.J₀ v.prj P.q (P.B ^ 2) cl.T₀ ∧ Sound cl.J₁ v.prj P.q (P.W ^ 2) cl.T₁ ∧
      Sound key.J v.prj P.q key.C.B2.toNat key.T2) : Holds C cl key c i v := by
  have hq : 0 < P.q := P.primeq.out.pos
  have lad := h.lad
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at lad
  obtain ⟨lβ, lR, lW, l0, l1, lG⟩ := lad
  obtain ⟨u1, u2, r0, y0, hl, hl', hreps, hchk⟩ := h.pos
  have hb : budget C c ≤ budQ C c := by
    have a := w2_le lβ; have b := w2_le lR; have d := w2_le lW; have e := w2_le l0
    have f := w2_le l1
    rw [budget, budQ]; push_cast
    have : 1 / (width C.ladβ / 2 ^ C.κβ) ^ 2 ≤ 4 ^ C.κβ / (w2 C.ladβ : ℝ) := by
      rw [div_pow, one_div_div, ← pow_mul, mul_comm, pow_mul]
      norm_num
      gcongr
      exacts [a.1, a.2]
    gcongr
    exacts [b.1, b.2, d.1, d.2, e.1, e.2, f.1, f.2]
  have b0 : 0 < budget C c := by
    have := width_pos lβ; have := width_pos lR; have := width_pos lW; have := width_pos l0
    have := width_pos l1
    rw [budget]; positivity
  have hsm : smooth C c ≤ un (smoothN P k.y) := by
    refine ofReal_le_upQ ?_
    have := eps1_le' (η := (√(budget C c))⁻¹) (by positivity) y0 (by
      rw [inv_pow, Real.sq_sqrt b0.le, ← div_eq_mul_inv, le_div_iff₀ b0]
      have h1 : (k.y : ℝ) * budQ C c ≤ 3141592 / 1000000 := by
        simpa using (Rat.cast_le (K := ℝ)).2 h.y.1
      have y0' : (0 : ℝ) ≤ k.y := by exact_mod_cast y0
      have := Real.pi_gt_d6
      nlinarith [mul_le_mul_of_nonneg_left hb y0']) h.y.2
    rw [Rat.cast_mul (4 * dim P : ℚ)]
    gcongr
    · exact eps1_nonneg _
    · push_cast; rfl
  have hd0 : d0 c ≤ un (d0N c) := binTail_le _ _ _ _ (by positivity)
  have hd1 : d1 c P ≤ un (d1N c P) := binTail_le _ _ _ _ (by positivity)
  have hs : epsSmp C ≤ un (smpN C k.r) := by
    have hr : (k.r : ℝ) ≤ width C.ladβ := le_of_sq_le_sq
      (le_trans (by exact_mod_cast h.r) (w2_le lβ).2) (width_pos lβ).le
    simp only [smpN, un_add, un_mul, epsSmp, Nat.cast_ofNat]
    gcongr
    any_goals exact callErr_le _ _
    exact ofReal_le_upQ (cosetErr_le' _ r0 hr)
  have hr : epsRank cl ≤ un (rankN cl) := div_le_up _ (by positivity)
  obtain ⟨-, hx, hM⟩ := lossOk_spec h.loss.1 (w2_le lG).2
  exact
    { fits := fits, thr := h.thr, prj := prj, epsCl := h.epsCl, epsPk := h.epsPk, ent := h.ent, ratio := h.ratio
      clDeg := .of_un (epsDeg_le _ _ _ hq _) h.clDeg
      clSum := .of_un (div_le_up 2 (by positivity)) h.clSum
      clQry := .of_un (epsQuery_le hl _ _) h.clQry
      pkDeg := .of_un (epsDeg_le _ _ _ hq _) h.pkDeg
      pkBatch := .of_un (inv_le_up (by positivity)) h.pkBatch
      pkQry := .of_un (epsQuery_le hl' _ _) h.pkQry
      rank := .of_un hr h.rank
      smooth := .of_un hsm h.smooth
      d0 := .of_un hd0 h.d0
      d1 := .of_un hd1 h.d1
      smp := .of_un hs h.smp
      pmax := ⟨h.pmax.1, fun t ht => .of_un (pMax_le hreps hchk) (by
        have := h.pmax.2; rw [Option.mem_def.1 ht] at this; simpa using this)⟩
      loss := ⟨hx, hM.trans (by gcongr; exact ofReal_le_two_rpow h.loss.2)⟩ }

end Sylvanite.Numbers
