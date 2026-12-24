import Sylvanite.Proof.Impl.NizkPkDefs
/-! The batched constraints of one norm group, as weights on the table. -/
open Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk Math.PkCert KeyLayout
variable {P : Params} (L : KeyLayout P)

/-- The weight on `g_j` of `∑ al c * G^[c]`. -/
noncomputable def gramW (al : ℕ → ZMod P.q) (j : ℕ) : ZMod P.q :=
  if j = 0 then ∑ c ∈ range (P.N / 2), al c
  else ∑ c ∈ range (P.N / 2), al c * (L.pt c ^ j + (L.pt c)⁻¹ ^ j)

def cosW (i j : ℕ) : ZMod P.q :=
  if j = 0 then 2 ^ L.C.κ else (L.C.T (j * (2 * i + 1) % (2 * P.N)) : ZMod P.q)

/-- Number of constraints of a group. -/
def gLen (P : Params) (G : Grp) : ℕ := 2 * gl P G + 1

noncomputable def gA (x : ℕ → ZMod P.q) (j : ℕ) : ZMod P.q :=
  ∑ i ∈ range (P.N / 2), x (P.N / 2 + 1 + i) * cosW L i j - gramW L x j + if j = 0 then x (P.N / 2) else 0

def gB (P : Params) (G : Grp) (x : ℕ → ZMod P.q) : ℕ → ZMod P.q :=
  glue G.fb (fun u => 2 ^ u * x (gl P G)) fun p => 2 ^ (p % G.nb) * x (P.N / 2 + 1 + p / G.nb)

noncomputable def gQ (P : Params) (G : Grp) (x : ℕ → ZMod P.q) (c : ℕ) : ZMod P.q :=
  if G.spectral then x c else x 0 * ((P.N / 2 : ℕ) : ZMod P.q)⁻¹

def gT (P : Params) (G : Grp) (x : ℕ → ZMod P.q) : ZMod P.q :=
  x (gl P G) * G.F2 + ∑ i ∈ range (gl P G), x (P.N / 2 + 1 + i) * G.bd i

theorem sum_glue_pk {F : Type} [Field F] (n m : ℕ) (f g w : ℕ → F) :
    ∑ i ∈ range (n + m), glue n f g i * w i =
      ∑ i ∈ range n, f i * w i + ∑ i ∈ range m, g i * w (n + i) := by
  rw [sum_range_add]
  congr 1
  · exact sum_congr rfl fun i hi => by rw [glue_left _ _ (mem_range.1 hi)]
  · exact sum_congr rfl fun i _ => by rw [glue_right]

theorem sum_blocks {F : Type} [AddCommMonoid F] (a b : ℕ) (f : ℕ → ℕ → ℕ → F) :
    ∑ p ∈ range (a * b), f (p / b) (p % b) p = ∑ i ∈ range a, ∑ u ∈ range b, f i u (i * b + u) := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    refine sum_congr rfl fun u hu => ?_
    have hu := mem_range.1 hu
    rw [Nat.mul_comm a b, Nat.mul_add_div (by omega), Nat.mul_add_mod, Nat.div_eq_of_lt hu,
      Nat.mod_eq_of_lt hu, Nat.add_zero]

theorem length_grpCons {ι : Type} [Fintype ι] (G : Grp) (idx : ι → Elem P) (go bo : ℕ) :
    (L.grpCons G idx go bo).length = gLen P G := by
  unfold grpCons gLen gl
  cases G.spectral <;> simp; omega

theorem split0 {F : Type} [AddCommMonoid F] {h : ℕ} (hh : 0 < h) (f : ℕ → F) :
    ∑ j ∈ range h, f j = f 0 + ∑ j ∈ Ico 1 h, f j := by
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hh]

theorem grp_batch (hh : 0 < P.N / 2) {ι : Type} [Fintype ι] (G : Grp) (idx : ι → Elem P) (go bo : ℕ)
    (x w : ℕ → ZMod P.q) :
    (batch (L.grpCons G idx go bo) x).lin w =
      ∑ j ∈ range (gl P G), gA L x j * w (go + j) + ∑ p ∈ range (bl P G), gB P G x p * w (bo + p) ∧
    (batch (L.grpCons G idx go bo) x).quad w =
      ∑ c ∈ range (P.N / 2), gQ P G x c * ∑ a, w (posE P (eIx P (idx a)) c) ∧
    (batch (L.grpCons G idx go bo) x).rhs = gT P G x := by
  unfold grpCons gQ gT gB bl gl
  cases hs : G.spectral
  · simp only [Bool.false_eq_true, if_false, batch, zero_mul, sum_glue_pk _ _ _ _ fun p => w (bo + p)]
    refine ⟨?_, ?_, by simp⟩
    · simp [bitsAt_apply, mul_sum]; exact sum_congr rfl fun _ _ => by ring
    · simp [mul_sum, mul_assoc]
  · simp only [if_true]
    obtain ⟨a1, a2, a3⟩ := batch_append _ _ x
    rw [a1, a2, a3]
    obtain ⟨b1, b2, b3⟩ := batch_append _ [_] x
    rw [b1, b2, b3]
    clear a1 a2 a3 b1 b2 b3
    rw [(batch_range ..).1, (batch_range ..).1, (batch_range ..).2.1, (batch_range ..).2.1,
      (batch_range ..).2.2, (batch_range ..).2.2]
    simp only [batch, List.length_append, List.length_map, List.length_range, List.length_singleton,
      sum_glue_pk _ _ _ _ fun p => w (bo + p)]
    refine ⟨?_, by simp, by simp⟩
    rw [sum_blocks _ _ fun i u p => 2 ^ u * x (P.N / 2 + 1 + i) * w (bo + (G.fb + p))]
    have e1 : ∑ j ∈ range (P.N / 2), (∑ i ∈ range (P.N / 2), x (P.N / 2 + 1 + i) * cosW L i j) * w (go + j) =
        ∑ i ∈ range (P.N / 2), x (P.N / 2 + 1 + i) * (2 ^ L.C.κ * w go +
          ∑ j ∈ Ico 1 (P.N / 2), (L.C.T (j * (2 * i + 1) % (2 * P.N)) : ZMod P.q) * w (go + j)) := by
      simp only [sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [split0 hh, mul_add, mul_sum]
      congr 1
      · simp [cosW, mul_assoc]
      · exact sum_congr rfl fun j hj => by
          rw [cosW, if_neg (by have := (mem_Ico.1 hj).1; omega), mul_assoc]
    have e2 : ∑ j ∈ range (P.N / 2), gramW L x j * w (go + j) = ∑ c ∈ range (P.N / 2), x c * (w go +
        ∑ j ∈ Ico 1 (P.N / 2), (L.pt c ^ j + (L.pt c)⁻¹ ^ j) * w (go + j)) := by
      rw [split0 hh]
      simp only [mul_add (x _), sum_add_distrib, mul_sum]
      congr 1
      · simp [gramW, sum_mul]
      · rw [sum_comm]
        exact sum_congr rfl fun j hj => by
          rw [gramW, if_neg (by have := (mem_Ico.1 hj).1; omega), sum_mul]
          exact sum_congr rfl fun _ _ => mul_assoc ..
    have e3 : ∑ j ∈ range (P.N / 2), (if j = 0 then x (P.N / 2) else 0) * w (go + j) = x (P.N / 2) * w go := by
      simp [hh]
    simp only [gA, add_mul (_ - _), sub_mul, sum_add_distrib, sum_sub_distrib, e1, e2, e3]
    simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.neg_apply,
      LinearMap.proj_apply, LinearMap.zero_apply, smul_eq_mul, bitsAt_apply, mul_neg, sum_neg_distrib,
      add_zero, mul_add (x _) (_ + _) (∑ _ ∈ range _, _), sum_add_distrib]
    have e4 : x (P.N / 2) * ∑ u ∈ range G.fb, 2 ^ u * w (bo + u) =
        ∑ u ∈ range G.fb, 2 ^ u * x (P.N / 2) * w (bo + u) := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    have e5 : ∑ i ∈ range (P.N / 2), x (P.N / 2 + 1 + i) * ∑ u ∈ range G.nb, 2 ^ u * w (bo + G.fb + i * G.nb + u) =
        ∑ i ∈ range (P.N / 2), ∑ u ∈ range G.nb, 2 ^ u * x (P.N / 2 + 1 + i) * w (bo + (G.fb + (i * G.nb + u))) :=
      sum_congr rfl fun i _ => by
        rw [mul_sum]; exact sum_congr rfl fun u _ => by simp only [add_assoc]; ring
    rw [← e4, ← e5]
    ring

/-- The coefficients of the polynomial with values `b`. -/
noncomputable def invC (b : ℕ → ZMod P.q) (j : ℕ) : ZMod P.q :=
  ∑ c ∈ range P.N, (P.N : ZMod P.q)⁻¹ * (L.pt c)⁻¹ ^ j * b c

theorem invC_eval (ok : L.Ok) (b : ℕ → ZMod P.q) {i : ℕ} (hi : i < P.N) :
    b i = ∑ j ∈ range P.N, invC L b j * L.pt i ^ j := by
  have := hat_coef ok (fun p => b (perm P.N p)) 0 hi
  simp only [posE, zero_mul, zero_add, perm_perm ok.even hi] at this
  rw [← this, sum_range]
  refine (Math.PkCert.evalAt_ofCoeff ..).trans (sum_congr rfl fun j _ => ?_)
  simp only [RingHom.id_apply, coef, invC, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.proj_apply, smul_eq_mul, posE, zero_mul, zero_add]
  congr 1
  exact sum_congr rfl fun c hc => by rw [perm_perm ok.even (mem_range.1 hc)]

theorem pt_rev (ok : L.Ok) {c : ℕ} (hc : c < P.N) : (L.pt (P.N - 1 - c))⁻¹ = L.pt c := by
  have h1 := Math.PkCert.brv_rev L.C.logN (ok.pow ▸ hc)
  have h2 := slot_mul_rev L.hψ (ok.pow ▸ Math.PkCert.brv_lt L.C.logN c)
  rw [← ok.pow] at h1
  unfold KeyLayout.pt nttPoint
  rw [h1]
  exact (eq_inv_of_mul_eq_one_left h2).symm

theorem invC_sym (ok : L.Ok) (hN : (P.N : ZMod P.q) ≠ 0) (al : ℕ → ZMod P.q) (j : ℕ) :
    (P.N : ZMod P.q) * invC L (glue (P.N / 2) al fun i => al (P.N / 2 - 1 - i)) j =
      ∑ c ∈ range (P.N / 2), al c * (L.pt c ^ j + (L.pt c)⁻¹ ^ j) := by
  have he := ok.even
  have e : P.N = P.N / 2 + P.N / 2 := by omega
  rw [invC, mul_sum]
  simp only [mul_assoc, mul_inv_cancel_left₀ hN, mul_comm (_ ^ j)]
  conv_lhs => rw [show range P.N = range (P.N / 2 + P.N / 2) from by rw [← e]]
  rw [sum_glue_pk, ← sum_range_reflect (fun i => al (P.N / 2 - 1 - i) * _), ← sum_add_distrib]
  refine sum_congr rfl fun c hc => ?_
  have hc := mem_range.1 hc
  rw [show P.N / 2 - 1 - (P.N / 2 - 1 - c) = c by omega,
    show P.N / 2 + (P.N / 2 - 1 - c) = P.N - 1 - c by omega, pt_rev L ok (by omega)]
  ring

end Sylvanite.Impl
