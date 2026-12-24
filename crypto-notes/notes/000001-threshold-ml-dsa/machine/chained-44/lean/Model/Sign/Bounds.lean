import Model.Sign.Shift
set_option linter.unusedSectionVars false
namespace Sig
open Lean.Grind NP
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

theorem mul_self_nonneg' (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem sumSq_nonneg (n : Nat) (a : Nat → Int) : 0 ≤ sumTo n (fun i => a i * a i) :=
  sumTo_nonneg (fun _ _ => mul_self_nonneg' _)

theorem cauchy_schwarz (n : Nat) (a b : Nat → Int) :
    sumTo n (fun i => a i * b i) * sumTo n (fun i => a i * b i)
      ≤ sumTo n (fun i => a i * a i) * sumTo n (fun i => b i * b i) := by
  have h0 : 0 ≤ sumTo n (fun i => sumTo n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))) :=
    sumTo_nonneg (fun i _ => sumSq_nonneg n (fun j => a i * b j - a j * b i))
  have h1 : ∀ i, sumTo n (fun j => (a i * b j - a j * b i) * (a i * b j - a j * b i))
      = a i * a i * sumTo n (fun j => b j * b j) - 2 * (a i * b i * sumTo n (fun j => a j * b j))
        + b i * b i * sumTo n (fun j => a j * a j) := fun i => by
    rw [← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_mul_left, ← sumTo_sub, ← sumTo_add]
    exact sumTo_congr (fun j _ => by grind)
  rw [sumTo_congr (fun i _ => h1 i), sumTo_add, sumTo_sub, sumTo_mul_left, sumTo_mul_right, sumTo_mul_right,
    sumTo_mul_right] at h0
  clear h1
  generalize sumTo n (fun i => a i * b i) = S at *
  generalize sumTo n (fun i => a i * a i) = A at *
  generalize sumTo n (fun i => b i * b i) = B at *
  rw [Int.mul_comm B A] at h0
  omega

theorem ip_self_nonneg (a : NP Int) : 0 ≤ ip a a := sumSq_nonneg 256 a.coeff

theorem reflect_normSq (t : NP Int) (k : Int) : sumTo 256 (fun i => t.f (k - i) * t.f (k - i)) = ip t t :=
  sumTo_reflect 256 (fun i => t.f i * t.f i) (fun i => by
    rw [show i + (256 : Nat) = i + 256 by omega, t.anti]; grind) k

theorem reflect_orth (t : NP Int) (k : Int) : sumTo 256 (fun i => t.f (k - i) * t.f (k + 128 - i)) = 0 := by
  have h := sumTo_reflect 256 (fun i => t.f i * t.f (i + 128)) (fun i => by
    rw [show i + (256 : Nat) = i + 256 by omega, show i + 256 + 128 = i + 128 + 256 by omega, t.anti, t.anti]
    grind) k
  rw [sumTo_congr (g := fun i => t.f (k - i) * t.f (k - i + 128)) (fun i _ => by congr 2; omega), h]
  have h2 := mul_conj_128 t
  rw [coeff, mul_f] at h2
  have h3 : sumTo 256 (fun i => t.f i * t.f (i + 128))
      = - sumTo 256 (fun i => t.f i * t.conj.f (((128 : Nat) : Int) - i)) := by
    rw [← sumTo_neg]
    exact sumTo_congr (fun i _ => by
      rw [conj_f, show -(((128 : Nat) : Int) - i) = (i + 128) - 256 by omega, t.anti']; grind)
  rw [h3, h2]; rfl

theorem bessel_pair (s t : NP Int) (k : Int) :
    (s * t).f k * (s * t).f k + (s * t).f (k + 128) * (s * t).f (k + 128) ≤ ip s s * ip t t := by
  have hcs := cauchy_schwarz 256 (fun i => s.f i)
    (fun i => (s * t).f k * t.f (k - i) + (s * t).f (k + 128) * t.f (k + 128 - i))
  have ha := mul_f s t k
  have hb := mul_f s t (k + 128)
  generalize (s * t).f k = α at *
  generalize (s * t).f (k + 128) = β at *
  have e1 : sumTo 256 (fun i => s.f i * (α * t.f (k - i) + β * t.f (k + 128 - i))) = α * α + β * β := by
    rw [sumTo_congr (g := fun i => α * (s.f i * t.f (k - i)) + β * (s.f i * t.f (k + 128 - i)))
      (fun i _ => by grind), sumTo_add, sumTo_mul_left, sumTo_mul_left, ← ha, ← hb]
  have e2 : sumTo 256 (fun i => (α * t.f (k - i) + β * t.f (k + 128 - i)) * (α * t.f (k - i) + β * t.f (k + 128 - i)))
      = (α * α + β * β) * ip t t := by
    rw [sumTo_congr (g := fun i => α * α * (t.f (k - i) * t.f (k - i))
        + 2 * α * β * (t.f (k - i) * t.f (k + 128 - i)) + β * β * (t.f (k + 128 - i) * t.f (k + 128 - i)))
      (fun i _ => by grind), sumTo_add, sumTo_add, sumTo_mul_left, sumTo_mul_left, sumTo_mul_left,
      reflect_normSq, reflect_normSq, reflect_orth]
    grind
  have e3 : sumTo 256 (fun i => s.f i * s.f i) = ip s s := rfl
  rw [e1, e2, e3] at hcs
  have hs := ip_self_nonneg s
  have ht := ip_self_nonneg t
  have hA : 0 ≤ α * α + β * β := by have := mul_self_nonneg' α; have := mul_self_nonneg' β; omega
  generalize α * α + β * β = A at *
  rcases Int.lt_or_eq_of_le hA with h | h
  · apply Int.le_of_mul_le_mul_left _ h
    rw [show A * (ip s s * ip t t) = ip s s * (A * ip t t) by grind]; exact hcs
  · rw [← h]; exact Int.mul_nonneg hs ht

theorem normSq_mul_le (s t : NP Int) : ip (s * t) (s * t) ≤ 128 * (ip s s * ip t t) := by
  have h0 := sumTo_split 128 128 (fun i => (s * t).coeff i * (s * t).coeff i)
  have h1 : sumTo 128 (fun i => (s * t).coeff i * (s * t).coeff i + (s * t).coeff (128 + i) * (s * t).coeff (128 + i))
      ≤ sumTo 128 (fun _ => ip s s * ip t t) := sumTo_le (fun i _ => by
    have := bessel_pair s t i
    rwa [show (i : Int) + 128 = ((128 + i : Nat) : Int) by omega] at this)
  rw [sumTo_add, ← h0, sumTo_const] at h1
  exact h1

theorem autocorr_normSq (n : Nat) (w : Nat → Int) (hw : ∀ i, i < n → 0 ≤ w i) (s : Nat → NP Int) :
    let G := sumTo n (fun i => C (w i) * (s i * (s i).conj))
    G.coeff 0 = sumTo n (fun i => w i * ip (s i) (s i)) ∧ ip G G ≤ 128 * (G.coeff 0 * G.coeff 0) := by
  intro G
  have h0 : G.coeff 0 = sumTo n (fun i => w i * ip (s i) (s i)) := by
    show (sumTo n _ : NP Int).f _ = _
    rw [sumTo_f]; exact sumTo_congr (fun i _ => by rw [C_mul_f, ip_eq]; rfl)
  refine ⟨h0, ?_⟩
  have h1 : ip G G = sumTo n (fun i => sumTo n (fun j => w i * w j * ip (s i * s j) (s i * s j))) := by
    rw [ip_sumTo]
    apply sumTo_congr; intro i _
    rw [ip_C_mul, ip_comm, ip_sumTo, ← sumTo_mul_left]
    apply sumTo_congr; intro j _
    rw [ip_C_mul, ip_eq, ip_eq, conj_mul, conj_mul, conj_conj,
      show s i * (s i).conj * ((s j).conj * s j) = s i * s j * ((s i).conj * (s j).conj) by grind]
    grind
  have h2 : 128 * (G.coeff 0 * G.coeff 0)
      = sumTo n (fun i => sumTo n (fun j => w i * w j * (128 * (ip (s i) (s i) * ip (s j) (s j))))) := by
    rw [h0, ← sumTo_mul_right, ← sumTo_mul_left]
    apply sumTo_congr; intro i _
    rw [← sumTo_mul_left, ← sumTo_mul_left]
    exact sumTo_congr (fun j _ => by grind)
  rw [h1, h2]
  exact sumTo_le (fun i hi => sumTo_le (fun j hj =>
    Int.mul_le_mul_of_nonneg_left (normSq_mul_le _ _) (Int.mul_nonneg (hw i hi) (hw j hj))))

theorem part_nonneg {ρ : Int} (hρ : 0 ≤ ρ) (i : Nat) : 0 ≤ part 1 ρ i := by unfold part; split <;> omega

theorem GammaP_zero (ρ : Int) (s : Nat → NP Int) :
    (GammaP ρ s).coeff 0 = sumTo 11 (fun i => part 1 ρ i * ip (s i) (s i)) := by
  rw [GammaP_eq, coeff, sumTo_f]; exact sumTo_congr (fun i _ => by rw [C_mul_f, ip_eq]; rfl)

theorem GammaP_zero_nonneg {ρ : Int} (hρ : 0 ≤ ρ) (s : Nat → NP Int) : 0 ≤ (GammaP ρ s).coeff 0 := by
  rw [GammaP_zero]
  exact sumTo_nonneg (fun i _ => Int.mul_nonneg (part_nonneg hρ i) (ip_self_nonneg _))

theorem sum127_le (ρ : Int) (hρ : 0 ≤ ρ) (s : Nat → NP Int) :
    2 * sum127 (GammaP ρ s) (GammaP ρ s) ≤ 127 * ((GammaP ρ s).coeff 0 * (GammaP ρ s).coeff 0) := by
  have h := (autocorr_normSq 11 (part 1 ρ) (fun i _ => part_nonneg hρ i) s).2
  rw [← GammaP_eq] at h
  have hs := GammaP_selfconj ρ s
  rw [ip_selfconj hs.1 hs.1, hs.2.1] at h
  unfold sum127
  omega

/-- Each coefficient of the first part has size at most b1, and of the second part at most b2. -/
def InRange (b1 b2 : Int) (s : Nat → NP Int) : Prop :=
  ∀ i, i < 11 → ∀ j, j < 256 → -part b1 b2 i ≤ (s i).coeff j ∧ (s i).coeff j ≤ part b1 b2 i

theorem sq_le_of_abs_le {a b : Int} (h : -b ≤ a ∧ a ≤ b) : a * a ≤ b * b := by
  have : 0 ≤ (b - a) * (b + a) := Int.mul_nonneg (by omega) (by omega)
  grind

theorem GammaP_zero_le {ρ b1 b2 : Int} (hρ : 0 ≤ ρ) {s : Nat → NP Int} (hs : InRange b1 b2 s) :
    (GammaP ρ s).coeff 0 ≤ 1280 * (b1 * b1) + ρ * (1536 * (b2 * b2)) := by
  rw [GammaP_zero]
  have h1 : sumTo 11 (fun i => part 1 ρ i * ip (s i) (s i))
      ≤ sumTo 11 (fun i => part 1 ρ i * (256 * (part b1 b2 i * part b1 b2 i))) := by
    apply sumTo_le; intro i hi
    apply Int.mul_le_mul_of_nonneg_left _ (part_nonneg hρ i)
    have := sumTo_le (n := 256) (f := fun j => (s i).coeff j * (s i).coeff j)
      (g := fun _ => part b1 b2 i * part b1 b2 i) (fun j hj => sq_le_of_abs_le (hs i hi j hj))
    rw [sumTo_const] at this
    exact this
  refine Int.le_trans h1 (Int.le_of_eq ?_)
  simp only [sumTo_succ, sumTo_zero, part]
  grind

/-- specs/moulin-signing.md, section 3.2: the key passes the key test if Γ'_0 ≤ cap_0 and ∑_{j=1}^{127} (Γ'_j)² ≤ cap_1. -/
def KeyTest (p : ParamSet) (ρ : Int) (s : Nat → NP Int) : Prop :=
  (GammaP ρ s).coeff 0 ≤ p.cap0 ∧ sum127 (GammaP ρ s) (GammaP ρ s) ≤ p.cap1

/-- specs/moulin-signing.md, section 6: the challenge filter of ML-DSA-65, ∑_{j=1}^{127} (cc*)²_j ≤ 1,250. The program for ML-DSA-44 filters at 930. -/
def Filter (c : NP Int) : Prop := sum127 (c * c.conj) (c * c.conj) ≤ 1250

/-- A challenge with coefficients in {-1, 0, 1} and n nonzero ones (39, or fewer when SampleInBall is cut
at 256 bytes). -/
def IsChallenge (n : Int) (c : NP Int) : Prop :=
  (∀ j, j < 256 → c.coeff j = -1 ∨ c.coeff j = 0 ∨ c.coeff j = 1) ∧
    sumTo 256 (fun j => (iv (c.coeff j ≠ 0) : Int)) = n

theorem challenge_cc0 {n : Int} {c : NP Int} (h : IsChallenge n c) : (c * c.conj).coeff 0 = n := by
  rw [← ip_eq, ← h.2]
  apply sumTo_congr; intro j hj
  rcases h.1 j hj with e | e | e <;> rw [e] <;> rfl

theorem le_isqrt {S M b : Int} (hb : 0 ≤ b) (h : S * S ≤ M) (hM : M < (b + 1) * (b + 1)) : S ≤ b := by
  apply Int.not_lt.1; intro hlt
  have := sq_le_of_abs_le (a := b + 1) (b := S) ⟨by omega, by omega⟩
  omega

theorem nu_normSq_le (p : ParamSet) (ρ b n : Int) (hρ : 0 ≤ ρ) (hg : p.g2 * p.g2 = ρ * (p.g1 * p.g1))
    (hb0 : 0 ≤ b) (hb : 1250 * p.cap1 < (b + 1) * (b + 1)) (s : Nat → NP Int) (c : NP Int)
    (hk : KeyTest p ρ s) (hc : IsChallenge n c) (hn : n ≤ 49) (hf : Filter c) :
    ipv (nu (part p.g1 p.g2) c s) (nu (part p.g1 p.g2) c s) ≤ 4 * (p.g1 * p.g1) * (49 * p.cap0 + 2 * b) := by
  rw [ipv_nu_nu, Gamma_eq_GammaP hg, challenge_cc0 hc]
  have e0 : (C (p.g1 * p.g1) * GammaP ρ s).coeff 0 = p.g1 * p.g1 * (GammaP ρ s).coeff 0 := C_mul_f _ _ _
  have e1 : sum127 (c * c.conj) (C (p.g1 * p.g1) * GammaP ρ s)
      = p.g1 * p.g1 * sum127 (c * c.conj) (GammaP ρ s) := by
    unfold sum127
    rw [← sumTo_mul_left]
    exact sumTo_congr (fun j _ => by unfold coeff; rw [C_mul_f]; grind)
  have hcs := cauchy_schwarz 127 (fun j => (c * c.conj).coeff (j + 1)) (fun j => (GammaP ρ s).coeff (j + 1))
  have hA : 0 ≤ sum127 (c * c.conj) (c * c.conj) := sumSq_nonneg _ _
  have hB : 0 ≤ sum127 (GammaP ρ s) (GammaP ρ s) := sumSq_nonneg _ _
  have hS : sum127 (c * c.conj) (GammaP ρ s) ≤ b :=
    le_isqrt hb0 (Int.le_trans hcs (Int.mul_le_mul hf hk.2 hB (by omega))) hb
  have h0 := GammaP_zero_nonneg hρ s
  have h49 : n * (GammaP ρ s).coeff 0 ≤ 49 * p.cap0 :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right hn h0) (by have := hk.1; omega)
  have hg1 := mul_self_nonneg' p.g1
  have := Int.mul_le_mul_of_nonneg_left
    (show n * (GammaP ρ s).coeff 0 + 2 * sum127 (c * c.conj) (GammaP ρ s) ≤ 49 * p.cap0 + 2 * b by omega) hg1
  rw [e0, e1]
  grind

def thetaMax (p : ParamSet) : Rat := ((p.wlo - 4 * 2 ^ 31 : Int) : Rat) / (6 * 472433829120)
def thetaCap (p : ParamSet) : Rat := ((3 * 2 ^ 42 - p.whi : Int) : Rat) / (6 * 472433829120)
def boundB (p : ParamSet) : Rat :=
  if thetaMax p / 9 ≤ thetaCap p / (168 / 10) then thetaMax p / 9 else thetaCap p / (168 / 10)
def vartheta : Rat := 1 - 1 / 16476570255361
/-- The ratio g_2²/g_1²: 16 for both sets of Table 2 of specs/moulin-signing.md, 25 and 36 for its Table 4. -/
def ratio (p : ParamSet) : Int := p.g2 * p.g2 / (p.g1 * p.g1)

theorem shift_bound (p : ParamSet) (hp : Listed p) (s : Nat → NP Int) (c : NP Int) (n : Int)
    (hk : KeyTest p (ratio p) s) (hc : IsChallenge n c) (hn : n ≤ 49) (hf : Filter c) :
    ((ipv (nu (part p.g1 p.g2) c s) (nu (part p.g1 p.g2) c s) : Int) : Rat)
        ≤ vartheta * vartheta * (boundB p * boundB p) * 472433829120 ∧
      vartheta * vartheta * (boundB p * boundB p) * 472433829120 ≤ boundB p * boundB p * 472433829120 ∧
      0 < boundB p ∧ boundB p ≤ 6273 / 100000 := by
  rcases hp with rfl | rfl | rfl | rfl
  · have := nu_normSq_le small _ 1994993 n (by decide) (by decide) (by decide) (by decide) s c hk hc hn hf
    exact ⟨Rat.le_trans (Rat.intCast_le_intCast.2 this) (by decide +kernel), by decide +kernel⟩
  · have := nu_normSq_le large _ 1994993 n (by decide) (by decide) (by decide) (by decide) s c hk hc hn hf
    exact ⟨Rat.le_trans (Rat.intCast_le_intCast.2 this) (by decide +kernel), by decide +kernel⟩
  · have := nu_normSq_le lop32 _ 1746928 n (by decide) (by decide) (by decide) (by decide) s c hk hc hn hf
    exact ⟨Rat.le_trans (Rat.intCast_le_intCast.2 this) (by decide +kernel), by decide +kernel⟩
  · have := nu_normSq_le lop128 _ 2121320 n (by decide) (by decide) (by decide) (by decide) s c hk hc hn hf
    exact ⟨Rat.le_trans (Rat.intCast_le_intCast.2 this) (by decide +kernel), by decide +kernel⟩

def gammaPrimeP (p : ParamSet) (s : Nat → NP Int) (j : Nat) : FP :=
  (Gamma (part (p.g1 : FP) (p.g2 : FP)) (fun i => toP (s i))).coeff j / ((p.g1 * p.g1 : Int) : FP)
def keyX0 (p : ParamSet) (s : Nat → NP Int) : FP := gammaPrimeP p s 0
def keyX1 (p : ParamSet) (s : Nat → NP Int) : FP :=
  sumTo 127 (fun j => gammaPrimeP p s (j + 1) * gammaPrimeP p s (j + 1))

theorem gammaPrimeP_eq (p : ParamSet) (ρ : Int) (hg : p.g2 * p.g2 = ρ * (p.g1 * p.g1))
    (h1 : ((p.g1 * p.g1 : Int) : FP) ≠ 0) (s : Nat → NP Int) (j : Nat) :
    gammaPrimeP p s j = (((GammaP ρ s).coeff j : Int) : FP) := by
  have hm := map_Gamma (S := FP) isHom_intCast (part p.g1 p.g2) s
  have hp : (fun i => ((part p.g1 p.g2 i : Int) : FP)) = part (p.g1 : FP) (p.g2 : FP) := by
    funext i; unfold part; split <;> rfl
  rw [hp] at hm
  unfold gammaPrimeP toP
  rw [← hm, Gamma_eq_GammaP hg, map_coeff, coeff, C_mul_f, Ring.intCast_mul (p.g1 * p.g1), coeff]
  generalize ((p.g1 * p.g1 : Int) : FP) = a at *
  grind

theorem key_bits (p : ParamSet) (ρ b1 b2 : Int) (hρ : 0 ≤ ρ) (hg : p.g2 * p.g2 = ρ * (p.g1 * p.g1))
    (h1 : ((p.g1 * p.g1 : Int) : FP) ≠ 0) (hr : 1280 * (b1 * b1) + ρ * (1536 * (b2 * b2)) < 𝐏)
    (hcap : 127 * (p.cap0 * p.cap0) < 2 * 𝐏) (s : Nat → NP Int) (hs : InRange b1 b2 s) :
    ((keyX0 p s).val : Int) = (GammaP ρ s).coeff 0 ∧
    ((GammaP ρ s).coeff 0 ≤ p.cap0 → ((keyX1 p s).val : Int) = sum127 (GammaP ρ s) (GammaP ρ s)) ∧
    ((((keyX0 p s).val : Int) ≤ p.cap0 ∧ ((keyX1 p s).val : Int) ≤ p.cap1) ↔ KeyTest p ρ s) := by
  have h0 := GammaP_zero_nonneg hρ s
  have hle := GammaP_zero_le hρ hs
  have e0 : ((keyX0 p s).val : Int) = (GammaP ρ s).coeff 0 := by
    rw [keyX0, gammaPrimeP_eq p ρ hg h1, ZP.val_intCast]
    exact Int.emod_eq_of_lt h0 (by omega)
  have e1 : ((keyX1 p s).val : Int) = sum127 (GammaP ρ s) (GammaP ρ s) % 𝐏 := by
    have := map_sum127 (S := FP) isHom_intCast (GammaP ρ s) (GammaP ρ s)
    rw [keyX1, sumTo_congr (fun j _ => by rw [gammaPrimeP_eq p ρ hg h1])]
    exact (congrArg (fun x : FP => (x.val : Int)) this).symm.trans (ZP.val_intCast _)
  have e2 : (GammaP ρ s).coeff 0 ≤ p.cap0 → ((keyX1 p s).val : Int) = sum127 (GammaP ρ s) (GammaP ρ s) := by
    intro hc
    have a1 := sum127_le ρ hρ s
    have a2 := sq_le_of_abs_le (a := (GammaP ρ s).coeff 0) (b := p.cap0) ⟨by omega, hc⟩
    have a3 : 0 ≤ sum127 (GammaP ρ s) (GammaP ρ s) := sumSq_nonneg _ _
    rw [e1]; exact Int.emod_eq_of_lt a3 (by omega)
  refine ⟨e0, e2, ?_⟩
  rw [e0, KeyTest]
  exact ⟨fun h => ⟨h.1, e2 h.1 ▸ h.2⟩, fun h => ⟨h.1, (e2 h.1).symm ▸ h.2⟩⟩

theorem key_values_exact_standard (s : Nat → NP Int) (hs : InRange 4 4 s) :
    sum127 (GammaP 16 s) (GammaP 16 s) < 𝐏 := by
  have a1 := sum127_le 16 (by decide) s
  have h0 := GammaP_zero_nonneg (ρ := 16) (by decide) s
  have hle := GammaP_zero_le (ρ := 16) (by decide) hs
  have a2 := sq_le_of_abs_le (a := (GammaP 16 s).coeff 0) (b := 413696) ⟨by omega, by omega⟩
  omega

theorem coeff_mul_abs_le {a s : NP Int} {A S : Int}
    (ha : ∀ j, j < 256 → -A ≤ a.coeff j ∧ a.coeff j ≤ A) (hs : ∀ j, j < 256 → -S ≤ s.coeff j ∧ s.coeff j ≤ S)
    (k : Nat) : -(256 * (A * S)) ≤ (a * s).coeff k ∧ (a * s).coeff k ≤ 256 * (A * S) := by
  have hs' : ∀ m : Int, -S ≤ s.f m ∧ s.f m ≤ S := fun m => by
    rw [← ofCoeffs_coeff s]
    have := hs (m % 256).toNat (by omega)
    simp only [ofCoeffs]; split <;> omega
  have := sumTo_abs_le (n := 256) (f := fun i => a.f i * s.f (k - i)) (b := A * S) (fun i hi => by
    have h1 := ha i hi
    have h2 := hs' (k - i)
    rw [coeff] at h1
    generalize a.f i = x at *
    generalize s.f (k - i) = y at *
    have p1 : 0 ≤ (A - x) * (S - y) := Int.mul_nonneg (by omega) (by omega)
    have p2 : 0 ≤ (A + x) * (S + y) := Int.mul_nonneg (by omega) (by omega)
    have p3 : 0 ≤ (A - x) * (S + y) := Int.mul_nonneg (by omega) (by omega)
    have p4 : 0 ≤ (A + x) * (S - y) := Int.mul_nonneg (by omega) (by omega)
    constructor <;> grind)
  exact this

def abarRow (A : Nat → Nat → NP Int) (s : Nat → NP Int) (r : Nat) : NP Int :=
  sumTo 5 (fun j => A r j * s j) + s (5 + r)

theorem abar_bound (A : Nat → Nat → NP Int) (s : Nat → NP Int) (b1 b2 : Int) (hs : InRange b1 b2 s)
    (hA : ∀ r j k, k < 256 → -4190208 ≤ (A r j).coeff k ∧ (A r j).coeff k ≤ 4190208)
    {r k : Nat} (hr : r < 6) (hk : k < 256) :
    -(1280 * 4190208 * b1 + b2) ≤ (abarRow A s r).coeff k ∧ (abarRow A s r).coeff k ≤ 1280 * 4190208 * b1 + b2 := by
  have h1 := sumTo_abs_le (n := 5) (f := fun j => (A r j * s j).f k) (b := 256 * (4190208 * b1)) (fun j hj => by
    have := hs j (by omega)
    rw [part, if_pos hj] at this
    exact coeff_mul_abs_le (hA r j) this k)
  have h2 := hs (5 + r) (by omega) k hk
  rw [part, if_neg (by omega), coeff] at h2
  rw [abarRow, coeff, add_f, sumTo_f]
  omega

end Sig
