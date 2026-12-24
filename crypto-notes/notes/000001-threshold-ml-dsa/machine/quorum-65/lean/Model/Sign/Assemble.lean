import Model.Sign.SBase
import Model.Sign.MLDSA
import Model.Sign.Fp
import Model.Sign.Nega
import Model.Sign.Pack
import Model.Sign.Encode
namespace Sig.Assemble
open Lean.Grind Sig Sig.Pack Sig.Encode
attribute [local instance] Semiring.natCast Ring.intCast
attribute [local irreducible] sumTo

/-- specs/moulin-signing.md, section 7.3, Assemble step 2, at one coefficient: h = [HighBits(Az − c t_1 2^d) ≠ w_1]. -/
def hintBit (r w1 : Int) : Bool := MLDSA.highBits 261888 r != w1

/-- The window of D = (r − w_1·2γ₂) mod± q on which UseHint returns w_1: (−2γ₂, 2γ₂], with one more value below at
w_1 = 0 and one more above at w_1 = 15, where the ranges of HighBits meet across q − 1. -/
def Window (r w1 : Int) : Prop :=
  (if w1 = 0 then -523776 else -523775) ≤ cmod (r - w1 * 523776) 𝐪 ∧
  cmod (r - w1 * 523776) 𝐪 ≤ (if w1 = 15 then 523777 else 523776)

instance (r w1 : Int) : Decidable (Window r w1) := by unfold Window; infer_instance

theorem valid : MLDSA.ValidGamma2 261888 := Or.inr (by decide)

theorem hint_exact (r w1 : Int) (hw : 0 ≤ w1 ∧ w1 < 16) :
    MLDSA.useHint 261888 (hintBit r w1) r = w1 ↔ Window r w1 := by
  have a := MLDSA.decompose_cases valid r
  have sp := MLDSA.decompose_spec valid r
  have u := MLDSA.useHint_cases 261888 (hintBit r w1) r
  have hb : hintBit r w1 = true ↔ MLDSA.highBits 261888 r ≠ w1 := by simp [hintBit]
  have hb' : hintBit r w1 = false ↔ MLDSA.highBits 261888 r = w1 := by simp [hintBit]
  rw [hb, hb'] at u
  have hD := cmod_q (r - w1 * 523776)
  unfold Window
  generalize MLDSA.useHint 261888 (hintBit r w1) r = v at *
  generalize MLDSA.highBits 261888 r = r1 at *
  generalize MLDSA.lowBits 261888 r = r0 at *
  generalize cmod (r - w1 * 523776) 𝐪 = D at *
  simp only [Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceNeg] at a sp u
  have hx : 0 ≤ r % 8380417 ∧ r % 8380417 < 8380417 := by omega
  have hD' : D = r % 8380417 - w1 * 523776 ∨ D = r % 8380417 - w1 * 523776 - 8380417 ∨
      D = r % 8380417 - w1 * 523776 + 8380417 := by omega
  obtain ⟨d1, d2, -⟩ := hD
  obtain ⟨-, s1, s2, s3, s4⟩ := sp
  generalize r % 8380417 = x at *
  clear hb hb'
  split <;> split <;> omega

theorem hint_unique (r w1 : Int) (h : Bool) (e : MLDSA.useHint 261888 h r = w1) : h = hintBit r w1 := by
  have sp := MLDSA.decompose_spec valid r
  have u := MLDSA.useHint_cases 261888 h r
  rw [e] at u
  unfold hintBit
  simp only [Int.reduceSub, Int.reduceMul, Int.reduceDiv, Int.reduceNeg] at sp u
  rcases u with ⟨rfl, u⟩ | ⟨rfl, -, u⟩ | ⟨rfl, -, u⟩
  · simp [u]
  · symm; rw [bne_iff_ne]; omega
  · symm; rw [bne_iff_ne]; omega

theorem window_of_pick (n : Nat) (a : Nat → Int) (p w r δ b : Int)
    (hp : p % 2 ^ 14 = sumTo n (fun i => rd (a i)) % 2 ^ 14) (hw : w % 𝐪 = sumTo n a % 𝐪)
    (hr : r % 𝐪 = (w + δ) % 𝐪) (hδ : -b ≤ δ ∧ δ ≤ b)
    (hb : 16384 * b + 512 * 𝐪 + n * 4190208 < 16384 * 523776 + 1024) : Window r (high p) := by
  obtain ⟨D0, h1, h2, h3⟩ := pick_distance n a p w hp hw
  have hr1 := high_range p
  have : cmod (r - high p * 523776) 𝐪 = D0 + δ := by
    have e : (r - high p * 523776) % 𝐪 = (D0 + δ) % 𝐪 := by omega
    have l : -523777 < D0 + δ ∧ D0 + δ ≤ 523776 := by omega
    unfold cmod; rw [e]; split <;> omega
  unfold Window; rw [this]; split <;> split <;> omega

/-- (Av)_i for a matrix with ℓ = 5 columns. -/
def matVec {R : Type _} [CommRing R] (A : Nat → Nat → R) (v : Nat → R) (i : Nat) : R :=
  sumTo 5 (fun l => A i l * v l)

theorem approx_identity {R : Type _} [CommRing R] (A : Nat → Nat → R) (z y o s1 : Nat → R) (c y' s2 t1 t0 : R)
    (i : Nat) (hz : ∀ l, l < 5 → z l = y l + o l + c * s1 l) (ht : matVec A s1 i + s2 = t1 * 8192 + t0) :
    matVec A z i - c * t1 * 8192 = (matVec A y i + y') + matVec A o i - (y' + c * s2) + c * t0 := by
  have e : matVec A z i = matVec A y i + matVec A o i + c * matVec A s1 i := by
    unfold matVec
    rw [← sumTo_mul_left, ← sumTo_add, ← sumTo_add]
    exact sumTo_congr (fun l hl => by rw [hz l hl]; grind)
  rw [e]; grind

abbrev Rq := NP Fq

/-- Coefficient j, in [0, q). -/
def coef (a : Rq) (j : Nat) : Int := (a.coeff j).val

/-- The class of an integer polynomial given by its coefficients. -/
def ofInts (f : Nat → Int) : Rq := NP.ofCoeffs (fun j => (f j : Fq))

/-- The class of an element of ℤ[X]/(X^256 + 1). -/
def toq (c : NP Int) : Rq := NP.map NP.isHom_intCast c

theorem coef_range (a : Rq) (j : Nat) : 0 ≤ coef a j ∧ coef a j < 𝐪 := by
  have := (a.coeff j).val_lt
  unfold coef; omega

theorem coef_add (a b : Rq) (j : Nat) : coef (a + b) j = (coef a j + coef b j) % 𝐪 := by
  have : ((a + b).coeff j).val = ((a.coeff j).val + (b.coeff j).val) % 𝐪ₙ := ZP.val_add _ _
  unfold coef; omega

theorem coef_zero (j : Nat) : coef 0 j = 0 := by
  have : (0 : Rq).coeff j = 0 := NP.zero_f _
  unfold coef; rw [this, ZP.val_zero]; rfl

theorem coef_ofInts (f : Nat → Int) {j : Nat} (hj : j < 256) : coef (ofInts f) j = f j % 𝐪 := by
  unfold coef ofInts
  rw [NP.coeff_ofCoeffs _ hj]
  exact ZP.val_intCast _

theorem ofInts_congr {f g : Nat → Int} (h : ∀ j, j < 256 → f j % 𝐪 = g j % 𝐪) : ofInts f = ofInts g :=
  NP.ext_coeff (fun j hj => by
    unfold ofInts
    rw [NP.coeff_ofCoeffs _ hj, NP.coeff_ofCoeffs _ hj]
    exact (ZP.intCast_eq_iff _ _).2 (h j hj))

theorem ofInts_coef (a : Rq) : ofInts (coef a) = a :=
  NP.ext_coeff (fun j hj => by
    unfold ofInts coef
    rw [NP.coeff_ofCoeffs _ hj]
    exact ZP.intCast_val _)

theorem ofInts_cmod (a : Rq) : ofInts (fun j => cmod (coef a j) 𝐪) = a := by
  rw [← ofInts_coef a]
  exact ofInts_congr (fun j hj => by
    rw [ofInts_coef]; have := cmod_q (coef a j); omega)

theorem norm_centred (z : Int) (h : -4190208 ≤ z ∧ z ≤ 4190208) : MLDSA.norm z = z.natAbs := by
  rw [MLDSA.norm_eq, MLDSA.modpm]; split <;> omega

theorem coef_X_pow (n j : Nat) :
    coef (NP.X ^ n) j = if ((j : Int) - n) % 512 = 0 then 1 else if ((j : Int) - n) % 512 = 256 then 𝐪 - 1 else 0 := by
  rw [NP.X_pow]
  show (((NP.delta ((j : Int) - n) : Fq)).val : Int) = _
  unfold NP.delta
  split
  · decide
  · split
    · decide
    · decide

/-- specs/moulin-signing.md, section 6: o_k = (X^{k mod 512}, X^{⌊k/512⌋}, 0, 0, 0) for k < 2^13. -/
def offset (k l : Nat) : Rq := if l = 0 then NP.X ^ (k % 512) else if l = 1 then NP.X ^ (k / 512) else 0

/-- Pick step 1: p_k = w~ + rd(X^{k mod 512} a_0) + rd(X^{⌊k/512⌋} a_1) mod 2^14, with both products reduced to [0, q)
before rounding, where a_0, a_1 are the first two columns of A.  Row i, coefficient j. -/
def pk (A : Nat → Nat → Rq) (wt : Nat → Nat → Int) (k i j : Nat) : Int :=
  (wt i j + rd (coef (NP.X ^ (k % 512) * A i 0) j) + rd (coef (NP.X ^ (k / 512) * A i 1) j)) % 2 ^ 14

/-- Step 2: score k by Σ max(0, |a mod± 1024| − 390)² over the 1,536 entries a of p_k. -/
def score (A : Nat → Nat → Rq) (wt : Nat → Nat → Int) (k : Nat) : Int :=
  sumTo 6 (fun i => sumTo 256 (fun j => scoreTerm (pk A wt k i j)))

/-- The order by score and then by k. -/
def before (sc : Nat → Int) (a b : Nat) : Bool := decide (sc a < sc b) || (sc a == sc b && decide (a ≤ b))

/-- Step 3: Sort by score and then by k, and take the first 16. -/
def candidates (A : Nat → Nat → Rq) (wt : Nat → Nat → Int) : List Nat :=
  ((List.range (2 ^ 13)).mergeSort (before (score A wt))).take 16

/-- Step 3.1. -/
def w1Of (A : Nat → Nat → Rq) (wt : Nat → Nat → Int) (k i j : Nat) : Int := high (pk A wt k i j)

/-- Step 3.3, the challenge filter: Σ_{j=1}^{127} (cc*)_j² ≤ cap_c, with the product cc* taken over the integers. -/
def Filter (c : NP Int) : Prop := sumTo 127 (fun j => ((c * c.conj).coeff (j + 1)) ^ 2) ≤ 1250

instance (c : NP Int) : Decidable (Filter c) := by unfold Filter; infer_instance

theorem matVec_offset (A : Nat → Nat → Rq) (k i : Nat) :
    matVec A (offset k) i = NP.X ^ (k % 512) * A i 0 + NP.X ^ (k / 512) * A i 1 := by
  unfold matVec
  simp only [sumTo_succ, sumTo_zero, offset]
  simp only [if_true, Nat.reduceEqDiff, if_false]
  grind

/-- Az − c t_1 2^d, for z given by integer coefficients. -/
def approx (A : Nat → Nat → Rq) (t1 : Nat → Rq) (c : Rq) (z : Nat → Nat → Int) (i : Nat) : Rq :=
  matVec A (fun l => ofInts (z l)) i - c * t1 i * 8192

/-- UseHint on the whole vector. -/
def useHints (A : Nat → Nat → Rq) (t1 : Nat → Rq) (c : Rq) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (i j : Nat) : Int := MLDSA.useHint 261888 (h i j) (coef (approx A t1 c z i) j)

/-- ‖z‖∞ < γ₁ − β. -/
def ShortZ (z : Nat → Nat → Int) : Prop := ∀ l, l < 5 → ∀ j, j < 256 → MLDSA.norm (z l j) < 524288 - 196

instance (z : Nat → Nat → Int) : Decidable (ShortZ z) := by unfold ShortZ; infer_instance

/-- Assemble step 1: z = (Σ_i z^(i) + o_k + y^pub) mod± q. -/
def zOf (zsum ypub : Nat → Rq) (k l j : Nat) : Int := cmod (coef (zsum l + offset k l + ypub l) j) 𝐪

/-- Step 2: h = [HighBits(Az − c t_1 2^d) ≠ w_1], coefficient by coefficient. -/
def hOf (A : Nat → Nat → Rq) (t1 : Nat → Rq) (c : Rq) (z w1 : Nat → Nat → Int) (i j : Nat) : Bool :=
  hintBit (coef (approx A t1 c z i) j) (w1 i j)

/-- The range test of step 3: every coefficient of z lies in (−γ₁, γ₁). -/
def InRange (z : Nat → Nat → Int) : Prop := ∀ l, l < 5 → ∀ j, j < 256 → -524288 < z l j ∧ z l j < 524288

instance (z : Nat → Nat → Int) : Decidable (InRange z) := by unfold InRange; infer_instance

theorem approx_congr (A : Nat → Nat → Rq) (t1 : Nat → Rq) (c : Rq) {z z' : Nat → Nat → Int}
    (h : ∀ l j, l < 5 → j < 256 → z l j = z' l j) (i : Nat) : approx A t1 c z i = approx A t1 c z' i := by
  unfold approx matVec
  rw [sumTo_congr (f := fun l => A i l * ofInts (z l)) (g := fun l => A i l * ofInts (z' l))
    (fun l hl => by rw [ofInts_congr (f := z l) (g := z' l) (fun j hj => by rw [h l j hl hj])])]

theorem shortZ_congr {z z' : Nat → Nat → Int} (h : ∀ l j, l < 5 → j < 256 → z l j = z' l j) :
    ShortZ z ↔ ShortZ z' :=
  ⟨fun s l hl j hj => h l j hl hj ▸ s l hl j hj, fun s l hl j hj => (h l j hl hj).symm ▸ s l hl j hj⟩

theorem zOf_centred (zsum ypub : Nat → Rq) (k l j : Nat) :
    -4190208 ≤ zOf zsum ypub k l j ∧ zOf zsum ypub k l j ≤ 4190208 :=
  ⟨(cmod_q _).1, (cmod_q _).2.1⟩

theorem inRange_of_short (zsum ypub : Nat → Rq) (k : Nat) (h : ShortZ (zOf zsum ypub k)) :
    InRange (zOf zsum ypub k) := by
  intro l hl j hj
  have a := h l hl j hj
  rw [norm_centred _ (zOf_centred zsum ypub k l j)] at a
  omega

theorem useHints_range (A : Nat → Nat → Rq) (t1 : Nat → Rq) (c : Rq) (z : Nat → Nat → Int) (h : Nat → Nat → Bool)
    (i j : Nat) : 0 ≤ useHints A t1 c z h i j ∧ useHints A t1 c z h i j < 16 :=
  MLDSA.useHint_range valid _ _

theorem coef_toq (a : NP Int) (j : Nat) : coef (toq a) j = a.coeff j % 𝐪 := ZP.val_intCast _

theorem coef_sub (a b : Rq) (j : Nat) : coef (a - b) j = (coef a j - coef b j) % 𝐪 := by
  have e := coef_add (a - b) b j
  rw [show a - b + b = a by grind] at e
  have := coef_range (a - b) j
  omega

end Sig.Assemble
