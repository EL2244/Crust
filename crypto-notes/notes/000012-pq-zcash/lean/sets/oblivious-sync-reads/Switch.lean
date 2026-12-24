import BalancedTreeRelease
import Gadget
/-! Theorem 1(a) with the digits and roundings of the page defined, and its use in Theorem 2(a). -/
namespace Switch
open Matrix TagTreeLabels Finset BalancedTreeRelease

/-- the integer nearest to a*x/b -/
def near (a b x : ℤ) : ℤ := (2 * a * x + b) / (2 * b)

/-- `near a b x` is within 1/2 of a*x/b -/
theorem near_spec {a b x : ℤ} (hb : 0 < b) : 2 * |b * near a b x - a * x| ≤ b := by
  unfold near
  have h1 : (2 * b) * ((2 * a * x + b) / (2 * b)) + (2 * a * x + b) % (2 * b) = 2 * a * x + b := by
    exact Int.mul_ediv_add_emod _ _
  have h2 := Int.emod_nonneg (2 * a * x + b) (show (2 * b) ≠ 0 by omega)
  have h3 := Int.emod_lt_of_pos (2 * a * x + b) (show 0 < 2 * b by omega)
  generalize (2 * a * x + b) / (2 * b) = n at h1 ⊢
  generalize (2 * a * x + b) % (2 * b) = r at h1 h2 h3
  rcases abs_cases (b * n - a * x) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

variable {v w : Type}

/-- the binary digits of the values of a row over Z_Q -/
def bits {Q : ℕ} (L : ℕ) (ξ : v → ZMod Q) (p : v × Fin L) : ℤ :=
  (((ξ p.1).val / 2 ^ (p.2 : ℕ) % 2 : ℕ) : ℤ)

/-- the rows 2^i P_j mod Q -/
def Pow (Q L : ℕ) (P : Matrix v w ℤ) : Matrix (v × Fin L) w ℤ :=
  fun p x => ((((2 ^ (p.2 : ℕ) * P p.1 x : ℤ) : ZMod Q).val : ℕ) : ℤ)

/-- the binary digits of rnd Pow(P) mod q -/
def Pi (Q q L lq : ℕ) (P : Matrix v w ℤ) : Matrix ((v × Fin L) × Fin lq) w ℤ :=
  fun p x => ((((near q Q (Pow Q L P p.1 x) : ℤ) : ZMod q).val / 2 ^ (p.2 : ℕ) % 2 : ℕ) : ℤ)

/-- the gadget row of powers of two -/
def gq {lq : ℕ} (i : Fin lq) : ℤ := 2 ^ (i : ℕ)

/-- a binary digit has absolute value at most 1 -/
theorem digit_le (k i : ℕ) : |((k / 2 ^ i % 2 : ℕ) : ℤ)| ≤ 1 := by
  generalize k / 2 ^ i = n
  rw [abs_le]; constructor <;> omega

/-- bits(ξ) Pow(P) = ξ P mod Q -/
theorem bits_pow {Q L : ℕ} [NeZero Q] [Fintype v] (hL : Q ≤ 2 ^ L) (ξ : v → ZMod Q)
    (P : Matrix v w ℤ) (x : w) :
    ((∑ i, bits L ξ i * Pow Q L P i x : ℤ) : ZMod Q) = ∑ j, ξ j * (P j x : ZMod Q) := by
  rw [Int.cast_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hs := KeyEquation.bitsum (ξ j).val L
  rw [Nat.mod_eq_of_lt ((ZMod.val_lt (ξ j)).trans_le hL)] at hs
  have h2 : ((∑ l : Fin L, 2 ^ (l : ℕ) * ((ξ j).val / 2 ^ (l : ℕ) % 2) : ℕ) : ZMod Q)
      * (P j x : ZMod Q) = ξ j * (P j x : ZMod Q) := by
    rw [hs, ZMod.natCast_zmod_val]
  refine Eq.trans ?_ h2
  rw [Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [bits, Pow, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  push_cast
  try ring

/-- the binary digits of t, weighted by powers of two, sum to t in Z_q -/
theorem digits_sum {q lq : ℕ} [NeZero q] (hq : q = 2 ^ lq) (t : ZMod q) :
    ∑ l : Fin lq, ((2 ^ (l : ℕ) : ℤ) : ZMod q) * (((t.val / 2 ^ (l : ℕ) % 2 : ℕ) : ℤ) : ZMod q) = t := by
  have hs := KeyEquation.bitsum t.val lq
  rw [Nat.mod_eq_of_lt ((ZMod.val_lt t).trans_eq hq)] at hs
  have h2 : ((∑ l : Fin lq, 2 ^ (l : ℕ) * (t.val / 2 ^ (l : ℕ) % 2) : ℕ) : ZMod q) = t := by
    rw [hs, ZMod.natCast_zmod_val]
  refine Eq.trans ?_ h2
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  generalize t.val / 2 ^ (l : ℕ) % 2 = d
  push_cast
  try ring

/-- Theorem 1(a): if Check passes, Eval = [C Π_a]_s - μY with noise (bk+1)Ω+2. -/
theorem switch_correct {Q q L lq : ℕ} [NeZero Q] (hL : Q ≤ 2 ^ L) (hq : q = 2 ^ lq) (hlq : 1 ≤ lq)
    {K ν a m : Type} [Fintype K] [Fintype ν] [Fintype v] [Fintype a] [Fintype m]
    {M : Matrix K v (ZMod Q)} {P : Matrix v w ℤ} {B : Matrix K m (ZMod Q)} {Z : Matrix K a (ZMod Q)}
    {H : Matrix a w ℤ} {Y : Matrix m w ℤ} {h γ bz bk : ℤ}
    (hck : M * up (R := ZMod Q) P - B * up (R := ZMod Q) Y = Z * up (R := ZMod Q) H)
    (hH : Col H h) (hY : Col Y γ)
    {r : K → ZMod Q} {z : a → ZMod Q} {y : m → ZMod Q} (hz : Enc r Z z bz) (hy : Enc r B y bz)
    (hbz : 0 ≤ bz) (μ : m → ℤ) {s : ν → ZMod q} {C : Matrix ν ((v × Fin L) × Fin lq) (ZMod q)}
    {c : (v × Fin L) × Fin lq → ZMod q} (hc : Enc s C c bk) (hbk : 0 ≤ bk)
    (hr : q * (bz * h + (bz + 1) * γ) ≤ Q) :
    let ks := c + fun i => (bits L (r ᵥ* M) i.1 * gq i.2 : ZMod q)
    let ρ : w → ℤ := fun x =>
      near q Q (((z ᵥ* up H + (y + fun i => (near Q q (μ i) : ZMod Q)) ᵥ* up Y) x).val)
    Enc s (C * up (R := ZMod q) (Pi Q q L lq P))
      (ks ᵥ* up (R := ZMod q) (Pi Q q L lq P) - (fun x => (ρ x : ZMod q))
        + (fun i => (μ i : ZMod q)) ᵥ* up (R := ZMod q) Y)
      ((bk + 1) * (Fintype.card v * L * lq) + 2) := by
  intro ks ρ
  haveI : NeZero q := ⟨by rw [hq]; positivity⟩
  have hQ : (0:ℤ) < Q := by exact_mod_cast NeZero.pos Q
  have hq0 : (0:ℤ) < q := by exact_mod_cast NeZero.pos q
  have hW : bk * ((Fintype.card v : ℤ) * L * lq) + (Fintype.card (v × Fin L) : ℤ) + 2
      ≤ (bk + 1) * (Fintype.card v * L * lq) + 2 := by
    have e1 : (Fintype.card (v × Fin L) : ℤ) = Fintype.card v * L := by simp [Fintype.card_prod]
    rw [e1]
    have h1 : (1:ℤ) ≤ lq := by exact_mod_cast hlq
    have h2 : (0:ℤ) ≤ Fintype.card v * L := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 h2]
  have hbits : ∀ x, (r ᵥ* (M * up (R := ZMod Q) P)) x
      = ((∑ i, bits L (r ᵥ* M) i * Pow Q L P i x : ℤ) : ZMod Q) := by
    intro x
    rw [bits_pow hL, ← vecMul_vecMul]
    rfl
  have hPcol : Col (Pi Q q L lq P) ((Fintype.card v : ℤ) * L * lq) := fun x => by
    calc ∑ i, |Pi Q q L lq P i x| ≤ ∑ _i : (v × Fin L) × Fin lq, (1:ℤ) :=
          Finset.sum_le_sum fun i _ => by
            exact digit_le _ _
      _ = (Fintype.card v : ℤ) * L * lq := by simp [Fintype.card_prod]
  have hPi : ∀ i x, ∑ j, ((gq j : ℤ) : ZMod q) * ((Pi Q q L lq P (i, j) x : ℤ) : ZMod q)
      = ((near q Q (Pow Q L P i x) : ℤ) : ZMod q) := by
    intro i x
    simp only [gq, Pi]; exact digits_sum hq _
  have hb : ∀ i, |bits L (r ᵥ* M) i| ≤ 1 := fun i => by
    exact digit_le _ _
  exact (cs_vec (NeZero.pos q) (fun i => near Q q (μ i)) μ hck hH hY hz hy hbz hbz hbk
    (fun i => near_spec hq0) (bits L (r ᵥ* M)) hb (Pow Q L P)
    (fun i x => near q Q (Pow Q L P i x)) hbits (fun i x => near_spec hQ) gq hPcol hPi hc ρ
    (fun x => near_spec hQ) hr).mono hW

#print axioms near_spec
#print axioms bits_pow
#print axioms digits_sum
#print axioms switch_correct

/-- The hypothesis hv of `release` follows from the conclusion of `switch_correct`, with μ = tᵀG and Y = G⁻¹(O Zt), where Y has column norm at most γ. -/
theorem eval_for_release {q : ℕ} [NeZero q] {ν m : Type} [Fintype ν] [Fintype m]
    (k : Pub (ZMod q) ν m) (t : ν → ZMod q) (O : Matrix ν m (ZMod q)) (Zt : Matrix m m ℤ)
    {s : ν → ZMod q} {X : Matrix ν m (ZMod q)} {ev : m → ZMod q} {nu : ℤ}
    (h : Enc s X (ev + (fun i => ((((t ᵥ* k.G) i).val : ℤ) : ZMod q))
      ᵥ* up (R := ZMod q) (k.gi (O * up (R := ZMod q) Zt))) nu) :
    Enc s X (ev + t ᵥ* (O * up (R := ZMod q) Zt)) nu ∧ Col (k.gi (O * up (R := ZMod q) Zt)) k.γ := by
  have e1 : (fun i => ((((t ᵥ* k.G) i).val : ℤ) : ZMod q)) = t ᵥ* k.G := by
    funext i
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
  have e2 : t ᵥ* k.G ᵥ* up (R := ZMod q) (k.gi (O * up (R := ZMod q) Zt))
      = t ᵥ* (O * up (R := ZMod q) Zt) := by
    rw [vecMul_vecMul, k.hg]
  refine ⟨?_, k.hc _⟩
  rw [e1, e2] at h
  exact h

/-- The public data of the tree with the binary gadget, for any leaves and pads. -/
def gadgetPub (q L : ℕ) (hq : 2 ≤ q) (hqL : q ≤ 2 ^ L) (hL : 0 < L) {K : Type} [Fintype K]
    [DecidableEq K] [Nonempty K] (P0 : ℕ → Matrix K (K × Fin L) (ZMod q))
    (Xl : ℕ → ℕ → ℕ → Matrix K (K × Fin L) (ZMod q)) : Pub (ZMod q) K (K × Fin L) where
  G := KeyEquation.gG q L K
  gi := KeyEquation.gdec q L
  γ := Fintype.card (K × Fin L)
  P0 := P0
  Xl := Xl
  hg := fun X => KeyEquation.gG_mul hq hqL X
  hc := fun X => KeyEquation.gdec_col X
  h1 := by
    haveI : Nonempty (Fin L) := ⟨⟨0, hL⟩⟩
    have h := Fintype.card_pos (α := K × Fin L)
    omega

/-- Theorem 1(a) at a pad: Eval, run with μ = t G and Y = G⁻¹(O Zt), gives the sample that
`BalancedTreeRelease.release` asks for. -/
theorem switch_for_release {Q q L lq : ℕ} [NeZero Q] (hL : Q ≤ 2 ^ L) (hq : q = 2 ^ lq) (hlq : 1 ≤ lq)
    {K ν a m : Type} [Fintype K] [Fintype ν] [Fintype v] [Fintype a] [Fintype m]
    (k : Pub (ZMod q) ν m) (t : ν → ZMod q) (O : Matrix ν m (ZMod q)) (Zt : Matrix m m ℤ)
    {M : Matrix K v (ZMod Q)} {P : Matrix v m ℤ} {B : Matrix K m (ZMod Q)} {Z : Matrix K a (ZMod Q)}
    {H : Matrix a m ℤ} {h bz bk : ℤ}
    (hck : M * up (R := ZMod Q) P - B * up (R := ZMod Q) (k.gi (O * up (R := ZMod q) Zt))
      = Z * up (R := ZMod Q) H)
    (hH : Col H h) {r : K → ZMod Q} {z : a → ZMod Q} {y : m → ZMod Q} (hz : Enc r Z z bz)
    (hy : Enc r B y bz) (hbz : 0 ≤ bz) {s : ν → ZMod q}
    {C : Matrix ν ((v × Fin L) × Fin lq) (ZMod q)} {c : (v × Fin L) × Fin lq → ZMod q}
    (hc : Enc s C c bk) (hbk : 0 ≤ bk) (hr : q * (bz * h + (bz + 1) * k.γ) ≤ Q) :
    let ks := c + fun i => (bits L (r ᵥ* M) i.1 * gq i.2 : ZMod q)
    let ρ : m → ℤ := fun x => near q Q (((z ᵥ* up H +
      (y + fun i => (near Q q (((t ᵥ* k.G) i).val : ℤ) : ZMod Q)) ᵥ*
        up (k.gi (O * up (R := ZMod q) Zt))) x).val)
    Enc s (C * up (R := ZMod q) (Pi Q q L lq P))
      ((ks ᵥ* up (R := ZMod q) (Pi Q q L lq P) - fun x => (ρ x : ZMod q))
        + t ᵥ* (O * up (R := ZMod q) Zt))
      ((bk + 1) * (Fintype.card v * L * lq) + 2) := by
  intro ks ρ
  haveI : NeZero q := ⟨by rw [hq]; positivity⟩
  have hsc := switch_correct (P := P) hL hq hlq hck hH (k.hc _) hz hy hbz
    (fun i => (((t ᵥ* k.G) i).val : ℤ)) hc hbk hr
  exact (eval_for_release k t O Zt hsc).1

end Switch

#print axioms Switch.eval_for_release
#print axioms Switch.switch_for_release
