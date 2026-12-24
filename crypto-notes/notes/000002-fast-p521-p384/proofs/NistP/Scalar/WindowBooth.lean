import NistP.Scalar.RecodeBooth
import NistP.Spec.P384
import NistP.Spec.P521

/-!
# Window methods with Booth digits

Digits and leading prefixes can be zero, so the addition has to deal with infinity by selection.
Apart from that, only the last addition can be exceptional, and for one scalar at most.
The condition for such a scalar to exist (for `w ≥ 2`: bit `w - 1` of `n` is clear) is proved in a comment
of BoringSSL and AWS-LC (`crypto/fipsmodule/ec/util.cc.inc` and `util.c`, "doubling case"), and s2n-bignum's
`p521_jscalarmul` names the scalar `n - 18` of P-521, which it excludes by a conditional negation.
`Curve.jacBooth384` in `WindowInstance` puts formulas into the loop.
-/
set_option exponentiation.threshold 600

namespace NistP

/-- An operand is zero as an integer (which code can tell from the scalar), or the addition is not
exceptional. -/
def MaskOkZ (n : ℕ) (a d : ℤ) : Prop := a = 0 ∨ d = 0 ∨ AddOkZ n a d

/-- An operand is the point at infinity, or the addition is not exceptional. -/
def MaskOk {G : Type*} [AddCommGroup G] (A T : G) : Prop := A = 0 ∨ T = 0 ∨ AddOk A T

theorem MaskOkZ.smul {G : Type*} [AddCommGroup G] {P : G} {n : ℕ} (hP : addOrderOf P = n) {a d : ℤ}
    (h : MaskOkZ n a d) : MaskOk (a • P) (d • P) := by
  rcases h with rfl | rfl | h
  · exact .inl (zero_smul _ _)
  · exact .inr (.inl (zero_smul _ _))
  · exact .inr (.inr ((addOkZ_iff hP _ _).1 h))

variable {n K p w : ℕ}

private theorem facts (K p : ℕ) (hw : 1 ≤ w) (hA : boothPrefix K (p + w) ≠ 0) :
    ∃ t : ℤ, 2 ^ w = 2 * t ∧ 2 ^ (w - 1) = t ∧ 0 < t ∧ -t ≤ boothDigit K p w ∧ boothDigit K p w ≤ t ∧
      2 * t ≤ 2 ^ w * (boothPrefix K (p + w) : ℤ) := by
  have h := abs_le.1 (boothDigit_abs_le K p hw)
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
  refine ⟨2 ^ v, pow_succ' _ _, rfl, by positivity, h.1, h.2, ?_⟩
  have : (1 : ℤ) ≤ boothPrefix K (p + (v + 1)) := by exact_mod_cast Nat.pos_of_ne_zero hA
  rw [← pow_succ']
  exact le_mul_of_one_le_right (by positivity) this

/-- STATUS: Booth windows, while the digits so far stay below `n - 2 ^ (w + 1)`: the addition is
exceptional only if the accumulator or the digit is zero as an integer. -/
theorem booth_small (hw : 1 ≤ w) (h : K >>> p + 2 ^ (w + 1) < n) :
    MaskOkZ n (2 ^ w * boothPrefix K (p + w)) (boothDigit K p w) := by
  by_cases hA : boothPrefix K (p + w) = 0
  · exact .inl (by simp [hA])
  by_cases hd : boothDigit K p w = 0
  · exact .inr (.inl hd)
  obtain ⟨t, e, -, ht, h1, h2, h3⟩ := facts K p hw hA
  have hs := boothPrefix_step K p w
  have hl : (boothPrefix K p : ℤ) ≤ (K >>> p : ℕ) + 1 := by exact_mod_cast boothPrefix_le K p
  have h' : ((K >>> p : ℕ) : ℤ) + 2 ^ w * 2 < n := by rw [← pow_succ]; exact_mod_cast h
  rw [e] at h'
  refine .inr (.inr (addOkZ_of_small (by omega) hd (by omega) (by omega) ?_))
  have : |boothDigit K p w| ≤ t := abs_le.2 ⟨h1, h2⟩
  rw [abs_of_nonneg (by omega)]
  omega

/-- A nonzero prefix stays nonzero. -/
theorem boothPrefix_ne_zero (hw : 1 ≤ w) (hA : boothPrefix K (p + w) ≠ 0) : boothPrefix K p ≠ 0 := by
  obtain ⟨t, -, -, ht, h1, -, h3⟩ := facts K p hw hA
  have hs := boothPrefix_step K p w
  omega

/-- Whether there is a scalar below `n` whose last addition is a doubling. -/
def boothHasBad (n w : ℕ) : Bool := n % 2 ^ w ≤ 2 ^ (w - 1)

theorem booth_diff_iff (hw : 1 ≤ w) (hK : K < n) (h : 2 ^ w < n) :
    (K : ℤ) - 2 * boothDigit K 0 w = n ↔ n % 2 ^ w ≠ 0 ∧ boothHasBad n w = true ∧ K = boothBad n w := by
  have hs := boothPrefix_step K 0 w
  have h1 := (abs_le.1 (boothDigit_abs_le K 0 hw)).1
  have h2 := boothDigit_zero_lt K hw
  rw [boothPrefix_zero] at hs
  have hr := Nat.mod_lt n (show 2 ^ w > 0 by positivity)
  have hn := Nat.div_add_mod n (2 ^ w)
  have hq : 1 ≤ n / 2 ^ w := (Nat.one_le_div_iff (by positivity)).2 h.le
  simp only [boothHasBad, boothBad, decide_eq_true_eq]
  obtain ⟨v, rfl⟩ := Nat.exists_eq_add_of_le' hw
  rw [Nat.add_sub_cancel] at *
  generalize boothPrefix K (0 + (v + 1)) = A at *
  generalize boothDigit K 0 (v + 1) = d at *
  generalize n % 2 ^ (v + 1) = r at *
  generalize n / 2 ^ (v + 1) = q at *
  have e : (2 : ℤ) ^ v = ((2 ^ v : ℕ) : ℤ) := by push_cast; rfl
  rw [pow_succ] at *
  rw [e] at hs h1 h2
  clear e
  have ht : 0 < 2 ^ v := by positivity
  generalize 2 ^ v = t at *
  have hn' : (t : ℤ) * 2 * q + r = n := by exact_mod_cast hn
  have small : ∀ c : ℤ, -(t * 2 : ℤ) < t * 2 * c → t * 2 * c < (t * 2 : ℤ) → c = 0 := by
    intro c a b
    have : (0 : ℤ) < t * 2 := by omega
    have h1 : c < 1 := by nlinarith
    have h2 : -1 < c := by nlinarith
    omega
  constructor
  · intro hd
    have e1 : (t : ℤ) * 2 * (A - q) = d + r := by linarith
    have := small (A - q) (by omega) (by omega)
    rw [this] at e1
    omega
  · rintro ⟨h0, hr', hb⟩
    have e1 : (t : ℤ) * 2 * (A - q) = -(d + r) := by
      have : (K : ℤ) = n - 2 * r := by omega
      linarith
    have := small (A - q) (by omega) (by omega)
    rw [this] at e1
    omega

/-- STATUS: The last Booth window, for `K < n` and odd `n`: besides a zero accumulator and a zero digit,
the addition is exceptional exactly if `n mod 2 ^ w ≤ 2 ^ (w - 1)` and `K = n - 2 (n mod 2 ^ w)`. -/
theorem booth_last_iff (hn : n % 2 = 1) (hw : 1 ≤ w) (hK : K < n) (h : 2 ^ (w + 1) < n) :
    MaskOkZ n (2 ^ w * boothPrefix K w) (boothDigit K 0 w) ↔
      ¬ (boothHasBad n w = true ∧ K = boothBad n w) := by
  have hlt : 2 ^ w < n := by rw [pow_succ] at h; omega
  have hiff := booth_diff_iff hw hK hlt
  have hr : n % 2 ^ w ≠ 0 := by
    intro h0
    have : 2 ∣ n := (dvd_pow_self 2 (by omega)).trans (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hs := boothPrefix_step K 0 w
  rw [boothPrefix_zero, zero_add] at hs
  have hb := abs_le.1 (boothDigit_abs_le K 0 hw)
  have h' : (2 : ℤ) ^ w * 2 < n := by rw [← pow_succ]; exact_mod_cast h
  have e : (2 : ℤ) ^ w = 2 * 2 ^ (w - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hw]
  have hpos : (0 : ℤ) < 2 ^ (w - 1) := by positivity
  constructor
  · rintro hok hbad
    have hd := hiff.2 ⟨hr, hbad⟩
    rcases hok with h0 | h0 | hok
    · omega
    · omega
    · exact hok.2.2.1 ⟨1, by omega⟩
  · intro hbad
    by_cases hA : boothPrefix K w = 0
    · exact .inl (by simp [hA])
    by_cases hd : boothDigit K 0 w = 0
    · exact .inr (.inl hd)
    obtain ⟨t, e1, e2, ht, h1, h2, h3⟩ := facts K 0 hw (by simpa using hA)
    rw [zero_add] at h3
    have hAle : (boothPrefix K w : ℤ) ≤ 2 ^ (w - 1) * boothPrefix K w :=
      le_mul_of_one_le_left (by positivity) (by omega)
    have e3 : (2 : ℤ) ^ w * boothPrefix K w = 2 * (2 ^ (w - 1) * boothPrefix K w) := by
      rw [e, mul_assoc]
    refine .inr (.inr ⟨NzMod.two_pow_mul hn (nzMod_of_abs_lt (by omega) ?_) w,
      nzMod_of_abs_lt hd (by rw [abs_lt]; omega), ?_, nzMod_of_abs_lt (by omega) ?_⟩)
    · rw [abs_of_nonneg (by omega)]; omega
    · rintro ⟨c, hc⟩
      have hn0 : (0 : ℤ) < n := by omega
      have c1 : 0 < c := by nlinarith
      have c2 : c < 2 := by nlinarith
      have : c = 1 := by omega
      subst this
      exact hbad (hiff.1 (by omega)).2
    · rw [abs_of_nonneg (by omega)]; omega

/-- In the one bad case the operands of the last addition are equal. -/
theorem booth_bad_doubles {G : Type*} [AddCommGroup G] {P : G} (hP : addOrderOf P = n)
    (hn : n % 2 = 1) (hw : 1 ≤ w) (h : 2 ^ w < n) (hb : boothHasBad n w = true) :
    ((2 : ℤ) ^ w * boothPrefix (boothBad n w) w) • P = boothDigit (boothBad n w) 0 w • P := by
  have hr : n % 2 ^ w ≠ 0 := by
    intro h0
    have : 2 ∣ n := (dvd_pow_self 2 (by omega)).trans (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hd := (booth_diff_iff (K := boothBad n w) hw (by unfold boothBad; omega) h).2 ⟨hr, hb, rfl⟩
  have hs := boothPrefix_step (boothBad n w) 0 w
  rw [boothPrefix_zero, zero_add] at hs
  exact zsmul_congr hP ⟨1, by omega⟩

/-! ## The loop -/

/-- The side condition on the widths of the windows (highest first). -/
def boothFit (n : ℕ) : List ℕ → Bool
  | [] => true
  | [w] => 1 ≤ w && 2 ^ (w + 1) < n
  | w :: w' :: ws => 1 ≤ w && n >>> (w' :: ws).sum + 2 ^ (w + 1) < n && boothFit n (w' :: ws)

/-- `w` doublings and one addition for each window; `ent p` is the entry for the digit at bit `p`. -/
def boothRun {S E : Type*} (dbl : S → S) (add : S → E → S) (ent : ℕ → E) : List ℕ → S → S
  | [], s => s
  | w :: ws, s => boothRun dbl add ent ws (add (dbl^[w] s) (ent ws.sum))

/-- The entries represent the digits of `K` times `P`. -/
def BoothEntries {G E : Type*} [AddCommGroup G] (RepE : E → G → Prop) (ent : ℕ → E) (K : ℕ) (P : G) :
    List ℕ → Prop
  | [] => True
  | w :: ws => RepE (ent ws.sum) (boothDigit K ws.sum w • P) ∧ BoothEntries RepE ent K P ws

section Loop
variable {G S E : Type*} [AddCommGroup G] {Rep : S → G → Prop} {RepE : E → G → Prop}
  {dbl : S → S} {add : S → E → S} {ent : ℕ → E} {P : G}

theorem iterate_dbl_rep (hdbl : ∀ {s A}, Rep s A → Rep (dbl s) (A + A)) (w : ℕ) :
    ∀ {s : S} {a : ℤ}, Rep s (a • P) → Rep (dbl^[w] s) ((2 ^ w * a) • P) := by
  induction w with
  | zero => intro s a h; simpa using h
  | succ w ih =>
    intro s a h
    have := hdbl h
    rw [← add_smul] at this
    have := ih this
    rwa [show (2 : ℤ) ^ w * (a + a) = 2 ^ (w + 1) * a by ring] at this

/-- STATUS: Loop theorem for Booth windows, for odd `n` and under the size condition `boothFit`, started
at the value of the digits above. With a doubling that is right for all points and an addition that is
right if an operand is infinity or the pair is not exceptional, the loop computes `K P` for every `K <
n` but the one scalar whose last addition is a doubling, where there is one. -/
theorem boothRun_rep (hP : addOrderOf P = n) (hn : n % 2 = 1) (hK : K < n)
    (hdbl : ∀ {s A}, Rep s A → Rep (dbl s) (A + A))
    (hadd : ∀ {s e A T}, Rep s A → RepE e T → MaskOk A T → Rep (add s e) (A + T))
    (hbad : ¬ (boothHasBad n w = true ∧ K = boothBad n w)) :
    ∀ (ws : List ℕ) (s : S), boothFit n (ws ++ [w]) = true →
      BoothEntries RepE ent K P (ws ++ [w]) →
      Rep s ((boothPrefix K (ws ++ [w]).sum : ℤ) • P) →
      Rep (boothRun dbl add ent (ws ++ [w]) s) ((K : ℤ) • P)
  | [], s, hf, he, hs => by
    simp only [List.nil_append, boothFit, Bool.and_eq_true, decide_eq_true_eq, List.sum_cons,
      List.sum_nil, add_zero, BoothEntries, boothRun] at *
    have := hadd (iterate_dbl_rep hdbl w hs) he.1
      (((booth_last_iff hn hf.1 hK hf.2).2 hbad).smul hP)
    have hstep := boothPrefix_step K 0 w
    rw [boothPrefix_zero, zero_add] at hstep
    rwa [← add_smul, ← hstep] at this
  | u :: ws, s, hf, he, hs => by
    have hf' : 1 ≤ u ∧ n >>> (ws ++ [w]).sum + 2 ^ (u + 1) < n ∧ boothFit n (ws ++ [w]) = true := by
      cases ws <;> simpa [boothFit, and_assoc] using hf
    rw [List.cons_append] at *
    rw [List.sum_cons, add_comm] at hs
    have hle : K >>> (ws ++ [w]).sum ≤ n >>> (ws ++ [w]).sum := by
      simp only [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_div_right hK.le
    have := hadd (iterate_dbl_rep hdbl u hs) he.1
      ((booth_small hf'.1 (by omega)).smul hP)
    rw [← add_smul, ← boothPrefix_step] at this
    exact boothRun_rep hP hn hK hdbl hadd hbad ws _ hf'.2.2 he.2 this

end Loop

/-! ## The two curves -/

/-- STATUS: P-521, Booth windows of width 4 to 7: the values of the test in `booth_last_iff`. By that theorem the scalar
whose last addition is a doubling does not exist for width 4 and is `n - 18` for widths 5, 6 and 7. -/
theorem booth521 :
    boothHasBad params521.n 4 = false ∧
      ∀ w ∈ [5, 6, 7], boothHasBad params521.n w = true ∧ boothBad params521.n w = params521.n - 18 := by
  decide +kernel

/-- STATUS: P-384, Booth windows of width 4 to 7: the values of the test in `booth_last_iff`. By that theorem the scalar
whose last addition is a doubling is `n - 6` for width 4 and does not exist for widths 5, 6 and 7. -/
theorem booth384 :
    (boothHasBad params384.n 4 = true ∧ boothBad params384.n 4 = params384.n - 6) ∧
      ∀ w ∈ [5, 6, 7], boothHasBad params384.n w = false := by
  decide +kernel

/-- The side condition holds for equal windows that cover one bit more than the scalar, so that the
loop may start from infinity (`boothPrefix_eq_zero`). -/
theorem boothFit521 : ∀ w ∈ [4, 5, 6, 7],
    boothFit params521.n (List.replicate (521 / w) w ++ [w]) = true ∧
      521 < (List.replicate (521 / w) w ++ [w]).sum := by decide +kernel

theorem boothFit384 : ∀ w ∈ [4, 5, 6, 7],
    boothFit params384.n (List.replicate (384 / w) w ++ [w]) = true ∧
      384 < (List.replicate (384 / w) w ++ [w]).sum := by decide +kernel

/-- STATUS: On P-384, Booth windows of width 5 started from infinity, with a doubling that is right for
all points and an addition that handles infinity by selection, compute `k P` for every `k < n` and every
finite `P`. -/
theorem boothRun384_five {S E : Type*} {Rep : S → P384.Point → Prop} {RepE : E → P384.Point → Prop}
    {dbl : S → S} {add : S → E → S} {ent : ℕ → E} {P : P384.Point} (hP : P ≠ 0) {k : ℕ}
    (hk : k < P384.n) (hdbl : ∀ {s A}, Rep s A → Rep (dbl s) (A + A))
    (hadd : ∀ {s e A T}, Rep s A → RepE e T → MaskOk A T → Rep (add s e) (A + T))
    (he : BoothEntries RepE ent k P (List.replicate 76 5 ++ [5])) {s : S} (hs : Rep s 0) :
    Rep (boothRun dbl add ent (List.replicate 76 5 ++ [5]) s) ((k : ℤ) • P) := by
  refine boothRun_rep (P384.addOrderOf_eq hP) (by decide +kernel) hk hdbl hadd
    (fun h => ?_) _ s (boothFit384 5 (by simp)).1 he ?_
  · exact absurd h.1 (by rw [show P384.n = params384.n from rfl, booth384.2 5 (by simp)]; simp)
  · rw [show (List.replicate 76 5 ++ [5] : List ℕ).sum = 384 + 1 by decide +kernel,
      boothPrefix_eq_zero (p := 384) (hk.trans (P384.n_lt_p.trans P384.p_upper))]
    simpa using hs

/-- STATUS: On P-521, Booth windows of width 5 started from infinity, with a doubling that is right for
all points and an addition that handles infinity by selection, compute `k P` for every finite `P` and
every `k < n` but `n - 18`. -/
theorem boothRun521_five {S E : Type*} {Rep : S → P521.Point → Prop} {RepE : E → P521.Point → Prop}
    {dbl : S → S} {add : S → E → S} {ent : ℕ → E} {P : P521.Point} (hP : P ≠ 0) {k : ℕ}
    (hk : k < P521.n) (hne : k ≠ P521.n - 18) (hdbl : ∀ {s A}, Rep s A → Rep (dbl s) (A + A))
    (hadd : ∀ {s e A T}, Rep s A → RepE e T → MaskOk A T → Rep (add s e) (A + T))
    (he : BoothEntries RepE ent k P (List.replicate 104 5 ++ [5])) {s : S} (hs : Rep s 0) :
    Rep (boothRun dbl add ent (List.replicate 104 5 ++ [5]) s) ((k : ℤ) • P) := by
  refine boothRun_rep (P521.addOrderOf_eq hP) (by decide +kernel) hk hdbl hadd
    (fun h => hne (h.2.trans (booth521.2 5 (by simp)).2)) _ s (boothFit521 5 (by simp)).1 he ?_
  have hk' : k < 2 ^ 524 := hk.trans (by decide +kernel)
  rw [show (List.replicate 104 5 ++ [5] : List ℕ).sum = 524 + 1 by decide +kernel, boothPrefix_eq_zero hk']
  simpa using hs

/-- A small check of `booth_last_iff`: for `n = 67` and `w = 3` exactly `K = 61` fails. -/
example : (List.range 67).filter (fun K => ¬ (boothPrefix K 3 = 0 ∨ boothDigit K 0 3 = 0 ∨
    AddOkZ 67 (2 ^ 3 * boothPrefix K 3) (boothDigit K 0 3))) = [61] ∧ boothBad 67 3 = 61 := by
  decide +kernel

end NistP
