import MoulinCores.Witness.Tiny
import Common.Tools.Law

/-! # Controls: what the true vault shows with no rules

Each theorem runs a short caller against the true vault, which tests no rule, and says what the caller learns. -/
noncomputable section
namespace MoulinCores.Witness
open Common Common.KeyOnly Common.Negacyclic Finset Function
variable {p : Profile}

/-- A caller of the vault. -/
abbrev Caller (p : Profile) := Prog (Ask p) Ask.Reply
/-- One call of the vault. -/
def put (x : Ask p) : Caller p x.Reply := call (R := Ask.Reply) x

theorem run_put {σ α : Type} (h : (x : Ask p) → σ → PMF (x.Reply × σ)) (x : Ask p) (f : x.Reply → Caller p α) (s : σ) :
    lawWith h (put x >>= f) s = (h x s).bind fun r => lawWith h (f r.1) r.2 := rfl

theorem run_sure {σ α : Type} {h : (x : Ask p) → σ → PMF (x.Reply × σ)} {x : Ask p} {f : x.Reply → Caller p α} {s s' : σ} {r : x.Reply}
    (e : h x s = PMF.pure (r, s')) : lawWith h (put x >>= f) s = lawWith h (f r) s' := by
  rw [run_put, e, PMF.pure_bind]

theorem inv32 : (32 : Fq) * 32⁻¹ = 1 := by
  have : Fact q.Prime := ⟨by norm_num⟩
  exact mul_inv_cancel₀ (show ((32 : ℕ) : Fq) ≠ 0 from mt (ZMod.natCast_eq_zero_iff 32 q).1 (by norm_num))

/-! ## Two reads of one block -/
/-- Opens the same slots of one attempt under two challenges, and gives the difference. -/
def openTwice (a : Name) (slots : Finset p.Slot) (c c' : Chal) : Caller p (Vec 6 Fq) := do
  let ψ ← put (.low a slots c); let ψ' ← put (.low a slots c')
  pure (ψ - ψ')

/-- Control: two openings of the same blocks within one attempt show `16 (c' - c) s₂` on their places. -/
theorem twice_in_one_attempt (key : Key) (V : Vault p) (a : Name) (slots : Finset p.Slot) (c c' : Chal) :
    lawWith (Vault.answer key) (openTwice a slots c c') V = .pure (onSlots slots (16 * scale (c' - c) (modq key.2.2)), V) := by
  refine (run_sure rfl).trans ((run_sure rfl).trans ?_)
  rw [lawWith_pure]
  congr 2
  funext i
  by_cases h : p.slot i ∈ slots <;> simp [onSlots, h, Vault.low, sub_scale, mul_sub]

/-- Rounds two attempts, opens one slot in each, and takes the public moves out of the difference. -/
def openCarried (a a' : Name) (b : p.Slot) (J J' : Vec 6 ℕ) (v : p.Named) (c c' : Chal) : Caller p (Vec 6 Fq) := do
  put (.round a J 0 v); put (.round a' J' 0 v)
  let ψ ← put (.low a {b} c); let ψ' ← put (.low a' {b} c')
  pure (ψ - ψ' - onSlots {b} (16 * (p.moved J - p.moved J')))

/-- Control: if two attempts carry one block and both open it, the openings show `16 (c' - c) s₂` on its places. -/
theorem twice_on_a_carried_block (key : Key) (V : Vault p) {a a' : Name} (ne : a ≠ a') (b : p.Slot)
    (same : (V.tries a).plan.born b = (V.tries a').plan.born b) (J J' : Vec 6 ℕ) (v : p.Named) (c c' : Chal) :
    (lawWith (Vault.answer key) (openCarried a a' b J J' v c c') V).map (·.1) =
      .pure (onSlots {b} (16 * scale (c' - c) (modq key.2.2))) := by
  rw [openCarried, run_sure rfl, run_sure rfl, run_sure rfl, run_sure rfl, lawWith_pure, PMF.pure_map]
  congr 1
  funext i
  by_cases h : p.slot i = b
  · simp [onSlots, h, Vault.low, sub_scale, mul_sub, update_of_ne ne, update_of_ne ne.symm, Plan.block, same]
    ring
  · simp [onSlots, h]

/-- Under the two admitted challenges `1` and `-1` this difference gives `s₂` itself. -/
theorem difference_gives_key (s₂ : Vec 6 ℤ) :
    Fit one ∧ Fit (-one) ∧ (fun i => (16 * scale (one - -one) (modq s₂)) i * 32⁻¹) = modq s₂ := by
  refine ⟨fit_one, Fit.neg fit_one, funext fun i => ?_⟩
  simp only [sub_scale, neg_scale, scale_one, Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Pi.ofNat_apply]
  linear_combination modq s₂ i * inv32

/-! ## A kit that serves more than once -/
theorem statistic_zero (k : ℕ) (s₁ : Vec 5 ℤ) (n : Nonce) : statistic k s₁ n 0 = 0 := by simp [statistic, mul]
theorem statistic_add_neg (k : ℕ) (s₁ : Vec 5 ℤ) (n : Nonce) (c : Chal) :
    statistic k s₁ n c + statistic k s₁ n (-c) = 2 * gain k * (∑ i, scale c s₁ i ^ 2 : ℤ) := by
  simp only [statistic, mul_neg_conj, square_cross, Pi.neg_apply, Int.cast_neg, neg_mul, sum_neg_distrib]
  ring

/-- Masks with one kit under two views, and gives the difference. -/
def maskTwice (a a' : Name) (v v' : View) : Caller p Fp := do
  let D ← put (.mask a v); let D' ← put (.mask a' v')
  pure (D - D')

/-- Control: a kit that masks two numbers shows the difference of the two statistics. -/
theorem kit_twice (key : Key) (V : Vault p) (a a' : Name) {v v' : View} (same : v.kit = v'.kit) :
    lawWith (Vault.answer key) (maskTwice a a' v v') V = .pure (statistic p.k key.2.1 (V.nonces (V.tries a).plan.nonce) v.chal -
      statistic p.k key.2.1 (V.nonces (V.tries a').plan.nonce) v'.chal, V) := by
  refine (run_sure rfl).trans ((run_sure rfl).trans ?_)
  rw [lawWith_pure]
  simp [Vault.masked, same]

/-- Masks with one kit under `c`, `-c` and `0`, in three attempts. -/
def maskThrice (a a' a'' κ : Name) (c : Chal) : Caller p Fp := do
  let D ← put (.mask a { msg := [], chal := c, kit := κ }); let D' ← put (.mask a' { msg := [], chal := -c, kit := κ })
  let D'' ← put (.mask a'' { msg := [], chal := 0, kit := κ })
  pure (D + D' - 2 * D'')

/-- Control: a kit that masks three numbers, two of them on one nonce under `c` and `-c`, shows `2 g ‖c s₁‖²`, which reads the key alone. -/
theorem kit_thrice (key : Key) (V : Vault p) {a a' : Name} (a'' κ : Name) (same : (V.tries a).plan.nonce = (V.tries a').plan.nonce)
    (c : Chal) : lawWith (Vault.answer key) (maskThrice a a' a'' κ c) V =
      .pure (2 * gain p.k * (∑ i, scale c key.2.1 i ^ 2 : ℤ), V) := by
  refine (run_sure rfl).trans ((run_sure rfl).trans ((run_sure rfl).trans ?_))
  rw [lawWith_pure]
  simp only [Vault.masked, statistic_zero, same, ← statistic_add_neg p.k key.2.1 (V.nonces (V.tries a').plan.nonce) c]
  congr 2
  ring

/-- The value that three masks show fixes `‖c s₁‖²`, for each scale and each shift in range. -/
theorem length_is_fixed {k : ℕ} (hk : Scale k) {x y : ℤ} (hx : 0 ≤ x ∧ x ≤ 843 ^ 2) (hy : 0 ≤ y ∧ y ≤ 843 ^ 2)
    (h : (2 * gain k * x : Fp) = 2 * gain k * y) : x = y := by
  have e : ((2 * gain k * x : ℤ) : Fp) = ((2 * gain k * y : ℤ) : Fp) := by push_cast; exact h
  have d := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 e
  have g : (45056 : ℤ) ≤ gain k ∧ (gain k : ℤ) ≤ 67584 := by rcases hk with rfl | rfl | rfl <;> norm_num [gain]
  have P : ((prime : ℕ) : ℤ) = 362484545617921 := by norm_num
  rw [P] at d
  have z := Int.eq_zero_of_abs_lt_dvd d (by rw [abs_lt]; constructor <;> nlinarith)
  have : (gain k : ℤ) * (y - x) = 0 := by linarith
  rcases mul_eq_zero.1 this with h | h <;> omega

end MoulinCores.Witness
