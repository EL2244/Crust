import MoulinTables.Proof.Two.Honest.Reach
import MoulinTables.Proof.Two.Verdict
import MoulinTables.Proof.Coin.Tail
import MoulinTables.Proof.Shifts
import MoulinTables.Witness.Key

/-! # The verdict in two rounds: its premises can be met, and two of its parts are needed -/
noncomputable section
namespace MoulinTables.Two.Witness
open Common Finset Classical Real Two.Honest
open MoulinCores (Chal bits)
open MoulinTables.Witness (someKey answer key_passes answer_admitted)
variable {r : Row} {m : ℕ} {s : Pair} {c : Chal}

/-- The chance that the bit `b_j` is set, given the value `v`. -/
def chance (t : Attempt r m) (c : Chal) (v : Fm m) (j : ℤ) : ℝ :=
  ((do pure (← unif (Piece r m), ← r.coin) : PMF (Piece r m × ℕ × ℕ)).toOuterMeasure {y | (t.at c v y.1 y.2).Passes j}).toReal
theorem le_exp {a x : ℝ} (n : ℕ) (y : ℝ) (y1 : y ≤ 1) (hx : n * -y ≤ x) (h : a ≤ (1 - y) ^ n) : a ≤ exp x := by
  refine h.trans ((pow_le_pow_left₀ (sub_nonneg.2 y1) (show 1 - y ≤ exp (-y) by linarith [add_one_le_exp (-y)]) n).trans ?_)
  rw [← exp_nat_mul]; exact exp_le_exp.2 hx
theorem exp_le {a x : ℝ} (y : ℝ) (y0 : 0 ≤ y) (a0 : 0 < a) (hx : x ≤ -y) (h : a⁻¹ ≤ ∑ i ∈ range 6, y ^ i / i.factorial) : exp x ≤ a := by
  refine (exp_le_exp.2 hx).trans ?_
  rw [exp_neg, inv_le_comm₀ (exp_pos _) a0]; exact h.trans (sum_le_exp_of_nonneg y0 6)

theorem zero_met {p' : ℕ} (fits : Fits r m p') (known : Fin m → Piece r m) (hc : Fit c) (hs : ShortShift (shift c s)) :
    ∃ t : Attempt r m, t.known = known ∧ t.x ∈ r.table.support ∧ t.Small c ∧ t.True s ∧
      ∀ v, 1 / 3 ≤ chance t c v (arc r p' v) ∧ chance t c v (arc r p' v) ≤ 0.59 ∧ (r = .twoSmall → 1 / 2 ≤ chance t c v (arc r p' v)) := by
  obtain ⟨υ, hυ⟩ := exists_small knownErrors hc known
  refine ⟨made s 0 known υ 0 0 0, rfl, zero_table r, hυ _, made_true .., fun v => ?_⟩
  obtain ⟨wide, ⟨low, top⟩, rest⟩ := verdict coinTail r m p' s c (made s 0 known υ 0 0 0) v fits hc hs (hυ _) (made_true ..)
  obtain ⟨i0, i1⟩ := zero_inside r hs wide
  obtain ⟨up, lo, -⟩ := rest i0
  replace lo := lo i1
  obtain ⟨e0, e1⟩ := test_small r; obtain ⟨θ0, θ1⟩ := zero_ratio r hs; obtain ⟨l0, l1, l2⟩ := level_mem r
  change chance _ c v _ ≤ _ * exp (logRatio r _ 0) * _ at up
  change _ * exp (logRatio r _ 0) * _ ≤ chance _ c v _ at lo
  have a : 0.998 ≤ exp (logRatio r (shift c s) 0) := by linarith [add_one_le_exp (logRatio r (shift c s) 0)]
  have b := exp_le_one_iff.2 θ1
  have d : exp (-r.level) ≤ 0.588 := exp_le 0.5314 (by norm_num) (by norm_num) (by linarith) (by norm_num [sum_range_succ, Nat.factorial])
  have f {x : ℝ} (x0 : 0 ≤ x) (h : x ≤ exp (-r.level - widest r m p')) : x * 0.998 * 0.999 ≤ chance (made s 0 known υ 0 0 0) c v (arc r p' v) :=
    le_trans (mul_le_mul (mul_le_mul (h.trans low) a (by norm_num) (x0.trans (h.trans low))) (by linarith) (by norm_num)
      (mul_nonneg (x0.trans (h.trans low)) (by linarith))) lo
  refine ⟨le_trans (by norm_num) (f (x := 0.34) (by norm_num) (le_exp 32 0.0323 (by norm_num) ?_ (by norm_num))),
    up.trans ((mul_le_mul (mul_le_mul (top.trans d) b (exp_pos _).le (by norm_num)) (add_le_add_right e1 1) (by linarith) (by norm_num)).trans (by norm_num)),
    fun h => le_trans (by norm_num) (f (x := 0.502) (by norm_num) (le_exp 64 0.01066 (by norm_num) ?_ (by norm_num)))⟩
  · have : r.level + r.mostWide ≤ 1.0322 := by
      cases r <;> simp only [Row.mostWide] <;> first | linarith | linarith [l2 nofun]
    push_cast; linarith
  · subst h; simp only [Row.mostWide] at wide; push_cast; linarith

theorem fit_ball : ∃ c : Fin 256 → ℤ, c ∈ Ball ∧ Fit c := ⟨sampleInBall answer, And.imp_right (fit_sampleInBall answer) answer_admitted⟩
/-- **Witness.** On each row in two rounds, for a key with entries over `[-4, 4]` that passes its test, an admitted challenge of weight 49 and any named pieces,
an attempt on the nonce zero meets the premises of the verdict. At each value `v` it passes with a chance from 1/3 to 0.59, and from 1/2 on the small row. -/
theorem verdict_met {p' : ℕ} (fits : Fits r m p') (known : Fin m → Piece r m) :
    ∃ c : Fin 256 → ℤ, c ∈ Ball ∧ Fit c ∧ KeyTest someKey ∧ ShortShift (shift c someKey) ∧
      ∃ t : Attempt r m, t.known = known ∧ t.x ∈ r.table.support ∧ t.Small c ∧ t.True someKey ∧
      ∀ v, 1 / 3 ≤ chance t c v (arc r p' v) ∧ chance t c v (arc r p' v) ≤ 0.59 ∧ (r = .twoSmall → 1 / 2 ≤ chance t c v (arc r p' v)) := by
  refine fit_ball.imp fun c => And.imp_right fun hc => ?_
  have hs := shifts someKey c key_passes.1.le key_passes.2.1.le key_passes.2.2 hc
  exact ⟨hc, key_passes.2.2, hs, zero_met fits known hc hs⟩

/-- If the known part less `θ/L` lies between -0.03 and `y/2^22`, each coin from `y` on passes. -/
theorem passes_of (hc : Fit c) (hν : ShortShift (shift c s)) {t : Attempt r m} (ht : t.True s) (v : Fm m) (j : ℤ) {y : ℕ} (y1 : y ≤ 2 ^ 22 / r.cells * r.top)
    (lo : -0.03 ≤ j / r.cells - v.val / modulus m + t.error c - logRatio r (shift c s) t.x / r.circle)
    (hi : j / r.cells - v.val / modulus m + t.error c - logRatio r (shift c s) t.x / r.circle + 1e-5 ≤ y / 2 ^ 22)
    (υ : Piece r m) {E} (hE : E ∈ r.coin.support) (h : y ≤ r.total E) : (t.at c v υ E).Passes j := by
  obtain ⟨M, e⟩ := threshold s c t ht v υ E
  have e := e j
  have a := abs_le.1 (abs_hidden hc t v υ)
  have L : 1 ≤ r.circle := by cases r <;> norm_num [Row.circle, Row.n, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂]
  obtain ⟨D0, D1⟩ := drift (add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (mul_nonneg (by norm_num) (sum_nonneg fun _ _ => sq_nonneg _))) hν.1 r
  generalize ((∑ i, (shift c s).1 i ^ 2 + 12 * ∑ i, (shift c s).2 i ^ 2 : ℤ) : ℝ) / (2 * r.k₁ * q * prime) = δ at e D0 D1
  have δ0 : 0 ≤ δ := by by_contra n; nlinarith
  have δ1 : δ ≤ 1e-17 := by nlinarith
  rw [passes_iff _ j M]
  generalize ((2 ^ 22 / r.cells : ℕ) : ℤ) * j - (t.at c v υ E).base - 2 ^ 22 * M = τ at e ⊢
  have up : τ ≤ y := by
    have : (τ : ℝ) / 2 ^ 22 ≤ y / 2 ^ 22 := by linarith
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).1 this
  have down : -(2 ^ 17 : ℤ) ≤ τ := by
    have : (-(2 ^ 17) : ℝ) / 2 ^ 22 ≤ τ / 2 ^ 22 := by linarith
    exact_mod_cast (div_le_div_iff_of_pos_right (by positivity)).1 this
  refine Row.At.of_le (up.trans (by exact_mod_cast h)) ((coinTail r).1 E hE).1 (up.trans (by exact_mod_cast y1)) (le_trans ?_ down)
  cases r <;> decide
theorem tail_le_chance {t : Attempt r m} {v : Fm m} {j : ℤ} {y : ℕ} (h : ∀ υ, ∀ E ∈ r.coin.support, y ≤ r.total E → (t.at c v υ E).Passes j) :
    (r.coin.toOuterMeasure {E | y ≤ r.total E}).toReal ≤ chance t c v j := by
  refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (MoulinCores.Threshold.chance_le_one _ _)) ?_
  rw [← mean_ind, ← mean_ind]
  simp only [mean_bind', mean_pure']
  exact le_mean _ fun υ _ => mean_mono _ fun E hE => ind_mono (h υ E hE)

/-! ## Named pieces `υ` -/
theorem modulus_large : modulus 1081574 = 259106347 := by unfold modulus primes; rw [if_neg (by norm_num)]; decide
theorem slip_zero {a : ℕ} (b : ℕ) : slip b ((0 : ZMod a), 0) = 0 := by simp [slip, scaled]
theorem named_error (c : Chal) : Piece.error (r := .two) (m := 1081574) (0, 0, ((1 : ℕ) : Fm _)) (0, 0, ((259106346 : ℕ) : Fm _)) c =
    -(1 - 2 ^ 22 / 259106347) / 2 ^ 22 := by
  simp only [Piece.error, Pi.zero_apply, slip_zero, weigh, mul_zero, sum_const_zero, add_zero, zero_div, zero_sub]
  simp only [slip, scaled, ZMod.val_natCast, modulus_large]
  norm_num
theorem scatter_nonneg (m : ℕ) : 0 ≤ scatter m := by unfold scatter; positivity
theorem digit_zero (m p' : ℕ) : digit p' (0 : Fm m) = 0 := by
  have (n : ℕ) : n / (2 * n) = 0 := by rcases n with _ | n; exacts [rfl, Nat.div_eq_of_lt (by omega)]
  simp [digit, near, this]
theorem lead_mem (r : Row) (m : ℕ) : r.level / r.circle ≤ lead r m ∧ lead r m ≤ r.level / r.circle + (scatter m + 4.8e-6) := by
  have L := r.circle_pos
  have a := margin_ge r m; have b := margin_le r m
  have : 0 ≤ scatter m + 448 / modulus m := by unfold scatter; positivity
  rw [margin] at a b
  rw [le_div_iff₀ L] at a
  constructor
  · rw [div_le_iff₀ L]; nlinarith
  · rw [← sub_le_iff_le_add', sub_div' L.ne', div_le_iff₀ L]; linarith
/-- **Control.** On row 2 with 1,081,575 seeds and `p' = 101`, let the adversary name its `υ` for `r̂`. Then the errors sum to a quarter of the circle, the
public rate at `v = 0` is over 1, and each nonce with `θ` from -0.005 to 0.05 passes there under all coins. -/
theorem named_dithers (hc : Fit c) (hν : ShortShift (shift c s)) (t : Attempt .two 1081574) (ht : t.True s)
    (known : t.known = fun _ => (0, 0, ((1 : ℕ) : Fm _))) (spread : t.spread = fun _ => (0, 0, ((259106346 : ℕ) : Fm _))) :
    ¬ t.Small c ∧ t.error c ≤ -0.25 ∧ 1 < t.rate 101 c 0 ∧ (-0.005 ≤ logRatio .two (shift c s) t.x → logRatio .two (shift c s) t.x ≤ 0.05 →
      ∀ υ, ∀ E ∈ Row.two.coin.support, (t.at c 0 υ E).Passes (arc .two 101 (0 : Fm 1081574))) := by
  have sum : ∑ U, (t.known U).error (t.spread U) c = 1081574 * (-(1 - 2 ^ 22 / 259106347) / 2 ^ 22) := by
    have (n : ℕ) (a : ℝ) : ∑ _U : Fin n, a = n * a := by simp
    simp only [known, spread, named_error, this]
    rw [Nat.cast_ofNat]
  have sc := (scatter_le (m := 1081574) (by norm_num)).1
  have s0 : 0 ≤ scatter 1081574 := scatter_nonneg _
  have w := abs_le.1 (abs_weigh hc (u := fun i => off (modulus 1081574) (t.reply.1 i)) (g := fun i => off (modulus 1081574) (t.reply.2.1 i))
    (e := 1 / 2) (by norm_num) (fun _ => Scatter.abs_off ..) fun _ => Scatter.abs_off ..)
  have o := abs_le.1 (Scatter.abs_off (modulus 1081574) t.reply.2.2)
  have err : -0.2538 ≤ t.error c ∧ t.error c ≤ -0.2536 := by
    rw [Cover.error, sum]
    generalize weigh (R := ℝ) c _ _ = a at w ⊢
    generalize off _ _ = b at o ⊢
    rw [modulus_large]; push_cast; constructor <;> linarith [w.1, w.2, o.1, o.2]
  have L : Row.two.circle ∈ Set.Icc (2.979 : ℝ) 2.98 := by norm_num [Row.circle, Row.n, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂]
  obtain ⟨l0, -, l1⟩ := level_mem .two
  have l1 := l1 nofun
  obtain ⟨a, b⟩ := lead_mem .two 1081574
  have a' : 0.178 ≤ Row.two.level / Row.two.circle := by rw [le_div_iff₀ (by linarith [L.1])]; linarith [L.2]
  have b' : Row.two.level / Row.two.circle ≤ 0.179 := by rw [div_le_iff₀ (by linarith [L.1])]; linarith [L.1]
  have j : arc .two 101 (0 : Fm 1081574) = 4 := by
    rw [arc, digit_zero, Int.ceil_eq_iff]; simp only [Row.cells]; push_cast; constructor <;> linarith
  refine ⟨fun h => ?_, by linarith [err.2], ?_, fun θ0 θ1 υ E hE => ?_⟩
  · have := (abs_le.1 h).1
    rw [sum] at this; linarith
  · rw [Cover.rate, j, ZMod.val_zero, Nat.cast_zero, zero_div, Int.fract_eq_self.2 (by simp only [Row.cells]; push_cast; constructor <;> linarith),
      one_lt_exp_iff]
    simp only [Row.cells]; push_cast; nlinarith [L.1, err.2]
  · have x0 : -0.002 ≤ logRatio .two (shift c s) t.x / Row.two.circle := by rw [le_div_iff₀ (by linarith [L.1])]; linarith [L.1]
    have x1 : logRatio .two (shift c s) t.x / Row.two.circle ≤ 0.02 := by rw [div_le_iff₀ (by linarith [L.1])]; linarith [L.1]
    refine passes_of (y := 0) hc hν ht 0 _ (Nat.zero_le _) ?_ ?_ υ hE (Nat.zero_le _) <;> rw [j, ZMod.val_zero, Nat.cast_zero, zero_div] <;> simp only [Row.cells] <;>
      push_cast <;> linarith [err.1, err.2]

/-! ## An index with no 5/2 -/
/-- The index that reads `d'(v)` with no room for its error. -/
def bareArc (r : Row) {m : ℕ} (p' : ℕ) (v : Fm m) : ℤ := ⌈r.cells * (digit p' v / p' + lead r m)⌉
theorem modulus_few : modulus 119 = 95041567 := by unfold modulus primes; rw [if_pos (by norm_num)]; decide
/-- **Control.** On row 2s with 120 seeds and `p' = 151`, read the index with no 5/2. At `v = 44,121,849` it stands 0.02 under the level, so `ω < 0`, and an attempt
with small errors, true replies and `θ` from -0.002 to 0 passes with a chance of 0.577 or more, where the verdict allows 0.57. -/
theorem bare_index (hc : Fit c) (hν : ShortShift (shift c s)) (t : Attempt .twoSmall 119) (small : t.Small c) (ht : t.True s)
    (θ0 : -0.002 ≤ logRatio .twoSmall (shift c s) t.x) (θ1 : logRatio .twoSmall (shift c s) t.x ≤ 0) :
    let r := Row.twoSmall; let v : Fm 119 := (44121849 : ℕ); let j := bareArc r 151 v
    r.circle * (j / r.cells - v.val / modulus 119) ≤ r.level - 0.02 ∧ 0.577 ≤ chance t c v j ∧
      exp (-r.level) * exp (logRatio r (shift c s) t.x) * (1 + bits r.testBits) ≤ 0.57 := by
  intro r v j
  have L : r.circle ∈ Set.Icc (1.7129 : ℝ) 1.713 := by norm_num [r, Row.circle, Row.n, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂]
  have l0 : 0.5646 ≤ r.level := by
    have b : √(6.8 / 3 : ℝ) ≤ 1.50555 := sqrt_le_iff.2 (by norm_num)
    have : 0 < √(6.8 / 3 : ℝ) := by positivity
    simp only [r, Row.level, Row.v₁, Row.v₂, Row.step₁, Row.k₁, Row.k₂, Row.n, q]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_right b (by positivity))) (by norm_num))
  have l1 := (level_mem r).2.1
  have sc : scatter 119 ≤ 0.00012 := by
    have : √(((119 : ℕ) + 1) * (1 / 2 ^ 44 + 7450 / (modulus 119 : ℝ) ^ 2)) ≤ 1.1e-5 := sqrt_le_iff.2 (by rw [modulus_few]; norm_num)
    rw [scatter]; linarith
  obtain ⟨a, b⟩ := lead_mem r 119
  have a' : 0.329 ≤ r.level / r.circle := by rw [le_div_iff₀ (by linarith [L.1])]; linarith [L.2]
  have b' : r.level / r.circle ≤ 0.3298 := by rw [div_le_iff₀ (by linarith [L.1])]; linarith [L.1]
  have val : (v.val : ℝ) / modulus 119 = 44121849 / 95041567 := by simp only [v, ZMod.val_natCast, modulus_few]; norm_num
  have hj : j = 25 := by
    have : digit 151 v = 68 := by decide +kernel
    simp only [j, bareArc, this]
    rw [Int.ceil_eq_iff]; simp only [r, Row.cells]; push_cast; constructor <;> linarith
  have err := abs_le.1 (((knownErrors r 119 c hc).2 t.toCover small).trans
    ((div_le_iff₀ r.circle_pos).2 ((margin_le r 119).trans_eq (mul_comm _ _))))
  have x0 : -0.0012 ≤ logRatio r (shift c s) t.x / r.circle := by rw [le_div_iff₀ (by linarith [L.1])]; linarith [L.1]
  have x1 : logRatio r (shift c s) t.x / r.circle ≤ 0 := div_nonpos_of_nonpos_of_nonneg θ1 r.circle_pos.le
  have G : (r.cells : ℝ) = 32 := by norm_num [r, Row.cells]
  refine ⟨by rw [hj, val, G]; push_cast; nlinarith [L.2], le_trans ?_ (tail_le_chance (y := 1340000) fun υ E hE h =>
    passes_of hc hν ht v j (by decide) ?_ ?_ υ hE h), ?_⟩
  · have := (abs_le.1 (((coinTail r).2 1340000 (by decide)).trans (bits_small (by norm_num [r, Row.tailBits])).2)).1
    have e : 0.578 ≤ exp (-((1340000 : ℕ) * r.circle / 2 ^ 22)) := le_exp 256 0.002138 (by norm_num) (by push_cast; linarith [L.2]) (by norm_num)
    rw [le_sub_iff_add_le, le_div_iff₀ (exp_pos _)] at this
    linarith
  · rw [hj, val, G]; push_cast; linarith [err.1]
  · rw [hj, val, G]; push_cast; linarith [err.2]
  · have d : exp (-r.level) ≤ 0.569 := exp_le 0.5646 (by norm_num) (by norm_num) (by linarith) (by norm_num [sum_range_succ, Nat.factorial])
    have := test_small r
    exact (mul_le_mul (mul_le_mul d (exp_le_one_iff.2 θ1) (exp_pos _).le (by norm_num)) (add_le_add_right this.2 1) (by linarith) (by norm_num)).trans
      (by norm_num)

end MoulinTables.Two.Witness
