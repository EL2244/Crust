import Common.Hardness
import Common.Tools.ChallengeLaw
import Common.Tools.Law
import Common.Tools.Calls
import Common.Tools.Prog
import Common.Tools.Rounding
import Common.Tools.Encoding
/-! # The search among challenges solves SelfTargetMSIS

Fix a challenge `c`, take `z = 0` and `w₁ = HighBits(-c t)`, and try values of `μ` until `H` gives `c`. A try takes two calls and
succeeds with a chance above `2^-226`, unless it meets an earlier point. So a bound that ends at SelfTargetMSIS of ML-DSA-65 says
nothing from about `2^227` classical calls on, whatever its other terms. -/
noncomputable section
namespace Common.Ladder.Search
open Classical Function
open scoped ENNReal
set_option linter.constructorNameAsVariable false
attribute [local irreducible] Ball sampleInBall
variable {α : Type}

/-- The values that the random oracle has given. -/
abbrev Table := Bytes → Option Out
/-- The chance that the program returns a false value, from the table `T`. -/
def miss (p : P Prop) (T : Table) : ℝ≥0∞ := mean (law p T) fun r => ind ¬ r
theorem miss_le_one (p : P Prop) (T : Table) : miss p T ≤ 1 := mean_ind_le_one _ _
theorem miss_pure (r : Prop) (T : Table) : miss (pure r) T = ind ¬ r := mean_pure _ _
theorem miss_sample (l : PMF α) (k : α → P Prop) (T : Table) : miss (sample l >>= k) T = mean l fun a => miss (k a) T :=
  mean_bind _ _ _
theorem miss_some {T : Table} {x : Bytes} {o : Out} (h : T x = some o) (k : Out → P Prop) :
    miss (call x >>= k) T = miss (k o) T := by
  show mean (law (.ask x k) T) _ = _
  rw [law, h]; rfl
theorem miss_none {T : Table} {x : Bytes} (h : T x = none) (k : Out → P Prop) :
    miss (call x >>= k) T = mean (unif Out) fun o => miss (k o) (update T x (some o)) := by
  show mean (law (.ask x k) T) _ = _
  rw [law, h]; exact mean_bind _ _ _
theorem pr_eq (p : P Prop) : Pr p = 1 - (miss p fun _ => none).toReal := by
  have h := congrArg ENNReal.toReal (mean_ind_add_not (law p fun _ => none) id)
  rw [ENNReal.toReal_add (mean_ind_ne_top _ _) (mean_ind_ne_top _ _), ENNReal.toReal_one] at h
  rw [Pr, ← mean_ind_true]
  exact eq_sub_of_add_eq h

/-- The oracle can answer `o` at `x`. -/
def Fits (T : Table) (x : Bytes) (o : Out) : Prop := T x = none ∨ T x = some o
theorem Fits.keeps {T : Table} {x y : Bytes} {o v : Out} (f : Fits T x o) (h : T y = some v) : update T x (some o) y = some v := by
  by_cases e : y = x
  · subst e
    rw [update_self, ← h]
    exact (f.resolve_left (by simp [h])).symm
  · rw [update_of_ne e, h]
/-- The table holds at most `m` points. -/
def Holds (T : Table) (m : ℕ) : Prop := {x | T x ≠ none}.encard ≤ m
theorem Holds.update {T : Table} {m : ℕ} (h : Holds T m) (x : Bytes) (o : Out) : Holds (update T x (some o)) (m + 1) := by
  have e : {y | Function.update T x (some o) y ≠ none} = insert x {y | T y ≠ none} := by
    ext y; by_cases h : y = x <;> simp [h]
  rw [Holds, e]
  exact (Set.encard_insert_le ..).trans (by push_cast; exact add_le_add h le_rfl)
/-- A point made from `j ≥ 48` uniform bytes lies in a table of at most `2^260` points with a chance of at most `1/32`. -/
theorem seldom {D : Set Bytes} {m j : ℕ} (h : D.encard ≤ m) (hm : m ≤ 2 ^ 260) (hj : 48 ≤ j) (hj' : j ≤ 256) {f : Bytes → Bytes}
    (hf : Injective f) : mean (unif Out) (fun o => ind (f (take j o) ∈ D)) ≤ 1 / 32 := by
  refine (mean_take_set j hj' (f ⁻¹' D) m ((Set.encard_le_encard_of_injOn (f := f) (fun _ h => h) hf.injOn).trans h)).trans ?_
  have e : 32 * m ≤ 2 ^ (8 * j) := le_trans (by omega : _ ≤ 2 ^ 265) (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul, ENNReal.le_div_iff_mul_le (by simp) (by simp), mul_comm]
  exact_mod_cast e

variable {c : Fin 256 → ℤ} {B : ℝ≥0∞}
/-- The chance that a fresh answer gives another challenge than `c`. -/
def other (c : Fin 256 → ℤ) : ℝ≥0∞ := mean (unif Out) fun o => ind ¬ sampleInBall o = c
theorem other_add : other c + ballLaw c = 1 := by rw [ballLaw_apply, add_comm]; exact mean_ind_add_not _ _
/-- A chance of at most `B`, and at most `B` times the chance that a try fails if it meets an earlier point with the chance `e`. -/
def Within (c : Fin 256 → ℤ) (B e x : ℝ≥0∞) : Prop := x ≤ B ∧ x ≤ B * (other c + e * ballLaw c)
theorem Within.of_one {x e : ℝ≥0∞} (h : x ≤ B) (he : 1 ≤ e) : Within c B e x :=
  ⟨h, h.trans (le_mul_of_one_le_right' (other_add.symm.le.trans (add_le_add le_rfl (le_mul_of_one_le_left' he))))⟩
theorem Within.mean {l : PMF α} {g loss : α → ℝ≥0∞} {e : ℝ≥0∞} (h : ∀ a, Within c B (loss a) (g a)) (he : mean l loss ≤ e) :
    Within c B e (mean l g) := by
  refine ⟨mean_le _ fun a _ => (h a).1, (mean_mono _ fun a _ => (h a).2).trans ?_⟩
  rw [mean_mul, mean_add, mean_const, mean_mul_const]
  gcongr
theorem old {T : Table} {x : Bytes} {k : Out → P Prop} {o : Out} (e : T x = some o) (h : miss (k o) (update T x (some o)) ≤ B) :
    miss (call x >>= k) T ≤ B := by rwa [miss_some e, ← update_eq_self x T, e]
/-- A call on the way to the challenge. -/
theorem hop {T : Table} {x : Bytes} {k : Out → P Prop} {loss : Out → ℝ≥0∞} {e : ℝ≥0∞} (he : mean (unif Out) loss ≤ e)
    (h : ∀ o, Fits T x o → Within c B (loss o) (miss (k o) (update T x (some o)))) :
    Within c B (ind (T x ≠ none) + e) (miss (call x >>= k) T) := by
  cases hx : T x with
  | none =>
    rw [miss_none hx, ind_neg (by simp), zero_add]
    exact .mean (fun o => h o (.inl hx)) he
  | some o => exact .of_one (old hx (h o (.inr hx)).1) (by rw [ind_pos (by simp)]; exact le_self_add)
/-- The two calls that give the challenge of `μ` and `w₁`. -/
theorem twoCalls {T : Table} {m : ℕ} (hT : Holds T m) (hm : m < 2 ^ 260) (mu : Bytes) (w : Vec 6 (ZMod 16))
    {k : Bytes × (Fin 256 → ℤ) → P Prop}
    (h : ∀ o o' T', Holds T' (m + 2) → (∀ y v, T y = some v → T' y = some v) → T' (mu ++ w1Encode w) = some o →
      T' (take 48 o) = some o' → miss (k (take 48 o, sampleInBall o')) T' ≤ B * ind ¬ sampleInBall o' = c) :
    Within c B (ind (T (mu ++ w1Encode w) ≠ none) + 1 / 32) (miss (challengeOf call mu w >>= k) T) := by
  simp only [challengeOf, bind_assoc, pure_bind]
  refine hop (loss := fun o => ind (id (take 48 o) ∈ insert (mu ++ w1Encode w) {x | T x ≠ none}))
    (seldom (m := m + 1) ((Set.encard_insert_le ..).trans (by push_cast; exact add_le_add hT le_rfl)) hm le_rfl (by norm_num)
      injective_id) fun o f => ?_
  have last (o' : Out) (f' : Fits (update T (mu ++ w1Encode w) (some o)) (take 48 o) o') :=
    h o o' _ ((hT.update _ o).update _ o') (fun y v e => f'.keeps (f.keeps e)) (f'.keeps (update_self ..)) (update_self ..)
  cases hx : update T (mu ++ w1Encode w) (some o) (take 48 o) with
  | none =>
    rw [miss_none hx]
    have : _ ≤ B * other c := (mean_mono _ fun o' _ => last o' (.inl hx)).trans_eq (mean_mul ..)
    exact ⟨this.trans (mul_le_of_le_one_right' (mean_ind_le_one ..)), this.trans (mul_le_mul_right le_self_add _)⟩
  | some o' =>
    refine .of_one (old hx ((last o' (.inr hx)).trans (mul_le_of_le_one_right' (ind_le_one _)))) (ind_pos ?_).ge
    by_cases e : take 48 o = mu ++ w1Encode w
    · exact .inl e
    · rw [update_of_ne e] at hx
      exact .inr (by simp [hx])
/-- A loop of tries, each of which fails with a chance of at most `ρ`. -/
theorem loop {once : P (Option α)} {K : Option α → P Prop} {Inv : ℕ → Table → Prop} {ρ : ℝ≥0∞}
    (step : ∀ n T B (rest : P Prop), Inv (n + 1) T → (∀ T', Inv n T' → miss rest T' ≤ B) →
      miss (once >>= fun r => r.elim rest fun a => K (some a)) T ≤ B * ρ) (n : ℕ) (T : Table) (h : Inv n T) :
    miss (firstSome once n >>= K) T ≤ ρ ^ n := by
  induction n generalizing T with
  | zero => exact (miss_le_one ..).trans_eq (pow_zero _).symm
  | succ n ih =>
    have e : firstSome once (n + 1) >>= K = once >>= fun r => r.elim (firstSome once n >>= K) fun a => K (some a) := by
      rw [firstSome, bind_assoc]
      exact congrArg _ (funext fun r => by cases r <;> rfl)
    rw [e, pow_succ]
    exact step n T _ _ h ih
set_option exponentiation.threshold 400 in
/-- With a chance of at most `1/8` to meet an earlier point, `n` tries fail with a chance of at most `exp(-n/2^226)`. -/
theorem rate (hc : c ∈ Ball) (n : ℕ) {x : ℝ≥0∞} (h : x ≤ (other c + 1 / 8 * ballLaw c) ^ n) : x.toReal ≤ Real.exp (-(n / 2 ^ 226)) := by
  have top : ballLaw c ≠ ⊤ := PMF.apply_ne_top _ _
  have top' : other c ≠ ⊤ := mean_ind_ne_top _ _
  have sum := congrArg ENNReal.toReal (other_add (c := c))
  rw [ENNReal.toReal_add top' top, ENNReal.toReal_one] at sum
  have low := event_le_add_excess (PMF.uniformOfFinset Ball Ball_nonempty) ballLaw {c}
  rw [PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_apply_singleton, PMF.uniformOfFinset_apply_of_mem _ hc] at low
  have low := toReal_le_add top (ENNReal.div_ne_top ENNReal.one_ne_top (pow_ne_zero _ two_ne_zero)) (low.trans (add_le_add le_rfl excess_ballLaw))
  have card : (Ball.card : ℝ) ≤ 3 * 2 ^ 224 := by
    have : Ball.card ≤ 3 * 2 ^ 224 := by rw [card_Ball, Nat.choose_eq_descFactorial_div_factorial]; decide +kernel
    exact_mod_cast this
  have pos : (0 : ℝ) < Ball.card := by exact_mod_cast Ball_nonempty.card_pos
  have inv := one_div_le_one_div_of_le pos card
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, ← one_div] at low
  have num : (1 : ℝ) / 2 ^ 226 ≤ 7 / 8 * (1 / (3 * 2 ^ 224) - 1 / 2 ^ 400) := by norm_num
  have eighth : (1 / 8 * ballLaw c) ≠ ⊤ := ENNReal.mul_ne_top (by simp) top
  have ρ : (other c + 1 / 8 * ballLaw c).toReal ≤ Real.exp (-(1 / 2 ^ 226)) := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [ENNReal.toReal_add top' eighth, ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    linarith
  refine (ENNReal.toReal_mono (ENNReal.pow_ne_top (ENNReal.add_ne_top.2 ⟨top', eighth⟩)) h).trans ?_
  rw [ENNReal.toReal_pow]
  refine (pow_le_pow_left₀ ENNReal.toReal_nonneg ρ n).trans_eq ?_
  rw [← Real.exp_nat_mul]; congr 1; ring

/-- One try: a uniform `μ`, which is kept if its challenge at `w₁` is `c`. -/
def tryDigest (c : Fin 256 → ℤ) (w : Vec 6 (ZMod 16)) : P (Option Bytes) := do
  let mu := take 64 (← sample (unif Out))
  let r ← challengeOf call mu w
  pure (if r.2 = c then some mu else none)
/-- The solver with `n` tries at the challenge `c`. -/
def solver (c : Fin 256 → ℤ) (n : ℕ) (a : Rho × Mat) (t : Vec 6 Fq) : P World.Target := do
  let w : Vec 6 (ZMod 16) := fun i => useHint false ((a.2.app 0 - scale c t) i)
  pure ((← firstSome (tryDigest c w) n).getD [], w, 0)
/-- With `2 n` calls the solver wins SelfTargetMSIS of ML-DSA-65 with a chance of at least `1 - exp(-n/2^226)`. -/
def Solves : Prop := ∀ c ∈ Ball, ∀ n ≤ 2 ^ 256, (∀ a t, (solver c n a t).Calls (fun _ => true) (2 * n)) ∧
  1 - Real.exp (-(n / 2 ^ 226)) ≤ World.rom.stmsis65 (solver c n)

theorem solves : Solves := fun c hc n hn => by
  refine ⟨fun a t => ?_, ?_⟩
  · refine Prog.Calls.bind_le (Prog.Calls.firstSome (a := 2) ?_ n) (fun _ => Prog.Calls.pure _ 0) (by omega)
    exact Prog.Calls.sample_bind fun o => Prog.Calls.bind_le (Prog.Calls.challengeOf (k := 1) (fun x => Prog.Calls.call_one x) ..)
      (fun _ => Prog.Calls.pure _ 0) le_rfl
  refine le_of_le_of_eq (sub_le_sub_left (rate hc n ?_) 1) ((World.rom_pr _).trans (pr_eq _)).symm
  refine (miss_sample ..).trans_le (mean_le _ fun a _ => (miss_sample ..).trans_le (mean_le _ fun t _ => ?_))
  set w : Vec 6 (ZMod 16) := fun i => useHint false ((a.2.app 0 - scale c t) i)
  let K (r : Option Bytes) : P Prop := challengeOf call (r.getD []) w >>= fun x => pure ((r.getD []).length = 64 ∧
    size (centred (0 : Vec 5 Fq)) ≤ 724481 ∧ size (centred ((fun k => (523776 * (w k).val : Fq)) - (a.2.app 0 - scale x.2 t))) ≤ 724481)
  refine le_of_eq_of_le (congrArg (miss · _) (bind_assoc (firstSome (tryDigest c w) n) ..)) (loop (K := K)
    (Inv := fun j T => ∃ m, Holds T m ∧ m + 2 * j ≤ 2 ^ 257) ?_ n (fun _ => none) ⟨0, by simp [Holds], by omega⟩)
  rintro j T B rest ⟨m, hT, hm⟩ ih
  simp only [tryDigest, bind_assoc, pure_bind]
  rw [miss_sample]
  refine (Within.mean (c := c) (loss := fun o => ind (take 64 o ++ w1Encode w ∈ {x | T x ≠ none}) + 1 / 32)
    (fun o => twoCalls hT (by omega) _ _ fun o₁ o₂ T' hT' _ e₁ e₂ => ?_) ?_).2
  · by_cases e : sampleInBall o₂ = c
    · rw [ind_neg (not_not.2 e), mul_zero]
      simp only [K, if_pos e, Option.elim_some, Option.getD_some, challengeOf, bind_assoc, pure_bind]
      rw [miss_some e₁, miss_some e₂, miss_pure]
      refine (ind_neg (not_not.2 ⟨length_take (by norm_num) _, ?_, ?_⟩)).le
      · rw [size_le_iff]; intro i; simp [centred]
      · rw [e]; exact (size_useHint_near (fun _ => false) _).trans (by norm_num)
    · rw [ind_pos e, mul_one]
      simp only [if_neg e, Option.elim_none]
      exact ih T' ⟨m + 2, hT', by omega⟩
  · rw [mean_add_const]
    refine (add_le_add (seldom hT (by omega) (by norm_num) (by norm_num) (f := (· ++ w1Encode w)) (List.append_left_injective _))
      le_rfl).trans ?_
    rw [ENNReal.div_add_div_same, ENNReal.div_le_iff (by simp) (by simp), one_div, ← ENNReal.div_eq_inv_mul,
      ENNReal.le_div_iff_mul_le (by simp) (by simp)]
    norm_num
end Common.Ladder.Search
