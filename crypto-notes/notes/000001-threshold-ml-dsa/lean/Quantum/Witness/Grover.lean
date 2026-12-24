import Quantum.Witness.GroverMat
import Common.OracleGames.Proof.Mean
import Common.OracleGames.Proof.RelayTop
import Common.OracleGames.Proof.RuleTop
import Common.OracleGames.Proof.CountLaw
import Common.OracleGames.Witness.Search
import Common.Prog
import Common.Laws
import Common.Oracle
/-! # Grover's step: the chance in the game Search -/
noncomputable section
namespace Quantum.Wit
open Classical Common Matrix
open scoped ENNReal
variable {Q α β γ : Type} {R : Q → Type}

/-- A map that reads the calls at pt from g reads a row of such calls from g. -/
theorem val_each (val : Prog Q R α → γ) (g : (x : Q) → R x) (P : Q → Prop)
    (h : ∀ x k, P x → val (.ask x k) = val (k (g x))) (n : ℕ) (pt : Fin n → Q) (e : (j : Fin n) → R (pt j) → β)
    (hp : ∀ j, P (pt j)) (K : (Fin n → β) → Prog Q R α) :
    val ((each n fun j => (.ask (pt j) fun r => .ret (e j r) : Prog Q R β)).bind K) = val (K fun j => e j (g (pt j))) := by
  induction n with
  | zero => exact congrArg (fun v => val (K v)) (funext fun j => j.elim0)
  | succ n ih =>
    refine (h (pt 0) _ (hp 0)).trans ?_
    refine (congrArg val (Law.map_bind (Fin.cons (e 0 (g (pt 0)))) _ K)).trans
      ((ih (fun j => pt j.succ) (fun j => e j.succ) (fun j => hp j.succ) _).trans ?_)
    exact congrArg (fun v => val (K v)) (funext fun j => by cases j using Fin.cases <;> rfl)
theorem val_every {S : Regs} (val : Prog Q R α → γ) (g : (x : Q) → R x) (P : Q → Prop)
    (h : ∀ x k, P x → val (.ask x k) = val (k (g x))) (pt : S.X → Q) (e : (j : S.X) → R (pt j) → S.V)
    (hp : ∀ j, P (pt j)) (K : (S.X → S.V) → Prog Q R α) :
    val (every (fun j => .ask (pt j) fun r => .ret (e j r)) >>= K) = val (K fun j => e j (g (pt j))) := by
  refine (congrArg val (Law.map_bind _ _ _)).trans ((val_each val g P h _ _ _ (fun _ => hp _) _).trans ?_)
  exact congrArg (fun v => val (K v)) (funext fun j => congrArg (fun j => e j (g (pt j))) (Equiv.symm_apply_apply _ j))
theorem born_eq {S : Regs} {k : ℕ} (op : Fin (k + 1) → Matrix S.Basis S.Basis ℂ) (ψ) (w : Fin (k + 1) → ℝ)
    (h1 : mass ψ = 1) (hw : ∀ o, mass (op o *ᵥ ψ) = w o) (h0 : ∀ o, 0 ≤ w o) (hs : ∑ o, w o = 1) (o) :
    born op ψ o = .ofReal (w o) := by
  have : ∑ o, ENNReal.ofReal (mass (op o *ᵥ ψ) / mass ψ) = 1 := by
    simp only [h1, hw, div_one]; rw [← ENNReal.ofReal_sum_of_nonneg fun o _ => h0 o, hs, ENNReal.ofReal_one]
  simp only [born, dif_pos this, PMF.ofFintype_apply]; rw [h1, hw, div_one]
/-- The unit matrix does not depend on the test of equality. -/
theorem one_any {B : Type} (i i' : DecidableEq B) : @OfNat.ofNat (Matrix B B ℂ) 1 (@One.toOfNat1 _ (@Matrix.one B ℂ i _ _)) =
    @OfNat.ofNat (Matrix B B ℂ) 1 (@One.toOfNat1 _ (@Matrix.one B ℂ i' _ _)) := by rw [Subsingleton.elim i i']
theorem weight_nonneg (v i) : 0 ≤ weight v i := by unfold weight; positivity
theorem sum_weight (v) : ∑ i, weight v i = 1 := by
  simp only [weight, Fin.sum_univ_four]
  linear_combination (sign_sq (v 0) + sign_sq (v 1) + sign_sq (v 2) + sign_sq (v 3)) / 4
/-- The chance of a marked outcome, given the bits v. -/
def hits (v : Fin 4 → ZMod 2) : ℝ := ∑ i, weight v i * if v i = 1 then 1 else 0
theorem hits_nonneg (v) : 0 ≤ hits v := Finset.sum_nonneg fun i _ => mul_nonneg (weight_nonneg v i) (by split <;> norm_num)
variable {m : ℕ}
abbrev Cells (m : ℕ) := Search.Both (fun _ : Empty => Unit) fun _ : Fin 4 => Fin (m + 1)
/-- The game around a program, on the tables of Search. -/
def game (p : Prog (Fin 4 ⊕ Fin 4) (Reply m) Unit) : Prog (Empty ⊕ Fin 4) (Cells m) Bool := do
  let r ← ((fun _ => ()) <$> (looks m).go p () fun _ => none).serve Search.answer []
  r.2.anyM fun y => (fun A => decide (y.2 ∈ A)) <$> Search.others ((needle m).rare () y.1)
def mark (y : Fin (m + 1)) : ZMod 2 := if y = 0 then 1 else 0
theorem fixed_game (g : (c : Empty ⊕ Fin 4) → Cells m c) :
    avg (fixed g (game ((grover m).shadow ()))) (fun b => if b then 1 else 0) = .ofReal (hits fun x => mark (g (.inr x))) := by
  have e : (0 : ZMod 2) ≠ 1 := by decide
  refine (val_every (S := one 4) (fun p => avg (fixed g (game p)) fun b => if b then 1 else 0)
    (fun | .inl x => g (.inr x) | .inr _ => ()) (·.isLeft) (fun | .inl _, _, _ => rfl) .inl _ (fun _ => rfl) _).trans ?_
  refine (avg_bind (born reflect (post 4 fun x => mark (g (.inr x)))) (fun i => fixed g (game (.ask (.inr i) .ret))) _).trans ?_
  rw [tsum_fintype, hits, ENNReal.ofReal_sum_of_nonneg fun i _ => mul_nonneg (weight_nonneg _ i) (by split <;> norm_num)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [born_eq _ _ _ (mass_shift_first (by norm_num) _) (mass_reflect _) (weight_nonneg _) (sum_weight _),
    ENNReal.ofReal_mul (weight_nonneg _ i)]
  congr 1
  have : fixed g (game (.ask (.inr i) .ret)) = .pure (decide (g (.inr i) = 0)) := by
    by_cases h : g (.inr i) = (0 : Fin (m + 1)) <;>
      simp [game, Relay.go, looks, down, needle, Search.answer, Search.others, Prog.bind, Prog.serve, List.anyM, pure, bind,
        Functor.map, call, fixed, h]
  rw [this, avg_pure]
  by_cases h : g (.inr i) = (0 : Fin (m + 1)) <;> simp [mark, h, e]
/-- The mean over one value. -/
def mix (m : ℕ) (G : ZMod 2 → ℝ) : ℝ := 1 / (m + 1) * G 1 + (1 - 1 / (m + 1)) * G 0
theorem share_le : (1 : ℝ) / (m + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
theorem mix_nonneg {G : ZMod 2 → ℝ} (h : ∀ b, 0 ≤ G b) : 0 ≤ mix m G :=
  add_nonneg (mul_nonneg (by positivity) (h 1)) (mul_nonneg (sub_nonneg.2 share_le) (h 0))
theorem tsum_mark {G : ZMod 2 → ℝ} (h : ∀ b, 0 ≤ G b) :
    ∑' y, unif (Fin (m + 1)) y * .ofReal (G (mark y)) = .ofReal (mix m G) := by
  have u (y : Fin (m + 1)) : unif (Fin (m + 1)) y = .ofReal (1 / (m + 1)) := by
    rw [PMF.uniformOfFintype_apply, Fintype.card_fin, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1; rw [← ENNReal.ofReal_natCast]; push_cast; rfl
  simp only [u, ← ENNReal.ofReal_mul (show (0 : ℝ) ≤ 1 / (m + 1) by positivity)]
  rw [tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun y _ => mul_nonneg (by positivity) (h _), Fin.sum_univ_succ]
  congr 1
  simp only [mark, if_true, Fin.succ_ne_zero, if_false, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mix]
  field_simp; ring
/-- The program that reads the four values in order. -/
def four : Prog (Empty ⊕ Fin 4) (Cells m) (Fin 4 → ZMod 2) := .ask (.inr 0) fun a => .ask (.inr 1) fun b =>
  .ask (.inr 2) fun c => .ask (.inr 3) fun d => .ret ![mark a, mark b, mark c, mark d]
theorem lazy_four (ν : (c : Empty ⊕ Fin 4) → PMF (Cells m c)) (h : ∀ x, ν (.inr x) = unif (Fin (m + 1))) :
    avg (lazy ν four fun _ => none) (fun v => .ofReal (hits v)) =
      .ofReal (mix m fun a => mix m fun b => mix m fun c => mix m fun d => hits ![a, b, c, d]) := by
  rw [← tsum_mark fun _ => mix_nonneg fun _ => mix_nonneg fun _ => mix_nonneg fun _ => hits_nonneg _,
    four, lazy_ask_none _ rfl, avg_bind, h]
  refine tsum_congr fun a => congrArg _ ?_
  rw [← tsum_mark fun _ => mix_nonneg fun _ => mix_nonneg fun _ => hits_nonneg _, lazy_ask_none _ (by simp), avg_bind, h]
  refine tsum_congr fun b => congrArg _ ?_
  rw [← tsum_mark fun _ => mix_nonneg fun _ => hits_nonneg _, lazy_ask_none _ (by simp), avg_bind, h]
  refine tsum_congr fun c => congrArg _ ?_
  rw [← tsum_mark fun _ => hits_nonneg _, lazy_ask_none _ (by simp), avg_bind, h]
  exact tsum_congr fun d => congrArg _ (avg_pure _ _)
def laws (m : ℕ) : (c : Empty ⊕ Fin 4) → PMF (Cells m c) := fun | .inl z => (needle m).ν z | .inr x => (needle m).μ x
theorem chance_eq (p : Prog (Fin 4 ⊕ Fin 4) (Reply m) Unit) : Search.chance (needle m) (fun _ => (fun _ => ()) <$> (looks m).run p) =
    avg (lazy (laws m) (game p) fun _ => none) fun b => if b then 1 else 0 := by
  unfold Search.chance avg
  rw [Relay.run_eq, tsum_fintype]
  simp only [Fintype.sum_bool, if_true, mul_one, Bool.false_eq_true, if_false, mul_zero, add_zero]
  refine (congrArg (fun ν => lazy ν _ _ true) (funext fun c => by cases c <;> rfl : _ = laws m)).trans ?_
  exact congrArg (fun q : PMF Bool => q true) (PMF.pure_bind () fun _ => lazy (laws m) (game p) fun _ => none)
theorem avg_eq {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (p' : Prog Z V β)
    (φ φ') (h : ∀ g, avg (fixed g p) φ = avg (fixed g p') φ') :
    avg (lazy ν p fun _ => none) φ = avg (lazy ν p' fun _ => none) φ' :=
  le_antisymm (averaged _ _ _ _ ν p p' φ φ' fun g => (h g).le) (averaged _ _ _ _ ν p' p φ' φ fun g => (h g).ge)
instance : ∀ c, Countable (Cells m c) := fun | .inl _ => inferInstance | .inr _ => inferInstance
theorem found_eq : found m = .ofReal (mix m fun a => mix m fun b => mix m fun c => mix m fun d => hits ![a, b, c, d]) := by
  refine (chance_eq _).trans ((avg_eq _ _ four _ _ fun g => ?_).trans (lazy_four _ fun _ => rfl))
  refine (fixed_game g).trans (Eq.symm ((avg_pure _ _).trans ?_))
  exact congrArg (fun v => ENNReal.ofReal (hits v)) (funext fun x => by fin_cases x <;> rfl)
theorem own_every {Q' σ : Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    {s n} (k : ℕ) (pt : Fin k → Q) (e : (j : Fin k) → R (pt j) → β) (hp : ∀ j, o (pt j)) (K : (Fin k → β) → Prog Q R α)
    (hK : ∀ v, Law.Own o o' h (K v) s n) :
    Law.Own o o' h ((each k fun j => (.ask (pt j) fun r => .ret (e j r) : Prog Q R β)).bind K) s n := by
  induction k with
  | zero => exact hK _
  | succ k ih =>
    refine (if_pos (hp 0)).mpr fun r => ?_
    exact (congrArg (Law.Own o o' h · s n) (Law.map_bind (Fin.cons (e 0 r)) _ K)).mpr
      (ih (fun j => pt j.succ) (fun j => e j.succ) (fun j => hp j.succ) _ fun _ => hK _)
theorem finds : Finds := fun m => by
  refine ⟨⟨mass_first (by norm_num), fun _ => ⟨fun x => ⟨.inl x, rfl, rfl⟩, (Finset.card_singleton _).le, le_rfl, reflect_keeps.trans (one_any _ _),
    fun i => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ _ => ⟨trivial, (Search.one_value _).trans_le (by simp)⟩,
    fits_of_own _ (fun | .inl x, _, _ => ⟨.ask (.inl (.ask x)) .ret, ⟨rfl, one_pos, fun _ => trivial⟩, rfl⟩) ?_, ?_⟩
  · refine (congrArg (Law.Own _ _ _ · _ 1) (Law.map_bind _ _ _)).mpr
      (own_every _ (fun j => Sum.inl _) _ (fun _ => rfl) _ fun _ i _ => ?_)
    exact (if_neg (by simp)).mpr ⟨le_rfl, fun _ => trivial⟩
  · have e : (0 : ZMod 2) ≠ 1 := by decide
    intro x
    rw [found_eq]; congr 1
    simp only [mix, hits, weight, Fin.sum_univ_four, sign, cons_val, e, e.symm, if_true, if_false, show 1 / ((m : ℝ) + 1) = x from rfl]
    ring
theorem grover_holds : Grover := by
  have v : found 3 = .ofReal (17 / 32) := (finds 3).2.2.2.trans (by norm_num)
  refine ⟨v, fun h => ?_, fun p hp => ?_⟩
  · have := h _ _ _ _ _ (needle 3) _ (fun _ => looks 3) (finds 3).2.1 (by
      rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num) fun _ => by convert (finds 3).2.2.1 using 1 <;> funext c <;> cases c <;> rfl
    rw [show Search.chance _ _ = found 3 from rfl, v, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
    norm_num at this
  · have := (counted.2.1 _ _ _ _ p 1 1 1 (1 / 4) hp).2.2.1
    norm_num at this ⊢; exact this
end Quantum.Wit
