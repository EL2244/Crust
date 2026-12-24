import Quantum.Witness.HideMore
import Quantum.Proof.SquaredStem
import Quantum.Proof.BaseFormTop
import Common.Oracle
import Common.Tools.Mean
import Common.Prog
import Common.Dist
/-! # Grover's step against the rule Squared -/
noncomputable section
namespace Quantum.Hiding.Wit
open Classical Common Finset Matrix
open scoped ENNReal
variable {m : ℕ}

/-- The measurement of pt. -/
def read {S : Regs} (pt : S.Basis → Fin (m + 1)) (i : Fin (m + 1)) : Matrix S.Basis S.Basis ℂ :=
  diagonal fun z => if pt z = i then 1 else 0
theorem read_keeps {S : Regs} (pt : S.Basis → Fin (m + 1)) : ∑ i, (read pt i)ᴴ * read pt i = 1 := by
  ext z z'
  simp only [read, diagonal_conjTranspose, diagonal_mul_diagonal, Matrix.sum_apply, diagonal_apply, one_apply]
  split_ifs <;> simp
theorem read_mulVec {S : Regs} (pt : S.Basis → Fin (m + 1)) (i) (ψ : S.Basis → ℂ) :
    read pt i *ᵥ ψ = fun z => if pt z = i then ψ z else 0 := by
  funext z; rw [read, mulVec_diagonal]; split_ifs <;> simp
theorem mass_read (w : Fin (m + 1) → ℝ) (i) : mass (read (S := regs (m + 1)) (·.1 0) i *ᵥ vec w) = w i ^ 2 := by
  have : (read (S := regs (m + 1)) (·.1 0) i *ᵥ vec w) = vec fun x => if x = i then w x else 0 := by
    rw [read_mulVec]; funext z; simp only [vec]; split_ifs <;> simp
  rw [this, mass_vec]; simp
/-- A layer of flagged calls, the reflection, a measurement, and an unflagged call at the outcome. -/
def seeker (m : ℕ) : Attacker Unit (Bool × Fin (m + 1)) (fun _ => Bool) Unit := ⟨regs (m + 1), vec (flat (m + 1)), fun _ =>
  .layer {0} (fun x => single (true, x)) (.act 0 (turn (vec (flat (m + 1)))) fun _ =>
    .act m (read (·.1 0)) fun i => .ask (false, i) fun _ => .ret ())⟩
theorem seeker_meets : (seeker m).Meets (Tell.asks fun _ => true) (Stems (Tell.asks fun _ => true) (Prod.map id id) · [] 1) 1 1 0 :=
  ⟨mass_flat, fun _ => ⟨fun x => by simp [single, Stems, Tell.asks], le_rfl, le_rfl, turn_keeps mass_flat, fun _ =>
    ⟨read_keeps _, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
/-- The handler that marks w at asks and keeps the point of the last other call. -/
def marks (w : Fin (m + 1)) (c : Bool × Fin (m + 1)) (s : Option (Fin (m + 1))) : Bool × Option (Fin (m + 1)) :=
  if Tell.asks (fun _ => true) c then (decide (c.2 = w), s) else (false, some c.2)
theorem lawWith_turn {Q α σ : Type} {R : Q → Type} {S : Regs} (h : (x : Q) → σ → PMF (R x × σ)) (u ψ : S.Basis → ℂ)
    (k : Tree S Q R α) (s) : lawWith h ((Tree.act 0 (turn u) fun _ => k).shadow ψ) s = lawWith h (k.shadow (turn u 0 *ᵥ ψ)) s :=
  PMF.bind_const (born (turn u) ψ) (lawWith h (k.shadow (turn u 0 *ᵥ ψ)) s)
theorem seeker_value (w : Fin (m + 1)) : Ahead.val (marks w) (fun _ s => ind (False ∨ s = some w)) ((seeker m).shadow ()) none =
    .ofReal ((3 - 4 / (m + 1 : ℕ)) ^ 2 / (m + 1 : ℕ)) := by
  have hf (x : Fin (m + 1)) : lawWith (fun c s => PMF.pure (marks w c s)) (single (true, x)) none =
      .pure (if decide (x = w) then 1 else 0, none) := by simp only [single, lawWith, PMF.pure_bind]; rfl
  rw [Telling.valued.1, Quantum.mean]
  change ∑' a, lawWith _ ((Tree.layer (S := regs (m + 1)) {0} _ _).shadow (vec (flat (m + 1)))) none a * _ = _
  rw [lawWith_layer hf, shift_vec, lawWith_turn]
  have e : (fun x => if decide (x = w) then -flat (m + 1) x else flat (m + 1) x) = mix w 1 (-(2 * 1 + 0)) := by
    rw [← flip_mix, ← flat_eq]
  have mw : mass (turn (vec (flat (m + 1))) 0 *ᵥ vec (mix w 1 (-(2 * 1 + 0)))) = 1 := by
    rw [mass_turn mass_flat, ← e, mass_flip, mass_flat]
  rw [e]
  rw [turn_mix] at mw ⊢
  generalize hv : mix w _ _ = v at mw ⊢
  have l : lawWith (fun c s => PMF.pure (marks w c s)) ((Tree.act m (read (S := regs (m + 1)) (·.1 0)) fun i =>
      .ask (false, i) fun _ => .ret ()).shadow (vec v)) none = (born (read (S := regs (m + 1)) (·.1 0)) (vec v)).map fun i => ((), some i) :=
    congrArg (PMF.bind _) (funext fun i => PMF.pure_bind _ _)
  rw [l, tsum_map_mul', tsum_eq_single w fun i n => by simp [ind, n],
    born_apply (read_keeps _) (mass_pos.1 (by rw [mw]; exact one_pos)), mw, mass_read, ← hv]
  simp only [ind, or_true, if_true, mul_one, div_one, mix, div_pow, Real.sq_sqrt (Nat.cast_nonneg (m + 1))]
  congr 2; ring
theorem val_zero {Q α σ : Type} {R : Q → Type} (h : (x : Q) → σ → R x × σ) (p : Prog Q R α) (s) :
    Ahead.val h (fun _ _ => ind False) p s = 0 := by
  rw [Telling.valued.1]; simp [Quantum.mean, ind]
theorem not_squared {c n : ℝ} (h : Tell.sq c n (1 / 16) (1 / 16) < 121 / 256) :
    ¬ Tell.Squared (R := fun _ : Fin 16 => Bool) (fun _ => true) id ((seeker 15).shadow ()) c n := fun r => by
  have one (P : Fin 16 → Prop) (a : Fin 16) (hP : ∀ w, P w → w = a) : (#{w | P w} : ℝ) ≤ 1 / 16 * Fintype.card (Fin 16) := by
    have : #{w | P w} ≤ 1 := card_le_one.2 fun x hx y hy => (hP x (mem_filter.1 hx).2).trans (hP y (mem_filter.1 hy).2).symm
    simpa using this
  have := r Unit (Fin 16) (Option (Fin 16)) (fun _ x _ => (false, some x)) (fun y _ x => decide (x = y.2)) (fun y _ x => x = y.2)
    (fun y s => s = some y.2) none (fun _ _ _ => False) (1 / 16) (1 / 16) (by norm_num) (fun y _ x n => by simp [n])
    (fun _ _ _ => Iff.rfl) (fun _ _ x => by convert one (x = ·) x fun _ => Eq.symm)
    (fun _ s => by convert one (s = some ·) (s.getD 0) fun w e => by simp [e])
  have a : Tell.chanceOn (R := fun _ : Fin 16 => Bool) (fun _ => true) (fun (_ : Unit × Fin 16) x (_ : Option (Fin 16)) => (false, some x))
      (fun y _ x => decide (x = y.2)) none ((seeker 15).shadow ()) (fun _ y s => False ∨ s = some y.2) = 121 / 256 := by
    refine (congrArg (fun F => (Common.mean (unif (Unit × Fin 16)) F).toReal) (funext fun ω =>
      (seeker_value ω.2).trans (show _ = ENNReal.ofReal (121 / 256) by norm_num))).trans ?_
    rw [Common.mean, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul, ENNReal.toReal_ofReal (by norm_num)]
  have b : Tell.chance (R := fun _ : Fin 16 => Bool) (fun _ => true) (fun (_ : Unit) x (_ : Option (Fin 16)) => (false, some x))
      none ((seeker 15).shadow ()) (fun _ _ _ => False) = 0 := by
    refine (congrArg (fun F => (Common.mean (unif Unit) F).toReal) (funext fun ω => val_zero _ _ _)).trans ?_
    simp [Common.mean]
  rw [a, b] at this
  linarith
theorem tight : Telling.Tight := by
  have e : √(1 / 16 : ℝ) = 1 / 4 := by rw [show (1 / 16 : ℝ) = (1 / 4) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨seeker 15, seeker_meets, ?_, not_squared ?_, not_squared ?_⟩
  · simp only [Tell.sq, zero_mul, zero_add, e]; norm_num
  · simp only [Tell.sq, zero_mul, zero_add, e]; norm_num
  · simp only [Tell.sq, zero_mul, zero_add]; rw [Real.sq_sqrt (by norm_num)]; norm_num
end Quantum.Hiding.Wit
