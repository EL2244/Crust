import Model.QM.Flat
import Model.QM.GameF
import Model.PF2.Count
import Model.PF2.Top
namespace E2E.QM
open MM Fields Classical Skel Skel.Dist Skel.Prog Skel.Q E2E.PF2
attribute [local irreducible] unifT draws keyLaw matLaw xaLaw tab fkey
variable {R : HReg} {α : Type}

theorem fullY' : Full (univ Y) := ⟨nodup_univ, mem_univ⟩
theorem read_one {τ : Type} (i : τ → Q2 → Prog Bytes Y (A2 × τ)) (t : τ) (O : Bytes → Y)
    (h : ∀ x G, Q.pv O G (i t (.hash x)) = G (.y (O x), t)) (P : Prog Bytes Y α) (G : α × τ → Rat) :
    Q.pv O G ((liftH2 P).via i t) = Q.pv O (fun a => G (a, t)) P := by
  induction P with
  | ret x => rfl
  | ask x k ih => simp only [liftH2, Prog.via, pv_bind]; rw [h]; exact ih _
  | coin d k ih => exact E_congr _ ih
section
variable (E : Env) (k : FKey) (n : Nat) (T : QF R)
theorem den_game (O : Bytes → Y) : Q.pv O ind (game2 E k n (T.den liftH2)) = Q.pv O ind (game2 E k n (T.born O R.v0)) := by
  unfold game2 QP.den
  rw [prog_via_bind, prog_bind_assoc, pv_bind, read_one (fun2 E k n) {} O (fun _ _ => rfl), Br.pv_read,
    Br.born_congr (fun x hx => Br.rd_mem R.y0 O hx)]
theorem real_born (O : Bytes → Y) :
    (poolReal (pool n) (prog3Q E k n T)).born O R.v0 = (pool n).realGame (prog3 E k n (T.born O R.v0)) := by
  unfold poolReal Pool.realGame prog3Q prog3
  refine congrArg (Prog.coin _) (funext fun κ => ?_)
  refine (QP.born_bind_ofProg O _ (fun r : Bool × _ => Prog.ret r.1) R.v0).trans ?_
  rw [QP.born_via, QP.born_bind_ofProg, QP.born_via]
  rfl
theorem to_pool (hL : StLazy) (hG : StChalIx) (hP : StPool) :
    win (game2 E k n (T.den liftH2)) [] ≤ val (univ Y) [] (poolReal (pool n) (prog3Q E k n T)) :=
  run_le_val fullY' _ _ _ fun O => by
    rw [den_game, real_born, pv_under, pv_under]
    exact Rat.le_trans (hL E k n _ O) (hP hG E k n _ O)
variable {T} {q m : Nat} (h1 : T.Budget Q2.isHash 1 q) (h2 : T.Budget Q2.isMsg 0 m)
include h1 h2
theorem prog3Q_bud : (prog3Q E k n T).Budget (fun _ => 0) 1 q ∧ (prog3Q E k n T).Budget isOracle 0 (q + 98 * m + 3) ∧
    (prog3Q E k n T).Budget isTest 0 m := by
  have c1 : CostP isOracle 1 0 := ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
  have c2 : CostP isTest 0 1 := ⟨fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => Nat.le_refl _⟩
  have a : T.Budget (fun _ => 0) 1 q := Budget_le (fun _ => Nat.zero_le _) (Nat.le_refl _) h1
  have b : T.Budget (cost3 1 0) 0 (q + 98 * m) :=
    Budget_le (fun x => by cases x <;> simp [cost3, Q2.isHash, Q2.isMsg]) (Nat.zero_le _) (h1.add (h2.scale 98))
  have c : T.Budget (cost3 0 1) 0 m := Budget_le (fun x => by cases x <;> simp [cost3, Q2.isMsg]) (Nat.le_refl _) h2
  exact ⟨(QP.Budget.via _ (fun _ _ => budget_zero _) a _).bind (m := 0) fun _ => .ofProg (budget_zero _),
    (QP.Budget.via _ (fun3_bud c1 E k n) b _).bind (m := 3) fun _ => .ofProg (liftP_bud c1 (finish_bud ..)),
    (QP.Budget.via _ (fun3_bud c2 E k n) c _).bind (m := 0) fun _ => .ofProg (liftP_bud c2 (finish_bud ..))⟩
end

theorem ar_pool {x r i f a b : Rat} (h1 : x ≤ r) (h2 : r ≤ f * (i + a) + (0 + b)) : x ≤ f * i + (f * a + b) := by grind
theorem ar_hid2 {x w f a b : Rat} (h : x ≤ f * w + (f * a + b)) : x ≤ f * (w + a) + b := by grind

theorem hidQ (hL : StLazy) (hG : StChalIx) (hP : StPool) (hO : StGood) (hQ : StmtPoolQ) : StmtHidQ := by
  intro R E n q m T ⟨h1, h2⟩ e he
  refine ar_hid2 ?_
  have e0 : 0 ≤ e := Rat.le_of_lt he
  have f0 : 0 ≤ (1 + e) ^ q := Rat.pow_nonneg (Rat.add_nonneg zero_le_one' e0)
  have n1 : (0 : Rat) ≤ (n : Rat) + 1 := Rat.add_nonneg Rat.natCast_nonneg zero_le_one'
  have u0 : (0 : Rat) ≤ ((n : Rat) + 1) / 2 ^ 323 := div_nonneg' n1 (Rat.pow_nonneg (by decide))
  have w0 : (0 : Rat) ≤ ((n : Rat) + 1) ^ 2 / 2 ^ 307 := div_nonneg' (Rat.pow_nonneg n1) (Rat.pow_nonneg (by decide))
  have a0 : (0 : Rat) ≤ ((1 + e⁻¹) * (4 * q) + (q + 98 * m + 3 : Nat)) * (((n : Rat) + 1) / 2 ^ 323) + m * (1 / 2 ^ 339) :=
    Rat.add_nonneg (Rat.mul_nonneg (Rat.add_nonneg (Rat.mul_nonneg (inv_add_nn he) (Rat.mul_nonneg (by decide) Rat.natCast_nonneg))
      Rat.natCast_nonneg) u0) (Rat.mul_nonneg Rat.natCast_nonneg (div_nonneg' zero_le_one' (Rat.pow_nonneg (by decide))))
  have L0 := Rat.add_nonneg (Rat.mul_nonneg f0 a0) w0
  have one : ∀ k : FKey, win (game2 E k n (T.den liftH2)) [] ≤ (1 + e) ^ q *
      val (univ Y) [] (poolIdeal (pool n) (univ Y) (prog3Q E k n T)) + _ := fun k => by
    obtain ⟨b1, b2, b3⟩ := prog3Q_bud E k n h1 h2
    have s := hQ _ _ _ _ R (pool n) (univ Y) _ _ _ e fullY' (hO n) he _ _ _ _ b1 b2 b3 []
    rw [show ((([] : Table Bytes Y).length : Nat) : Rat) = 0 from rfl, Rat.zero_mul] at s
    exact ar_pool (to_pool E k n T hL hG hP) s
  generalize (1 + e) ^ q * (((1 + e⁻¹) * (4 * q) + (q + 98 * m + 3 : Nat)) * (((n : Rat) + 1) / 2 ^ 323) + m * (1 / 2 ^ 339)) +
    ((n : Rat) + 1) ^ 2 / 2 ^ 307 = L at L0 one ⊢
  rw [succF2_eq]
  unfold win2
  rw [← E_mul_left]
  refine Rat.le_trans (E_mono _ (g := fun k => (1 + e) ^ q * (if k.pass then
    val (univ Y) [] (poolIdeal (pool n) (univ Y) (prog3Q E k n T)) else 0) + L) fun k => ?_) ?_
  · split
    · exact one k
    · rw [Rat.mul_zero, Rat.zero_add]; exact L0
  · rw [E_add, E_const]
    have := Rat.mul_le_mul_of_nonneg_right fkey.mass_le_one L0
    rw [Rat.one_mul] at this
    exact Rat.add_le_add_left.2 this

end E2E.QM
