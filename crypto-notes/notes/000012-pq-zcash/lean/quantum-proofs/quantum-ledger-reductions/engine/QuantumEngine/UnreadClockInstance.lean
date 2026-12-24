import QuantumEngine.UnreadClockKeyMean
/-! The theorem on the clock with no read (Val false), an instance. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

open Classical QueryEngine.LayerBudget
set_option synthInstance.maxSize 1024
attribute [local irreducible] Nest.prj Nest.H Nest.form Nest.prjT Nest.HT Nest.JT Nest.jT Eng.keptV
variable {σ : Sig} {Key : Type} [Fintype Key]
/-- The start of clock_nest_theorem. -/
def OneC.prior (I : OneC σ) (N : NumU) := (I.eng N.r).priorV N.P N.Q N.n
theorem rest_toyC {I : OneC σ} {r : ℕ} {cm : ℕ → ℝ} {ν x : ℝ} (hν : 2 ≤ ν) (l : I.lam = 1) (ha : I.a = 1) (x0 : 0 ≤ x)
    (o : ∀ P : UP, P.Hyp → P.ν = ν → P.e0 = 1 / 2 ^ 10 → P.ℓ = 200 → I.Ok r 1 1 1 cm P x) (w : ∀ u, I.M.W u)
    (i1 : Function.Injective I.M.h) (i2 : Function.Injective I.M.hd) (i3 : Function.Injective I.M.hw) :
    ∃ N : NumU, RestC (fun _ : Unit => 1) N 1 x (fun _ => I) (fun _ _ => False)
      (fun _ => I.prior N) ∧ 1 ≤ N.Q.C ∧ N.n * (1 + N.Q.e / N.Q.lam) ≤ 4 ∧ N.a 4 ≤ 1 / 4 ∧
      ∀ B, N.mainC 1 x B + N.ph 4 / (1 - N.Q.δ) ≤ 4.008 * B + 4 * x + 1 / 50 := by
  obtain ⟨P, Q, hP, hQ, p1, p2, p3, q1, q2, q3, q4, q5, c⟩ := num_toy hν
  have o := o P hP p1 p2 p3
  obtain ⟨Φ, f⟩ := OneC.fit (σ := σ) (r := r) (t := 1) o.cm0 hP
  refine ⟨⟨r, 1, 1, 1, cm, P, Q, 0, 0, 0, 0, 0, 0⟩, ⟨fun _ => o, fun _ => ha, x0, fun _ => l.trans q2.symm, fun _ u _ _ => w u,
    by simp [Inst.b], one_pos, hQ, by simp only [q3]; norm_num, lt_of_lt_of_le (by norm_num) c, (f _ _ _ _ o).advIn0 i2 i1, ?_, ?_⟩,
    q5.ge, by simp only [q1, q2]; norm_num, by simp only [NumU.a, q4]; norm_num, fun B => ?_⟩
  · rw [Fintype.sum_unique, one_mul]; exact (((o.programs hQ one_pos).2 _ (Or.inl rfl)).1.adv_inj i1 _).le
  · rw [Fintype.sum_unique, one_mul]
    exact (sum_eq_zero fun a _ => if_neg fun c => c.elim (fun ⟨_, _, _, _, _, _, c⟩ => c.1 (i1 c.2)) fun c => c.1 (i3 c.2)).le
  · simp only [NumU.mainC, NumU.ph, NumU.hash, NumU.a, q1, q3, q4, q5]
    refine add_le_add (le_of_eq (by simp; ring)) ?_
    rw [div_div, div_le_iff₀ (mul_pos (mul_pos (lt_of_lt_of_le (by norm_num) c) (by norm_num)) (by norm_num))]
    generalize Q.c0 P (1 : ℕ) = z at c
    norm_num; linarith
theorem toyC {X Y K Rs : Type} {k : ℕ} [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs] (x : X)
    {S : Option X → Finset (Vl K k Rs)} {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε ≤ 1 / 2 ^ 20)
    (hS : ∀ Z, ((S Z).card : ℝ) ≤ ε * Fintype.card (Vl K k Rs)) :
    ∃ (I : OneC _) (N : NumU), I.M = NamedToy.M Y S ε ∧
      (S (some x)).card / Fintype.card (Vl K k Rs) - 31 / Fintype.card Y ≤ I.inst.p (fun _ => True) ∧
      RestC (fun _ : Unit => 1) N 1 ε (fun _ => I) (fun _ _ => False) (fun _ => I.prior N) ∧
      1 ≤ N.Q.C ∧ N.n * (1 + N.Q.e / N.Q.lam) ≤ 4 ∧ N.a 4 ≤ 1 / 4 ∧
      ∀ B, N.mainC 1 ε B + N.ph 4 / (1 - N.Q.δ) ≤ 4.008 * B + 4 * ε + 1 / 50 := by
  have v : 0 < 4 / (ε / 1000) := by positivity
  have e : 4 / (ε / 1000) * (ε / 1000) = 4 := div_mul_cancel₀ _ (by positivity)
  let I : OneC (sig2 (Option Y × Option (Vl K k Rs)) X Y (Option Y) K Rs k) := ⟨NamedToy.M Y S ε, (toy x).comp, 2, (toy x).plainFl.flags,
    useg (h := 1) (m := 1) (e := 1) one_pos rfl le_rfl, 1, 1, ⟨one_pos, one_pos⟩, 4 / (ε / 1000), 1 / 2 ^ 10, 1, 1,
    fun _ _ => 3, fun _ _ => 3, fun _ _ => ε / 1000, fun _ _ => ε⟩
  obtain ⟨N, h⟩ := rest_toyC (I := I) (r := 1) (cm := fun _ => 3) (ν := 4 / (ε / 1000) + 6) (by linarith) rfl rfl ε0.le
    (fun P hP p1 p2 p3 =>
    { hyp := NamedToy.hyp hS
      none := fun _ => rfl
      Wt := ⟨2, fun _ => (card_le_univ _).trans_eq (Fintype.card_fin 2), fun _ _ => by
        show 200 * (ε / 1000) * ((1 : ℕ) + 1) * (√1 + (2 : ℕ) * 1) ≤ (2 * (2 : ℕ) * 1 + √1) * ε
        norm_num; linarith⟩
      ε0 := fun _ _ => ε0.le
      ν0 := v
      e0 := by show (0 : ℝ) ≤ 1 / 2 ^ 10; norm_num
      lam := one_pos.le
      a0 := one_pos
      α1 := fun _ _ => by show (1 : ℝ) < 3; norm_num
      τ0 := fun _ _ => by show 0 < ε / 1000; positivity
      τβ0 := fun _ _ => ε0
      G := fun _ _ => by
        show 1 + 4 / (ε / 1000) * (ε / 1000 / ε * ε) / (3 - 1) ≤ 3
        rw [div_mul_cancel₀ _ ε0.ne', e]; norm_num
      τ := fun _ _ => by show (3 : ℝ) + 1 ≤ 4 / (ε / 1000) * (ε / 1000); rw [e]; norm_num
      τ1 := fun _ _ => by show ε / 1000 ≤ _; linarith
      τ2 := fun _ _ => by
        show 2 * √(ε / 1000) ≤ 1 / (((1 : ℕ) : ℝ) + 1)
        have : √(ε / 1000) ≤ 1 / 4 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
        rw [Nat.cast_one]; linarith
      hop := fun _ => by
        show ∑ _i ∈ range 1, (3 : ℝ) * (4.05 * (ε / 1000) * (((1 : ℕ) : ℝ) + 1) ^ 2 / 3) ≤ ε
        rw [sum_range_one, Nat.cast_one]; linarith
      cm0 := fun _ => three_pos
      cm := fun _ _ => le_rfl
      par := hP
      floor := p2
      top := fun _ _ => by rw [p1]; show 4 / (ε / 1000) + 3 + 1 / 2 ^ 10 + 2 ≤ _; linarith
      places := by rw [p3]; show ((Fintype.card Unit : ℕ) : ℝ) ≤ 200; simp })
    (fun u b w _ v => v.elim) Function.injective_id Function.injective_id Function.injective_id
  refine ⟨I, N, rfl, (NamedToy.named (Y := Y) (S := S) (ε := ε) x).trans_eq ?_, h⟩
  unfold Inst.p; rfl

end QueryEngine
