import Sylvanite.Proof.Math.Quantum.HideLink
import Sylvanite.Proof.Math.Quantum.HideLazy
/-! Hidden points of a quantum-accessible oracle: the real game against the ideal one. -/
open ENNReal
namespace Sylvanite.Quantum.Hide
open Hidden (fill)
variable {Q : Type} {R : Q → Type} {J : Type} {N : J → Type} [Fintype J] [DecidableEq J]
  [∀ j, Fintype (N j)] [∀ j, Nonempty (N j)] {G : Hide R N}
  [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] {M : Reg Q} {α : Type}
  {c : Prog R M G.X G.XR α} {s : G.St} {L : Log Q R} {T n b : ℕ}

/-- The value of the ideal game, in which the table is drawn as it is revealed. -/
noncomputable def ideal (c : Prog R M G.X G.XR α) (s : G.St) (L : Log Q R)
    (g : (∀ j, N j) → α × G.St → ℝ≥0∞) : ℝ≥0∞ :=
  wp (c.sim (idealK lazy) (s, L)) (out fun o =>
    Ex (PMF.uniformOfFintype _) fun ω => g (fill o.2.1.ρ ω) (o.1, o.2.1)) (start R M)

/-- `T` queries that may meet a hidden point, `n` hidden points made in the game. -/
theorem real_le_ideal (hs : G.Ok s.ρ) (hL : ∀ e ∈ L, ∀ k, G.key e.1 = some k → (s.ent k).isSome)
    (hT : c.Cost (weight 1 G.wAsk) T) (hn : c.Cost (weight 0 G.wHide) n)
    {g : (∀ j, N j) → α × G.St → ℝ≥0∞} (hg : ∀ ω o, g ω o ≤ 1) :
    rt (Ex (PMF.uniformOfFintype _) fun ω => Ex (play c s L (fill s.ρ ω)) (g (fill s.ρ ω))) ≤
      rt (ideal c s L g) + (2 * T * rt G.p + 2 * rt (n * T * G.p)) := by
  set ψ := start R M
  let e₁ := fun ω => tot (idealK (eager ω)) (pend ω) c (s, L) ψ
  let e₂ := fun ω => tot (idealK (eager ω)) (hit ω) c (s, L) ψ
  let I := fun ω => wp (c.sim (idealK (eager ω)) (s, L)) (out fun o => g ω (o.1, o.2.1)) ψ
  have four : ∀ x : ℝ≥0∞, rt (4 * x) = 2 * rt x := fun x => by
    rw [rt_mul, show (4 : ℝ≥0∞) = 2 ^ 2 by norm_num, rt_of_sq]
  have cm : ∀ (a : ℝ≥0∞) (f : (∀ j, N j) → ℝ≥0∞),
      (Ex (PMF.uniformOfFintype _) fun ω => a * f ω) = a * Ex (PMF.uniformOfFintype _) f :=
    fun a f => by simp only [mul_comm a, ex_mul_const]
  have h₁ := rt_Ex_le (PMF.uniformOfFintype (∀ j, N j))
    (f := fun ω => Ex (play c s L (fill s.ρ ω)) (g (fill s.ρ ω)))
    (g := fun ω => (rt (I (fill s.ρ ω)) + rt (4 * (T * e₁ (fill s.ρ ω)))) ^ 2)
    (e := fun ω => 4 * (n * e₂ (fill s.ρ ω))) fun ω _ => by
      rw [play_eq, rt_of_sq, four, four, add_assoc]
      exact (hop _ hT hn (Eff.out fun o => hg _ _) (s := (s, L)) hs (Hidden.cons_fill _ _) ψ).1
  have h₂ := rt_Ex_le (PMF.uniformOfFintype (∀ j, N j))
    (f := fun ω => (rt (I (fill s.ρ ω)) + rt (4 * (T * e₁ (fill s.ρ ω)))) ^ 2)
    (g := fun ω => I (fill s.ρ ω)) (e := fun ω => 4 * (T * e₁ (fill s.ρ ω)))
    fun ω _ => (rt_of_sq _).le
  have hI : (Ex (PMF.uniformOfFintype _) fun ω => I (fill s.ρ ω)) = ideal c s L g := by
    refine (wp_lazy c (s, L) (fun ω => out fun o => g ω (o.1, o.2.1)) ψ).trans ?_
    simp only [out, ex_mul_const]; rfl
  rw [hI, cm, cm, four] at h₂
  rw [cm, cm, four] at h₁
  refine h₁.trans ((add_le_add h₂ le_rfl).trans ?_)
  rw [add_assoc, mul_assoc 2, mul_assoc (n : ℝ≥0∞)]
  gcongr
  · refine (rt_mono (mul_le_mul_right (pend_le hs hT ψ) _)).trans (le_of_eq ?_)
    rw [nsq_start, mul_one, ← mul_assoc, ← sq, rt_mul, rt_of_sq]
  · exact rt_mono (mul_le_mul_right (hit_le hs hL hT) _)

open Classical in
theorem won_le (hs : G.Ok s.ρ) (hL : ∀ e ∈ L, ∀ k, G.key e.1 = some k → (s.ent k).isSome)
    (h0 : s.bets = []) (hT : c.Cost (weight 1 G.wAsk) T) (hn : c.Cost (weight 0 G.wHide) n)
    (hb : c.Cost (weight 0 G.wBet) b) :
    (Ex (PMF.uniformOfFintype _) fun ω =>
      Pr (play c s L (fill s.ρ ω)) fun o => o.2.won (fill s.ρ ω)) ≤
      (2 * T * rt G.p + 2 * rt (n * T * G.p) + rt (b * G.β)) ^ 2 := by
  simp only [pr_eq_ex]
  refine le_sq_of_rt_le ((real_le_ideal hs hL hT hn
    (g := fun ω o => if o.2.won ω then 1 else 0) fun _ _ => by split <;> simp).trans ?_)
  rw [add_comm]
  gcongr
  exact rt_mono ((bets_le h0 hb _).trans (by rw [nsq_start, mul_one]))

end Sylvanite.Quantum.Hide
