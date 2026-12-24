import LowerBounds.Trapdoor.Hedged.Statement
import LowerBounds.Trapdoor.Proof.Run
import Common.Tools.Law
/-! # Games as means over a source of nonces

A program that asks a signer for signatures is run beside a source of nonces with a state. Each game of the statement is
such a run: the signer on uniform nonces, the hedged signer, and the distinguishers under their keys and under a lazily
drawn function. -/
noncomputable section
namespace LowerBounds.Trapdoor.Hedged
open Classical Function Common
open scoped ENNReal
variable {Γ : Scheme} {N D K Rnd α τ : Type}

/-- The mean of `Φ` over a run of `p` beside the signer of `sk`, whose nonces at request `i` on the digest `d` come from
`h i d` with a state. -/
def val (ν : Nonced Γ N D) (h : ℕ → D → τ → PMF (N × τ)) (sk : Γ.SK) :
    Asks Γ α → Log Γ → τ → (α × Log Γ → ℝ≥0∞) → ℝ≥0∞
  | .ret a, l, _, Φ => Φ (a, l)
  | .draw q k, l, t, Φ => ex q fun b => val ν h sk (k b) l t Φ
  | .ask (.inl e) _, _, _, _ => e.elim
  | .ask (.inr m) k, l, t, Φ => ex (h l.length (ν.digest sk m) t) fun r =>
      val ν h sk (k (ν.answer sk m r.1)) ((m, ν.answer sk m r.1) :: l) r.2 Φ

variable (ν : Nonced Γ N D)
theorem val_le_one (h : ℕ → D → τ → PMF (N × τ)) (sk : Γ.SK) (p : Asks Γ α) (l : Log Γ) (t : τ)
    {Φ : α × Log Γ → ℝ≥0∞} (hΦ : ∀ r, Φ r ≤ 1) : val ν h sk p l t Φ ≤ 1 := by
  induction p generalizing l t with
  | ret a => exact hΦ _
  | draw q k ih => exact ex_le_one _ fun b => ih b l t
  | ask x k ih =>
    rcases x with e | m
    · exact e.elim
    · exact ex_le_one _ fun r => ih _ _ _
/-- Two sources that agree from request `l.length` on give the same mean. -/
theorem val_congr (h h' : ℕ → D → τ → PMF (N × τ)) (sk : Γ.SK) (p : Asks Γ α) (l : Log Γ) (t : τ)
    (Φ : α × Log Γ → ℝ≥0∞) (e : ∀ i d t, l.length ≤ i → h i d t = h' i d t) : val ν h sk p l t Φ = val ν h' sk p l t Φ := by
  induction p generalizing l t with
  | ret a => rfl
  | draw q k ih => exact congrArg (ex q) (funext fun b => ih b l t e)
  | ask x k ih =>
    rcases x with x | m
    · exact x.elim
    · show ex _ _ = ex _ _
      rw [e _ _ _ le_rfl]
      exact congrArg (ex _) (funext fun r => ih _ _ _ fun i d t c => e i d t (by simp at c; omega))

/-- A run beside a host of any environment, with the nonces from programs. -/
theorem ex_sourced {Q : Type} {R : Q → Type} {σ : Type} (g : (x : Q) → σ → PMF (R x × σ)) (src : ℕ → D → Prog Q R N)
    (sk : Γ.SK) (p : Asks Γ α) (l : Log Γ) (s : σ) (Φ : α × Log Γ → ℝ≥0∞) :
    (ex (lawWith g (p.serve (sourced ν src sk) l) s) fun r => Φ r.1) =
      val ν (fun i d s => lawWith g (src i d) s) sk p l s Φ := by
  induction p generalizing l s with
  | ret a => exact ex_pure _ _
  | draw q k ih => exact (ex_bind _ _ _).trans (congrArg (ex q) (funext fun b => ih b l s))
  | ask x k ih =>
    rcases x with x | m
    · exact x.elim
    · refine (congrArg (ex · _) (lawWith_bind _ _ s)).trans ((ex_bind _ _ _).trans ?_)
      rw [sourced, lawWith_map, ex_map]
      exact congrArg (ex _) (funext fun r => ih _ _ r.2)

/-- The signer on uniform nonces. -/
abbrev uniformly (N : Type) [Fintype N] [Nonempty N] (D : Type) : ℕ → D → Unit → PMF (N × Unit) :=
  fun _ _ t => (unif N).map (·, t)
theorem ex_runs [Fintype N] [Nonempty N] (hν : ν.Exact) (sk : Γ.SK) (p : Asks Γ α) (l : Log Γ) (Φ : α × Log Γ → ℝ≥0∞) :
    ex (runs sk p l) Φ = val ν (uniformly N D) sk p l () Φ := by
  induction p generalizing l with
  | ret a => exact (congrArg (ex · Φ) (runs_ret sk a l)).trans (ex_pure _ _)
  | draw q k ih => exact (congrArg (ex · Φ) (runs_draw sk q k l)).trans ((ex_bind _ _ _).trans
      (congrArg (ex q) (funext fun b => ih b l)))
  | ask x k ih =>
    rcases x with x | m
    · exact x.elim
    · refine (congrArg (ex · Φ) (runs_ask sk m k l)).trans ((ex_bind _ _ _).trans ?_)
      rw [hν, ex_map]
      show _ = ex ((unif N).map _) _
      rw [ex_map]
      exact congrArg (ex _) (funext fun y => ih _ _)
/-- The hedged signer with the seed `κ`. -/
abbrev hedging [Fintype Rnd] [Nonempty Rnd] (F : K → Rnd × D → N) (κ : K) : ℕ → D → Unit → PMF (N × Unit) :=
  fun _ d t => (unif Rnd).map fun r => (F κ (r, d), t)
theorem ex_runs_hedged [Fintype Rnd] [Nonempty Rnd] [Fintype K] [Nonempty K] (F : K → Rnd × D → N) (sk : Γ.SK) (κ : K)
    (p : Asks Γ α) (l : Log Γ) (Φ : α × Log Γ → ℝ≥0∞) :
    ex (runs (Γ := hedged ν F) (sk, κ) p l) Φ = val ν (hedging F κ) sk p l () Φ := by
  induction p generalizing l with
  | ret a => exact (congrArg (ex · Φ) (runs_ret (Γ := hedged ν F) _ a l)).trans (ex_pure _ _)
  | draw q k ih => exact (congrArg (ex · Φ) (runs_draw (Γ := hedged ν F) _ q k l)).trans ((ex_bind _ _ _).trans
      (congrArg (ex q) (funext fun b => ih b l)))
  | ask x k ih =>
    rcases x with x | m
    · exact x.elim
    · refine (congrArg (ex · Φ) (runs_ask (Γ := hedged ν F) _ m k l)).trans ((ex_bind _ _ _).trans ?_)
      refine ((congrArg (ex · _) (distr_draw (unif Rnd) _)).trans ((ex_bind _ _ _).trans ?_)).trans (ex_map _ _ _).symm
      exact congrArg (ex _) (funext fun r => (congrArg (ex · _) (distr_ret _)).trans ((ex_pure _ _).trans (ih _ _)))

theorem true_eq_ex (p : PMF Prop) : p True = ex p ind := by
  rw [apply_eq_ex]; congr 1; funext P; by_cases h : P <;> simp [h, ind]

/-! ## The values -/
namespace Game
variable (G : Game Γ)
/-- The judge's verdict as a weight. -/
def J (z : G.Z) (r : G.A × Log Γ) : ℝ≥0∞ := G.judge z r True
theorem J_le_one (z : G.Z) (r : G.A × Log Γ) : G.J z r ≤ 1 := PMF.coe_le_one _ _
theorem uniform_eq [Fintype N] [Nonempty N] (hν : ν.Exact) :
    G.uniform = (ex G.first fun z => val ν (uniformly N D) (G.key z) (G.play z) [] () (G.J z)).toReal := by
  rw [uniform, bind_apply_ex]
  congr 1; refine congrArg (ex _) (funext fun z => ?_)
  rw [bind_apply_ex]; exact ex_runs ν hν _ _ _ _
theorem hidden_eq [Fintype N] [Nonempty N] [Fintype K] [Nonempty K] [Fintype Rnd] [Nonempty Rnd] (F : K → Rnd × D → N) :
    G.hidden ν F = (ex (unif K) fun κ => ex G.first fun z => val ν (hedging F κ) (G.key z) (G.play z) [] () (G.J z)).toReal := by
  rw [hidden, bind_apply_ex]
  congr 1; refine congrArg (ex _) (funext fun κ => ?_)
  rw [bind_apply_ex]; refine congrArg (ex _) (funext fun z => ?_)
  rw [bind_apply_ex]; exact ex_runs_hedged ν F _ κ _ _ _
theorem known_eq [Fintype N] [Nonempty N] [Fintype K] [Nonempty K] [Fintype Rnd] [Nonempty Rnd] (F : K → Rnd × D → N)
    (seed : G.Z → K) : G.known ν F seed =
      (ex G.first fun z => val ν (hedging F (seed z)) (G.key z) (G.play z) [] () (G.J z)).toReal := by
  rw [known, bind_apply_ex]
  congr 1; refine congrArg (ex _) (funext fun z => ?_)
  rw [bind_apply_ex]; exact ex_runs_hedged ν F _ _ _ _ _
/-- A game with its nonces from a source, under any host. -/
theorem ex_withSource {Q : Type} {R : Q → Type} {σ : Type} (g : (x : Q) → σ → PMF (R x × σ))
    (src : G.Z → ℕ → D → Prog Q R N) (s : σ) : (ex (lawWith g (G.withSource ν src) s) fun r => ind r.1) =
      ex G.first fun z => val ν (fun i d s => lawWith g (src z i d) s) (G.key z) (G.play z) [] s (G.J z) := by
  rw [withSource, lawWith_sample_seq, ex_bind]
  refine congrArg (ex _) (funext fun z => ?_)
  rw [lawWith_seq, ex_bind, ← ex_sourced ν g (src z) (G.key z) (G.play z) [] s]
  refine congrArg (ex _) (funext fun r => ?_)
  rw [lawWith_sample, ex_map, J, true_eq_ex]
end Game

/-- The chance of a true result under the closed environment. -/
theorem pr_closed (p : Prog Empty (fun _ => Unit) Prop) :
    Env.closed.Pr p = (ex (lawWith Env.closed.answer p ()) fun r => ind r.1).toReal := by
  rw [Env.Pr, Env.law, true_eq_ex]
  refine congrArg ENNReal.toReal ((ex_bind _ _ _).trans ((ex_pure _ _).trans (ex_map _ _ _)))

end LowerBounds.Trapdoor.Hedged
