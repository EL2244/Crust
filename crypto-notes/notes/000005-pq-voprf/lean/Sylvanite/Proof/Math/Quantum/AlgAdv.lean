import Sylvanite.Spec.Math.Quantum.AlgAdv
import Sylvanite.Proof.Math.Quantum.AlgCost
import Sylvanite.Proof.Math.Oracle.Split
import Sylvanite.Spec.Games
/-!
A quantum program that is run on a lazily sampled table has the law of a quantum algorithm with no
random oracle: the one that runs it on the compressed oracle.
-/
open ENNReal
namespace Sylvanite.Quantum
open Sylvanite.Comp hiding pure
set_option linter.unusedSectionVars false

theorem wp_sim_state {B X σ τ α : Type} [Fintype B] {RX : X → Type} (e : σ → τ)
    (k : ∀ x, σ → KProg B (RX x × σ)) (k' : ∀ x, τ → KProg B (RX x × τ))
    (step : ∀ x s f ψ, wp (k x s) (fun o => f (o.1, e o.2)) ψ = wp (k' x (e s)) f ψ)
    (c : Comp X RX α) (s f ψ) :
    wp (c.sim k s) (fun o => f (o.1, e o.2)) ψ = wp (c.sim k' (e s)) f ψ := by
  induction c generalizing s ψ with
  | pure a => rfl
  | sample p c ih => exact ex_congr _ fun b _ => ih b s ψ
  | query x c ih =>
    rw [wp_sim_query, wp_sim_query, ← step]
    exact congrArg (wp _ · ψ) (funext fun o => funext fun φ => ih o.1 o.2 φ)

variable {Q Y α : Type} {R : Q → Type} {RY : Y → Type} [DecidableEq Q] [∀ q, Fintype (R q)]
  [∀ q, Nonempty (R q)] {M : Reg Q}

theorem den_map' {β : Type} (hash : ∀ q, Comp Y RY (R q)) (f : α → β) (c : Prog R M Y RY α) :
    den hash (f <$> c) = f <$> den hash c := by simp [den, map_def, sim_bind]

/-- The same as a quantum algorithm; `d` is returned after an abort, which never happens. -/
noncomputable def free (c : Prog R M (Q ⊕ Y) (SumR R RY) α) (L : Log Q R) (d : α) :
    Algo (M.withDb R ∅) Y RY α := (·.getD d) <$> (ops c L).run

/-- The program with its hash calls answered from a lazily sampled table. -/
noncomputable def lazily (c : Prog R M (Q ⊕ Y) (SumR R RY) α) (L : Log Q R) : Comp Y RY α :=
  Prod.fst <$> (den (fun q => ask (R := SumR R RY) (.inl q)) c).sim (keepR (ro (unif R))) L

/-- The calls `Y` answered by `G`. -/
def fixY (G : ∀ y, RY y) : ∀ x : Op R M ⊕ (Q ⊕ Y), Game R M (SumR OpR (SumR R RY) x)
  | .inl o => ask (R := SumR OpR APR) (.inl o)
  | .inr (.inl q) => ask (R := SumR OpR APR) (.inr (.ask q))
  | .inr (.inr y) => .pure (G y)

theorem ex_lazily (c : Prog R M (Q ⊕ Y) (SumR R RY) α) (L) (G : ∀ y, RY y) (f : α → ℝ≥0∞) :
    Ex ((lazily c L).eval G) f = Ex (law (c.subst (fixY G)) L) f := by
  set h : ∀ x : Q ⊕ Y, Log Q R → PMF (SumR R RY x × Log Q R) :=
    fun x s => (keepR (ro (unif R)) x s).eval G with hh
  have hr : ∀ (l : List Q) L, (readAll (fun q => ask (R := SumR R RY) (.inl q)) l).run h L =
      (readAll askP l).run roP L := fun l => by
    induction l with
    | nil => exact fun _ => rfl
    | cons q l ih =>
      intro L
      have : h (.inl q) L = ro (unif R) q L := eval_coin ..
      simp [readAll, ih, this, askP, roP]
  rw [lazily, eval_map, eval_sim, ← hh, law, ex_map, ex_map, ex_den, ex_den, sim_subst]
  refine wp_sim_state id _ _ (fun x s f ψ => ?_) c L _ _
  rcases x with (I | q) | q | y
  · refine Eq.trans ?_ (wp_sim_query (kstep askP roP) (.inl (.act I)) .pure s f ψ).symm
    rfl
  · refine Eq.trans ?_ (wp_sim_query (kstep askP roP) (.inl (.query q)) _ s f ψ).symm
    simp only [kstep, ← hh, hr]; rfl
  · refine Eq.trans ?_ (wp_sim_query (kstep askP roP) (.inr (.ask q)) _ s f ψ).symm
    simp only [kstep, hh, keepR, eval_coin, roP]; rfl
  · simp only [kstep, hh, keepR, wp_coin, eval_map, eval_ask, PMF.pure_map, ex_pure]; rfl

theorem ex_ops (c : Prog R M (Q ⊕ Y) (SumR R RY) α) (L) (G : ∀ y, RY y) (f : α → ℝ≥0∞) :
    Ex ((Algo.den (ops c L).run).eval G) (fun o => o.elim 0 f) = Ex ((lazily c L).eval G) f := by
  have h := ex_alg (D₂ := ∅) (R₂ := NoR) (fun e => e.elim) (fun y (u : Unit) => PMF.pure (G y, u))
    (c.subst regroup) L () fun o => f o.1
  rw [eval_eq_run, ex_map] at h
  have e : Algo.den (ops c L).run = Option.map Prod.fst <$>
      den (fun e => e.elim) (alg (D₂ := ∅) (R₂ := NoR) (c.subst regroup) L).run := by
    rw [Algo.den, ops, CProg.run, subst_map, den_map']; rfl
  rw [e, eval_map, ex_map, ex_lazily, law_eq_cval, cval, sim_subst]
  refine Eq.trans (ex_congr _ fun o _ => by cases o <;> rfl) (h.trans ?_)
  rw [sim_subst]
  refine wp_sim_state Prod.fst
    (fun x t => (regroup x).sim (coBy fun y (u : Unit) => PMF.pure (G y, u)) t)
    (fun x t => (fixY G x).sim co t) (fun x s f ψ => ?_) c (L, ()) (out fun o => f o.1) _
  rcases x with o | q | y
  · exact ((wp_sim_query ..).trans (wp_map ..)).trans (wp_sim_query co (.inl o) _ s.1 f ψ).symm
  · exact ((wp_sim_query ..).trans (wp_map ..)).trans
      (wp_sim_query co (.inr (.ask q)) _ s.1 f ψ).symm
  · refine ((wp_sim_query ..).trans (wp_map ..)).trans ?_
    rw [wp_coin, ex_pure]; rfl

theorem map_some_of_ex {p : PMF (Option α)} {p' : PMF α}
    (h : ∀ f, Ex p (fun o => o.elim 0 f) = Ex p' f) : p = p'.map some := by
  classical
  have hs : ∀ a, p (some a) = p' a := fun a => by
    have := h fun b => if b = a then 1 else 0
    rw [Ex, Ex, tsum_eq_single (some a), tsum_eq_single a] at this
    · simpa using this
    · intro b hb; simp [hb]
    · rintro (_ | b) hb
      · simp
      · simp [show b ≠ a from fun e => hb (e ▸ rfl)]
  have hn : p none = 0 := by
    have h1 := p.tsum_coe
    have h2 : ∑' o, (if o = none then 0 else p o) = 1 :=
      (tsum_congr fun o => by cases o <;> simp).trans ((h fun _ => 1).trans (ex_const _ _))
    rw [ENNReal.tsum_eq_add_tsum_ite none] at h1
    replace h1 : p none + 1 = 1 := by convert h1; convert h2.symm
    exact (ENNReal.add_left_inj one_ne_top).1 (h1.trans (zero_add 1).symm)
  ext (_ | a)
  · simp [hn]
  · rw [hs, PMF.map_apply, tsum_eq_single a] <;> simp +contextual [eq_comm]

/-- **The reduction needs no random oracle.** -/
theorem eval_free (c : Prog R M (Q ⊕ Y) (SumR R RY) α) (L) (d : α) (G : ∀ y, RY y) :
    (free c L d).den.eval G = (lazily c L).eval G := by
  have e : (free c L d).den = (·.getD d) <$> Algo.den (ops c L).run := by
    rw [Algo.den, free, den_map']; rfl
  rw [e, eval_map, map_some_of_ex (ex_ops c L G), PMF.map_comp]
  exact PMF.map_id _

/-- What the calls of a program cost once compiled. -/
def Price.prog (p : Price) (w : Y → ℕ) : Op R M ⊕ (Q ⊕ Y) → ℕ
  | .inl (.act _) => p.act
  | .inl (.query _) => 2 * p.swap + p.ctrl
  | .inr (.inl _) => p.read
  | .inr (.inr y) => w y

theorem cost_ops (p : Price) (w : Y → ℕ) {c : Prog R M (Q ⊕ Y) (SumR R RY) α} {n}
    (hc : c.Cost (p.prog w) n) (L) : (ops c L).Cost (Sum.elim p.op w) n := by
  refine (cost_alg p w (Cost.subst (fun x => ?_) hc) L).map _
  rcases x with (I | q) | q | y <;> exact Cost.ask _

end Sylvanite.Quantum
