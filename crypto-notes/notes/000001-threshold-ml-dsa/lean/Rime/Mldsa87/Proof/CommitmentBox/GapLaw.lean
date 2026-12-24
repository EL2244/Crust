import Common.Hops.Proof.LawPlay
import Rime.Mldsa87.Proof.CommitmentBox.GapSim
open Common.Hop Rime.Lemmas.Binding
noncomputable section
namespace Rime.Mldsa87.Tokens.Gapping
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
open Rime.Lemmas.Binding (Ex)
variable {ρ : Row} {n M : ℕ} {Cn : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

theorem lazy_empty {α : Type} {W : Empty → Type} (ν : (e : Empty) → PMF (W e)) (p : Prog Empty W α) (T T' : Tab W) :
    lazy ν p T = lazy ν p T' := by rw [Subsingleton.elim T T']
theorem lazy_fixed {α : Type} (p : Prog Empty Nothing α) (T : Tab Nothing) :
    lazy (fun e : Empty => e.elim) p T = fixed (fun e => e.elim) p :=
  (lazy_empty _ p T _).trans (lazy_full _ (fun e => e.elim) p)
variable (A : Mat) (c : Cast ρ n) (f : Fin n → Dig → Pack ρ Cn M) (pre : Mat → Vec 8 Fq → PMF (Cast ρ n))
theorem sim (p : Prog (Call ρ n) Call.Reply Bool) (a : Fin n → Option Dig) :
    fixed (unpack f) (p.serve (hostS O pre) ((A, c), notes O A c f a)) =
      (lazy (fun e : Empty => e.elim) (p.serve (tapedH A (tapes O A c f)) a) fun _ => none).map
        fun r => (r.1, ((A, c), notes O A c f r.2)) := by
  induction p generalizing a with
  | ret b => exact (PMF.pure_map (fun r => (r.1, ((A, c), notes O A c f r.2))) (b, a)).symm
  | draw q k ih => exact (congrArg q.bind (funext fun b => ih b a)).trans (PMF.map_bind ..).symm
  | ask x k ih =>
    show fixed (unpack f) (hostS O pre x ((A, c), notes O A c f a) >>= fun r => (k r.1).serve (hostS O pre) r.2) =
      (lazy _ (tapedH A (tapes O A c f) x a >>= fun r => (k r.1).serve (tapedH A (tapes O A c f)) r.2) _).map _
    rw [fixed_bind, step, PMF.bind_map, lazy_fixed, lazy_fixed, fixed_bind, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    simp only [Function.comp]
    rw [ih r.1 r.2, lazy_fixed]
def hostL (x : Call ρ n) (s : σ₀ ρ n) : Prog (Empty ⊕ Side ρ n) (Two Nothing (Side.Ans Cn M)) (x.Reply × σ₀ ρ n) :=
  (solver O M pre).host x s
variable (B : Caller ρ n)
theorem solver_odds (y : Vec 8 Fq) : ENNReal.ofReal (odds ((solver O M pre).run B (A, y))) =
    Lemmas.Binding.Ex (pre A y) fun c => Lemmas.Binding.Ex (unif (Fin n → Dig → Pack ρ Cn M)) fun f =>
                     (tapedLaw A B (tapes O A c f)).map (fun r => c.flip != (r.1 && decide (c.fin (notes O A c f r.2)))) true := by
  rw [odds, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  show fixed _ (aside (Side.law M) ((((fun r => (A, ((A, r), fun _ => none))) <$> sample (pre A y)) : Prog (Empty ⊕ Side ρ n)
    (Two Nothing (Side.Ans Cn M)) (Mat × σ₀ ρ n)) >>= fun y' => (B y'.1).serve (hostL O pre) y'.2 >>= fun r =>
      (pure (r.2.1.2.flip != (r.1 && decide (r.2.1.2.fin r.2.2))) : Prog (Empty ⊕ Side ρ n) (Two Nothing (Side.Ans Cn M)) Bool))) true = _
  rw [fixed_aside, raise_bind, raise_map]
  show lazy (Side.law M) (Prog.draw (pre A y) fun c => raise ((B A).serve (hostL O pre) ((A, c), fun _ => none) >>= fun r =>
    (pure (r.2.1.2.flip != (r.1 && decide (r.2.1.2.fin r.2.2))) : Prog (Empty ⊕ Side ρ n) (Two Nothing (Side.Ans Cn M)) Bool)))
    (fun _ => none) true = _
  rw [lazy_draw, PMF.bind_apply]
  refine tsum_congr fun c => congrArg _ ?_
  rw [whole, PMF.bind_apply]
  refine tsum_congr fun f => congrArg _ ?_
  rw [raise_bind, raise_serve, fixed_bind]
  rw [show ((A, c), (fun _ => none : Fin n → Option Bool)) = ((A, c), notes O A c f fun _ => none) from rfl]
  rw [show (fun x s => raise (hostL O pre x s)) = hostS (M := M) O pre from rfl, sim, PMF.bind_map]
  show ((lazy _ _ _).bind (PMF.pure ∘ fun r : Bool × (Fin n → Option Dig) => c.flip != (r.1 && decide (c.fin (notes O A c f r.2))))) true = _
  rw [PMF.bind_pure_comp]; rfl
theorem table_eq (ts : Fin n → Tape ρ) (a : Fin n → Option Dig) :
    table B A ts a = (tapedLaw A B ts).map (fun r => r.1 && decide (r.2 = a)) true := by
  rw [table, chance_eq, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  show lazy (fun e : Empty => (e.elim : PMF (Nothing e))) ((B A).serve (tapedH A ts) (fun _ => none) >>=
    fun r : Bool × (Fin n → Option Dig) => (pure (r.1 && decide (r.2 = a)) : Prog Empty Nothing Bool)) (fun _ => none) true = _
  rw [← map_eq_bind, lazy_map]; rfl
theorem sum_table (ts : Fin n → Tape ρ) (P : (Fin n → Option Dig) → Prop) :
    ∑ a, table B A ts a * Lemmas.Binding.ind (P a) = (tapedLaw A B ts).map (fun r => r.1 && decide (P r.2)) true := by
  simp only [table_eq, PMF.map_apply, tsum_fintype, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rcases r with ⟨_ | _, s⟩
  · simp
  · by_cases h : P s
    · rw [Finset.sum_eq_single s (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      simp [h, Lemmas.Binding.ind]
    · rw [Finset.sum_eq_zero fun b _ => ?_]
      · simp [h]
      · by_cases hb : s = b
        · subst hb; simp [h, Lemmas.Binding.ind]
        · simp [hb]
end Rime.Mldsa87.Tokens.Gapping
