import Shamir.EndToEnd.Defs
import Rep3.EndToEnd.KeysLazy
/-! Keys that are drawn when first used may as well be drawn at the start, and so may the coins of key generation. -/
namespace Faest.Shamir.E2E.Keys
open Prog hiding pure bind
open Rep3 (Output)
open Rep3.E2E.Keys (Mean patch lazily_simulate lazily_lift)
variable {α σ : Type}
variable (D : Scenario)

theorem mean_keys (h : Handler (Boxes D.G) Sig.empty σ) (f : α → σ → Rat) (p : Prog (Needs D.G) α) (c s) :
    Mean (fun κ : KeyFn D.G => ((p.lift (S := Needs D.G) (D.fixKeys (patch c κ))).simulate h s).expect fun r => f r.1 r.2)
      (((p.simulate (keys D.G) c).simulate h s).expect fun r => f r.1.1 r.2) := by
  induction p generalizing c s with
  | pure a => exact .const (f a s)
  | unif m k ih => simp only [lift_unif, simulate_unif, expect_unif]; exact .average fun i => ih i c s
  | query q k ih =>
    cases q with
    | box m =>
      simp only [lift_query, simulate_query, Scenario.fixKeys, keys, ask, query_bind, pure_eq, pure_bind', expect_bind]
      exact .expected _ fun r => ih r.1 c r.2
    | key x =>
      simp only [lift_query, simulate_query, Scenario.fixKeys, keys, pure_bind', simulate_bind, lazily_simulate, expect_bind, expect_pure]
      exact Mean.lazy (fun v κ => (((k v).lift (S := Needs D.G) (D.fixKeys κ)).simulate h s).expect fun r => f r.1 r.2) x c
        fun v c => ih v c s

theorem mean_prf (f : α → Rat) (p : Prog (Static.PrfSig D.G) α) (c) :
    Mean (fun κ : KeyFn D.G => (p.lift (S := Static.PrfSig D.G) (D.fixPrf (patch c κ))).expect f)
      (Thr.ex D.H (p.simulate (Static.realPrf D.prf) c) fun r => f r.1) := by
  have lz (x : Static.KeyName D.G) (c g) :
      Thr.ex D.H (Group.lazily (bits (2 * D.G.C.P.lam)) x c) g = (Group.lazily (bits (2 * D.G.C.P.lam)) x c).expect g := by
    rw [Thr.ex, Thr.under, lazily_lift]
  induction p generalizing c with
  | pure a => exact .const (f a)
  | unif m k ih => simp only [lift_unif, simulate_unif, expect_unif, Thr.ex_unif]; exact .average fun i => ih i c
  | query q k ih =>
    cases q with
    | ro q => exact ih (D.H q) c
    | coins x y =>
      simp only [simulate_query, Static.realPrf, bind_eq, pure_eq, Thr.ex_bind, Thr.ex_pure, lz]
      exact Mean.lazy (fun v κ => ((k (D.prf.coins v y)).lift (S := Static.PrfSig D.G) (D.fixPrf κ)).expect f) x c
        fun v c => ih _ c
    | mask x y =>
      simp only [simulate_query, Static.realPrf, bind_eq, pure_eq, Thr.ex_bind, Thr.ex_pure, lz]
      exact Mean.lazy (fun v κ => ((k (D.prf.mask v y)).lift (S := Static.PrfSig D.G) (D.fixPrf κ)).expect f) x c
        fun v c => ih _ c

/-! ## Key generation runs at most once -/
variable (M : Simulation D.G)

def generation : Prog Sig.empty Output := D.runProgram .keyGen ⟨0, 0⟩ fun _ _ => []

theorem already (kg) (X : Prog (Boxes D.G) α) (s : Scenario.Boxed D.G) (h : (s .keyGen).2.isSome = true) :
    X.simulate (D.idealBoxes M (D.runWith kg)) s = X.simulate (D.idealBoxes M D.runProgram) s := by
  induction X generalizing s with
  | pure a => rfl
  | unif m k ih => exact congrArg (Prog.unif m) (funext fun i => ih i s h)
  | query m k ih =>
    simp only [simulate_query, Scenario.idealBoxes, bind_assoc', pure_bind']
    refine congrArg _ (funext fun I => ?_)
    by_cases e : m.job = .keyGen
    · obtain ⟨o, ho⟩ := Option.isSome_iff_exists.1 h
      simp only [e, ho, pure_bind']
      exact ih _ _ (by simp)
    · simp only [Scenario.runWith, ite_eq_right e]
      exact congrArg _ (funext fun out => ih _ _ (by rwa [update_other _ _ (Ne.symm e)]))

theorem upfront (X : Prog (Boxes D.G) α) (s f) : (X.simulate (D.idealBoxes M D.runProgram) s).expect f =
    (generation D).expect fun kg => (X.simulate (D.idealBoxes M (D.runWith kg)) s).expect f := by
  induction X generalizing s with
  | pure a => simp only [simulate_pure, expect_const]
  | unif m k ih => simp only [simulate_unif, expect_unif, ih]; exact (expect_avg_comm _ _).symm
  | query m k ih =>
    simp only [simulate_query, Scenario.idealBoxes, expect_bind, expect_pure]
    rw [expect_comm (generation D)]
    refine congrArg _ (funext fun I => ?_)
    split
    · simp only [expect_bind, expect_pure]
      by_cases e : m.job = .keyGen
      · simp only [e, Scenario.runWith, ite_true, expect_pure]
        refine congrArg (generation D).expect (funext fun kg => ?_)
        rw [already D M kg _ _ (by simp)]
      · simp only [Scenario.runWith, ite_eq_right e, ih]
        exact expect_comm _ _ _
    · exact ih _ _

end Faest.Shamir.E2E.Keys
