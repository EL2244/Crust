import Potluck.Static.Assemble
/-! The static game without the test of single use, with rule (a) read as one message. -/
namespace Faest.Static.Rules
open Prog hiding pure bind
open Thr (ex val under ex_bind ex_pure probWith_eq)
open Glue
variable {G : Group} (E : Setup G) {α : Type} (H : Query → G.C.Ans) (F : Prf G)

theorem sim_real (p : Prog G.C.O α) (s : Keyring G) :
    (hashing p).simulate (realPrf F) s = p.bind fun a => .pure (a, s) := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext ih)
  | query q k ih => exact congrArg (Prog.query q) (funext ih)

theorem all_real {P : α → Prop} {p : Prog (PrfSig G) α} (h : All P (p.lift (fixHash H))) (s) :
    All (fun r => P r.1) (under H (p.simulate (realPrf F) s)) := by
  simp only [under]
  induction p generalizing s with
  | pure a => exact h
  | unif n k ih => exact fun i => ih i (h i) s
  | query q k ih =>
    cases q with
    | ro q => exact ih (H q) h s
    | _ => rw [simulate_query, lift_bind]; exact Thr.Asm.skip fun r => ih r.1 (h r.1) r.2

theorem messages (hc : E.corrupt.length < G.t) (A : Forger G) :
    All (fun r => (∀ sid, G.Coordinated (·.msg) r.2.2 sid) → G.singleUse r.2.2 = true) ((play E A).lift (fixHash H)) := by
  simp only [play, bind_eq, pure_eq, lift_bind, lift_pure]
  refine Thr.Once.all_then fun kp => Thr.Once.all_then fun lbl => Thr.Once.all_then fun share => ?_
  refine (Votes.inv_run E (D := fun msg mu => mu = val H (G.C.digest kp.2 msg)) (pk := kp.2) (fixHash H)
    (fun msg => show val H (G.C.digest kp.2 msg) = _ from rfl) _).bind fun r h => all_pure.2 ?_
  exact Votes.singleUse hc h fun v hv w hw (e : v.msg = w.msg) => by rw [(h.valid v hv).2, (h.valid w hw).2, e]

theorem forges_le (hc : E.corrupt.length < G.t) (strong) (A : Forger G) :
    probWith H (forges E F strong A) ≤ probWith H (game E F strong A) + probWith H (breaksRules E F A) := by
  simp only [probWith_eq, forges, game, breaksRules, experiment, withPrf, bind_eq, pure_eq, simulate_bind, simulate_pure, sim_real,
    ex_bind, ex_pure]
  unfold ex
  rw [← expect_add]
  refine expect_mono_on (all_real H F (messages E H hc A) []) fun r h => ?_
  by_cases hr : ∀ sid, G.Coordinated (·.msg) r.1.2.2 sid
  · rw [h hr]
    exact (by grind : ∀ a b : Rat, 0 ≤ b → a ≤ a + b) _ _ (ind_nonneg _)
  · refine (by grind : ∀ a b c : Rat, a ≤ 1 → 0 ≤ b → c = 1 → a ≤ b + c) _ _ _ ?_ ?_ (by simp only [hr]; simp [ind])
    · exact Rat.le_trans (expect_mono _ fun _ => ind_le_one _) (by rw [expect_const]; exact Rat.le_refl)
    · exact Rat.le_trans (by rw [expect_const]; exact Rat.le_refl) (expect_mono _ fun _ => ind_nonneg _)

end Faest.Static.Rules
