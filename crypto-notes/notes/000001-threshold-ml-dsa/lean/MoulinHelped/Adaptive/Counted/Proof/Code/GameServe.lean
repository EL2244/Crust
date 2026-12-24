-- Counterpart under static corruption: `MoulinHelped.Counted.Proof.Programs.GameServe`.
import Cost.Proof.StepPick
import MoulinHelped.Adaptive.Counted.Proof.Code.GameServCase
open Common Cost MoulinMajority
noncomputable section
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option synthInstance.checkSynthOrder false
set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 200000
set_option exponentiation.threshold 400
set_option maxRecDepth 8000
namespace MoulinHelped.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Function Shared.Games Moulin.Proof MoulinHelped Cost.Val Common
open Cost.Data (code)
open Moulin.Engine (nth)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} (k : Kit G)

theorem serve_made : Made (2 ^ 20) fun c => ∀ E β π [Lends E G k β π] δ f n [Bad] (s : State G) a x ws wa wx, n < 2 ^ 299 →
    state β n s ws → lateRun β a wa → asked β a.own.2 x wx → (lateKind β G).ok x →
    Cost.Ex E δ (oraPort β f) (tuple [ws, wa, wx]) (s.serve a x)
           (fun y w => answered x y.1 w.fst ∧ state β (n + 1) y.2 w.snd ∧ y.2.runs = s.runs ∧ y.2.fast = s.fast) c (2 ^ 47 + 2 ^ 31 + 2 ^ 7 * π + 2 ^ 10 * f) := by
  refine ⟨Cost.pick (.comp .fst (placeCode 2)) [(serve_matrix G).code, (serve_weights G).code, (serve_spend G).code, (serve_picks G).code,
    (serve_store G).code, (serve_report G).code] 0, fun E β π L δ f n _ s a x ws wa wx hn hs ha hx ok => ?_,
    Sized.out.trans (by decide +kernel)⟩
  have := L.large
  have tag (j : ℕ) (e : wx.fst = num j) : run E (.comp .fst (placeCode 2)) (tuple [ws, wa, wx]) = pure (num j, 7) := e ▸ rfl
  have z : Nat.size 0 = 0 ∧ Nat.size 1 = 1 ∧ Nat.size 2 = 2 ∧ Nat.size 3 = 2 ∧ Nat.size 4 = 3 ∧ Nat.size 5 = 3 := by decide
  cases x with
  | matrix => exact (Ex.pick (tag 0 (by rw [show wx = _ from hx]; rfl)) rfl
      ((serve_matrix G).spec E β δ f n s a _ ws wa wx L.large.1 hn hs ha hx ok rfl)).mono (fun _ _ => id) (by omega)
  | weights => exact (Ex.pick (tag 1 (by rw [show wx = _ from hx]; rfl)) rfl
      ((serve_weights G).spec E β δ f n s a _ ws wa wx L.large.1 hn hs ha hx ok rfl)).mono (fun _ _ => id) (by omega)
  | spend => exact (Ex.pick (tag 2 (by obtain ⟨_, _, _, rfl, _⟩ := hx; rfl)) rfl
      ((serve_spend G).spec E β δ f n s a _ ws wa wx L.large.1 hn hs ha hx ok rfl)).mono (fun _ _ => id) (by omega)
  | offsets => exact (Ex.pick (tag 3 (by obtain ⟨_, _, _, _, rfl, _⟩ := hx; rfl)) rfl
      ((serve_picks G).spec E β δ f n s a _ ws wa wx L.large.1 hn hs ha hx ok rfl)).mono (fun _ _ => id) (by omega)
  | store => exact (Ex.pick (tag 4 (by obtain ⟨_, _, rfl, _⟩ := hx; rfl)) rfl
      ((serve_store G).spec E β δ f n s a _ ws wa wx L.large.1 hn hs ha hx ok rfl)).mono (fun _ _ => id) (by omega)
  | report => exact (Ex.pick (tag 5 (by obtain ⟨_, rfl, _⟩ := hx; rfl)) rfl
      ((serve_report G).spec E β δ f n s a _ ws wa wx L.large.1 hn hs ha hx ok rfl)).mono (fun _ _ => id) (by omega)
end MoulinHelped.Adaptive.Code
