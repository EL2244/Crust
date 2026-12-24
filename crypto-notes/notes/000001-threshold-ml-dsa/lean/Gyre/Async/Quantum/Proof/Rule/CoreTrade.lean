import Gyre.Async.Proof.Keys.Guess
import Gyre.Async.Quantum.Proof.Rule.Plan
open Gyre.Async.Game Common
noncomputable section
namespace Gyre.Async.Rule
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling Classical
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Coupling.Env L}

def hush (p : Game.Setup L) (τ : Place (V L) → V L) : Place (V L) → V L
  | .stream s b i l κ u => if p.pair s i l then 0 else τ (.stream s b i l κ u)
  | x => τ x
section Sim
variable (p : Game.Setup L) (u : Public) (H : Bytes → Common.Out) (τ τ' : Place (V L) → V L) (υ : MulCall (V L) → V L)
  (ς : SaltName (V L) → ℕ) (π : PadName L → V L)
theorem params_hush (circ strm) : p.params u (hush p τ) υ π circ strm = p.params u τ υ π circ strm := rfl
theorem own_hush : p.own u (hush p τ) τ' υ π = p.own u τ τ' υ π := by
  funext circ
  unfold Setup.own
  rw [params_hush]
  refine congrArg (fun strm => p.excused (p.params u τ υ π circ strm)) ?_
  funext s b i l key v
  simp only [hush]
  split_ifs <;> rfl
theorem move_hush : p.move (hush p τ) = p.move τ := rfl
theorem play_hush (m : Rec L) : p.play u H (hush p τ) τ' υ π m = p.play u H τ τ' υ π m := by
  funext a σ
  unfold Setup.play
  rw [own_hush]
theorem before_hush (m : Rec L) : p.before u H (hush p τ) τ' υ π m = p.before u H τ τ' υ π m := by
  funext x s pub st
  unfold Setup.before
  rw [own_hush]
theorem act_hush (a : Act ℕ (V L)) (m : Rec L) :
    p.answer u H (hush p τ) τ' υ ς π (.old (.act a)) m = p.answer u H τ τ' υ ς π (.old (.act a)) m := by
  simp only [Setup.answer, Setup.ahead, move_hush, play_hush, before_hush, own_hush]
end Sim

theorem swap_tau (z : Wide I) (y : Place (V L)) :
    (swap E z).1.τ y = if Hid E z.1 (.old (.hash y)) then third z.2 y else z.1.τ y := by
  split_ifs with h
  · refine inField_congr sidOf ?_
    simp only [Ω.raw, table, swap, h, if_true]
  · refine inField_congr sidOf ?_
    simp only [Ω.raw, table, swap, h, if_false]
theorem swap_hid (z : Wide I) : Hid E (swap E z).1 = Hid E z.1 :=
  hid_env ⟨fun _ _ _ _ => (swap_tau z _).trans (if_neg id), fun _ _ _ _ => (swap_tau z _).trans (if_neg id)⟩ rfl
theorem swap_swap (z : Wide I) : swap E (swap E z) = z := by
  have h := swap_hid (E := E) z
  obtain ⟨⟨⟨f, r⟩, t⟩, ψ⟩ := z
  rw [swap, h]
  simp only [swap, Prod.mk.injEq, and_true]
  constructor <;> funext y <;> split_ifs <;> rfl
theorem hush_swap (z : Wide I) : hush E.p (swap E z).1.τ = hush E.p z.1.τ := by
  funext y
  cases y with
  | stream s b i l κ u =>
    simp only [hush]
    split_ifs with h
    · rfl
    · exact (swap_tau z _).trans (if_neg fun k => h k.1)
  | _ => exact (swap_tau z _).trans (if_neg id)
theorem swap_answer (z : Wide I) (x : Call₂ (V L)) (m : Rec L) :
    E.p.answer E.u (swap E z).1.H (swap E z).1.τ (swap E z).1.τ' (swap E z).1.υ (swap E z).1.ς (swap E z).1.π x m =
      if Hid E z.1 x then pure (fake (third z.2) x, m)
      else E.p.answer E.u z.1.H z.1.τ z.1.τ' z.1.υ z.1.ς z.1.π x m := by
  rcases x with (y | _ | _ | a) | _ | _
  · have e := swap_tau (E := E) z y
    split_ifs at e ⊢ with h
    · cases y with
      | stream => exact congrArg (fun v => (pure (v, m) : Game.Sim (V L × Rec L))) e
      | _ => exact (h : False).elim
    · cases y <;> first | rfl | exact congrArg (fun v => (pure (v, m) : Game.Sim (V L × Rec L))) e
  · split_ifs <;> rfl
  · exact (if_neg id).symm
  · refine Eq.trans ?_ (if_neg id).symm
    rw [← act_hush, hush_swap, act_hush]
    rfl
  · exact (if_neg id).symm
  · split_ifs <;> rfl
theorem simH_swap (z : Wide I) (x : Call₂ (V L)) (g : Rec L × Coupling.ISt) : simH E (swap E z).1 x g =
    if Hid E z.1 x then (fake (third z.2) x, g) else simH E z.1 x g := by
  unfold simH
  rw [swap_answer]
  split_ifs <;> rfl
end Gyre.Async.Rule
