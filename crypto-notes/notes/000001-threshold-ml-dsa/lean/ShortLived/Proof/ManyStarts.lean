import ShortLived.Proof.ManyPlan
import Common.Tools.Prog
/-! # The real game with many signers is game `U` -/
noncomputable section
namespace ShortLived.Many.Plan
open Common ShortLived ShortLived.Many Classical Function

variable (S : Signer) (W : Widths)

theorem stepWith_call (a : Rho × Mat) (m : ShortLived.Move S.X S.Off) (st : State S) :
    stepWith S call a m st = ShortLived.step S a m st := by
  cases m <;> rfl

theorem look_empty : look (fun _ : Bytes => (none : Option Out)) = call := rfl

/-- The signers of the game, read as the desk of a reduction with no set point. -/
def asDesk (g : Signers S) : Desk S := ⟨fun _ => none, fun j => (g.slots j).map Slot.real, fun _ => 0, g.next⟩

theorem makeAt_lt {U i : ℕ} (h : i < U) : makeAt S W U i = realSlot S := by
  simp [makeAt, h]

theorem update_map_real (f : ℕ → Option (State S)) (n : ℕ) (st : State S) :
    (fun j => ((update f n (some st)) j).map Slot.real) = update (fun j => (f j).map Slot.real) n (some (Slot.real st)) := by
  funext j; by_cases h : j = n
  · subst h; simp
  · simp [update_of_ne h]

theorem update_zero_shift (n : ℕ) : update (fun _ : ℕ => (0 : Vec 5 ℤ)) n 0 = fun _ => 0 := by
  funext j; by_cases h : j = n
  · subst h; simp
  · simp [update_of_ne h]

theorem step_asDesk (U : ℕ) (a : Rho × Mat) (x : Move S.X S.Off) (g : Signers S) :
    (fun r => (r.1, asDesk S r.2)) <$> Many.step S U a x g = simHost S U a (makeAt S W U) x (asDesk S g) := by
  cases x with
  | hash y => simp [Many.step, simHost, asDesk, look_empty]
  | new =>
    simp only [Many.step, simHost, asDesk]
    by_cases hU : g.next < U
    · simp only [hU, if_true, makeAt_lt S W hU, realSlot]
      simp [update_map_real]
    · simp only [hU, if_false]; rfl
  | signer j m =>
    simp only [Many.step, simHost, asDesk]
    cases h : g.slots j with
    | none => simp [look_empty]
    | some st =>
      simp only [Option.map_some, look_empty, stepWith_call, Functor.map_map]
      congr 1; funext r
      simp only [update_map_real]

theorem starts : Starts := fun S W U 𝒜 => by
  unfold chance game hyb played winsOn
  congr 1
  refine congrArg (fun f => sample (unif (Rho × Mat)) >>= f) (funext fun a => ?_)
  have e := serve_abs (asDesk S) (step_asDesk S W U a) (𝒜 a) ⟨fun _ => none, 0⟩
  have d0 : asDesk S ⟨fun _ => none, 0⟩ = Desk.empty := rfl
  rw [d0] at e
  rw [← e, bind_map_left]
  congr 1; funext r
  have hk : (fun j => (Option.map Slot.real (r.2.slots j)).bind Slot.key) = fun j => (r.2.slots j).bind (·.t) := by
    funext j; cases r.2.slots j <;> rfl
  have hs : (fun j k => (Option.map Slot.real (r.2.slots j)).bind (·.sessions k)) =
      fun j k => (r.2.slots j).bind (·.sessions k) := by
    funext j k; cases r.2.slots j <;> rfl
  simp only [asDesk, look_empty]
  rw [hk, hs]
end ShortLived.Many.Plan
