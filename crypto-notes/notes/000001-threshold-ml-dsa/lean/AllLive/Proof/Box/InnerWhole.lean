import AllLive.Proof.Box.WholeRun
/-! # The simulator with the table at 48 bytes drawn whole or read by calls -/
noncomputable section
namespace AllLive.Proof.Steps
open Classical Common Common.Hop Function
open Finset hiding image
open Inner (Call look)
variable {β : Type} {r : Row} (C : Finset r.Party) (qs : ℕ) (h : Bytes → P Out)

theorem via_hash_look (c : Inner.Cover) (y : Bytes) : (look call c y).via h = look h c y := by
  unfold look; cases c y <;> simp only [Option.elim, Common.via_call, Common.via_pure]
theorem via_hash_challenges (o : Fin 8 → Out) : (Inner.challenges call o).via h = Inner.challenges h o := by
  simp only [Inner.challenges, Common.via_each, Common.via_map, Common.via_call]
theorem via_again (s : Inner.State r) (off : Pad r.bits) (others : Vec 6 Fq) (n : ℕ) :
    (Inner.again C call s off others n).via h = Inner.again C h s off others n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [Inner.again, Common.via_bind, Common.via_sample, Common.via_call, via_hash_challenges, Common.via_ite,
      Common.via_pure, ih]
theorem via_attempt (s : Inner.State r) (off : Pad r.bits) (others : Vec 6 Fq) (ok : Prop) :
    (Inner.attempt C call s off others ok).via h = Inner.attempt C h s off others ok := by
  simp only [Inner.attempt, Common.via_bind, Common.via_sample, via_hash_challenges, Common.via_ite, Common.via_pure, via_again]
theorem via_answer (x : Call r) (s : Inner.State r) : (Inner.answer C qs call x s).via h = Inner.answer C qs h x s := by
  cases x with
  | f y => simp only [Inner.answer, Common.via_map, via_hash_look]
  | start mu => rfl
  | bind m i off =>
    simp only [Inner.answer]
    rcases s.contents[m]? with _ | c
    · rfl
    · dsimp only
      simp only [Common.via_ite]
      split_ifs with h1 h2
      · simp only [Common.via_bind, Common.via_sample, Common.via_each, via_attempt, Common.via_ite, Common.via_pure]
      · simp only [Common.via_map, Common.via_sample]
      · rfl
  | flag m i streams =>
    simp only [Inner.answer]
    rcases s.contents[m]? with _ | c
    · rfl
    · dsimp only; split_ifs <;> simp only [Common.via_map, Common.via_sample, Common.via_pure]
  | respond m i want =>
    simp only [Inner.answer]
    rcases s.contents[m]? with _ | c <;> rfl
theorem via_ending (o : Bytes × Sig) (s : Inner.State r) : (Inner.ending call o s).via h = Inner.ending h o s := by
  simp only [Inner.ending, accepts, verify, recompute, digest, Common.via_bind, Common.via_pure, Common.via_map, via_hash_look]
/-- The run of a caller from a state of the simulator. -/
def innerRun (h : Bytes → P Out) (p : Prog (Call r) Call.Reply (Bytes × Sig)) (s : Inner.State r) : P Bool :=
  p.serve (Inner.answer C qs h) s >>= fun y => Inner.ending h y.1 y.2
theorem via_run (p : Prog (Call r) Call.Reply (Bytes × Sig)) (s : Inner.State r) :
    (innerRun C qs call p s).via h = innerRun C qs h p s := by
  induction p generalizing s with
  | ret a => exact via_ending h a s
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih =>
    have e (h' : Bytes → P Out) : innerRun C qs h' (.ask x k) s =
        Inner.answer C qs h' x s >>= fun y => innerRun C qs h' (k y.1) y.2 := Law.bind_assoc ..
    rw [e, e, Common.via_bind, via_answer]
    exact congrArg _ (funext fun y => ih y.1 y.2)
end AllLive.Proof.Steps
