import Adaptive.Records.Witness.Toy
/-! # A fall: the simulator's cells fit the record that it made up -/
noncomputable section
namespace Adaptive.Records.Witness
open Classical Common Function Net
open scoped ENNReal

/-- Party false has made the message ±1 for party true. The one act makes true fall. -/
abbrev falls : Net Empty None Unit (ZMod 3) where
  P := Bool
  Pid := Unit
  Hd := Unit
  St := Bool × Bool
  Act := Unit
  View := Unit
  O := Empty
  Body _ := ZMod 3
  RO _ := Unit
  start := (fun b => ((), b, false)) <$> sample (unif Bool)
  out s := [(false, true, ⟨(), if s.1 then 1 else -1⟩)]
  owner _ _ := some true
  fell s p := s.2 ∧ p
  oracle y := y.elim
  act _ s := pure ((), s.1, true)
  take _ _ _ s := pure ((), s)
  win a s := pure (a = if s.1 then 1 else -1)
abbrev place : falls.Slot Unit := ⟨false, true, (), ()⟩
/-- It sends the message, makes the receiver fall, and takes the pad off the record. -/
def late : Unit → Prog (falls.Real Unit (Fin 2)) Real.Reply (ZMod 3) := fun _ => .ask (.seal 0 place) fun
  | some w => .ask (.pub (.act ())) fun _ => .ask (.peek (.pad place w.1)) fun p => .ret (w.2 - p.getD 0)
  | none => .ret 0
/-- It finds the message in both games. -/
def Fallen : Prop := falls.Grows ∧ Env.closed.Pr ((real 0).run late ()) = 1 ∧ Env.closed.Pr (falls.ideal ((simulator 0).run late)) = 1

theorem fallen : Fallen := by
  have a (b f) : At (N := falls) (b, f) place 0 (if b then 1 else -1) := rfl
  refine ⟨⟨fun _ _ => ⟨List.prefix_rfl, fun _ h => ⟨rfl, h.2⟩⟩, fun _ _ _ _ => ⟨List.prefix_rfl, fun _ => id⟩⟩, ?_, ?_⟩
  · rw [Env.Pr, real_run, pr_aside]
    refine (congrArg _ ((mean_congr _ fun e _ => ?_).trans (mean_const _ 1))).trans ENNReal.toReal_one
    simp only [ev_bind, ev_map, ev_left, mean_lawWith_map, mean_lawWith_sample, mean_lawWith_pure]
    refine (mean_congr _ fun b _ => ?_).trans (mean_const ..)
    have pk : (pick fun x : ZMod 3 => (falls.out (b, false))[0]? = some (place.src, place.dst, ⟨place.hd, x⟩)) = some (if b then 1 else -1) :=
      pick_eq (a b false) fun _ x => (a b false).unique x
    simp only [late, Prog.serve, ← Prog.bind_eq, ev_bind, records, pk, ev_map, sealBy, ev_pure]
    rw [ev_none rfl]
    refine (mean_congr _ fun t _ => ?_).trans (mean_const ..)
    rw [ev_none (update_of_ne (by simp) ..)]
    refine (mean_congr _ fun p _ => ?_).trans (mean_const ..)
    simp only [pub, ev_left, mean_lawWith_pure, Cell.slot, Slot.Bare, and_self, or_true, if_true, ev_map]
    rw [ev_some (update_self ..), ev_ret]
    exact ind_pos (by simp [book])
  · rw [Env.Pr, Env.law_true]
    refine (congrArg _ ((mean_congr _ fun e _ => ?_).trans (mean_const _ 1))).trans ENNReal.toReal_one
    simp only [ideal, mean_lawWith_seq, mean_lawWith_map, mean_lawWith_sample, mean_lawWith_pure]
    refine (mean_congr _ fun b _ => ?_).trans (mean_const ..)
    rw [mean_lawWith_serve]
    simp only [sim_run, aside, mean_lawWith_map, mean_lawWith_serve]
    refine (ev_bind (g := under Env.closed.answer falls.frames) (ν := Cell.law) (T := fun _ => none) (e := ((b, false), e)) _ _
      fun a _ u => ind (a = if u.1.1 then 1 else -1)).trans ((ev_below _ _).trans ((mean_lawWith_pure ..).trans ?_))
    simp only [late, Prog.serve, ← Prog.bind_eq, ev_bind, Sim.host, ev_pure]
    rw [if_pos (at_iff_head.2 ⟨_, a b false⟩), if_neg (by simp [Slot.Bare, Net.shown])]
    simp only [Sim.madeUp, List.find?_nil, List.length_nil, add_zero, le_refl, if_true, twin, ev_bind, ev_pure, Option.elim, ev_map, ev_sample]
    refine (mean_congr _ fun w _ => ?_).trans (mean_const ..)
    simp only [Prog.serve, ← Prog.bind_eq, ev_bind, Sim.host]
    rw [show ev _ _ (Sim.step _ _) _ _ _ = _ from ev_step _ _]
    simp only [frames, pub, mean_lawWith_pure]
    rw [if_pos (by simp [Slot.Bare, Cell.slot, Net.shown])]
    have pl : Sim.plain (T := Fin 2) ⟨falls.shown (b, true), update (fun _ => []) place [(0, w)], 0⟩ place 0 = some (if b then 1 else -1) :=
      pick_eq (by simp [Net.shown]) fun b' e => by simpa [Net.shown] using e.symm
    simp only [ev_map, Sim.read, update_self, List.find?_cons, decide_true, Option.elim, pl, ev_pure, ev_ret]
    exact ind_pos (by simp)
end Adaptive.Records.Witness
