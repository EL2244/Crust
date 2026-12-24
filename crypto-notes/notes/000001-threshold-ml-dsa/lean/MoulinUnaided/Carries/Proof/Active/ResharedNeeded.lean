import MoulinUnaided.Carries.Proof.Active.Board
import MoulinUnaided.Carries.Witness.ActiveReshare
import MoulinUnaided.Proof.Active.ResharedNeeded
/-! # Without its key toward an old party, the new party stores nothing -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active.Reshared
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools closedC keyFor)
open OneKey.Played (com all_sorted)

variable {T : Tools G₅} {old sid : ℕ} {α β K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
abbrev CfgC (T : Tools G₅) := Config (Unkeyed (τ := τ) (heardC caps T limits 5) T.suite)
def answerC (x : Move (Real (closedC caps T limits 5) T.suite)) (g : CfgC T) : Told T κ σ X (x.Reply × CfgC T) :=
  ((upC x).via fun y => .ask (.inl y) .ret).serve (reading (boardC caps T limits 5)) g
def FixedC : Event (Unkeyed (τ := τ) (heardC caps T limits 5) T.suite) → Prop | .corrupt j => j = 2 | _ => True
def StaticC (g : CfgC T) : Prop := ∀ e ∈ g.log.events, FixedC e
theorem staysC (x g) (h : StaticC g) : Leaves (fun r => StaticC r.2) (answerC (T := T) (κ := κ) (σ := σ) (X := X) x g) := by
  have one (y) := Witness.logged_answer (wired (τ := τ) (boardC caps T limits 5)) (FixedC (T := T))
    (fun _ _ _ _ _ _ _ => trivial) (fun _ _ h => h.elim) y
  refine Leaves.serve _ (fun y g h => ?_) _ _ h
  rcases y with y | y
  exacts [WireKeys.leaves_via (Leaves.serve _ one _ _ h) _, fun _ => h]
theorem lastC (L tags past view) (g : CfgC T) (h : StaticC g) : Must (Reads T old sid (κ := κ) (σ := σ) (X := X)) (fun r => ∀ y ∈ r.1, y.2 = [])
    (answerC (.step 3 0 (.inr (.view L, .passed (Place.at ⟨sid, mov old, none, view⟩) tags past))) g) := by
  have good {j} (q : j ≠ 2) : ¬ g.log.Corrupt j := fun c => q (h _ c)
  refine Must.bind (P := fun r => ∀ y ∈ r.1, y.2 = []) (Must.via (c := fun y => ∃ x, y = .inr (((sid, mov old), 1, 3), x) ∧
    T.suite.handle x.2.1 x.2.2.1 x = ((sid, mov old), 1, 3)) (fun _ ⟨x, e, q⟩ => e ▸ .inl ⟨x, rfl, q⟩) ?_) fun _ => id
  erw [carry_step (τ := τ)]
  rw [Model.answer]
  split_ifs
  swap; · exact nofun
  intro c
  show Must _ _ (((Unkeyed (τ := τ) (heardC caps T limits 5) T.suite).step 3 0 _ c (g.state 3)).serve
    ((Unkeyed (τ := τ) (heardC caps T limits 5) T.suite).link g.log.Corrupt 3) g.shared >>= _)
  refine Must.bind (P := fun r => r.1.1.2 = []) ?_ fun _ q y e => by cases e; exact q
  refine Must.serve (c := fun y : _ ⊕ (Unkeyed (τ := τ) (heardC caps T limits 5) T.suite).Ask => ∃ x, y = Sum.inr (Sum.inr (Suite.Prim.stream 1 x)) ∧
    T.suite.handle 3 1 x = ((sid, mov old), 1, 3) ∧ T.suite.handle x.2.1 x.2.2.1 x = ((sid, mov old), 1, 3))
    (P := fun r : (_ × List (Note τ)) × _ => r.1.2 = []) ?_ ?_ _
  · rintro _ z ⟨x, rfl, q, q'⟩
    simp only [Scheme.link, Suite.serve, if_neg (good (j := 3) (by decide)), if_neg (good (j := 1) (by decide)), q]
    exact .inl ⟨x, by rw [← q], q'⟩
  refine Must.bind (P := fun r => r.1 = False) (Must.via (c := fun y => ∃ x, y = .stream 1 x ∧ T.suite.handle 3 1 x = ((sid, mov old), 1, 3) ∧
    T.suite.handle x.2.1 x.2.2.1 x = ((sid, mov old), 1, 3)) (fun _ ⟨x, e, q⟩ => e ▸ .inl ⟨x, rfl, q⟩) ?_) fun r e => ?_
  · simp only [Sum.elim_inr, Suite.hear]
    split_ifs
    · rfl
    rw [Suite.tagged, show ((Place.at ⟨sid, mov old, none, view⟩, past) : T.suite.View).1.2.erase 3 = {0, 1, 2} from
      (by decide : ({0, 1, 2} : Finset ℕ).erase 3 = {0, 1, 2}), all_sorted (.inr rfl)]
    exact .inr fun _ => .inl ⟨_, rfl, rfl, rfl⟩
  · refine Must.of (Leaves.bind (P := fun r => r.1.1.2 = []) ?_ fun _ q => by
      exact Leaves.bind (Leaves.of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ => q)
    rw [e, heard_stepC]
    show Leaves _ (Prog.serve _ (Prog.via _ (ite _ _ _)) _)
    split_ifs
    · rfl
    show Leaves _ (Prog.serve _ (Prog.via _ (@ite _ True (propDecidable _) _ _)) _)
    rw [@if_pos _ (_) trivial, via_map, serve_map]
    exact Leaves.map _ (deaf _ L (fun _ _ => rfl) (fun _ => rfl) _)
attribute [local irreducible] answerC
theorem aheadC {p : NetC T α} {k : α → NetC T (List (Note τ))} {g} (h : StaticC g)
    (f : ∀ a g, StaticC g → Must (Reads T old sid) (fun r => r.1 ≠ some [.key key]) ((k a).run.serve (answerC (κ := κ) (σ := σ) (X := X)) g)) :
    Must (Reads T old sid) (fun r => r.1 ≠ some [.key key]) ((p >>= k).run.serve (answerC (κ := κ) (σ := σ) (X := X)) g) := by
  show Must _ _ (Prog.serve _ (p.run >>= _) _)
  rw [serve_seq]
  refine (Must.of (Leaves.serve _ staysC _ _ h)).bind fun ⟨r, g⟩ h => ?_
  cases r; exacts [nofun, f _ g h]
theorem echo_readsC (L view m) {g} (h : StaticC g) : Must (Reads T old sid) (fun r => r.1 ≠ some [.key key])
    ((echoC L ⟨sid, mov old, none, view⟩ m).run.serve (answerC (κ := κ) (σ := σ) (X := X)) g) := by
  rw [echoC]
  refine aheadC h fun t _ h => aheadC h fun t' g h => ?_
  show Must _ _ (Prog.serve _ ((goC ..).run >>= _) _)
  rw [goC, OptionT.run_mk, serve_seq, serve_map, serve_call, bind_map_left]
  refine (lastC _ _ _ _ g h).bind fun ⟨r, g⟩ e => ?_
  rcases r with _ | r
  · exact nofun
  · exact fun c => by cases (e r rfl).symm.trans (Option.some.inj c)
attribute [local irreducible] dealingC echoC goC needC resourceC EngineWire.Played.sessionC in
theorem relay_readsC {g} (h : StaticC g) : Must (Reads T old sid) (fun r => ¬ r.1) ((relayC T old sid).serve (answerC (κ := κ) (σ := σ) (X := X)) g) := by
  rw [relayC, serve_map]
  refine Must.bind (P := fun r => r.1 ≠ some [.key key]) ?_ fun _ => id
  exact aheadC h fun _ _ h => aheadC h fun _ _ h => aheadC h fun _ _ h => aheadC h fun _ _ h => aheadC h fun _ _ h => aheadC h fun _ _ h =>
    aheadC h fun ⟨_, _⟩ _ h => aheadC h fun _ _ h => aheadC h fun _ _ h => echo_readsC _ _ _ h
variable (q : Prog (Crossed.Asks (plan T) κ σ X) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) Unit)
attribute [local irreducible] Engine.crs EngineWire.matrix Common.each EngineWire.constants relayC
theorem named_readsC : Must (Reads T old sid) (¬ ·) (namedC (fun r _ => pure r) (movingC old sid q)) := by
  refine Must.after fun u => Must.bind (P := fun r => ¬ r.1) ?_ fun _ => id
  rw [upwardC, movingC, via_bind, serve_seq, via_via, serve_via]
  refine (Must.of (Leaves.serve (B := StaticC (T := T)) _ (fun _ _ h => by exact fun _ => h) _ _ fun e m => ?_)).bind fun r h => ?_
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 m
    exact Finset.mem_singleton.1 (Finset.mem_toList.1 hj)
  · rw [via_via, serve_via]
    refine (congrArg (fun H => Must (Reads T old sid) (fun r => ¬ r.1) ((relayC T old sid).serve H r.2)) (funext₂ fun x g => ?_)).mpr (relay_readsC h)
    rw [answerC]; exact congrArg (Prog.serve _ · g) (via_call ..)
theorem named_handsC {o : Crossed.Asks (plan T) κ σ X → Bool} (hq : q.Calls o 0) :
    (namedC (fun r _ => pure r) (movingC old sid q)).Calls (Sum.elim (Sum.elim (fun _ => false) o) fun _ => false) 0 := by
  have left {β : Type} (p : Prog (Ora G₅) (Ora.Ans _) β) : (p.via fun y => .ask (.inl (.inl y)) .ret : Told T κ σ X β).Calls
      (Sum.elim (Sum.elim (fun _ => false) o) fun _ => false) 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none p 0)
  refine (left _).bind (b := 0) fun u => Prog.Calls.bind (a := 0) (b := 0) (Prog.Calls.serve (o := Sum.elim (fun _ => false) o) (k := 1) (m := 0)
    (fun y g => ?_) (Prog.Calls.via (o := Sum.elim (fun _ => false) o) (k := 1) (m := 0) (fun y => ?_) (Prog.Calls.bind (a := 0) (b := 0) ?_ fun _ => ?_)) _)
    fun _ => left _
  · rcases y with y | y
    exacts [Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by cases y <;> exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0),
      ⟨(one_mul _).ge, fun _ => trivial⟩]
  · rcases y with y | y
    exacts [Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0), ⟨(one_mul _).ge, fun _ => trivial⟩]
  · exact Prog.Calls.via (k := 1) (m := 0) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) hq
  · exact Prog.Calls.via (o := fun _ => false) (k := 0) (fun y => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)
theorem neededC : NeededC := by
  intro T old sid K₀ X κ σ _ _ _ party F₀ Ψ q hq
  generalize eo : (Sum.elim _ _ : Crossed.Asks (plan T) κ σ X → Bool) = o at hq
  refine chance_zero (s := ((T.name sid, 1, 4), true)) (o := o) _ _ _ ?_ (fun _ _ _ => by subst eo; exact decide_eq_true rfl) ?_ _
  · refine Must.via ?_ (named_readsC q)
    rintro _ ⟨x, rfl, h⟩
    refine .inl ⟨_, .inr x, ((T.name sid, 1, 4), false), rfl, ?_, congrArg (Prod.mk _) (side (T := T) (old := old) (sid := sid))⟩
    show (MadeKeys.plan T).root (keyFor T (T.suite.handle x.2.1 x.2.2.1 x)) = _
    rw [h]; rfl
  · refine Prog.Calls.via (k := 1) (m := 0) (fun y => ?_) (named_handsC q hq)
    rcases y with ((_ | (_ | _) | _) | _) | _ <;> first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | trivial
end MoulinUnaided.Active.Reshared
