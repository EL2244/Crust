import MoulinHelped.Probed.Proof.Plan
/-! # The game with tests at a fixed table, the cut on torn shares, and the simulator over the ideal signer -/
open Common.Hop Moulin.Proof.Box MoulinMajority MoulinMajority.IdealSigner MoulinHelped.Sim MoulinHelped.Fast
noncomputable section
namespace MoulinHelped
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {α : Type}

theorem answerProbed_peek {m : Type → Type 1} [Monad m] (η : Hooks G m) (s : State G) (c r) :
    State.answerProbed η (.peek c r) s = match s.runs[c]?, s.fast.waits.lookup c with
    | some a, some k => (·, s) <$> State.peekProbed η a s ((s.fast.marks.lookup (a.party, a.transcript)).getD 0) (k r 0)
    | _, _ => pure (.other, s) := by
  simp only [State.answerProbed]
  cases s.runs[c]? <;> cases s.fast.waits.lookup c <;> rfl
theorem fixed_probe (g : Oracles) {η : Hooks G X} (h : ∀ {β : Type} (p : X β), η.lift p = p) (s : State G) (c r) :
    fixed g (State.answerProbed η (.peek c r) s) = PMF.pure (s.probed g c r, s) := by
  have one (a : OnlineRun G) (y : Vals) (p : PostCommit G Unit) : fixed g (State.peekProbed η a s y p) =
      PMF.pure (match p.head g with | .send f _ => if f.holds y then f.step else .commit | _ => .other) := by
    induction p with
    | ask z k ih => show fixed g (η.lift (s.serve a z) >>= _) = _; rw [h, fixed_bind, fixed_serve, PMF.pure_bind]; exact ih _
    | _ => rfl
  rw [answerProbed_peek, State.probed]
  cases s.runs[c]? <;> cases s.fast.waits.lookup c <;> try rfl
  dsimp only; rw [fixed_map, one, PMF.pure_map]; rfl
theorem onBox_probe (g : Oracles) (s : State G) (c r l) :
    onBox G g (State.answerProbed Sim.hooks (.peek c r) s) l = PMF.pure ((s.probed g c r, s), l) := by
  have one (a : OnlineRun G) (y : Vals) (p : PostCommit G Unit) : onBox G g (State.peekProbed Sim.hooks a s y p) l =
      PMF.pure ((match p.head g with | .send f _ => if f.holds y then f.step else .commit | _ => .other), l) := by
    induction p with
    | ask z k ih =>
      show onBox G g (viaIdeal (s.serve a z) >>= _) l = _
      rw [onBox_bind, onBox_boxed, fixed_serve, PMF.pure_map, PMF.pure_bind]; exact ih _
    | _ => rfl
  rw [answerProbed_peek, State.probed]
  cases s.runs[c]? <;> cases s.fast.waits.lookup c <;> try rfl
  dsimp only; rw [onBox_map, one, PMF.pure_map]; rfl
section
variable {m : Type → Type 1} [Monad m] (η : Hooks G m) (first : World G → PrepRun G → PrepResult G → m (Party G → OutputShares))
theorem hostProbed_other {x : Move G} (h : ∀ c r, x ≠ .online (.peek c r)) (z) : host (modeProbed η first) x z = host (mode η first) x z := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _ | _ | _ | _) <;> first | rfl | exact absurd rfl (h _ _)
theorem hostProbed_peek [LawfulMonad m] (c r) (z : GameState G) : host (modeProbed η first) (.online (.peek c r)) z =
    (fun y => (y.1, z.1, y.2)) <$> State.answerProbed η (.peek c r) z.2 := by
  show _ <$> (State.answerProbed η (.peek c r) z.2 >>= fun x => pure ((x.1, z.1), x.2)) = _
  rw [← map_eq_pure_bind, Functor.map_map]
end
theorem peek_or (x : Move G) : (∃ c r, x = .online (.peek c r)) ∨ ∀ c r, x ≠ .online (.peek c r) :=
  (Classical.em _).imp_right fun h c r e => h ⟨c, r, e⟩

theorem endsP : EndsP := by
  intro G α g last A _ _
  have ok := later_ok g last
  refine ⟨⟨ok.most, ⟨ok.lost.1, ok.lost.2.1, ok.lost.2.2.1, fun x s hs r hr => ?_⟩, ok.kin⟩, ?_⟩
  · cases x with
    | peek c q => obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hs
    | _ => exact ok.lost.2.2.2 _ s hs r hr
  rw [show (gameProbed last).play A = _ from play_on Ora.law _ _ _ A]
  rw [show ∀ (H : (x : Move G) → GameState G → X (x.Reply × GameState G)) (L : α → GameState G → X Bool),
    play (pure ((), (GameState.init : GameState G))) H L A = (A ()).serve H GameState.init >>= fun r => L r.1 r.2 from
      fun _ _ => rfl]
  refine (fixed_run g _ (fun a (z : GameState G) => last a z.2) (A ()) GameState.init).trans ?_
  refine (val_embed _ _ _ _ (fun z => (z.1, z.2, false)) (fun x z => ?_) (fun a z => ?_) (A ()) GameState.init).symm
  · obtain ⟨c, r, rfl⟩ | h := peek_or x
    · refine (stepP_peek (U := later G g) ..).trans ?_
      rw [coreProbed, hostProbed_peek, fixed_map, fixed_probe g (fun _ => rfl), PMF.pure_map, PMF.pure_map]; rfl
    refine (stepP_other (U := later G g) _ _ h _).trans ?_
    rw [coreProbed, hostProbed_other _ _ h]
    simp only [step, host, fixed_map, StateT.run]
    rw [(fixHom_carries g).answer Task.plan x z.1]
    simp only [fixHom, PMF.map_comp]
    rfl
  · simp only [paid, Bool.false_eq_true, if_false]

theorem cutsP : CutsP := by
  intro G g A
  refine val_split (stepP (leftMode g) (tests g)) (fun a z => paid g (adversaryWins true) a z.2) (fun a z => lined g a z.2)
    (fun a z => payOn g State.Split a z.2) (fun o z => ?_) (A ()) _
  simp only [paid, payOn, lined]
  by_cases h : z.2.2 = true
  · simp [h]
  · by_cases h' : z.2.1.Split
    · simp only [h, h', if_true, if_false, Bool.false_eq_true]
      exact (PMF.coe_le_one _ _).trans le_self_add
    · simp [h, h', show ¬ z.2.1.Torn from fun c => h' (Key.split_of_shares c)]

theorem simProbed_run (A : Adversary G Win) :
    (simulatorProbed G).run A () = (A ()).serve (host (modeProbed Sim.hooks firstCommit)) .init >>= fun r => Sim.last r.1 r.2.2 := by
  have : (simulatorProbed G).run A () = aside (simulator G).ν
      (lowered ((A ()).serve (host (modeProbed Sim.hooks firstCommit)) .init >>= fun r => Sim.last r.1 r.2.2)) := by
    rw [lowered, Hop.via_bind, Hop.via_serve]; rfl
  rw [this]
  refine (congrArg (Prod.fst <$> ·) (keeps_lowered _ _ _)).trans ?_
  rw [Functor.map_map]
  exact LawfulFunctor.id_map _
theorem unrollsP_at (g : Oracles) (A : Adversary G Win) : fixed g ((idealGame G.caps).play ((simulatorProbed G).run A)) true =
    worthP (simMode g) (tests g) (simPay g) (A ()) (GameState.init.2, []) := by
  let H := host (modeProbed (Sim.hooks (G := G)) firstCommit)
  let B := MoulinMajority.IdealSigner.answer G.caps (MoulinMajority.IdealSigner.step G.caps)
  have e : (idealGame G.caps).play ((simulatorProbed G).run A) = (A ()).serve (Law.nest H B) (GameState.init, []) >>= fun r =>
      (Sim.last r.1 r.2.1.2).serve B r.2.2 >>= fun y => verdict y.1 y.2 := by
    rw [show (idealGame G.caps).play ((simulatorProbed G).run A) = _ from play_on Box.Ora.law _ _ _ _]
    simp only [play, pure_bind, simProbed_run, Law.serve_serve, map_eq_pure_bind, Up.serve_bind, LawfulMonad.bind_assoc, H, B]
    rfl
  rw [e]
  refine (fixed_run g _ (fun o (z : GameState G × List KeyState) =>
    (Sim.last o z.1.2).serve B z.2 >>= fun y => verdict y.1 y.2) (A ()) (GameState.init, [])).trans ?_
  refine (val_embed _ _ _ _ (fun z => (z.1.1, z.1.2, z.2)) (fun x z => ?_) (fun o z => ?_) (A ()) (GameState.init, [])).symm
  · have on (p : OverIdeal (x.Reply × GameState G)) :
        fixed g (p.serve (MoulinMajority.IdealSigner.answer G.caps (MoulinMajority.IdealSigner.step G.caps)) z.2) = onBox G g p z.2 := rfl
    obtain ⟨c, r, rfl⟩ | h := peek_or x
    · refine (stepP_peek (U := onSign G g) ..).trans ?_
      simp only [Law.nest, H, B, Up.fixed_map]
      rw [on, hostProbed_peek, onBox_map, onBox_probe, PMF.pure_map, PMF.pure_map, PMF.pure_map]; rfl
    refine (stepP_other (U := onSign G g) _ _ h _).trans ?_
    simp only [step, StateT.run]
    rw [(boxHom_carries g).answer Task.plan x z.1.1]
    simp only [boxHom, Law.nest, H, B, hostProbed_other _ _ h]
    simp only [host, Up.fixed_map, PMF.map_comp]
    rw [on, onBox_map, PMF.map_comp]
    rfl
  · rw [Up.fixed_bind]
    exact (bind_true _ _).symm
theorem unrollsP : UnrollsP := fun _ g A => unrollsP_at g A
end MoulinHelped
