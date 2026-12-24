import MoulinUnaided.Carries.Proof.Active.Across
import MoulinUnaided.Proof.Active.Ties
/-! # With the readers dropped, the game is that of one key for each pair -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools openedC closedC)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants

variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {α β : Type}
def wideC (w : Log (Unkeyed (τ := τ) (heardC Q T L n) T.suite)) : Log (Unkeyed (τ := τ) (openedC Q T L n) T.suite) := ⟨w.pub, w.events.map fun
  | .step i k x o l => .step i k x o l | .corrupt i => .corrupt i⟩
theorem plain_wideC (w : Log (Unkeyed (τ := τ) (heardC Q T L n) T.suite)) : plain (wideC w) = acrossC (plain w) := by
  simp only [plain, wideC, acrossC, List.map_map]
  exact congrArg (Log.mk _) (congrArg (List.map · _) (funext fun e => by cases e <;> rfl))
theorem wide_corruptC (w : Log (Unkeyed (τ := τ) (heardC Q T L n) T.suite)) : (wideC w).Corrupt = w.Corrupt := by
  funext i
  simp only [Log.Corrupt, wideC, List.mem_map, eq_iff_iff]
  exact ⟨fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h, fun h => ⟨_, h, rfl⟩⟩
theorem wide_startedC (w : Log (Unkeyed (τ := τ) (heardC Q T L n) T.suite)) : (wideC w).Started = w.Started := by
  funext i k t
  simp only [Log.Started, wideC, List.mem_map, eq_iff_iff]
  exact ⟨fun ⟨o, l, e, h, c⟩ => by cases e <;> cases c; exact ⟨_, _, h⟩, fun ⟨o, l, h⟩ => ⟨o, l, _, h, rfl⟩⟩
def widenedC (g : Config (Unkeyed (τ := τ) (heardC Q T L n) T.suite)) : Config (Unkeyed (τ := τ) (openedC Q T L n) T.suite) :=
  ⟨wideC g.log, g.state, g.shared⟩
variable (hF : EngineWire.ForgetsC)
include hF
theorem ideal_forgetC (bad c y z) : ((heardC Q T L n).ideal bad c y z).via (forget T) = (openedC Q T L n).ideal bad c y z := by
  rcases y with _ | _ | _ | y
  · exact (via_map ..).trans (congrArg _ (forget_inner _))
  · rfl
  · rfl
  show Prog.via _ (ite _ _ _) = ite _ _ _
  split_ifs; · rfl
  rw [via_map, via_serve, ← (hF _ _ _ T.wider (rules n) L z.1.1 y z.1.2).1, serve_via]
  refine congrArg (_ <$> Prog.serve · _ _) (funext₂ fun x w => ?_)
  rcases x with x | x
  · exact (forget_inner _).trans (serve_call (OneKey.onStore Q) (Sum.inl x) w).symm
  · rfl
theorem wired_forgetC (bad c y z) : ((Unkeyed (τ := τ) (heardC Q T L n) T.suite).ideal bad c y z).via (forgets T) =
    (Unkeyed (τ := τ) (openedC Q T L n) T.suite).ideal bad c y z := by
  rcases y with y | ⟨j, x⟩ | ⟨a, j, r⟩ | _
  · exact (via_map ..).trans (congrArg _ ((forgets_inl _).trans (by rw [ideal_forgetC hF])))
  · cases c with
    | none => rfl
    | some i =>
      refine (via_map ..).trans (congrArg _ ?_)
      simp only [Suite.serve]; split_ifs <;> rfl
  · refine (via_map ..).trans (congrArg _ ((via_map ..).trans (congrArg _ ?_)))
    unfold Suite.lookup; cases z.2.1.G (a, j, r) <;> rfl
  · rfl
/-- The calls of a step, in both protocols. -/
def rewireC : (y : (Ora (Z.setup C R) ⊕ T.suite.Handle × T.suite.Input) ⊕ JoinedWhole.Want Q T.engine ⊕ T.suite.Prim) →
    (openedC Q T L n).Wired (τ := τ) T.suite (RO' := Two (OneKey.Ora.Ans (Z.setup C R)) fun _ : T.suite.Handle × T.suite.Input => T.suite.Stream)
      (Two (Two (Ora.Ans _) fun _ => T.suite.Stream) (Two (JoinedWhole.Want.Ans Q T.engine) (Suite.Prim.Ans T.suite)) y)
  | .inl y => (forgets T y).via fun z => .ask (.inl z) .ret
  | .inr y => .ask (.inr y) .ret
omit hF in
theorem step_rewireC (i k x c s) : ((Unkeyed (τ := τ) (heardC Q T L n) T.suite).step i k x c s).via (rewireC (L := L) (n := n)) =
    (Unkeyed (τ := τ) (openedC Q T L n) T.suite).step i k x c s := by
  have code {β : Type} (p : T.suite.Code β) : ((heardC Q T L n).code (τ := τ) T.suite p).via (rewireC (Q := Q) (L := L) (n := n)) =
      (openedC Q T L n).code (τ := τ) T.suite p := by rw [Protocol.code, via_via]; rfl
  simp only [via_bind, via_pure, code, via_serve, serve_via]
  refine congrArg _ (funext fun r => congrArg (· >>= _) (congrArg (Prog.serve · _ _) (funext₂ fun y t => ?_)))
  rcases y with (y | y) | y <;> rfl
theorem answer_forgetC (x : Move (Real (closedC Q T L n) T.suite)) (g : Config (Unkeyed (τ := τ) (heardC Q T L n) T.suite)) :
    (fun r => (r.1, widenedC r.2)) <$> (((upC x).via (carry (τ := τ))).serve (wired (τ := τ) (boardC Q T L n)).answer g).via (forgets T) =
      ((OneKey.upC x).via (carry (τ := τ))).serve (wired (τ := τ) (OneKey.boardC Q T L n)).answer (widenedC g) := by
  rcases x with z | ⟨i, k, x⟩ | i | ⟨c, y⟩
  · rfl
  · refine Eq.trans (congrArg (fun p => _ <$> Prog.via _ p) (serve_call (wired (τ := τ) (boardC Q T L n)).answer (Move.step i k x) g)) (.trans ?_ (serve_call (wired (τ := τ) (OneKey.boardC Q T L n)).answer (Move.step i k x) (widenedC g)).symm)
    have e : (¬ (widenedC g).log.Corrupt i ∧ (wired (τ := τ) (OneKey.boardC Q T L n)).allows (widenedC g).log i k x ∧ (x.isLeft → ∀ t, ¬ (widenedC g).log.Started i k t)) =
        (¬ g.log.Corrupt i ∧ (wired (τ := τ) (boardC Q T L n)).allows g.log i k x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i k t)) := by
      simp only [widenedC, wired, allows_eqC]
      erw [wide_corruptC, wide_startedC, plain_wideC]
    rw [Model.answer, Model.answer]
    by_cases h : ¬ g.log.Corrupt i ∧ (wired (τ := τ) (boardC Q T L n)).allows g.log i k x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i k t)
    swap; · rw [if_neg h, if_neg (e ▸ h)]; rfl
    rw [if_pos h, if_pos (e ▸ h)]
    refine congrArg (Prog.draw _) (funext fun c => ?_)
    show _ <$> Prog.via _ (Prog.serve _ ((Unkeyed (τ := τ) (heardC Q T L n) T.suite).step i k x c (g.state i)) g.shared >>= _) =
      Prog.serve _ ((Unkeyed (τ := τ) (openedC Q T L n) T.suite).step i k x c (g.state i)) g.shared >>= _
    rw [← step_rewireC, serve_via, via_bind, via_serve, _root_.map_bind]
    refine congrArg₂ (· >>= ·) (congrArg (Prog.serve · _ _) (funext₂ fun y z => ?_)) rfl
    rcases y with y | y
    · rcases y with (y | (_ | _) | y) | y <;> rfl
    · refine (wired_forgetC hF ..).trans ?_
      rw [widenedC, wide_corruptC]
      exact (serve_call ((Unkeyed (τ := τ) (openedC Q T L n) T.suite).link g.log.Corrupt i) (Sum.inr y) z).symm
  · rfl
  · refine Eq.trans (congrArg (fun p => _ <$> Prog.via _ p) (serve_call (wired (τ := τ) (boardC Q T L n)).answer (Move.ideal c y) g)) (.trans ?_ (serve_call (wired (τ := τ) (OneKey.boardC Q T L n)).answer (Move.ideal c y) (widenedC g)).symm)
    rw [Model.answer, Model.answer, widenedC, wide_corruptC]
    split_ifs
    · rw [via_map, wired_forgetC hF, Functor.map_map]; rfl
    · rfl
theorem open_forgetC {win : LogGoal (heardC Q T L n) α} {win' : LogGoal (openedC Q T L n) α} (e : ∀ a w, (win a w).via (forget T) = win' a (acrossC w))
    (A : OneKey.PlayerC Q T L n α) : (openGame (τ := τ) (boardC Q T L n) C win fun w => (A w).via upC).via (forgets T) =
      openGame (τ := τ) (OneKey.boardC Q T L n) C win' (OneKey.liftedC A) := by
  simp only [openGame, Model.game, Model.play, via_bind, via_map, via_pure, LawfulMonad.bind_assoc, bind_map_left, pure_bind, constants_via,
    OneKey.liftedC]
  refine congrArg _ (funext fun s => ?_)
  have := serve_abs widenedC (answer_forgetC hF) (A ((), fun i => if i ∈ C then some ((.init, ∅), .init _) else none))
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => ((.init, ∅), .init _), ((s, .init), (.empty, fun _ _ => False), []), .init _, ()⟩
  rw [show widenedC _ = ⟨⟨(), C.toList.map .corrupt⟩, fun _ => ((.init, ∅), .init _), ((s, .init), (.empty, fun _ _ => False), []), .init _, ()⟩ by
    simp only [widenedC, wideC, List.map_map]; rfl] at this
  rw [via_via, via_via, serve_via, serve_via, via_serve]
  erw [← this, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  exact (forgets_inl _).trans (by rw [e, ← plain_wideC]; rfl)
variable (hR : Readers) {X : Type} {RX : X → Type}
include hR
/-- The game with readers, under a map that drops them. -/
theorem read_forgetC {win : LogGoal (heardC Q T L n) α} {win' : LogGoal (openedC Q T L n) α} (e : ∀ a w, (win a w).via (forget T) = win' a (acrossC w))
    (g : (y : X) → RX y) (A : OneKey.PlayerC Q T L n α) :
    ((readGame (τ := τ) (RX := RX) (boardC Q T L n) C win fun w => ((A w).via upC).via fun x => .ask (.inl x) .ret).via fun
      | .inl (.inl y) => forgets T (.inl y) | .inl (.inr y) => pure (g y) | .inr y => .ask (.inr y.2) .ret) =
      openGame (τ := τ) (OneKey.boardC Q T L n) C win' (OneKey.liftedC A) := by
  rw [← open_forgetC hF e, ← (hR τ _ X α _ RX rounds _ T.suite (boardC Q T L n) C win).1 _ g, via_via]
  refine congrArg (Prog.via · _) (funext fun y => ?_)
  rcases y with (y | y) | y
  exacts [(via_call (forgets T) (.inl y)).symm, rfl, rfl]
theorem ties_quietC {K₀ : Type} {κ : Capsule K₀} {σ : Slots} (g : (y : Crossed.Asks (plan T) κ σ X) → y.Ans (plan T) κ σ X (Octets 32))
    (A : OneKey.PlayerC Q T L n (Forgery τ)) :
    ((gameC (κ := κ) (σ := σ) (X := X) ((boardC Q T L n).unanswered 4) fun w => (A w).via fun x => .ask (.inl x) .ret).via fun
      | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr y) => pure (g y) | .inr y => .ask (.inr (pairKey T y.2, flat T y.2)) .ret) =
      OneKey.gameC ((OneKey.boardC Q T L n).unanswered 4) A := by
  rw [OneKey.gameC, OneKey.loggedC, ← OneKey.loggedC, ← read_forgetC hF hR (fun a w => unanswered_eqC w a) g A, gameC, via_via, via_via]
  have e : upwardC (κ := κ) (σ := σ) (X := X) (fun w => (A w).via fun x => .ask (.inl x) .ret) = fun w => ((A w).via upC).via fun x => .ask (.inl x) .ret :=
    funext fun w => by rw [upwardC, via_via, via_via]; exact congrArg (A w).via (funext fun x => via_call ..)
  rw [namedC, e]
  refine via_congr (fun y m => ?_) ((hR τ _ _ _ _ _ rounds _ T.suite (boardC Q T L n) C _).2 _)
  rcases y with ((z | (_ | _) | y) | y) | ⟨i, h, x⟩
  any_goals rfl
  obtain rfl : h = T.suite.handle x.2.1 x.2.2.1 x := (not_not.1 (of_decide_eq_false m)).1
  rfl
theorem tiesC : TiesC := fun Q Z C R T L n K₀ X υ κ σ g u A => by
  let H : (y : Crossed.Asks (plan T) κ σ X) → υ → Prog (Ora (Z.setup C R) ⊕ Crossed.Asks (plan T) κ σ X)
      (Two (Ora.Ans _) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) (y.Ans (plan T) κ σ X (Octets 32) × υ) := fun y U => sample (g y U)
  let k : (y : Move (Real (closedC Q T L n) T.suite) ⊕ Crossed.Asks (plan T) κ σ X) → υ → Prog (Move (Real (closedC Q T L n) T.suite)) Move.Reply
      (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) y × υ)
    | .inl x, U => .ask x fun r => .ret (r, U) | .inr y, U => sample (g y U)
  have e : upwardC (κ := κ) (σ := σ) (X := X) (fun w => (Prod.fst <$> (A w).serve k u).via fun x => .ask (.inl x) .ret) =
      fun w => Prod.fst <$> (upwardC A w).serve (within (τ := τ) H) u := by
    funext w
    rw [upwardC, upwardC, via_map, via_map, via_serve, via_serve, serve_via]
    refine congrArg (_ <$> Prog.serve · _ _) (funext₂ fun y U => ?_)
    rcases y with (_ | _ | _ | _) | y <;> rfl
  refine Eq.trans ?_ (ties_quietC hF hR (fun y => (g y u).support_nonempty.some.1) fun w => Prod.fst <$> (A w).serve k u)
  rw [gameC, gameC, namedC, namedC, e, ← read_serve (τ := τ), via_map, via_map, via_serve, via_serve, serve_via]
  refine congrArg (_ <$> Prog.serve · _ _) (funext₂ fun y U => ?_)
  rcases y with ((z | (_ | _) | ⟨i, x⟩) | y) | ⟨i, h, x⟩ <;> rfl
end MoulinUnaided.Active
