import MoulinUnaided.Proof.Active.Across
import MoulinUnaided.Proof.Active.Board
import MoulinUnaided.Proof.Active.Moved
/-! # With the readers dropped, the game is that of one key for each pair -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.Active
open Common Common.Threshold Common.Channels Moulin Classical Function MoulinUnaided.Joined
open OneKey (Tools opened closed)
open IdealSigner (Oracle)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants

theorem via_congr {Q Q' α : Type} {R : Q → Type} {R' : Q' → Type} {bad : Q → Bool} {h h' : (x : Q) → Prog Q' R' (R x)}
    (e : ∀ x, bad x = false → h x = h' x) {p : Prog Q R α} (c : p.Calls bad 0) : p.via h = p.via h' := by
  induction p with
  | ret => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (c b))
  | ask x k ih =>
    have m : bad x = false := by have := c.1; cases e : bad x <;> simp_all
    show (h x).bind _ = (h' x).bind _
    rw [e x m]
    exact congrArg _ (funext fun r => ih r (by simpa [m] using c.2 r))
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {α β : Type}
abbrev Wide (T : Tools (Z.setup C R)) := Prog (OneKey.Ora (Z.setup C R) ⊕ T.suite.Handle × T.suite.Input)
  (Two (OneKey.Ora.Ans _) fun _ => T.suite.Stream)
/-- The same in a game that leaves the streams of the later rounds open. -/
def forgets (T : Tools (Z.setup C R)) : (y : Ora (Z.setup C R) ⊕ T.suite.Handle × T.suite.Input) →
    Wide T (Two (Ora.Ans _) (fun _ => T.suite.Stream) y)
  | .inl y => (forget T y).via fun z => .ask (.inl z) .ret
  | .inr y => .ask (.inr y) .ret
theorem forgets_inl (p : Prog (Ora (Z.setup C R)) (Ora.Ans _) β) :
    (p.via fun y => .ask (.inl y) .ret).via (forgets T) = (p.via (forget T)).via fun y => .ask (.inl y) .ret := by
  rw [via_via, via_via]
  exact congrArg p.via (funext fun y => via_call ..)
def wide (w : Log (Unkeyed (τ := τ) (heard Q T L n) T.suite)) : Log (Unkeyed (τ := τ) (opened Q T L n) T.suite) := ⟨w.pub, w.events.map fun
  | .step i k x o l => .step i k x o l | .corrupt i => .corrupt i⟩
theorem plain_wide (w : Log (Unkeyed (τ := τ) (heard Q T L n) T.suite)) : plain (wide w) = across (plain w) := by
  simp only [plain, wide, across, List.map_map]
  exact congrArg (Log.mk _) (congrArg (List.map · _) (funext fun e => by cases e <;> rfl))
theorem wide_corrupt (w : Log (Unkeyed (τ := τ) (heard Q T L n) T.suite)) : (wide w).Corrupt = w.Corrupt := by
  funext i
  simp only [Log.Corrupt, wide, List.mem_map, eq_iff_iff]
  exact ⟨fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h, fun h => ⟨_, h, rfl⟩⟩
theorem wide_started (w : Log (Unkeyed (τ := τ) (heard Q T L n) T.suite)) : (wide w).Started = w.Started := by
  funext i k t
  simp only [Log.Started, wide, List.mem_map, eq_iff_iff]
  exact ⟨fun ⟨o, l, e, h, c⟩ => by cases e <;> cases c; exact ⟨_, _, h⟩, fun ⟨o, l, h⟩ => ⟨o, l, _, h, rfl⟩⟩
def widened (g : Config (Unkeyed (τ := τ) (heard Q T L n) T.suite)) : Config (Unkeyed (τ := τ) (opened Q T L n) T.suite) :=
  ⟨wide g.log, g.state, g.shared⟩
variable (hF : EngineWire.Forgets)
include hF
theorem ideal_forget (bad c y z) : ((heard Q T L n).ideal bad c y z).via (forget T) = (opened Q T L n).ideal bad c y z := by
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
theorem wired_forget (bad c y z) : ((Unkeyed (τ := τ) (heard Q T L n) T.suite).ideal bad c y z).via (forgets T) =
    (Unkeyed (τ := τ) (opened Q T L n) T.suite).ideal bad c y z := by
  rcases y with y | ⟨j, x⟩ | ⟨a, j, r⟩ | _
  · exact (via_map ..).trans (congrArg _ ((forgets_inl _).trans (by rw [ideal_forget hF])))
  · cases c with
    | none => rfl
    | some i =>
      refine (via_map ..).trans (congrArg _ ?_)
      simp only [Suite.serve]; split_ifs <;> rfl
  · refine (via_map ..).trans (congrArg _ ((via_map ..).trans (congrArg _ ?_)))
    unfold Suite.lookup; cases z.2.1.G (a, j, r) <;> rfl
  · rfl
/-- The calls of a step, in both protocols. -/
def rewire : (y : (Ora (Z.setup C R) ⊕ T.suite.Handle × T.suite.Input) ⊕ JoinedWhole.Want Q T.engine ⊕ T.suite.Prim) →
    (opened Q T L n).Wired (τ := τ) T.suite (RO' := Two (OneKey.Ora.Ans (Z.setup C R)) fun _ : T.suite.Handle × T.suite.Input => T.suite.Stream)
      (Two (Two (Ora.Ans _) fun _ => T.suite.Stream) (Two (JoinedWhole.Want.Ans Q T.engine) (Suite.Prim.Ans T.suite)) y)
  | .inl y => (forgets T y).via fun z => .ask (.inl z) .ret
  | .inr y => .ask (.inr y) .ret
omit hF in
theorem step_rewire (i k x c s) : ((Unkeyed (τ := τ) (heard Q T L n) T.suite).step i k x c s).via (rewire (L := L) (n := n)) =
    (Unkeyed (τ := τ) (opened Q T L n) T.suite).step i k x c s := by
  have code {β : Type} (p : T.suite.Code β) : ((heard Q T L n).code (τ := τ) T.suite p).via (rewire (Q := Q) (L := L) (n := n)) =
      (opened Q T L n).code (τ := τ) T.suite p := by rw [Protocol.code, via_via]; rfl
  simp only [via_bind, via_pure, code, via_serve, serve_via]
  refine congrArg _ (funext fun r => congrArg (· >>= _) (congrArg (Prog.serve · _ _) (funext₂ fun y t => ?_)))
  rcases y with (y | y) | y <;> rfl
theorem answer_forget (x : Move (Real (closed Q T L n) T.suite)) (g : Config (Unkeyed (τ := τ) (heard Q T L n) T.suite)) :
    (fun r => (r.1, widened r.2)) <$> (((up x).via (carry (τ := τ))).serve (wired (τ := τ) (board Q T L n)).answer g).via (forgets T) =
      ((OneKey.up x).via (carry (τ := τ))).serve (wired (τ := τ) (OneKey.board Q T L n)).answer (widened g) := by
  rcases x with z | ⟨i, k, x⟩ | i | ⟨c, y⟩
  · rfl
  · refine Eq.trans (congrArg (fun p => _ <$> Prog.via _ p) (serve_call (wired (τ := τ) (board Q T L n)).answer (Move.step i k x) g)) (.trans ?_ (serve_call (wired (τ := τ) (OneKey.board Q T L n)).answer (Move.step i k x) (widened g)).symm)
    have e : (¬ (widened g).log.Corrupt i ∧ (wired (τ := τ) (OneKey.board Q T L n)).allows (widened g).log i k x ∧ (x.isLeft → ∀ t, ¬ (widened g).log.Started i k t)) =
        (¬ g.log.Corrupt i ∧ (wired (τ := τ) (board Q T L n)).allows g.log i k x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i k t)) := by
      simp only [widened, wired, allows_eq]
      erw [wide_corrupt, wide_started, plain_wide]
    rw [Model.answer, Model.answer]
    by_cases h : ¬ g.log.Corrupt i ∧ (wired (τ := τ) (board Q T L n)).allows g.log i k x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i k t)
    swap; · rw [if_neg h, if_neg (e ▸ h)]; rfl
    rw [if_pos h, if_pos (e ▸ h)]
    refine congrArg (Prog.draw _) (funext fun c => ?_)
    show _ <$> Prog.via _ (Prog.serve _ ((Unkeyed (τ := τ) (heard Q T L n) T.suite).step i k x c (g.state i)) g.shared >>= _) =
      Prog.serve _ ((Unkeyed (τ := τ) (opened Q T L n) T.suite).step i k x c (g.state i)) g.shared >>= _
    rw [← step_rewire, serve_via, via_bind, via_serve, _root_.map_bind]
    refine congrArg₂ (· >>= ·) (congrArg (Prog.serve · _ _) (funext₂ fun y z => ?_)) rfl
    rcases y with y | y
    · rcases y with (y | (_ | _) | y) | y <;> rfl
    · refine (wired_forget hF ..).trans ?_
      rw [widened, wide_corrupt]
      exact (serve_call ((Unkeyed (τ := τ) (opened Q T L n) T.suite).link g.log.Corrupt i) (Sum.inr y) z).symm
  · rfl
  · refine Eq.trans (congrArg (fun p => _ <$> Prog.via _ p) (serve_call (wired (τ := τ) (board Q T L n)).answer (Move.ideal c y) g)) (.trans ?_ (serve_call (wired (τ := τ) (OneKey.board Q T L n)).answer (Move.ideal c y) (widened g)).symm)
    rw [Model.answer, Model.answer, widened, wide_corrupt]
    split_ifs
    · rw [via_map, wired_forget hF, Functor.map_map]; rfl
    · rfl
theorem open_forget {win : LogGoal (heard Q T L n) α} {win' : LogGoal (opened Q T L n) α} (e : ∀ a w, (win a w).via (forget T) = win' a (across w))
    (A : OneKey.Player Q T L n α) : (openGame (τ := τ) (board Q T L n) C win fun w => (A w).via up).via (forgets T) =
      openGame (τ := τ) (OneKey.board Q T L n) C win' (OneKey.lifted A) := by
  simp only [openGame, Model.game, Model.play, via_bind, via_map, via_pure, LawfulMonad.bind_assoc, bind_map_left, pure_bind, constants_via,
    OneKey.lifted]
  refine congrArg _ (funext fun s => ?_)
  have := serve_abs widened (answer_forget hF) (A ((), fun i => if i ∈ C then some ((.init, ∅), .init _) else none))
    ⟨⟨(), C.toList.map .corrupt⟩, fun _ => ((.init, ∅), .init _), ((s, .init), (.empty, fun _ _ => False), []), .init _, ()⟩
  rw [show widened _ = ⟨⟨(), C.toList.map .corrupt⟩, fun _ => ((.init, ∅), .init _), ((s, .init), (.empty, fun _ _ => False), []), .init _, ()⟩ by
    simp only [widened, wide, List.map_map]; rfl] at this
  rw [via_via, via_via, serve_via, serve_via, via_serve]
  erw [← this, bind_map_left]
  refine congrArg _ (funext fun r => ?_)
  exact (forgets_inl _).trans (by rw [e, ← plain_wide]; rfl)
variable (hR : Readers) {X : Type} {RX : X → Type}
include hR
/-- The game with readers, under a map that drops them. -/
theorem read_forget {win : LogGoal (heard Q T L n) α} {win' : LogGoal (opened Q T L n) α} (e : ∀ a w, (win a w).via (forget T) = win' a (across w))
    (g : (y : X) → RX y) (A : OneKey.Player Q T L n α) :
    ((readGame (τ := τ) (RX := RX) (board Q T L n) C win fun w => ((A w).via up).via fun x => .ask (.inl x) .ret).via fun
      | .inl (.inl y) => forgets T (.inl y) | .inl (.inr y) => pure (g y) | .inr y => .ask (.inr y.2) .ret) =
      openGame (τ := τ) (OneKey.board Q T L n) C win' (OneKey.lifted A) := by
  rw [← open_forget hF e, ← (hR τ _ X α _ RX rounds _ T.suite (board Q T L n) C win).1 _ g, via_via]
  refine congrArg (Prog.via · _) (funext fun y => ?_)
  rcases y with (y | y) | y
  exacts [(via_call (forgets T) (.inl y)).symm, rfl, rfl]
theorem ties_quiet {K₀ : Type} {κ : Capsule K₀} {σ : Slots} (g : (y : Crossed.Asks (plan T) κ σ X) → y.Ans (plan T) κ σ X (Octets 32))
    (A : OneKey.Player Q T L n (Forgery τ)) :
    ((game (κ := κ) (σ := σ) (X := X) ((board Q T L n).unanswered 4) fun w => (A w).via fun x => .ask (.inl x) .ret).via fun
      | .inl (.inl z) => .ask (.inl z) .ret | .inl (.inr y) => pure (g y) | .inr y => .ask (.inr (pairKey T y.2, flat T y.2)) .ret) =
      OneKey.game ((OneKey.board Q T L n).unanswered 4) A := by
  rw [OneKey.game, OneKey.logged, ← OneKey.logged, ← read_forget hF hR (fun a w => unanswered_eq w a) g A, game, via_via, via_via]
  have e : upward (κ := κ) (σ := σ) (X := X) (fun w => (A w).via fun x => .ask (.inl x) .ret) = fun w => ((A w).via up).via fun x => .ask (.inl x) .ret :=
    funext fun w => by rw [upward, via_via, via_via]; exact congrArg (A w).via (funext fun x => via_call ..)
  rw [named, e]
  refine via_congr (fun y m => ?_) ((hR τ _ _ _ _ _ rounds _ T.suite (board Q T L n) C _).2 _)
  rcases y with ((z | (_ | _) | y) | y) | ⟨i, h, x⟩
  any_goals rfl
  obtain rfl : h = T.suite.handle x.2.1 x.2.2.1 x := (not_not.1 (of_decide_eq_false m)).1
  rfl
theorem ties : Ties := fun Q Z C R T L n K₀ X υ κ σ g u A => by
  let H : (y : Crossed.Asks (plan T) κ σ X) → υ → Prog (Ora (Z.setup C R) ⊕ Crossed.Asks (plan T) κ σ X)
      (Two (Ora.Ans _) (Crossed.Asks.Ans (plan T) κ σ X (Octets 32))) (y.Ans (plan T) κ σ X (Octets 32) × υ) := fun y U => sample (g y U)
  let k : (y : Move (Real (closed Q T L n) T.suite) ⊕ Crossed.Asks (plan T) κ σ X) → υ → Prog (Move (Real (closed Q T L n) T.suite)) Move.Reply
      (Two Move.Reply (Crossed.Asks.Ans (plan T) κ σ X (Octets 32)) y × υ)
    | .inl x, U => .ask x fun r => .ret (r, U) | .inr y, U => sample (g y U)
  have e : upward (κ := κ) (σ := σ) (X := X) (fun w => (Prod.fst <$> (A w).serve k u).via fun x => .ask (.inl x) .ret) =
      fun w => Prod.fst <$> (upward A w).serve (within (τ := τ) H) u := by
    funext w
    rw [upward, upward, via_map, via_map, via_serve, via_serve, serve_via]
    refine congrArg (_ <$> Prog.serve · _ _) (funext₂ fun y U => ?_)
    rcases y with (_ | _ | _ | _) | y <;> rfl
  refine Eq.trans ?_ (ties_quiet hF hR (fun y => (g y u).support_nonempty.some.1) fun w => Prod.fst <$> (A w).serve k u)
  rw [game, game, named, named, e, ← read_serve (τ := τ), via_map, via_map, via_serve, via_serve, serve_via]
  refine congrArg (_ <$> Prog.serve · _ _) (funext₂ fun y U => ?_)
  rcases y with ((z | (_ | _) | ⟨i, x⟩) | y) | ⟨i, h, x⟩ <;> rfl
end MoulinUnaided.Active
