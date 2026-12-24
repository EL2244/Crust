import Block.Active.Proof.Game.Board
import MoulinUnaided.Proof.Active.Across
/-! # The game with the readers of streams dropped -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets Bits)
open MoulinBlock.Engine (Crs Top Piece Tossed Rules Face)
open MoulinBlock.EngineWire (Limits Handle Read Wider naming compileParts)
open IdealSigner (Oracle)
open MoulinUnaided.Active (Alike via_mapM)
set_option linter.unusedSectionVars false
variable [p : Params]
namespace Flat
variable (Q : Caps) {Z : Members} {C : Finset ℕ} {R : ℕ} (T : Tools (Z.setup C R)) (L : Limits) (n : ℕ) {α : Type}
/-- The oracles, and the engine's streams as calls. -/
abbrev Ora (G : Engine.Setup) := Oracle ⊕ Handle G × Early G
abbrev Ora.Ans (G : Engine.Setup) : Ora G → Type := Two Oracle.Answer fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad
def inner {G : Engine.Setup} {β : Type} (p : Prog Oracle Oracle.Answer β) : Prog (Ora G) (Ora.Ans G) β := p.via fun z => .ask (.inl z) .ret
def onStore : (x : Top (face Q Z C R) ⊕ Handle (Z.setup C R) × Early (Z.setup C R)) → Store Z C R → Prog (Ora (Z.setup C R)) (Ora.Ans _)
    (Two (Top.Reply _) (fun _ => (Octets 32 × Engine.Dealt) × EngineWire.Pad) x × Store Z C R)
  | .inl x, w => inner (around Q Z C R x w)
  | .inr y, w => .ask (.inr y) fun r => .ret (r, w)
abbrev Player (α : Type) := Adversary (Real (closed Q T L n) T.suite) α
/-- The same protocol, where the engine's streams are left open. -/
@[reducible] def opened : Protocol τ (Ora (Z.setup C R)) (Ora.Ans _) rounds where
  In := In
  Out := Option (ℕ × LateSeed × (Fin 21 → Fq))
  State := Machine × Set ℕ
  Shared := (Crs (Z.setup C R) × EngineWire.Whole T.engine) × Store Z C R
  Ask := Want Q T.engine
  Ans := Want.Ans Q T.engine
  setup := do pure ((), fun _ => (.init, ∅), (← EngineWire.constants, .init), (.empty, fun _ _ => False), [])
  card _ i := i
  coins := .pure ()
  step i k x _ m := (stepping Q T.engine i k x m).via fun
    | .inl (.inl z) => .ask (.inl (.inl (.inl z))) .ret | .inl (.inr y) => .ask (.inl (.inr y)) .ret | .inr y => .ask (.inr y) .ret
  ideal bad c
    | .fetch sid t new, z => (fun r => (r.1, z.1, (r.2.1, z.2.1.2), z.2.2)) <$> inner ((protocol Q).ideal bad c (.fetch sid t new) (z.2.1.1, 0))
    | .live sid a, z => pure ((∃ i ∈ c, ¬ bad i) ∧ z.2.1.2 sid a, z)
    | .crs, z => pure (z.1.1, z)
    | .join sid, z => pure ((), z.1, (if ∃ i ∈ c, ¬ bad i then z.2.1.1.join sid else z.2.1.1, z.2.1.2), z.2.2)
    | .engine y, z => if isBase Q T.engine y then pure (none, z) else (fun r => (some r.1.1, (z.1.1, r.1.2), r.2)) <$>
        (EngineWire.lines T.wider (rules n) L z.1.1 y z.1.2).serve (onStore Q) z.2
  verify p k m s := inner ((protocol Q).verify p k m s)
def board : Model (opened Q T L n).onBoard := capped _ Q
variable {Q T L n}
/-- The same move. No move of the adversary reads a stream. -/
def up : (x : Move (Real (closed Q T L n) T.suite)) → Prog (Move (Real (opened Q T L n) T.suite)) Move.Reply x.Reply
  | .oracle z => .ask (.oracle (.inl z)) .ret
  | .step i k x => .ask (.step i k x) .ret
  | .corrupt _ => pure none
  | .ideal c x => .ask (.ideal c x) .ret
def lifted (A : Player Q T L n α) : Adversary (Real (opened Q T L n) T.suite) α := fun w => (A w).via up
/-- A goal of the game that reads the log alone. -/
def logged (win : Goal (opened Q T L n).onBoard α) : LogGoal (opened Q T L n) α :=
  onLog win (fun _ => (.init, ∅), ((⟨0, 0, 0, 0, 0, 0, 0⟩, .init), (.empty, fun _ _ => False), []), .init _)
end Flat
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits}

/-- Drops the reader of a stream and hashes its input. -/
def forget (T : Tools (Z.setup C R)) : (y : Ora (Z.setup C R)) → Prog (Flat.Ora (Z.setup C R)) (Flat.Ora.Ans _) (Ora.Ans _ y)
  | .inl z => .ask (.inl z) .ret
  | .inr (.inl (.inl _)) => pure ()
  | .inr (.inl (.inr _)) => pure False
  | .inr (.inr y) => .ask (.inr (y.2.handle, T.engine.flat y.2)) .ret
theorem forget_inner {β : Type} (p : Prog IdealSigner.Oracle IdealSigner.Oracle.Answer β) : (inner p).via (forget T) = Flat.inner p := by
  rw [inner, via_via]; rfl
def across (w : Log (heard Q T L n).onBoard) : Log (Flat.opened Q T L n).onBoard := ⟨w.pub, w.events.map fun
  | .step i k x o l => .step i k x o l | .corrupt i => .corrupt i⟩
variable (w : Log (heard Q T L n).onBoard)
theorem step_mem {i k x o l} : .step i k x o l ∈ (across w).events ↔ .step i k x o l ∈ w.events := by
  simp only [across, List.mem_map]
  exact ⟨fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h, fun h => ⟨_, h, rfl⟩⟩
theorem started_eq : w.Started = (across w).Started := by funext i k t; simp only [Log.Started, step_mem]
theorem corrupt_eq : w.Corrupt = (across w).Corrupt := by
  funext i
  simp only [Log.Corrupt, across, List.mem_map, eq_iff_iff]
  exact ⟨fun h => ⟨_, h, rfl⟩, fun ⟨e, h, c⟩ => by cases e <;> cases c; exact h⟩
theorem noted_eq : w.Noted = (across w).Noted := by funext i k y; simp only [Log.Noted, step_mem]
theorem alike : Alike (board Q T L n) (Flat.board Q T L n) w (across w) :=
  { started := started_eq w, corrupt := corrupt_eq w, noted := noted_eq w
    party := funext₂ fun c P => show (∃ i : ℕ, i = c ∧ P i) = ∃ i : ℕ, i = c ∧ P i from rfl
    given := funext fun _ => show False = False from rfl
    echo := funext₂ fun _ _ => show none = none from rfl
    tolerates := funext₂ fun c B => show (B.card < c.T ∧ B.card ≤ c.T - 1) = (B.card < c.T ∧ B.card ≤ c.T - 1) from rfl
    mobile := show False = False from rfl }
theorem allows_eq : (board Q T L n).allows w = (Flat.board Q T L n).allows (across w) := by
  funext i k x; simp only [board, Flat.board, capped, started_eq]
theorem born : Alike (board Q T L n).bearing (Flat.board Q T L n).bearing w (across w) := 
  ⟨(alike w).started, (alike w).corrupt, (alike w).noted, (alike w).party, (alike w).given, (alike w).echo,
    funext₂ fun _ _ => show True = True from rfl, show False = False from rfl⟩
/-- The goals of forging and of delivering read both logs alike. -/
theorem unanswered_eq (a) : (logged ((board Q T L n).bearing.unanswered 4) a w).via (forget T) =
    Flat.logged ((Flat.board Q T L n).bearing.unanswered 4) a (across w) := by
  simp only [logged, Flat.logged, onLog, Model.unanswered, Model.forged, Model.valid, via_bind, via_pure, forget_inner, (born w).protects,
    (born w).new, (alike w).answered]
theorem notes_eq : w.notes = (across w).notes := by
  funext i k
  simp only [Log.notes, across, List.flatMap_map]
  exact congrArg (List.flatMap · _) (funext fun e => by cases e <;> rfl)
theorem delivered_eq (a) : (logged (board Q T L n).delivered a w).via (forget T) = Flat.logged (Flat.board Q T L n).delivered a (across w) := by
  simp only [logged, Flat.logged, onLog, Model.delivered, Log.signed, via_bind, via_pure, via_mapM, (alike w).live, notes_eq]
  refine congrArg (· >>= _) (congrArg (· >>= _) (congrArg (List.mapM · _) (funext fun y => ?_)))
  cases y <;> first | rfl | exact forget_inner _
attribute [local irreducible] layout handed Engine.crs EngineWire.constants
omit w
variable {α β : Type}
abbrev Broad (T : Tools (Z.setup C R)) := Prog (Flat.Ora (Z.setup C R) ⊕ T.suite.Handle × T.suite.Input)
  (Two (Flat.Ora.Ans _) fun _ => T.suite.Stream)
/-- The same in a game that leaves the streams of the later rounds open. -/
def forgets (T : Tools (Z.setup C R)) : (y : Ora (Z.setup C R) ⊕ T.suite.Handle × T.suite.Input) →
    Broad T (Two (Ora.Ans _) (fun _ => T.suite.Stream) y)
  | .inl y => (forget T y).via fun z => .ask (.inl z) .ret
  | .inr y => .ask (.inr y) .ret
theorem forgets_inl (p : Prog (Ora (Z.setup C R)) (Ora.Ans _) β) :
    (p.via fun y => .ask (.inl y) .ret).via (forgets T) = (p.via (forget T)).via fun y => .ask (.inl y) .ret := by
  rw [via_via, via_via]
  exact congrArg p.via (funext fun y => via_call ..)
def wide (w : Log (Unkeyed (τ := τ) (heard Q T L n) T.suite)) : Log (Unkeyed (τ := τ) (Flat.opened Q T L n) T.suite) := ⟨w.pub, w.events.map fun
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
def widened (g : Config (Unkeyed (τ := τ) (heard Q T L n) T.suite)) : Config (Unkeyed (τ := τ) (Flat.opened Q T L n) T.suite) :=
  ⟨wide g.log, g.state, g.shared⟩
variable (hF : EngineWire.Forgets)
include hF
theorem ideal_forget (bad c y z) : ((heard Q T L n).ideal bad c y z).via (forget T) = (Flat.opened Q T L n).ideal bad c y z := by
  rcases y with _ | _ | _ | y | _
  rotate_right
  · rfl
  · exact (via_map ..).trans (congrArg _ (forget_inner _))
  · rfl
  · rfl
  show Prog.via _ (ite _ _ _) = ite _ _ _
  split_ifs; · rfl
  rw [via_map, via_serve, ← (hF _ _ _ T.wider (rules n) L z.1.1 y z.1.2).1, serve_via]
  refine congrArg (_ <$> Prog.serve · _ _) (funext₂ fun x w => ?_)
  rcases x with x | x
  · exact (forget_inner _).trans (serve_call (Flat.onStore Q) (Sum.inl x) w).symm
  · rfl
theorem wired_forget (bad c y z) : ((Unkeyed (τ := τ) (heard Q T L n) T.suite).ideal bad c y z).via (forgets T) =
    (Unkeyed (τ := τ) (Flat.opened Q T L n) T.suite).ideal bad c y z := by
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
def rewire : (y : (Ora (Z.setup C R) ⊕ T.suite.Handle × T.suite.Input) ⊕ Want Q T.engine ⊕ T.suite.Prim) →
    (Flat.opened Q T L n).Wired (τ := τ) T.suite (RO' := Two (Flat.Ora.Ans (Z.setup C R)) fun _ : T.suite.Handle × T.suite.Input => T.suite.Stream)
      (Two (Two (Ora.Ans _) fun _ => T.suite.Stream) (Two (Want.Ans Q T.engine) (Suite.Prim.Ans T.suite)) y)
  | .inl y => (forgets T y).via fun z => .ask (.inl z) .ret
  | .inr y => .ask (.inr y) .ret
omit hF in
theorem step_rewire (i k x c s) : ((Unkeyed (τ := τ) (heard Q T L n) T.suite).step i k x c s).via (rewire (L := L) (n := n)) =
    (Unkeyed (τ := τ) (Flat.opened Q T L n) T.suite).step i k x c s := by
  have code {β : Type} (p : T.suite.Code β) : ((heard Q T L n).code (τ := τ) T.suite p).via (rewire (Q := Q) (L := L) (n := n)) =
      (Flat.opened Q T L n).code (τ := τ) T.suite p := by rw [Protocol.code, via_via]; rfl
  simp only [via_bind, via_pure, code, via_serve, serve_via]
  refine congrArg _ (funext fun r => congrArg (· >>= _) (congrArg (Prog.serve · _ _) (funext₂ fun y t => ?_)))
  rcases y with (y | y) | y <;> rfl
theorem answer_forget (x : Move (Real (closed Q T L n) T.suite)) (g : Config (Unkeyed (τ := τ) (heard Q T L n) T.suite)) :
    (fun r => (r.1, widened r.2)) <$> (((up x).via (carry (τ := τ))).serve (wired (τ := τ) (board Q T L n)).answer g).via (forgets T) =
      ((Flat.up x).via (carry (τ := τ))).serve (wired (τ := τ) (Flat.board Q T L n)).answer (widened g) := by
  rcases x with z | ⟨i, k, x⟩ | i | ⟨c, y⟩
  · rfl
  · refine Eq.trans (congrArg (fun p => _ <$> Prog.via _ p) (serve_call (wired (τ := τ) (board Q T L n)).answer (Move.step i k x) g)) (.trans ?_ (serve_call (wired (τ := τ) (Flat.board Q T L n)).answer (Move.step i k x) (widened g)).symm)
    have e : (¬ (widened g).log.Corrupt i ∧ (wired (τ := τ) (Flat.board Q T L n)).allows (widened g).log i k x ∧ (x.isLeft → ∀ t, ¬ (widened g).log.Started i k t)) =
        (¬ g.log.Corrupt i ∧ (wired (τ := τ) (board Q T L n)).allows g.log i k x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i k t)) := by
      simp only [widened, wired, allows_eq]
      erw [wide_corrupt, wide_started, plain_wide]
    rw [Model.answer, Model.answer]
    by_cases h : ¬ g.log.Corrupt i ∧ (wired (τ := τ) (board Q T L n)).allows g.log i k x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i k t)
    swap; · rw [if_neg h, if_neg (e ▸ h)]; rfl
    rw [if_pos h, if_pos (e ▸ h)]
    refine congrArg (Prog.draw _) (funext fun c => ?_)
    show _ <$> Prog.via _ (Prog.serve _ ((Unkeyed (τ := τ) (heard Q T L n) T.suite).step i k x c (g.state i)) g.shared >>= _) =
      Prog.serve _ ((Unkeyed (τ := τ) (Flat.opened Q T L n) T.suite).step i k x c (g.state i)) g.shared >>= _
    rw [← step_rewire, serve_via, via_bind, via_serve, _root_.map_bind]
    refine congrArg₂ (· >>= ·) (congrArg (Prog.serve · _ _) (funext₂ fun y z => ?_)) rfl
    rcases y with y | y
    · rcases y with (y | (_ | _) | y) | y <;> rfl
    · refine (wired_forget hF ..).trans ?_
      rw [widened, wide_corrupt]
      exact (serve_call ((Unkeyed (τ := τ) (Flat.opened Q T L n) T.suite).link g.log.Corrupt i) (Sum.inr y) z).symm
  · rfl
  · refine Eq.trans (congrArg (fun p => _ <$> Prog.via _ p) (serve_call (wired (τ := τ) (board Q T L n)).answer (Move.ideal c y) g)) (.trans ?_ (serve_call (wired (τ := τ) (Flat.board Q T L n)).answer (Move.ideal c y) (widened g)).symm)
    rw [Model.answer, Model.answer, widened, wide_corrupt]
    split_ifs
    · rw [via_map, wired_forget hF, Functor.map_map]; rfl
    · rfl
theorem open_forget {win : LogGoal (heard Q T L n) α} {win' : LogGoal (Flat.opened Q T L n) α} (e : ∀ a w, (win a w).via (forget T) = win' a (across w))
    (A : Flat.Player Q T L n α) : (openGame (τ := τ) (board Q T L n) C win fun w => (A w).via up).via (forgets T) =
      openGame (τ := τ) (Flat.board Q T L n) C win' (Flat.lifted A) := by
  simp only [openGame, Model.game, Model.play, via_bind, via_map, via_pure, LawfulMonad.bind_assoc, bind_map_left, pure_bind, constants_via,
    Flat.lifted]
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
theorem read_forget {win : LogGoal (heard Q T L n) α} {win' : LogGoal (Flat.opened Q T L n) α} (e : ∀ a w, (win a w).via (forget T) = win' a (across w))
    (g : (y : X) → RX y) (A : Flat.Player Q T L n α) :
    ((readGame (τ := τ) (RX := RX) (board Q T L n) C win fun w => ((A w).via up).via fun x => .ask (.inl x) .ret).via fun
      | .inl (.inl y) => forgets T (.inl y) | .inl (.inr y) => pure (g y) | .inr y => .ask (.inr y.2) .ret) =
      openGame (τ := τ) (Flat.board Q T L n) C win' (Flat.lifted A) := by
  rw [← open_forget hF e, ← (hR τ _ X α _ RX rounds _ T.suite (board Q T L n) C win).1 _ g, via_via]
  refine congrArg (Prog.via · _) (funext fun y => ?_)
  rcases y with (y | y) | y
  exacts [(via_call (forgets T) (.inl y)).symm, rfl, rfl]
end MoulinBlock.Active
