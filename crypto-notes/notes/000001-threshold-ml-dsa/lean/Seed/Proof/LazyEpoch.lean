import Seed.Proof.Epoch
import Seed.Statement.LazyEpoch
import Seed.Proof.LazyMember
import Seed.Proof.LazyPhase
import Seed.Proof.LazyCapsules
/-! # The epoch's reduction is local -/
set_option linter.unusedSectionVars false
set_option linter.constructorNameAsVariable false
noncomputable section
namespace Seed.Lz
open Classical Common Function Finset Seed.Keys Seed.Epoch
variable {D S U V P Pr K G Col Y R K' G' Col' I Root C Lb : Type} {A : Session.Kinds} {A' : Phase.Kinds} {k k' f : ℕ}
  {p : Setup Zp S U V P} [Fintype Pr] [Fintype R] [Fintype Col'] [Fintype S] [Fintype U] [Fintype V] [Fintype P]
  [Fintype K] [Nonempty K] [Fintype G] [Nonempty G] [Fintype Y] [Nonempty Y] [Fintype K'] [Fintype G'] [Nonempty G']
  [Fintype I] [Fintype C] [Fintype Lb] {cells : Cells D}

theorem roundReads_eq (V F : Type) [Fintype V] [Fintype F] : Session.Real.roundReads V F = 120 * square F V := rfl
theorem wide_le (V F : Type) [Fintype V] [Fintype F] : Ph.wide F * Ph.wide F ≤ square F V :=
  Nat.mul_le_mul_right _ (by unfold Ph.wide; omega)
attribute [local irreducible] wide square Ph.wide Session.Real.roundReads

/-! ## The session on objects -/
section Session
open Seed.Session
variable {F : Type} [Field F] [Fintype F] {p : Setup F S U V P} {w : Session.Frame p Pr A K G Col k}
def isRound0 (x : w.Call) : Bool := x matches .round ..
structure Entries0 (cells : Cells D) (z : D → w.Draws Y) : Prop where
  part : ∀ r i, Knows cells 1 fun d => (z d).part r i
  blind : ∀ r i, Knows cells 1 fun d => (z d).blind r i
  key : ∀ r v j h κ, Knows cells 1 fun d => (z d).key r v j h κ
  pad : ∀ r v j h κ, Knows cells 1 fun d => (z d).pad r v j h κ
  stream : ∀ r i j κ, Knows cells 1 fun d => (z d).stream r i j κ
  weigh : ∀ r i a, Knows cells 1 fun d => (z d).weigh r i a
  seed : ∀ r u y, Knows cells 1 fun d => (z d).seed r u y
  freshSeed : ∀ r u, Knows cells 1 fun d => (z d).freshSeed r u
  freshTail : ∀ r v, Knows cells 1 fun d => (z d).freshTail r v
theorem entries0 {D' : Type} (c' : Cells D') : Entries0 ((sessionCells w Y).prod c') fun d => d.1 where
  part r i := ((((knows_one p.Coin).row i).row r).fst.of _).fst
  blind r i := ((((knows_one (Fin k → F)).row i).row r).fst.snd.of _).fst
  key r v j h κ := (((((((knows_one K).row κ).row h).row j).row v).row r).fst.snd.snd.of _).fst
  pad r v j h κ := (((Knows.at (cs := fun v => .table F (.table F (.table K (.one (p.Pair v))))) v
    ((((knows_one (p.Pair v)).row κ).row h).row j)).row r).fst.snd.snd.snd.of _).fst
  stream r i j κ := ((((((knows_one (Point p w.τ)).row κ).row j).row i).row r).fst.snd.snd.snd.snd.of _).fst
  weigh r i a := (((((knows_one G).row a).row i).row r).fst.snd.snd.snd.snd.snd.of _).fst
  seed r u y := (((((knows_one Y).row y).row u).row r).fst.snd.snd.snd.snd.snd.snd.of _).fst
  freshSeed r u := ((((knows_one Y).row u).row r).fst.snd.snd.snd.snd.snd.snd.snd.of _).fst
  freshTail r v := (((Knows.at (cs := fun v => .one (p.Tail v)) v (knows_one (p.Tail v))).row
    r).snd.snd.snd.snd.snd.snd.snd.snd.of _).fst
def source0 (z : w.Draws Y) (π : Pr) : Sources p w.τ :=
  ⟨w.plan.run, w.plan.part, w.plan.id, w.plan.counted, w.plan.fileId, w.plan.echoed, w.plan.slice, w.plan.root,
    (w.env z π).dealCoins, (w.env z π).fileCoins, (w.env z π).part, (w.env z π).blind, z.key, z.pad, z.stream, z.weigh⟩

variable {z : D → w.Draws Y} (hz : Entries0 cells z) (σ : w.State)
include hz
theorem k_out0 (π x) : Knows cells (55 * square F V) fun d => Frame.out (z d) σ π x := by
  have := sizes (F := F) (V := V)
  let z₀ : w.Draws Y := Classical.arbitrary _
  have fed : Fed cells fun d => source0 (z d) π :=
    ⟨fun _ _ => knows_const _, fun _ => knows_const _, fun _ _ _ => knows_const _, fun _ _ => knows_const _,
      fun _ _ _ => knows_const _, fun _ _ => knows_const _, fun _ => knows_const _, fun _ => knows_const _,
      fun r j => knows_const (w.coins r (w.point π) j false), fun r j => knows_const (w.coins r (w.point π) j true),
      fun _ => hz.part _ _, fun _ => hz.blind _ _, hz.key, hz.pad, hz.stream, hz.weigh⟩
  have h : Knows cells (6 * wide F V) fun d j => (x j).filter fun y => Frame.Counts (z d) σ π j y.1 := by
    refine (k_context fed w.plan (w.env z₀ π) (σ.mem π)).of_fixes fun d d' e => ?_
    have e' : context w.plan (w.env (z d) π) (σ.mem π) = context w.plan (w.env (z d') π) (σ.mem π) := e
    unfold Frame.Counts
    rw [e']
  refine knows_ite _ (Knows.mono (h.bind (f := fun y d => Session.round w.plan (w.env (z d) π) (σ.mem π) y)
    fun y => k_round fed w.plan (w.env z₀ π) (σ.mem π) y) (by omega)) (knows_const _)
theorem k_step0 (x : w.Call) : Knows cells (cost isRound0 (55 * square F V) 0 x)
    fun d => Frame.step (z d) σ Frame.Safe x := by
  cases x with
  | round π y => exact (k_out0 hz σ π y).of_fixes fun d d' e => by simp only [Frame.step, e]
  | _ => exact (knows_const ()).of_fixes fun _ _ _ => rfl
theorem k_reply0 (σ' : w.State) (x : w.Call) : Knows cells (cost isRound0 (55 * square F V) 2 x)
    fun d => Frame.reply (z d) σ false σ' x := by
  cases x with
  | hashKey r v j h κ => exact knows_ite _ (knows_const _) (((hz.key r v j h κ).map some).mono one_le_two)
  | hashPad r v j h κ => exact (hz.pad r v j h κ).mono one_le_two
  | hashStream r i j κ => exact knows_ite _ (knows_const _) (((hz.stream r i j κ).map some).mono one_le_two)
  | hashWeigh r i a => exact (hz.weigh r i a).mono one_le_two
  | hashSeed r u y => exact (hz.seed r u y).mono one_le_two
  | coins r i => exact knows_ite _ (((hz.part r i).pair (hz.blind r i)).map some) (knows_const _)
  | round π y => exact (k_out0 hz σ π y).map (Option.map (·.2))
  | vote r v j h c => exact knows_ite _ (((hz.key r v j h _).map some).mono one_le_two) (knows_const _)
  | testSeed r u =>
    exact ((hz.freshSeed r u).of_fixes fun d d' e => by simp only [Frame.reply, e, Bool.false_eq_true, if_false]).mono
      one_le_two
  | testTail r v =>
    exact ((hz.freshTail r v).of_fixes fun d d' e => by simp only [Frame.reply, e, Bool.false_eq_true, if_false]).mono
      one_le_two
  | _ => exact (knows_const ()).of_fixes fun _ _ _ => rfl
theorem k_both0 (x : w.Call) : Knows cells (cost isRound0 (110 * square F V) 2 x) fun d =>
    (Frame.reply (z d) σ false (Frame.step (z d) σ Frame.Safe x) x, Frame.step (z d) σ Frame.Safe x) := by
  refine ((k_step0 hz σ x).bind (f := fun s d => (Frame.reply (z d) σ false s x, s))
    fun s => (k_reply0 hz σ s x).map (·, s)).mono ?_
  cases x <;> first
    | exact (by omega : 0 + 2 ≤ 2)
    | exact (by omega : 55 * square F V + 55 * square F V ≤ 110 * square F V)
end Session
theorem cost_mono {Q : Type} {o : Q → Bool} {a b a' b' : ℕ} (h : a ≤ a') (h' : b ≤ b') (x : Q) :
    cost o a b x ≤ cost o a' b' x := by unfold cost; split_ifs <;> assumption

/-! ## The phase's simulator -/
variable {w : Epoch.Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C}
section Phase
open Seed.Phase
variable {z : D → w.keys.Draws} (hz : Ph.Entries cells z) (θ : Frame.Left R)
  (ht : ∀ d d', Game.target (w := w.game θ) (z d) = Game.target (w := w.game θ) (z d')) (σ : w.keys.State)
include hz ht
theorem k_plant (u ω t o j x) : Knows cells (102 * (Ph.wide Zp * Ph.wide Zp))
    fun d => Frame.plant θ (z d) σ u ω t o j x :=
  (Ph.k_out (w := w.game θ) hz σ j x).of_fixes fun d d' e => by
    unfold Frame.plant Game.before Game.goOn Game.move
    rw [e, ht d d']
theorem k_turn (u ω t o j x) : Knows cells (204 * (Ph.wide Zp * Ph.wide Zp)) fun d =>
    ((Game.out (w := w.game θ) (z d) (Frame.plant θ (z d) σ u ω t o j x) j x).map (·.2),
      Game.record (w := w.game θ) (z d) (Frame.plant θ (z d) σ u ω t o j x) j x) :=
  ((k_plant hz θ ht σ u ω t o j x).bind (f := fun τ d => ((Game.out (w := w.game θ) (z d) τ j x).map (·.2),
    Game.record (w := w.game θ) (z d) τ j x)) fun τ => (Ph.k_out (w := w.game θ) hz τ j x).of_fixes fun d d' e => by
      unfold Game.record
      rw [e]).mono (by omega)
omit ht in
theorem k_other (x : w.keys.Call) (hx : ¬ (x matches .round ..)) : Knows cells 4 fun d =>
    (Game.reply (w := w.game θ) (z d) σ false x, Game.step (w := w.game θ) (z d) σ false x) := by
  have fed := hz.fed σ.shift
  cases x with
  | hashStream r κ i j c =>
    exact ((fed.stream r κ i j c).map fun y => (if Game.Open (w := w.game θ) σ r i j c then some y else none, σ)).mono
      (by omega)
  | hashWeigh r κ i y => exact ((hz.weigh r κ i y).map (·, σ)).mono (by omega)
  | coins r i s =>
    exact ((fed.values r i s).pair (fed.blind r i s)).map fun y =>
      (if s ≠ w.keys.seed r.1 i ∨ Game.Read (w := w.game θ) σ r.1 i then some y else none, σ)
  | round j y => exact absurd rfl hx
  | _ => exact (knows_const ()).of_fixes fun _ _ _ => rfl
end Phase

theorem k_onSeed {z : D → w.seed.Draws Y} (hz : Entries0 cells z) {n : ℕ} (h : 110 * square Zp V ≤ n) (σ : w.State Lb)
    (x : w.seed.Call) : Knows cells (cost isRound0 n 4 x) fun d => Frame.onSeed (z d) σ false x :=
  knows_ite _ (knows_const _) (((k_both0 hz σ.seed x).map fun a =>
    ((some a.1, { σ with seed := a.2 }) : Option (x.Reply Y) × w.State Lb)).mono (cost_mono h (by omega) x))

/-! ## The reduction -/
abbrev EDraws (w : Epoch.Frame p Pr A K G Col k A' K' G' Col' I Root R k' f C) (Y : Type) :=
  w.seed.Draws Y × w.keys.Draws × (Fin 205 → Zp) × Bool
/-- The host of toKey. -/
def keyHost (e : EDraws w Y) (ω : Fin 44 → Zp) (t : Keys.Vec) (x : w.Call Lb) (σ : w.State Lb) :
    Prog (Timelock.Call Lb C) Timelock.Call.Reply (x.Reply Y × w.State Lb) := match x with
  | .seed x => pure (Frame.onSeed e.1 σ false x)
  | .start r u => pure (Frame.start e.1 r σ u)
  | .keys x => pure (match σ.named with
    | some (r, u, θ) => if Frame.Taken r σ θ x then
        let θ : Frame.Left R :=
          (θ.1, fun x q => if x = 0 ∧ q.1 = u then e.2.2.1 q.2 else Frame.trueTails σ.seed r x q, θ.2.2)
        match x with
        | .round j y => let τ := Frame.plant θ e.2.1 σ.keys u ω t e.2.2.1 j y
          (some ((Phase.Game.out (w := w.game θ) e.2.1 τ j y).map (·.2)),
            { σ with keys := Phase.Game.record (w := w.game θ) e.2.1 τ j y })
        | x => (some (Phase.Game.reply (w := w.game θ) e.2.1 σ.keys false x),
            { σ with keys := Phase.Game.step (w := w.game θ) e.2.1 σ.keys false x })
      else (none, σ)
    | none => (none, σ))
  | .seal x => (·, σ) <$> match x with
    | .start => pure (0, none)
    | .challenge l M₀ M₁ => if Frame.Served σ then call (Timelock.Call.challenge l M₀ M₁) else pure none
    | .verdict l b => if Frame.Served σ then call (Timelock.Call.verdict l b) else pure none
    | x => call x
/-- The signs, the fresh values, the offset and the game's key, which the host keeps. -/
abbrev Fixed (R : Type) := ((Phase.KeyV R → Bool) × (Phase.KeyV R → Zp) × (Fin 205 → Zp)) × (Fin 44 → Zp) × Keys.Vec
def withFixed (e : EDraws w Y) (u : Fixed R) : EDraws w Y :=
  (e.1, { e.2.1 with flip := u.1.1, fresh := u.1.2.1 }, u.1.2.2, false)
def keyFirst (y : ((Phase.KeyV R → Bool) × (Phase.KeyV R → Zp) × (Fin 205 → Zp)) × Bool) :
    Prog (Timelock.Call Lb C) Timelock.Call.Reply ((Fixed R × w.State Lb) ⊕ Bool) :=
  (fun a : (Fin 8224 → Zp) × Option ((Fin 44 → Zp) × Keys.Vec) => a.2.elim (.inr y.2) fun b => .inl ((y.1, b), {})) <$>
    call (Q := Timelock.Call Lb C) (R := Timelock.Call.Reply) .start
def keptKey (e : EDraws w Y) (x : w.Call Lb) (u : Fixed R × w.State Lb) :=
  (fun r => (r.1, u.1, r.2)) <$> keyHost (withFixed e u.1) u.1.2.1 u.1.2.2 x u.2
theorem toKey_eq (𝒜 : w.Adversary Y Lb) : Frame.toKey 𝒜 = whole (EDraws w Y) >>= fun e =>
    keyFirst ((e.2.1.flip, e.2.1.fresh, e.2.2.1), e.2.2.2) >>=
      Sum.elim (fun s => 𝒜.serve (keptKey e) s >>= fun r => pure r.1) pure := by
  unfold Frame.toKey keyFirst
  refine congrArg (sample _ >>= ·) (funext fun e => ?_)
  rw [bind_map_left]
  refine congrArg (call _ >>= ·) (funext fun ⟨a, b⟩ => ?_)
  rcases b with _ | ⟨ω, t⟩
  · rfl
  · refine Eq.trans ?_ (serve_kept (fun u : Fixed R => keyHost (withFixed e u) u.2.1 u.2.2)
      ((e.2.1.flip, e.2.1.fresh, e.2.2.1), ω, t) 𝒜 {} fun r => pure r.1)
    rw [bind_pure_comp]
    rfl

theorem epoch_of {n : ℕ} (h1 : 110 * square Zp V ≤ n) (h2 : 204 * (Ph.wide Zp * Ph.wide Zp) ≤ n) :
    Local ((sessionCells w.seed Y).prod <| (phaseCells w.keys).prod <| (Cells.one (Fin 205 → Zp)).prod (.one Bool))
      (whole (EDraws w Y)) (cost (w.on (· matches .round ..) (· matches .round ..) fun _ => false) n 4)
      (2 * Fintype.card (Phase.KeyV R) + 3) (Frame.toKey (w := w) (Y := Y) (Lb := Lb)) := by
  let cells := (sessionCells w.seed Y).prod <| (phaseCells w.keys).prod <| (Cells.one (Fin 205 → Zp)).prod (.one Bool)
  have flip : ∀ v, Knows cells 1 fun e => e.2.1.flip v := fun v =>
    (((knows_one Bool).row v).fst.snd.snd.snd.snd.of _).fst.snd
  have fresh : ∀ v, Knows cells 1 fun e => e.2.1.fresh v := fun v =>
    (((knows_one Zp).row v).snd.snd.snd.snd.snd.of _).fst.snd
  have first : Knows cells _ fun e => ((e.2.1.flip, e.2.1.fresh, e.2.2.1), e.2.2.2) :=
    ((knows_all flip).pair ((knows_all fresh).pair (knows_one (Fin 205 → Zp)).fst.snd.snd)).pair
      (knows_one Bool).snd.snd.snd
  refine ⟨_, _, _, _, fun _ => True, toKey_eq, ⟨(((fun _ => false, 0, 0), 0, 0), {}), trivial⟩,
    fun _ => leaves_map _ fun a => by cases a.2 <;> trivial, fun _ _ _ _ => leaves_true _,
    Reads.mono (first.use (b := 1) (f := fun y _ => keyFirst y) fun _ => reads_const (brief_ask _ _)) (by omega),
    fun x ⟨u, σ⟩ _ => Reads.map ?_ _, fun _ => reads_pure _⟩
  have hs : Entries0 cells fun e => e.1 := entries0 _
  have hp : Ph.Entries cells fun e => (withFixed e u).2.1 :=
    ⟨fun r i s => (((((knows_one (I → Zp)).row s).row i).row r).fst.of _).fst.snd,
      fun r i s => (((((knows_one (Fin k' → Zp)).row s).row i).row r).fst.snd.of _).fst.snd,
      fun r κ i j c => (((((((knows_one (Phase.Point Zp w.keys.τ)).row c).row j).row i).row κ).row
        r).fst.snd.snd.of _).fst.snd,
      fun r κ i y => ((((((knows_one G').row y).row i).row κ).row r).fst.snd.snd.snd.of _).fst.snd⟩
  cases x with
  | seed x => exact (k_onSeed hs h1 σ x).mono (by cases x <;> exact le_rfl) _ _
  | start r v => exact (knows_const ()).of_fixes (fun _ _ _ => rfl) _ _
  | keys x =>
    unfold keyHost
    dsimp only
    rcases σ.named with _ | ⟨r, v, θ⟩
    · exact reads_pure _
    dsimp only
    by_cases hT : Frame.Taken r σ θ x
    swap
    · simp only [hT, if_false]
      exact reads_pure _
    simp only [hT, if_true]
    let θ' : Frame.Left R :=
      (θ.1, fun x q => if x = 0 ∧ q.1 = v then u.1.2.2 q.2 else Frame.trueTails σ.seed r x q, θ.2.2)
    have other := fun hx => (k_other hp θ' σ.keys x hx).map
      (fun a => ((some a.1, { σ with named := some (r, v, θ), keys := a.2 }) : Option x.Reply × w.State Lb))
      (Timelock.Call Lb C) Timelock.Call.Reply
    cases x with
    | round j y =>
      exact Reads.mono ((k_turn hp θ' (fun _ _ => rfl) σ.keys v u.2.1 u.2.2 u.1.2.2 j y).map
        (fun a => ((some a.1, { σ with named := some (r, v, θ), keys := a.2 }) : Option _ × w.State Lb)) _ _) h2
    | _ => exact other Bool.false_ne_true
  | «seal» x =>
    refine reads_const (a := 4) (brief_map ?_ _)
    cases x <;> first
      | exact brief_pure _
      | exact brief_ite _ (Brief.mono (brief_call _) (by omega)) (brief_pure _)
      | exact Brief.mono (brief_call _) (by omega)
theorem epoch : EpochLazy Y Lb w :=
  have := wide_le V Zp
  have := roundReads_eq V Zp
  ⟨epoch_of (by omega) (by omega), fun _ _ _ h0 h => Epoch.Frame.toKey_calls h0 h⟩
end Seed.Lz
