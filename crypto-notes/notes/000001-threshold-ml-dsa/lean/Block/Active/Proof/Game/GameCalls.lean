import Block.Active.Proof.Game.EngineReads
import Block.Active.Proof.Game.Counts
import MoulinUnaided.Proof.Active.GameCalls
import Block.Proof.CheapParty
/-! # The calls of the game under an active network -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinBlock.Active
open Common Common.Threshold Common.Channels Moulin Classical Function Block Block.Joined
open MoulinUnaided (Octets Bits)
open MoulinBlock.Engine (Crs Top Piece Tossed Rules Face)
open MoulinBlock.EngineWire (Limits Handle Read Wider naming compileParts)
open Block.Wire (Name Part Functions readView)
open Block.Joined.Layout (opened coinOf)
open IdealSigner (Oracle)
open MoulinUnaided.Active (within beneath read_serve read_draw read_then read_calls)
set_option linter.unusedSectionVars false
variable [p : Params]
open MoulinUnaided.Active (read_counts read_further read_streams)
attribute [local irreducible] layout handed Engine.crs EngineWire.constants
variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : EngineWire.Limits} {K₀ X β : Type} {κ : Capsule K₀} {σ : Slots}
theorem inner_calls {G : Engine.Setup} {o : Ora G → Bool} {c : Oracle → Bool} (e : ∀ z, o (.inl z) = c z) {p : Prog Oracle Oracle.Answer β} {m}
    (h : p.Calls c m) : (inner (G := G) p).Calls o m :=
  (Prog.Calls.via (k := 1) (fun z => by exact ⟨by rw [e, one_mul], fun _ => trivial⟩) h).mono (one_mul _).le
/-- A step calls the oracles 39 times at most and makes no move in the engine. -/
theorem heard_calls {c : (Ora (Z.setup C R) ⊕ Want Q T.engine) ⊕ Act rounds Val F → Bool} {a} (h1 : ∀ z, (c (.inl (.inl (.inl z)))).toNat ≤ a)
    (h2 : ∀ sid t new, c (.inl (.inr (.fetch sid t new))) = false) (h3 : ∀ sid x, c (.inl (.inr (.live sid x))) = false) (h4 : ∀ y, c (.inr y) = false) (h5 : ∀ sid, c (.inl (.inr (.join sid))) = false)
    (i k x e m) : ((heard Q T L n).step i k x e m).Calls c (39 * a) := by
  let c₁ : (Oracle ⊕ Want Q T.engine) ⊕ Act rounds Val F → Bool
    | .inl (.inl z) => c (.inl (.inl (.inl z))) | .inl (.inr y) => c (.inl (.inr y)) | .inr y => c (.inr y)
  rw [heard_step]
  refine (Prog.Calls.via (o := c₁) (k := 1) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨(one_mul _).ge, fun _ => trivial⟩) ?_).mono (one_mul _).le
  refine .ite trivial (Prog.Calls.bind_le (a := 0) (b := 39 * a) ?_ (fun _ => .ite (Prog.Calls.map ?_) trivial) (by simp))
  · cases asked x
    exacts [trivial, ⟨(congrArg Bool.toNat (h3 ..)).le, fun _ => trivial⟩]
  · refine (Prog.Calls.via (o := fun | .inl (.inl z) => c (.inl (.inl (.inl z))) | _ => false) (k := 1) (fun y => ?_)
      (Block.Machine.calls_step (a := a) (b := 0) h1 (fun _ => le_rfl) (fun _ => le_rfl) i k m.1 x)).mono (by simp)
    rcases y with (z | _ | _ | _ | _) | y
    exacts [⟨(one_mul _).ge, fun _ => trivial⟩, trivial, ⟨(congrArg Bool.toNat (h2 ..)).le, fun _ => trivial⟩,
      ⟨(congrArg Bool.toNat (h5 ..)).le, fun _ => trivial⟩, trivial,
      ⟨(congrArg Bool.toNat (h4 _)).le, fun _ => trivial⟩]
theorem fetch_free (bad c sid t new z) : ((protocol Q).ideal bad c (.fetch sid t new) z).Calls (fun _ => true) 0 := by
  obtain ⟨b, s⟩ := z
  cases c with
  | none => trivial
  | some i =>
    simp only [Prep.answer]
    cases b.may bad i sid t new with
    | none => trivial
    | some N => cases b.drawn sid; exacts [fun _ _ => trivial, trivial]
theorem upward_calls {α : Type} {A : Player Q T L n κ σ X α} {o o' e m} (h : ∀ x, (up x).Calls o' (o x).toNat)
    (hA : ∀ w, (A w).Calls (Sum.elim o e) m) (w) : (upward A w).Calls (Sum.elim o' e) m := by
  refine (Prog.Calls.via (k := 1) (fun y => ?_) (hA w)).mono (one_mul m).le
  rcases y with y | y
  · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (h y))
  · exact ⟨(one_mul _).ge, fun _ => trivial⟩
theorem setup_free (o : Ora (Z.setup C R) → Bool) : (heard Q T L n).setup.Calls o 0 :=
  (EngineWire.Apart.constants_free o).bind (b := 0) fun _ => trivial
theorem last_calls {o : Ora (Z.setup C R) → Bool} {c : Oracle → Bool} {l : ℕ} (e : ∀ z, o (.inl z) = c z)
    (h : ∀ u v x y, ((protocol Q).verify u v x y).Calls c l) (a : Forgery τ) (w : Log (heard Q T L n).onBoard) :
    (logged ((board Q T L n).bearing.unanswered 4) a w).Calls o l :=
  Prog.Calls.bind (b := 0) (Prog.Calls.bind (b := 0) (inner_calls e (h w.pub ..)) fun _ => trivial) fun _ => trivial
theorem upward_none {α : Type} (A : Player Q T L n κ σ X α) {o' : Move (Real (heard Q T L n) T.suite) → Bool} (h : ∀ x, (up x).Calls o' 0) (w) :
    (upward A w).Calls (Sum.elim o' fun _ => false) 0 :=
  upward_calls (o := fun _ => false) h (fun w => (Prog.Calls.none _ 0).of_le fun y => by cases y <;> exact id) w
theorem game_asks {A : Player Q T L n κ σ X (Forgery τ)} {k s h m w q d : ℕ} (hA : Bounded A k s h m w q d) :
    MoulinUnaided.Crossed.Asking (game ((board Q T L n).bearing.unanswered 4) A) (k + 39 * s + 5) (1280 * (s + m)) d := by
  have steps := upward_calls (A := A) (o := (· matches .step ..)) (o' := realMoves (τ := τ) (fun _ => false) true fun _ => false) (e := fun _ => false)
    (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
    fun w => (hA.steps w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id
  have oracles := read_counts (τ := τ) (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (upward A) (o := Sum.isLeft) (b := fun _ => false)
    (a := 39) (u := 0) (l := 5) (k := k) (m := 0) (setup_free _)
    (last_calls (c := fun _ => true) (fun _ => rfl) fun _ _ _ _ => Prog.Calls.bind (a := 1) (.call_one _) fun _ => .accepts (k := 1) (fun _ => .call_one _) ..)
    (heard_calls (a := 1) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl)
    (fun bad c y z => by
      rcases y with _ | _ | _ | y | _
      rotate_right
      · trivial
      · exact (inner_calls (fun _ => rfl) (fetch_free ..)).map
      · trivial
      · trivial
      show Prog.Calls _ (ite _ _ _) _
      split_ifs with h; · trivial
      refine Prog.Calls.map (Prog.Calls.serve (k := 1) (m := 0) (fun x u => ?_) (EngineWire.quiet_lines (e := outside) _ _ _ _ (fun _ _ => rfl)
        (fun _ _ => rfl) (y := y) (fun x e => h (by rw [e]; rfl)) _) _)
      rcases x with x | x
      swap; · exact ⟨le_rfl, fun _ => trivial⟩
      refine inner_calls (c := fun _ => true) (fun _ => rfl) ?_
      rcases x with ((_ | _ | _ | _) | ⟨_ | v, _ | _⟩) | _ | ⟨v, e⟩
      any_goals trivial
      exacts [⟨le_rfl, fun _ => trivial⟩, .ite (fun _ => trivial) trivial, fun _ => trivial, .ite (.ite (fun _ => trivial) trivial) trivial])
    (upward_calls (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.oracles) steps
    (upward_none A fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
  have early := read_counts (τ := τ) (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (upward A)
    (o := (· matches .inr (.inr _))) (b := Want.isMessage) (a := 0) (u := 1280) (l := 0) (k := 0) (setup_free _)
    (last_calls (c := fun _ => false) (fun _ => rfl) fun _ _ _ _ => .none _ 0)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl)
    (heard_calls (a := 0) (fun _ => le_rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) fun _ => rfl)
    (fun bad c y z => by
      rcases y with _ | _ | _ | y | _
      rotate_right
      · trivial
      · exact (inner_calls (c := fun _ => false) (fun _ => rfl) (.none _ _)).map
      · trivial
      · trivial
      refine .ite trivial (Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun x u => ?_) (EngineWire.reads_lines _ _ _ _ y _) _).mono ?_))
      · rcases x with x | x
        exacts [inner_calls (c := fun _ => false) (fun _ => rfl) (.none _ _), ⟨le_rfl, fun _ => trivial⟩]
      · rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl)
    (upward_none A fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) steps
    (upward_calls (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) hA.messages)
  have later := read_streams (τ := τ) (board Q T L n) C (logged ((board Q T L n).bearing.unanswered 4)) (upward A) (b := 2) (fun i k x c z => by
    rw [heard_step]
    exact Prog.Calls.via (k := 1) (o := Sum.isRight) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
      (acts_joined i k x z)) steps
  refine ⟨(Prog.Calls.via (k := 1) (fun y => ?_) oracles).mono (by simp), (Prog.Calls.via (k := 1) (fun y => ?_) (early.or later)).mono
    (le_of_eq (by show _ * (_ + (2 * 2 + 1) * 256 * s) = _; ring)), fun j => (Prog.Calls.via (k := 1) (fun y => ?_)
    (read_further (τ := τ) (board Q T L n) C _ (upward A) (upward_calls (o := fun _ => false)
      (fun x => (Prog.Calls.none _ 0)) (hA.opens j)))).mono (one_mul d).le⟩
  all_goals rcases y with ((_ | (_ | _) | ⟨_, _⟩) | _) | ⟨_, _, _⟩ <;> first | exact ⟨(one_mul _).ge, fun _ => trivial⟩ | trivial
theorem solvers (hK : MoulinUnaided.Crossed.Solvers) : Solvers := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ Ψ A k s h m w q d hA =>
  have c := hK _ _ _ _ _ _ _ (plan T) κ σ party F₀ Ψ.prf (flat T) _ (.random Oracle.law) _ _ _ (game_asks hA)
  ⟨c, (c.clash _).map⟩
end MoulinBlock.Active
