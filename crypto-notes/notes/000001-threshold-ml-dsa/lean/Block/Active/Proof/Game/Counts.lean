import Block.Active.Proof.Game.Board
import MoulinUnaided.Proof.OneKey.Counts
/-! # The calls of the reduction under an active network -/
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
open MoulinBlock.EngineWire.Join
attribute [local irreducible] layout handed Engine.crs EngineWire.constants

variable {Q : Caps} {Z : Members} {C : Finset ℕ} {R n : ℕ} {T : Tools (Z.setup C R)} {L : Limits} {K₀ X : Type} {κ : Capsule K₀} {σ : Slots}
  [AddCommGroup (Octets 32)] [Fintype K₀] [Inhabited K₀] {party : Fin σ.U → Fin Z.n}
  {F₀ : K₀ → Half κ σ (MoulinUnaided.KeyChain.Context (plan T) κ σ X) → Octets 32} {A : Player Q T L n κ σ X (Forgery τ)}
omit [Fintype K₀] [Inhabited K₀] in
theorem public_calls {Q : Type} {R : Q → Type} (o : Q → Bool) (w y U) : (MoulinUnaided.KeyChain.publicSide (R := R) F₀ w y U).Calls o 0 := by
  rcases y with _ | _ | ⟨j, c, x⟩
  any_goals trivial
  simp only [MoulinUnaided.KeyChain.publicSide, byOrigin, Suite.lookup]
  cases Channels.slotOf (fun s => (w.2 s).1) j c none; · trivial
  simp only [Option.elim]; split; exacts [trivial, fun _ => trivial]
/-- A mark that spares cuts, and that a move keeps when it is lifted. -/
theorem alone_calls {o o' m} (h : ∀ x, (up x).Calls o' (o x).toNat) (hc : ∀ p, o' (.oracle (.inr (.inl (.inl p)))) = false)
    (hA : ∀ w, (A w).Calls (Sum.elim o fun _ => false) m) (w) : (alone party F₀ A w).Calls (Sum.elim o' fun _ => false) m := by
  refine .sample_bind fun v => Prog.Calls.map ((Prog.Calls.serve (k := 1) (fun y U => ?_) (hA w) _).mono (one_mul m).le)
  rw [one_mul]
  rcases y with y | y | ⟨s, a, u, c⟩
  · exact ((Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩) (h y)).mono (one_mul _).le).map
  · exact (public_calls ..).map
  · refine .ite (Prog.Calls.map (.ite ⟨?_, fun _ => ⟨Nat.zero_le _, fun _ => trivial⟩⟩ trivial)) trivial
    exact (congrArg Bool.toNat (hc _)).le
theorem lower_calls {c : Asked Q T.engine → Bool} {d : Move (heard Q T L n).onBoard → Bool}
    (h1 : ∀ z, (c (.inl (.base (.inl (.oracle z))))).toNat ≤ (d (.oracle (.inl z))).toNat)
    (h2 : ∀ i k x, (c (.inl (.base (.inl (.step i k x))))).toNat ≤ (d (.step i k x)).toNat)
    (h3 : ∀ e y, (c (.inl (.base (.inl (.ideal e (.inr y)))))).toNat ≤ (d (.ideal e (.inr y))).toNat)
    (h4 : ∀ e y, ¬ isBase Q T.engine y → (c y).toNat ≤ (d (.ideal e (.inl (.engine y)))).toNat) {k}
    (hB : ∀ i, (Apart.simulator (τ := τ) 2 (alone party F₀ A) i).Calls d k) (i) :
    (lower party F₀ A i).Calls (Sum.elim c fun _ => false) k := by
  refine ((Prog.Calls.serve (k := 1) (fun x w => ?_) (hB _) _).mono (one_mul k).le).map
  rw [one_mul]
  rcases x with (z | (p | z) | z) | ⟨j, k, x⟩ | j | ⟨e, y | y⟩
  · exact ⟨h1 z, fun _ => trivial⟩
  · exact ⟨Nat.zero_le _, fun _ => trivial⟩
  · trivial
  · trivial
  · simp only [lowering]; split_ifs
    exacts [trivial, ⟨h2 .., fun _ => trivial⟩, trivial]
  · trivial
  · simp only [lowering]; split_ifs
    · rcases y with _ | _ | _ | y | _ <;> first | trivial | skip
      dsimp only; split_ifs with h
      exacts [trivial, ⟨h4 _ _ h, fun _ => trivial⟩]
    · trivial
  · exact ⟨h3 .., fun _ => trivial⟩
theorem acts_joined {Γ : EngineWire.Suite (Z.setup C R)} (i k x m) : (stepping Q Γ i k x m).Calls Sum.isRight 2 := by
  have h : ((m.1.step i k x).via (pass Q Γ)).Calls Sum.isRight (1 * 2) :=
    Prog.Calls.via (o := Sum.isRight) (fun y => by rcases y with (_ | _ | _ | _ | _) | _ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (Block.Wire.acts_step x)
  refine .ite trivial ?_
  cases asked x with
  | none =>
    show Prog.Calls _ (@ite _ True (propDecidable _) _ _) _
    rw [if_pos trivial]; exact h.map
  | some y => exact ⟨Nat.zero_le _, fun _ => .ite h.map trivial⟩
variable (hS : Apart.SameCalls)
include hS
/-- Moves in the engine that `a` marks reach the network as often. -/
theorem lower_wants {a : Want Q T.engine → Bool} {k}
    (hA : ∀ x, (A x).Calls (Sum.elim (realMoves (τ := τ) (fun _ => false) false a) fun _ => false) k)
    {c : Asked Q T.engine → Bool} (hb : ∀ x, c (.inl (.base x)) = false) (hc : ∀ y, (c y).toNat ≤ (a (.engine y)).toNat) (i) :
    (lower party F₀ A i).Calls (Sum.elim c fun _ => false) k :=
  lower_calls (fun _ => by rw [hb]; rfl) (fun _ _ _ => by rw [hb]; rfl) (fun _ _ => by rw [hb]; rfl) (fun _ y _ => hc y)
    ((hS τ _ _ _ rounds (heard Q T L n) T.suite (alone party F₀ A) 2 k).1 (fun _ => false) false a (alone_calls (fun x => by
      rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl) hA)) i
variable {k s h m w q d : ℕ} (hA : Bounded A k s h m w q d)
include hA
omit hS in
theorem alone_steps (x) : (alone party F₀ A x).Calls (Sum.elim MoulinUnaided.OneKey.isStep fun _ => false) s :=
  alone_calls (o := MoulinUnaided.OneKey.isStep) (fun x => by cases x <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl)
    (fun w => (hA.steps w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id) x
theorem lower_messages (i) : (lower party F₀ A i).Calls
    (Sum.elim (fun y : Asked Q T.engine => y matches .inl (.begin ..) | .inl (.reply ..) | .inl (.pass ..)) fun _ => false) m :=
  lower_wants hS hA.messages (fun _ => rfl) (fun y => by rcases y with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl) i
theorem lower_whole (i) : (lower party F₀ A i).Calls (Sum.elim (fun y => isWhole (.engine y)) fun _ => false) w :=
  lower_wants hS hA.whole (fun _ => rfl) (fun _ => le_rfl) i
omit hA
theorem asking : Asking := fun Q Z C R T L n K₀ X κ σ _ _ _ party F₀ _ A k s h m w q d hA =>
  ⟨alone_calls (o := fun _ => false) (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial)
      (fun _ => rfl) fun x => (Prog.Calls.none _ 0).of_le fun y => by cases y <;> exact id,
    ⟨fun w => (alone_steps hA w).of_le fun y => by rcases y with (_ | _ | _ | _) | _ <;> exact id, fun x => (alone_calls (o := (· matches .ideal _ (.inr (.G ..)))) (o' := (· matches .ideal _ (.inr (.G ..))))
        (fun x => by rcases x with _ | _ | _ | ⟨_, _ | _ | _ | _⟩ <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | trivial) (fun _ => rfl)
        (fun w => (hA.hashes w).of_le fun y => by rcases y with (_ | _ | _ | ⟨_, _ | _ | _ | _⟩) | _ <;> exact id) x).of_le fun y => by
          rcases y with (_ | _ | _ | ⟨_, _ | _ | _ | _⟩) | _ <;> exact id,
      fun i k x c z => by
        rw [heard_step]
        exact Prog.Calls.via (k := 1) (o := Sum.isRight) (fun y => by rcases y with (_ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩)
          (acts_joined i k x z)⟩,
    fun i => (lower_messages hS hA i).of_le fun y => by rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id,
    fun i => ((lower_whole hS hA i).or (lower_wants hS (c := fun y => isSmall (.engine y)) hA.parts (fun _ => rfl) (fun _ => le_rfl) i)).of_le
      fun y => by rcases y with ((_ | _ | _ | _ | _ | (_ | _ | _) | _) | _) | _ <;> exact id, hA.cap⟩
end MoulinBlock.Active
