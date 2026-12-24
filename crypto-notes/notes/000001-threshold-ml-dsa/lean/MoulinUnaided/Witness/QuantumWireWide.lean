import MoulinUnaided.Witness.QuantumWire
import MoulinUnaided.Witness.Joined
import MoulinUnaided.Proof.Joined.QuantumWire
import Common.Channels.Quantum.Witness.Wide
/-! # Wide registers meet the premises on real messages, and the game and solvers of the channels at the goal of a forgery -/
noncomputable section
open Common Common.Threshold Common.Channels Moulin Classical MoulinUnaided.Witness _root_.Quantum
open Common.Channels.Quantum.Witness (sweeping sweeps)
attribute [local irreducible] sweeping

theorem MoulinUnaided.unanswered_onWire {τ : Types} [LinearOrder τ.Id] {O : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ}
    {Γ : Suite ρ} (M : Model P.onBoard) (level z) : (wired (Γ := Γ) M).unanswered level =
      (onLog (M.unanswered level) z).onWire (ora := fun x => call x) (src := Γ.keyed) := by
  funext x g
  refine Eq.trans ?_ (Common.via_self _).symm
  simp only [Model.unanswered, Model.forged, onLog, valid_eq, new_eq, answered_eq]
theorem MoulinUnaided.adv_unanswered {τ : Types} [LinearOrder τ.Id] {O : Type} {RO : O → Type} {ρ : Rounds τ.Id} {P : Protocol τ O RO ρ}
    {Γ : Suite ρ} (M : Model P.onBoard) (E : Env O RO) (C level z) (A : Adversary (Real P Γ) (Forgery τ)) :
    (wired M).adv E C ((wired M).unanswered level) A = (wired M).adv E C (onLog (M.unanswered level) z).onWire A := by
  rw [unanswered_onWire M level z]
theorem MoulinUnaided.same_map {Q α β : Type} {R : Q → Type} {p p' : Prog Q R α} (h : Same p p') (g : α → β) : Same (g <$> p) (g <$> p') :=
  Prog.Same.map h g
attribute [local irreducible] _root_.Quantum.Same Model.adv

namespace MoulinUnaided.QuantumWire
theorem covers : Covers := fun f Q A s h M c m t => by
  obtain ⟨𝒜, e, u⟩ := Channels.Quantum.covers τ _ _ _ rounds (protocol Q) (suite f) A h c
  exact ⟨𝒜, e, u, e ▸ m, e ▸ t⟩
theorem played : Played := fun f Q C A => by
  intro goal
  obtain ⟨⟨a, -⟩, b, -⟩ := Channels.Quantum.solvers τ _ _ _ rounds (protocol Q) (suite f) _ C goal ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
  refine ⟨?_, ?_, ?_⟩
  · unfold wireForgery
    convert adv_unanswered (τ := τ) (Γ := suite f) (model Q) _ C 4 _ A
  · unfold leftOpen
    convert a A
  · unfold toHash leftOpen
    convert same_map (b A) _
/-- **An adversary that reads `G` at all `2^512` openings in superposition meets all premises**, with one step. -/
def Wide : Prop := ∀ f c, Inside f caps (sweeping (τ := τ) c 0 (.step 0 0 (.inl (.coordinate (request key0 [])))) ⟨hold0, [], sig0 0⟩) 2 1 1 1 0 1
theorem wide : Wide := fun f c => by
  obtain ⟨a, b, t⟩ := sweeps τ _ _ _ rounds (protocol caps) (suite f) c 0 (.step 0 0 (.inl (.coordinate (request key0 []))))
    (⟨hold0, [], sig0 0⟩ : Forgery τ) nofun
  exact ⟨rfl, ⟨by decide, by decide, by norm_num, by norm_num⟩, ⟨a, b, fun w => (t w).of_le fun x => by cases x <;> exact id⟩, by norm_num⟩
end MoulinUnaided.QuantumWire

namespace MoulinUnaided.Joined.QuantumWire
attribute [local irreducible] layout handed Engine.crs
theorem covers : Covers := fun f Q Z C R n A s h M c m t => by
  obtain ⟨𝒜, e, u⟩ := Channels.Quantum.covers τ _ _ _ rounds (joined Q Z C R n) (suite f) A h c
  exact ⟨𝒜, e, u, e ▸ m, e ▸ t⟩
theorem played : Played := fun f Q Z C R n A => by
  intro goal
  obtain ⟨⟨a, -⟩, b, -⟩ := Channels.Quantum.solvers τ _ _ _ rounds (joined Q Z C R n) (suite f) _ C goal ((⟨0, .keygen ⟨0, ∅, 0⟩, none, []⟩, ∅), [])
  refine ⟨?_, ?_, ?_⟩
  · unfold wireForgery
    convert adv_unanswered (τ := τ) (Γ := suite f) (board Q Z C R n) _ C 4 _ A
  · unfold leftOpen
    convert a A
  · unfold toHash leftOpen
    convert same_map (b A) _
/-- **The same on the engine**, with two committees that share two parties and one corrupt party. -/
def Wide : Prop := ∀ f R n c, Inside (f := f) (Q := caps) (Z := Joined.Witness.two) (C := {1}) (R := R) (n := n)
  (sweeping (τ := τ) c 0 (.step 0 0 (.inl (.coordinate (request key0 [])))) ⟨hold0, [], sig0 0⟩) 2 1 1 1 0 1
theorem wide : Wide := fun f R n c => by
  obtain ⟨a, b, t⟩ := sweeps τ _ _ _ rounds (joined caps Joined.Witness.two {1} R n) (suite f) c 0
    (.step 0 0 (.inl (.coordinate (request key0 [])))) (⟨hold0, [], sig0 0⟩ : Forgery τ) nofun
  exact ⟨Joined.Witness.fits, rfl, ⟨by decide, by decide, by norm_num, by norm_num⟩,
    ⟨a, b, fun w => (t w).of_le fun x => by cases x <;> exact id⟩, by norm_num⟩
end MoulinUnaided.Joined.QuantumWire
