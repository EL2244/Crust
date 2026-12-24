import Glaze.Game.Proof.Engine.Through
import Glaze.Game.Quantum.At228.Statement.All
import Glaze.Game.Quantum.At228.Proof.Honest.Correct
/-! # The joined game can be won -/
namespace Glaze.Game.At228.All.Control
export Glaze.Game.All.Control (lift sure w0)
end Glaze.Game.At228.All.Control
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (rest setup)
end Glaze.Game.At228.OnEngine
noncomputable section
namespace Glaze.Game.At228.All.Control
open Common hiding Vec
open Common.Threshold Common.Threshold.Witness Common.KeyOnly Common.Prog Function Classical JointTest OnEngine All
open Finset hiding image
variable {Γ : Setting} {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {R : ℕ} {n : Numbers} {Qr : ℕ} (Φ : MoulinUnaided.EngineWire.Suite (setup Γ ∅ R))
/-- The hash of ML-DSA-65, as an oracle of the joined game. -/
def hash' (y : Bytes) : Prog (protocol D oneKey 0).O (protocol D oneKey 0).RO Out := call (R := (protocol D oneKey 0).RO) (.inl (.inl y))
/-- Signs under the key zero with three calls. -/
def zeroSigner (x : (rest ∅ R (All.model D oneKey 0 n Qr)).I) : Prog (protocol D oneKey 0).O (protocol D oneKey 0).RO (Forgery (types Γ)) := do
  let mu ← digest hash' x.1.1.pk []
  let y ← hash' (mu ++ w1Encode 0)
  pure ⟨holding x.1.1, [], ⟨take 48 y, 0, fun _ => false⟩⟩
/-- **Control: with no deal, three calls forge for certain** in the joined game on real messages. -/
def NoDeal : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey R n Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ ∅ R)) r, Γ.ρ ∈ rows →
  let A : OnWire.Attacker (All.model D oneKey 0 n Qr) Φ := fun x => lift _ Φ (zeroSigner (R := R) (n := n) (Qr := Qr) x.1)
  OnWire.forgery r A = 1 ∧ MoulinUnaided.EngineWire.Bounded A 0 0 ∧ OnWire.Counted A 3 0

set_option maxRecDepth 8000 in
theorem win_eq (M : Model (protocol D oneKey 0).scheme) (g : (z : (protocol D oneKey 0).O) → (protocol D oneKey 0).RO z) (f : Forgery (types Γ))
    (c : Config (protocol D oneKey 0).scheme) :
    fixed g (M.unapproved 0 f c) = .pure ((((size (centred f.sig.z) < 524288 - 196 ∧ f.sig.ct = take 48 (g (.inl (.inl
      (take 64 (g (.inl (.inl (take 64 (g (.inl (.inl f.origin.key.encode))) ++ f.msg)))) ++ w1Encode fun i => useHint (f.sig.h i)
        ((f.origin.key.A.app f.sig.z - scale (sampleInBall (g (.inl (.inl f.sig.ct)))) fun i => ((f.origin.key.t1 i).val * 2 ^ 13 : Fq)) i)))))) ∧
      Common.weight f.sig.h ≤ 55) ∧ M.Protects c.log (strictAt 0) f.origin) ∧ M.New c.log c.log.Approved false 0 f) := rfl
set_option maxRecDepth 8000 in
theorem wins (row : Γ.ρ ∈ rows) (r : ℕ) :
    OnWire.forgery r (fun x => lift (All.model D oneKey 0 n Qr) Φ (zeroSigner (R := R) (D := D) (oneKey := oneKey) (n := n) (Qr := Qr) x.1)) = 1 := by
  have T0 : 0 < Γ.ρ.T := (by decide +kernel : ∀ ρ ∈ rows, 0 < ρ.T) _ row
  refine sure _ Φ r _ fun g => ⟨_, _, _, rfl, rfl, ?_⟩
  refine (Common.Channels.Witness.fixed_map g (win_eq ..) _).trans (congrArg PMF.pure (@decide_eq_true _ (Classical.propDecidable _) ?_))
  have z (A : Mat) : image A (Deal.secret (ρ := Γ.ρ) ⟨0, 0⟩) = 0 := by
    funext i
    simp [Deal.secret, image, Mat.app, modq, ringMul]
  dsimp only
  rw [z]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, .inl rfl, fun h rr => ?_⟩, fun h _ ⟨_, _, _, _, _, _, _, _, _, st⟩ => ?_⟩
  · show size (centred (0 : Common.Vec 5 Fq)) < _
    have : centred (0 : Common.Vec 5 Fq) = 0 := by funext i; simp [centred]
    rw [this]; simp [size]
  · exact congrArg (fun w => take 48 (g (.inl (.inl (_ ++ w1Encode w))))) (w0 (_, _) _).symm
  · show Common.weight (fun _ => false) ≤ 55
    simp [Common.weight]
  · cases rr with
    | first =>
      have e : ∀ (w : Log (protocol D oneKey 0).scheme) (h : Holding (types Γ)), w.events = [] →
          ({c ∈ h.com.parties | ¬ (All.model D oneKey 0 n Qr).Honest w h c} : Finset _) = ∅ := by
        intro w h e
        ext i
        simp [Model.Honest, Log.Party, Log.Corrupt, e]
      unfold Model.Fit
      rw [e _ _ (by simp only [Finset.toList_empty]; rfl)]
      exact ⟨T0, Nat.zero_le _⟩
    | next _ a => obtain ⟨_, _, _, _, _, _, _, _, st⟩ := a; rw [Finset.toList_empty] at st; exact nomatch st
  · rw [Finset.toList_empty] at st; exact nomatch st
theorem bounded : MoulinUnaided.EngineWire.Bounded (fun x => lift (All.model D oneKey 0 n Qr) Φ (zeroSigner (R := R) (D := D) (oneKey := oneKey) (n := n) (Qr := Qr) x.1)) 0 0 :=
  ⟨fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, Nat.zero_le _⟩
theorem counted : OnWire.Counted (fun x => lift (All.model D oneKey 0 n Qr) Φ (zeroSigner (R := R) (D := D) (oneKey := oneKey) (n := n) (Qr := Qr) x.1)) 3 0 :=
  fun _ => ⟨⟨by show 1 ≤ 3; omega, fun _ => ⟨by show 1 ≤ 2; omega, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩, ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩⟩⟩
theorem noDeal : NoDeal := fun _ _ _ _ _ _ Φ r row => ⟨wins Φ row r, bounded Φ, counted Φ⟩

end Glaze.Game.At228.All.Control
