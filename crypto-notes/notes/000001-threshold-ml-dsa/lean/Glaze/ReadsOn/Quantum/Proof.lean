import Glaze.ReadsOn.Quantum.Statement
import Glaze.ReadsOn.Proof
import Fips204.ReadsOn.Parts.Proof
import Quantum.Proof.BaseLaw
noncomputable section
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
namespace Glaze.Game.ReadsOn.Quantum
open Common hiding Vec
open Common.Hop Common.Threshold _root_.ReadsOn _root_.ReadsOn.Parts

/-- The moves of a program with oracles of its own, from those of its branches. -/
theorem sends_aside {I Q Z α : Type} {R : Q → Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {o : Q → Bool}
    {𝒜 : _root_.Quantum.Attacker I (Q ⊕ Z) (Two R V) α} {q d h M : ℕ} (u : 𝒜.Caps (Sum.elim o fun _ => true) 1 q d h)
    (c : ∀ x, Law.Calls (!Sum.elim o (fun _ => true) ·) (𝒜.tree x).skel M) : Sends o (fun i => aside ν (𝒜.shadow i)) M := fun i => by
  have quiet {β : Type} (f : Prog (Q ⊕ Z) (Two R V) β) (k) (h : Law.Plain (Sum.elim o fun _ => true) f k) : Law.Calls (!Sum.elim o (fun _ => true) ·) f 0 := by
    induction f generalizing k with
    | ret a => trivial
    | draw p g ih => exact h.elim
    | ask x g ih => exact ⟨by simp [h.1], fun r => by simpa using ih r _ (h.2.2 r)⟩
  refine calls_aside (calls_less (fun z => ?_) (_root_.Quantum.calls_shadow_skel (u.2 i) (fun f => quiet f _) (c i) _))
  cases z <;> simp
theorem step : Step := fun Γ C n Qr A v M b s => by
  have st (i run x r s) : Law.Calls onH ((scheme₃ Γ).step i run x r s) (128 * Γ.ρ.K + 4) := by
    dsimp only
    split_ifs
    exacts [trivial, zero_map (Law.calls_mono (calls_host (calls_argue _ _) (calls_step₂ ..) _) (Nat.le_succ _))]
  have t := thresholdStep _ _ _ _ _ _ (left alone (others Γ)) (model₃ Γ n.Qa n.Qs Qr) C ((model₃ Γ n.Qa n.Qs Qr).unapproved 0) A
  have e : (Env.random (both (fun _ : Bytes => Common.unif Out) (others Γ))) = (world₃ Γ).env :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
  rw [e, show (left alone (others Γ)).isH = Sum.isLeft from funext fun | .inl _ => rfl | .inr _ => rfl] at t
  exact ⟨t.1, t.2 v _ M (fun _ _ _ _ _ _ => trivial) (calls_answer _ st fun _ _ _ _ => calls_sample _)
    (fun f g => Law.calls_mono (calls_forged _ (t := 4) (fun _ _ _ _ => (Prog.Calls.accepts (k := 1) (fun _ => .call_one _) ..).law) 0 _ f g) (by omega)) b s⟩
theorem unforgeable_of (u : Game.Quantum.Unforgeable) : Unforgeable := fun Γ n Qr C U j Z V _ ν 𝒜 q d h M a₁ a₂ a₃ c =>
  let ⟨v, b, g⟩ := «private» _ _ _ _ _ _ ν Move.isOracle 𝒜 q d h c.1
  have s := (step Γ C n Qr _ v M b (sends_aside c.1 c.2)).2
  have y := u Γ n Qr C U j Z V ν 𝒜 q d h M a₁ a₂ a₃ c
  ⟨quantum_of s y.1 g, quantum_of s y.2 g⟩
end Glaze.Game.ReadsOn.Quantum

namespace Glaze.Game.At228.ReadsOn
open Common hiding Vec
open Common.Hop Common.Threshold _root_.ReadsOn _root_.ReadsOn.Parts
open Game.ReadsOn (onH calls_step₂)
open Game.ReadsOn.Quantum (sends_aside)

theorem calls_argue {Γ : Setting} (i os y s) : Law.Calls onH (argue (Γ := Γ) i os y s) (onH y).toNat := by
  have pr {α : Type} (p : Code₃ Γ α) : Law.Calls onH (proving p) 0 :=
    calls_through (o := fun _ => false) (fun _ => zero_call rfl) (Prog.Calls.none p 0).law
  rcases y with (x | x) | x
  · exact zero_map (calls_one _)
  · exact zero_map (zero_call rfl)
  · show Law.Calls _ _ 0
    cases x <;> simp only [argue] <;> repeat' first | exact trivial | exact pr _ | exact zero_call rfl | apply zero_map | apply zero_elim | intro _
theorem step : Step := fun Γ C n Qr A v M b s => by
  have st (i run x r s) : Law.Calls onH ((scheme₃ Γ).step i run x r s) (128 * Γ.ρ.K + 4) := by
    dsimp only
    split_ifs
    exacts [trivial, zero_map (Law.calls_mono (calls_host (calls_argue _ _) (calls_step₂ ..) _) (Nat.le_succ _))]
  have t := thresholdStep _ _ _ _ _ _ (left alone (others Γ)) (model₃ Γ n.Qa n.Qs Qr) C ((model₃ Γ n.Qa n.Qs Qr).unapproved 0) A
  have e : (Env.random (both (fun _ : Bytes => Common.unif Out) (others Γ))) = (world₃ Γ).env :=
    congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
  rw [e, show (left alone (others Γ)).isH = Sum.isLeft from funext fun | .inl _ => rfl | .inr _ => rfl] at t
  exact ⟨t.1, t.2 v _ M (fun _ _ _ _ _ _ => trivial) (calls_answer _ st fun _ _ _ _ => calls_sample _)
    (fun f g => Law.calls_mono (calls_forged _ (t := 4) (fun _ _ _ _ => (Prog.Calls.accepts (k := 1) (fun _ => .call_one _) ..).law) 0 _ f g) (by omega)) b s⟩
theorem unforgeable_of (u : At228.Quantum.Unforgeable) : Unforgeable := fun Γ n Qr C U j Z V _ ν 𝒜 q d h M a₁ a₂ a₃ c =>
  let ⟨v, b, g⟩ := «private» _ _ _ _ _ _ ν Move.isOracle 𝒜 q d h c.1
  have s := (step Γ C n Qr _ v M b (sends_aside c.1 c.2)).2
  have y := u Γ n Qr C U j Z V ν 𝒜 q d h M a₁ a₂ a₃ c
  ⟨quantum_of s y.1 g, quantum_of s y.2 g⟩
end Glaze.Game.At228.ReadsOn
