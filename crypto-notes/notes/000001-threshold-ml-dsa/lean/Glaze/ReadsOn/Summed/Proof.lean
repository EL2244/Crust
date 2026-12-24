import Glaze.ReadsOn.Summed.Statement
import Glaze.ReadsOn.Quantum.Proof
import Glaze.Game.Quantum.Proof.Wire.Calls
import Glaze.Game.Quantum.At228.Quantum.Proof.Joined.Plan
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Quantum.Tossing.ReadsOn
open Common hiding Vec
open Common.Threshold Common.Hop OnEngine Joining _root_.ReadsOn _root_.ReadsOn.Parts
open MoulinUnaided.EngineWire (Suite)
open Sess (Costs)

section
variable {Γ : Setting} {P : Above Γ} {M : Model P.scheme} {C : Finset (Party Γ.ρ)} {R : ℕ} {Φ : Suite (setup Γ C R)}
theorem flat_keying {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α : Type} (Φ : Suite G) (K : Moulin.Engine.After F α) :
    Sessions.Paid.Flat (plain (keying Φ K)) (fun _ => 1) 1 (fun y => y.isLeft.toNat) 0 := by
  refine flat_plain (fun _ => trivial) (fun x s => ?_) fun _ _ => trivial
  rcases x with x | x
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine Costs.map ?_
    unfold Channels.Suite.lookup; split
    exacts [trivial, fun _ _ => trivial]
theorem fund_game {G : Moulin.Engine.Setup} {F : Moulin.Engine.Face G} {α : Type} (Φ : Suite G) (ρ) {K : Moulin.Engine.After F α} {c T a} (u : Backed K c T a) :
    ∃ J, Sessions.Paid.Fund (gameLayer Φ ρ K) (fun _ => 1) 1 (mailCost Φ c) J a :=
  ⟨_, fund_flat (fund_flat (fund_unrolled Φ ρ u) (flat_hashing Φ 1)) (flat_keying Φ K)⟩
theorem one_call {r} : Law.Pointwise isHashed (fun _ => true) 1 (gameLayer Φ (rules r) ((rest C R M).after layout)).host :=
  pointwise_all (pointwise_of (L := gameLayer Φ (rules r) ((rest C R M).after layout))
    (Pass.profile_comp (Pass.profile_comp solver_unrolled (profile_hashing Φ _)) (profile_keying Φ _)) le_rfl)
attribute [local irreducible] gameLayer Sess.Costs Law.Calls in
theorem own_calls {b a J r} {A : OnWire.Attacker M Φ} {l : ℕ} (t : Thrifty M C R b a J) (m : ∀ x, Law.Calls OnWire.isMove (A x) l) :
    (gameLayer Φ (rules r) ((rest C R M).after layout)).Own isHashed (fun _ => true) A (a + (b + 1032) * l) :=
  let ⟨_, f⟩ := fund_game Φ (rules r) (backed t).1
  f.own (fun | .inl _ => rfl | .inr _ => rfl) fun i => (Costs.of_marked (m i) (b + 1032)).of_le fun x => by
    rcases x with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;>
      first | exact Nat.zero_le _ | exact (by omega : b + 0 ≤ (b + 1032) * 1) | exact (by omega : 1032 ≤ (b + 1032) * 1)
attribute [local irreducible] gameLayer Layer.Own Layer.run OnWire.chance in
theorem wins (H : HashAt P.ν) {b a J r} {A : OnWire.Attacker M Φ} {v : Gains} {l n : ℕ} (t : Thrifty M C R b a J) (hv : v.Bounds isHashed A)
    (m : ∀ x, Law.Calls OnWire.isMove (A x) l) (le : a + (b + 1032) * l ≤ n) : Wins H r A (OnWire.forgery r A + max 0 (v.search 1 n (1 / 2 ^ 425))) := by
  obtain ⟨e₁, -, e₃⟩ := closedStep _ _ _ _ _ _ _ H (gameLayer Φ (rules r) ((rest C R M).after layout)) A
  have e : (Env.random P.ν).Pr ((gameLayer Φ (rules r) ((rest C R M).after layout)).run A ()) = OnWire.forgery r A :=
    game_run Φ (rules r) ((rest C R M).after layout) A
  exact ⟨e₁.trans e, (e₃ _ v n one_call (own_less (fun _ _ => rfl) (Sessions.Paid.own_mono (own_calls t m) le)) hv).mono (add_le_add e.le le_rfl)⟩
theorem moves {Z : Type} {V : Z → Type} {ν : (z : Z) → PMF (V z)} {𝒜 : Networked M Φ V} {q d h l : ℕ} (c : AllCounts 𝒜 q d h l) (x) :
    Law.Calls OnWire.isMove (Networked.plays 𝒜 ν x) l := by
  have e (y) : OnWire.isMove (M := M) (Φ := Φ) y = !isHashed y := by rcases y with ((_ | _ | _ | _) | _) | _ | _ | _ | _ | _ | _ <;> rfl
  rw [funext e]
  exact Game.ReadsOn.Quantum.sends_aside c.1 (fun x => by convert c.2 x using 1; funext y; cases y; exacts [(e _).symm, rfl]) x
end
theorem step_of (u : Joining.Frugal) : Step := fun Γ D oneKey k C R n Qr Φ r A v l row cap b m =>
  let ⟨_, t⟩ := u Γ D oneKey k C R n Qr row cap
  wins _ t b m (by unfold calls; generalize k * 2 ^ (Γ.ρ.N + 2) = x; omega)
theorem summed_of (s : Step) (u : ClosedSummed) : Summed := by
  intro reciprocal root a₁ ρ row L Qa Qs a₂ a₃ Γ n P oneKey C R Qr Φ r U j Z V _ ν 𝒜 q d h l m b₁ c b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₀ A z
  obtain ⟨v, b, g⟩ := «private» _ _ _ _ _ _ ν isHashed 𝒜 q d h c.1
  have t := s Γ P.draws oneKey 256 C R n Qr Φ r A v l row a₂ b (moves c)
  exact ⟨t.1, quantum_of t.2 (u reciprocal root a₁ ρ row L Qa Qs a₂ a₃ oneKey C R Qr Φ r U j Z V ν 𝒜 q d h l m b₁ c b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₀) g⟩
end Glaze.Game.Quantum.Tossing.ReadsOn

namespace Glaze.Game.At228.Quantum.Tossing.ReadsOn
open Common hiding Vec
open _root_.ReadsOn.Parts
open Game.Quantum.Tossing (isHashed)
open Game.Quantum.Tossing.ReadsOn (wins moves calls)

theorem step_of (u : Joining.Frugal) : Step := fun Γ D oneKey k C R n Qr Φ r A v l row cap b m =>
  let ⟨_, t⟩ := u Γ D oneKey k C R n Qr row cap
  wins _ t b m (by unfold calls; generalize k * 2 ^ (Γ.ρ.N + 2) = x; omega)
theorem summed_of (s : Step) (u : ClosedSummed) : Summed := by
  intro reciprocal root a₁ ρ row L Qa Qs a₂ a₃ Γ n P oneKey C R Qr Φ r U j Z V _ ν 𝒜 q d h l m b₁ c b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₀ A z
  obtain ⟨v, b, g⟩ := «private» _ _ _ _ _ _ ν isHashed 𝒜 q d h c.1
  have t := s Γ P.draws oneKey 256 C R n Qr Φ r A v l row a₂ b (moves c)
  exact ⟨t.1, quantum_of t.2 (u reciprocal root a₁ ρ row L Qa Qs a₂ a₃ oneKey C R Qr Φ r U j Z V ν 𝒜 q d h l m b₁ c b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉ b₀) g⟩
end Glaze.Game.At228.Quantum.Tossing.ReadsOn
