import Refine.Seed.Proof.BatchTop.Carries
import Refine.Seed.Proof.BatchTop.Costs
import Refine.Seed.Proof.BatchTop.Frame
import Seed.Main

/-! # BatchTop: Bounds, from Carries, Rare, Costs and the model's DClaim -/

noncomputable section
namespace Refine.Seed.BatchTop.Proof

open Refine.Seed Refine.Seed.BatchTop

theorem calls_same {Q α : Type} {R : Q → Type} {p : Common.Prog Q R α} {o o' : Q → Bool} {n : ℕ} (h : p.Calls o n)
    (e : ∀ x, o x = o' x) : p.Calls o' n := funext e ▸ h

theorem bounds : Bounds := by
  intro st G γ δ code ok hsp hδ α 𝒜 q c D l hc hl
  obtain ⟨c1, c2, -⟩ := costs α st G ok.2.1 𝒜 q c D hc
  obtain ⟨-, k1, k2, k3, k4⟩ := _root_.Seed.Phase.Real.dclaim (kem G) (frame G) Dig _ _ _ γ code (frame_ok ok) hsp α
    (wrap 𝒜) _ c _ c1 (calls_same c2 fun x => by rcases x with x | _ | _ | _ | _ <;> (try cases x) <;> rfl)
    (calls_same (wrap_weighs ok.2.1 hc hl) fun x => by cases x <;> rfl)
  have R := rare_bound α st G δ ok hδ 𝒜 q c D hc
  have C := fun E => abs_le.1 (carries α st G ok 𝒜 E)
  refine ⟨?_, ?_, ?_, fun E => ?_⟩
  · have := (C fun _ g σ => g.Disorder σ).2
    linarith
  · have := (C fun _ _ σ => σ.jammed).2
    push_cast at k2 ⊢
    linarith
  · have := (C fun _ g σ => g.FalseSquares σ ∨ g.FalseRoot σ).2
    linarith
  · obtain ⟨a1, a2⟩ := C fun a _ _ => E a
    obtain ⟨b1, b2⟩ := k4 E
    rw [abs_le] at b1 b2
    have e : cPlay 𝒜 (fun a _ _ => E a) = cPlay 𝒜 (onGhost fun a _ _ => E a) := rfl
    rw [e]
    constructor <;> rw [abs_le] <;> constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

end Refine.Seed.BatchTop.Proof
