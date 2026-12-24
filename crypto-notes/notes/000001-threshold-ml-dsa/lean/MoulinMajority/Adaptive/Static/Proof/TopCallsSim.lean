-- Counterpart under static corruption: `MoulinMajority.Proof.TopCallsSim`.
import MoulinMajority.Adaptive.Static.Model.Claims
import MoulinMajority.Adaptive.Static.Proof.TopCallsState
open Common.Hop MoulinMajority.IdealSigner
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive
open Classical Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
open Common.Hop (calls_one calls_add calls_le calls_sample calls_via calls_call calls_each calls_pure)
variable {G : Setup} {α : Type}

theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {p : Prog Q R α} {r : (x : Q) → Prog Q' R' (R x)}
    {P : α → Prop} (h : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true (r x)) fun y _ => ih y (h y)
section
variable {e : Call → Bool} {A B : ℕ} (ha : ∀ z, (e (.ora z)).toNat ≤ A) (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B)
include ha in
theorem calls_boxed {p : X α} {n : ℕ} (h : Law.Calls (fun _ => true) p n) : Law.Calls e (viaIdeal p) (A * n) :=
  calls_via h fun z => calls_call _ (by simpa using ha z)
include hb in
theorem calls_under (κ : ℕ) (x : IdealSigner.Step) : Law.Calls e (under κ x) B := calls_call _ (hb _ rfl)
end
section
variable {e : Call → Bool} {B : ℕ} (hb : ∀ x, x.isOra = false → (e x).toNat ≤ B)
include hb
theorem spends_before (r : OnlineRun G) (x : Step) (s : State G) (hs : s.Tame) :
    Law.Spends e (Sim.before r x s) (if x.costly then 32 * B else 0) fun s' _ => s'.Tame := by
  have post : ∀ f : OnlineRun G → OnlineRun G, (∀ b, (f b).wait = b.wait) → State.Tame { s with runs := s.runs.map f } := by
    intro f hf a ha k hk
    obtain ⟨b, hb', rfl⟩ := List.mem_map.1 ha
    rw [hf] at hk
    exact hs b hb' k hk
  unfold Sim.before
  split
  · dsimp only
    refine Law.spends_bind.2 (Law.spends_of_calls (Law.calls_mono (calls_each (n := if x.costly then B else 0)
      fun τ => ?_) ?_) le_rfl fun v m _ => post _ fun b => by split <;> rfl)
    · cases x with
      | w A img =>
        show Law.Calls e _ B
        dsimp only; split; exacts [Law.calls_map.2 (calls_under hb _ _), trivial]
      | testValue c =>
        show Law.Calls e _ B
        dsimp only; cases c τ; exacts [trivial, Law.calls_map.2 (calls_under hb _ _)]
      | accept g =>
        show Law.Calls e _ B
        dsimp only; cases g τ; exacts [trivial, Law.calls_map.2 (calls_under hb _ _)]
      | other => exact True.intro
      | commit => exact True.intro
    · split <;> simp
  · exact hs
end
end MoulinMajority.Adaptive
