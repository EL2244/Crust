import MoulinMajority.Proof.AlgSpread
import MoulinMajority.Proof.Findings.RunCoin
import MoulinMajority.Proof.Packed.SizeForms
import MoulinMajority.Witness.Runs.KeyLate
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (D₀ : Transcript G)

theorem walk_two_spread (i : Party G) (γ0 γ1 : Broadcast G × (Party G → Vals)) {c1 : ℕ → Vals}
    (h1 : fit G.point t.parties t.f γ1.2 = some c1) :
    ∃ m k, (walkLog g (keyQ t D₀ i) [γ0, γ1]).2 = .send m k ∧ m.spread = true ∧
      ∀ o, (m.body o).toCoordinator = cut (1536, 0) (publicVectorShares (g (Ora.a (rhoOf fun l => (c1 0 l).1))) o) := by
  simp only [walkLog, servedLog, keyQ, keygenFinish, openChecked, openBatched, listing, exchange, fitted, ask, PartySteps.bind_eq,
    PartySteps.bind, Functor.map, Function.comp, h1, Option.elim, keyLate_pure]
  exact ⟨_, _, rfl, rfl, fun _ => rfl⟩

theorem lin_curve (L : Vals →ₗ[Twin] Vals) (f : ℕ) (c : ℕ → Vals) (e : ℕ) : L (curve f c e) = curve f (fun k => L (c k)) e :=
  Find.curve_lin L.toAddMonoidHom (fun a v => L.map_smul a v) f c e

theorem heard_two (hS : t.parties ⊆ S) {c1 : ℕ → Vals} (h1 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 1 i).2 = some c1)
    (j i : Party G) (hi : i ∈ t.parties) :
    (heardAt g t S own (keyQ t D₀) 2 j).2 i =
      codeword t.f (cut (1536, 0) (publicVectorShares (g (Ora.a (rhoOf fun l => (c1 0 l).1))) (own i))) (G.point j) := by
  have hw : lq g t S own (keyQ t D₀) 2 i =
      (walkLog g (keyQ t D₀ i) [heardAt g t S own (keyQ t D₀) 0 i, heardAt g t S own (keyQ t D₀) 1 i]).2 := by
    show (lateAt g t S own (keyQ t D₀) 2 i).2 = _
    rw [lateAt_walk]; rfl
  obtain ⟨m, k, hm, hsp, htold⟩ := walk_two_spread g t D₀ i _ _ (h1 i)
  rw [← hw] at hm
  have hspread : lateSpread S (lq g t S own (keyQ t D₀) 2) := ⟨i, hS hi, m, k, hm, hsp⟩
  simp only [heardAt, lateGot, if_pos hspread, lateView, honest, formReply, decide_eq_true hspread, if_true, hm, htold]

theorem fit_two_curve (hS : t.parties ⊆ S) {c1 : ℕ → Vals}
    (h1 : ∀ i, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 1 i).2 = some c1)
    (hX : ∃ X : ℕ → Vals, ∀ i ∈ t.parties, publicVectorShares (g (Ora.a (rhoOf fun l => (c1 0 l).1))) (own i) = curve t.f X (G.point i))
    (j : Party G) : ∃ oa, fit G.point t.parties t.f (heardAt g t S own (keyQ t D₀) 2 j).2 = some oa := by
  obtain ⟨X, hX⟩ := hX
  refine fit_of_curve (c := fun m => codeword t.f (cut (1536, 0) (X m)) (G.point j)) fun i hi => ?_
  rw [heard_two g t S own D₀ hS h1 j i hi, hX i hi, ← cutL_apply, ← symbolsL_apply, lin_curve, lin_curve]
  rfl
end MoulinMajority.Witness
