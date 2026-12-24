import MoulinHelped.Proof.Simulation.ShapeDigest
import MoulinHelped.Witness.Fast.DuoPathLoad
open MoulinMajority MoulinMajority.Check MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Fast.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
open MoulinHelped.Witness (lq lateAt lateGot lateView lateSpread batchQ batchQ_shape lrun Dl LHalf lateHeard)
variable {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (key : KeyInfo) (D₀ : Transcript G)
  (told : ℕ → Option (ℕ → Moulin.Fp))

theorem load_doneA (hG : G.Ok) (ht : t.Ok) (hcard : t.f + 1 ≤ #t.parties) (hS : ∃ j ∈ S, True) {A : ℕ → Vals}
    (hA : ∀ j ∈ t.parties, own j .key - own j .keyMask = curve t.f A (G.point j)) :
    ∃ p, (∀ j, lq g t S own (fun j => batchQ t key D₀ told j) 2 j = .done (some p)) ∧ p.key = key ∧ p.A = g (Ora.a key.rho) ∧
      ∀ τ, (p.image τ).isSome = (told τ).isSome := by
  have hone := load_oneC g t S own key D₀ told hS hA
  obtain ⟨j, -⟩ := id hS
  choose c k hc hL h1 hk using hone
  have hinj : Set.InjOn G.point (t.parties : Set (Party G)) := (point_injOn hG t.committee).mono ht.1
  have hle : ∀ a ∈ t.parties, G.point a ≤ 128 := fun a _ => (point_le hG a).2
  have hnsp : ¬ lateSpread S (lq g t S own (fun j => batchQ t key D₀ told j) 1) := by
    rintro ⟨i, -, m, k', hm, hs⟩
    rw [h1 i] at hm; obtain ⟨rfl, -⟩ := PartySteps.send.inj hm; exact absurd hs (by simp [Witness.listSent])
  have hc0 : ∀ i, c i 0 = codeword t.f (cut (2816, 0) (A 0)) (G.point i) := fun i =>
    spread_own hinj hle (hc i) (K := t.parties) subset_rfl hcard (2816, 0) A (G.point i) (fun j' hj' => hL i j' hj')
  have hL2c : ∀ i ∈ t.parties, lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 1) j i =
      curve t.f (fun m => cat (ceilDiv 2816 (t.f + 1), ceilDiv 0 (t.f + 1))
        (groups t.f (cut (2816, 0) (A 0)) m) ((fun _ => (0 : Vals)) m)) (G.point i) := by
    intro i hi
    have e : lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 1) j i =
        cat (ceilDiv 2816 (t.f + 1), ceilDiv 0 (t.f + 1))
          (codeword t.f (cut (2816, 0) (A 0)) (G.point i)) 0 := by
      simp only [lateGot, if_neg hnsp, lateView, honest, formReply, decide_eq_false hnsp, h1 i, Witness.listSent]
      simp [hc0 i, hi]
    rw [e, ← cat_curve, ← symbols_eq, curve_zero_vals]
  obtain ⟨c₂, hc₂⟩ := fit_of_curve hL2c
  have same (i) : lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 1) i =
      lateGot t S own (lq g t S own (fun j => batchQ t key D₀ told j) 1) j := by simp only [lateGot, if_neg hnsp]
  have all (i) : lq g t S own (fun j => batchQ t key D₀ told j) 2 i = lq g t S own (fun j => batchQ t key D₀ told j) 2 j := by
    rw [lq_succ_of_fly g _ _ _ _ (h1 i), lq_succ_of_fly g _ _ _ _ (h1 j), hk i, hk j, same i]
  simp only [all]
  rw [lq_succ_of_fly g _ _ _ _ (h1 j), hk j, fitted_some hc₂]
  exact ⟨_, fun _ => rfl, rfl, rfl, fun τ => Option.isSome_map⟩

end MoulinHelped.Fast.Witness
