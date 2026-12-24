import Refine.Pingo.Statement.Reloads
import Refine.Pingo.Proof.Store.Key
/-! # A store that passed the check gives keys -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Coin (Row)
/-- Draws and the key check read the held seeds alone. -/
theorem held_only {ρ : Row} (k k' : Keyed ρ) (hi : k'.i = k.i) (h1 : k'.sid = k.sid) (h2 : k'.salt = k.salt)
    (hs : ∀ H ∈ k'.held, k'.seed H = k.seed H) : (k.Good → k'.Good) ∧ ∀ A, k.Passes A → k'.Passes A := by
  have root (U : Finset (Fin ρ.N)) (hU : k.i ∈ U) : k'.root (word U) = k.root (word U) := by
    unfold Keyed.root
    rw [h1]
    congr 2
    refine List.flatMap_congr fun H hH => hs H ?_
    obtain ⟨a, b⟩ := List.mem_filter.1 hH
    refine List.mem_filter.2 ⟨a, ?_⟩
    rw [hi]
    exact (Sto.holds_iff H U).1 (of_decide_eq_true b) _ hU
  have piece V (hV : k.i ∉ V.1) : k'.piece V = k.piece V := by
    unfold Keyed.piece Keyed.sample; rw [h2, root _ (Finset.mem_compl.2 hV)]
  have noise G (hG : k.i ∈ G.1) : k'.noise G = k.noise G := by
    unfold Keyed.noise Keyed.sample; rw [h2, root _ hG]
  refine ⟨fun g => ⟨fun V hV => ?_, fun G hG => ?_⟩, fun A p => ?_⟩
  · rw [hi] at hV; rw [piece V hV]; exact g.1 V hV
  · rw [hi] at hG; rw [noise G hG]; exact g.2 G hG
  · have dp V (hV : k.i ∉ V.1) : k'.draw.piece V = k.draw.piece V := by simp only [Keyed.draw, piece V hV]
    have e : k'.draw.rest k'.i A = k.draw.rest k.i A := by
      rw [hi]
      have s : k'.draw.share k.i A = k.draw.share k.i A := by
        unfold Ramp.Draw.share
        exact Finset.sum_congr rfl fun V hV => by rw [dp V (Finset.mem_filter.1 hV).2]
      have a : k'.draw.acc k.i A = k.draw.acc k.i A := by
        unfold Ramp.Draw.acc
        refine congrArg₂ (· + ·) ?_ ?_
        · exact Finset.sum_congr rfl fun V hV => by rw [dp V (Finset.mem_filter.1 hV).2]
        · exact Finset.sum_congr rfl fun G hG => by rw [Sto.noise_eq, Sto.noise_eq, noise G (Finset.mem_filter.1 hG).2]
      funext p c
      unfold Ramp.Draw.rest
      rw [s, a]
    unfold Keyed.Passes at p ⊢
    rwa [e]
theorem then_keys : ThenKeys := fun hw Γ s x k k' set hπ st hi h1 h2 hs g5 S j hS hj => by
  obtain ⟨a, b⟩ := held_only k k' hi h1 h2 hs
  obtain ⟨y, e, h⟩ := spec_imp_exists ((stores hw Γ s x k' set hπ st).2 S j hS hj)
  have ok' : k'.Good ∧ ∀ n, Γ.Active n j → k'.Passes ((Γ.actives n).map S.toEmbedding) := ⟨a g5.1, fun n hn => b _ (g5.2 _
    (Sto.team_card st.1.row.1 S.toEmbedding j n) (by rw [← hi, ← hj]; exact Finset.mem_map_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hn⟩)))⟩
  rw [if_pos ok'] at h
  obtain ⟨key, rfl, -⟩ := h
  exact ⟨key, e⟩

end Refine.Pingo
