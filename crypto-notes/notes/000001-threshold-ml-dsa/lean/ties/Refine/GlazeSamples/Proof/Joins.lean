import Refine.GlazeSamples.Statement.Joins
import Refine.GlazeSamples.Statement.Desk
import Refine.GlazeLasting.Statement.Hub
import Refine.GlazeSamples.Statement.Pool
import Refine.GlazeSamples.Statement.Check
import Refine.GlazeSamples.Proof.Desk
import Refine.GlazeLasting.Proof.Pool.Go
import Refine.GlazeLasting.Proof.Joins
import Refine.MoulinUnaided.Proof.Honest
/-! # A signer reads what the coordinator writes -/
noncomputable section
namespace Refine.GlazeSamples.Desk.Meet
open Rust Classical
open Common (Bytes)
open Glaze (F Four two four Parse)
open GlazeJoined (Setting cut head packF unpackF verified)
open GlazeJoined.Pool (framed)
open MoulinUnaided.Wire (Field Gather Parties calls len packMod readMod Fits)
open GlazeLasting (need need_then)
open GlazeLasting.Store (piece flat_len after)
open GlazeLasting.Desk.Meet (head_length packF_length packs cut_flat mapM_all frames others)

theorem framed_frames (ms : List Bytes) (h : ∀ m ∈ ms, m.length < 2 ^ 16) : framed ms.length (ms.flatMap frame) = some ms := by
  have e : ms = (List.range ms.length).map (ms[·]!) := List.ext_getElem (by simp) fun i h _ => by simp [h]
  have := frames (ms[·]!) (fun l => by
    by_cases c : l < ms.length
    · rw [getElem!_pos ms l c]; exact h _ (List.getElem_mem c)
    · rw [getElem!_neg ms l c]; decide) (List.range ms.length) (List.range ms.length) rfl
  rw [← e, show (List.range ms.length).flatMap _ = ms.flatMap frame by conv_rhs => rw [e, List.flatMap_map]
                                                                       rfl] at this
  rw [framed, Parse.all, this]; rfl
theorem proves : Proves := fun Γ B => GlazeLasting.Desk.Meet.proves Γ ⟨B.d, []⟩
theorem answers : Answers := by
  intro Γ B m k t hm hp hq
  have le l (h : l < t) : ((List.range t).erase l).length = t - 1 := by rw [List.length_erase_of_mem (List.mem_range.2 h), List.length_range]
  have lf l (h : l < t) (f : ℕ → Bytes) (hf : ∀ j, (f j).length = 179) : (((List.range t).erase l).flatMap f).length = (t - 1) * 179 := by
    rw [flat_len f _ fun j _ => hf j, le l h, mul_comm]
  set R := (List.range t).map fun l => ((List.range t).erase l).flatMap (k l) with hR
  have low j (h : j < t) : ∀ l ∈ verified j t Γ.T, B.proofs[l]! ∈ B.proofs := fun l e => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 e
    rw [getElem!_pos B.proofs _ (hp ▸ Nat.mod_lt _ (by omega))]; exact List.getElem_mem _
  simp only [Block.answerRequests]
  rw [show guard _ = some () from if_pos ⟨by simp [hR, t], hp, List.forall_mem_map.2 fun l h => lf l (List.mem_range.1 h) _ (hm l)⟩]
  refine ⟨_, rfl, by simp [t], fun j h => ⟨_, (verified j t Γ.T).flatMap (B.proofs[·]!.1), (verified j t Γ.T).zipIdx.flatMap fun (l, i) => frame B.proofs[l]!.2[i]!,
    ?_, rfl, lf j h _ (hm · j), by rw [flat_len _ _ fun l e => (hq _ (low j h l e)).1, mul_comm], cut_flat _ _ (fun l e => (hq _ (low j h l e)).1) _, ?_⟩⟩
  · rw [getElem!_pos _ j (by simpa using h), List.getElem_map, List.getElem_range, List.append_assoc]
    refine congrArg₂ _ (congrArg _ (List.flatMap_congr fun l e => ?_)) rfl
    obtain ⟨ne, hl⟩ := (List.Nodup.mem_erase_iff List.nodup_range).1 e
    obtain ⟨i, e'⟩ := others (List.mem_range.1 hl) h ne
    rw [getElem!_pos R l (by simpa [hR] using hl)]
    simp only [hR, List.getElem_map, List.getElem_range]
    rw [← List.append_nil (List.flatMap _ _), piece (k l) _ (fun _ _ => hm _ _) _ i, e']
  · have := framed_frames ((verified j t Γ.T).zipIdx.map fun (l, i) => B.proofs[l]!.2[i]!) (List.forall_mem_map.2 fun x e => by
      show (B.proofs[x.1]!.2[x.2]!).length < _
      by_cases c : x.2 < B.proofs[x.1]!.2.length
      · rw [getElem!_pos B.proofs[x.1]!.2 x.2 c]; exact (hq _ (low j h _ (List.fst_mem_of_mem_zipIdx e))).2 _ (List.getElem_mem c)
      · rw [getElem!_neg B.proofs[x.1]!.2 x.2 c]; decide)
    rwa [List.length_map, List.length_zipIdx, List.flatMap_map] at this
end Refine.GlazeSamples.Desk.Meet
