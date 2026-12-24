import Refine.GlazeSamples.Statement.Check
import Refine.GlazeLasting.Proof.Check.Test
import Refine.GlazeSamples.Proof.Load
import Refine.GlazeLasting.Proof.Session.Gate
/-! # Lanes, partners and hashes of Check -/
noncomputable section
namespace Refine.GlazeSamples.Check
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Classical Finset
open glaze_lasting (zq.Zq error.Abort)
open Glaze (F Runs)
open MoulinUnaided (Word)
open MoulinUnaided.Wire (Holding)
open Moulin (secret_deref secret_deref_mut secret_new)
open GlazeLasting (ZQ IsZ AreZ Alike PairsIs outcome need due packZ isZ_zero check_eq need_then need_ok need_pos need_neg branch_ok branch_err residual_err others_mem others_length)
open GlazeLasting.Check (Claim ClaimsAre Few PowersAre timesX joined inner lanes weights target context held_iff held_length held_get held_set rel_get rel_push
  range_map_succ vec_at vec_mut vec_at' vec_mut' slice_at range_set range_at set_z zclone to_vec_of take_succ! nats_at deref_z or_zero gate alike_of check_alike go_opt)
theorem lane_step {α} (f g : ℕ → α) (n i : ℕ) : ((List.range n).map fun l => if l < i then f l else g l).set i (f i) =
    (List.range n).map fun l => if l < i + 1 then f l else g l := by
  rw [range_set]
  refine List.map_congr_left fun j _ => ?_
  rw [Function.update_apply]
  split_ifs <;> first | rfl | omega | (subst_vars; rfl)
theorem lane_end {α} (f g : ℕ → α) (n : ℕ) : ((List.range n).map fun l => if l < n then f l else g l) = (List.range n).map f :=
  List.map_congr_left fun _ hl => if_pos (List.mem_range.1 hl)
theorem powers_of {p : List (alloc.vec.Vec zq.Zq)} {beta : List ZQ} (five : beta.length = 5) :
    List.Forall₂ (AreZ ·.val ·) p ((List.range 5).map (timesX^[·] beta)) ↔ PowersAre p beta := by
  refine ⟨fun h => ?_, fun h => List.forall₂_of_length_eq_of_get (by simp [h.1, five]) fun i a b => ?_⟩
  · have l : p.length = 5 := by simpa using h.length_eq
    refine ⟨l.trans five.symm, fun m hm => ?_⟩
    have := rel_get h (i := m) (by omega)
    rwa [range_at _ (by omega), ← getElem!_pos p m (by omega)] at this
  · have := h.2 i (h.1 ▸ a)
    rw [getElem!_pos p i a] at this; simpa only [List.get_eq_getElem, List.getElem_map, List.getElem_range] using this
theorem toward_spec [Load.Laws] {L l} (hl : IsLoaded L l) (j : Usize) (a : j.val < l.store.n) (b : j.val ≠ l.store.party) :
    L.toward j ⦃ r => let p := l.partner j.val; IsToward r.1 p ∧ IsOn r.2 p ∧ p.tags.Ok ∧ (p.digits.length = 20 ∧ ∀ x ∈ p.digits, -1024 ≤ x ∧ x < 1024) ∧ p.keys.Ok ⦄ := by
  refine spec_mono (Load.Laws.toward j hl a b) ?_
  rintro r ⟨p, hp, h1, h2⟩
  have := hl.store.fine.parts p (List.mem_of_getElem? hp)
  simp only [Option.mem_def] at hp
  simp only [Loaded.partner, List.getElem!_eq_getElem?_getD, hp]
  exact ⟨h1, h2, this⟩
theorem hashed_length (cx p v m x) : (hashed cx p v m x).length = 64 := by simp [hashed, Packed.sums, Glaze.digest, Mldsa.read]
end Refine.GlazeSamples.Check
