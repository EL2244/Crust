import Seed.Proof.PhasePoly
import Refine.Seed.Proof.Batch.World

/-! # Results, squares and votes -/

namespace Refine.Seed.Batch.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Batch Classical
open Finset Rust Result ControlFlow
open Refine.Seed.Proof hiding slice_val
open _root_.Seed (through hankel)
open _root_.Seed.Phase (Member Step Ctx Got Body active nameOf runOf frameOf countedOf seedOf context)
open _root_.Refine.Seed.Session (Wide wide rising parties present following packF unpackF keyBytes keyIn digIn setOfPoints
  decode words octets numbers sourceOf)
open _root_.Refine.Seed.Session.Proof hiding World Outcome Inv FrameIs Fits Came
attribute [local irreducible] rising

variable {H : Calls} {st : setup.Setup} {γ : Ground} {π : Process} {c : session.Carry} {m : Member F (types st)} {t : Trail}
  {r : varve_keys.batch.Member}

open _root_.Seed.Phase (result Low)

theorem present_nodup' {α : Type} {l : List F} (h : Rises l) (x : F → Option α) : ((present l x).map (·.1)).Nodup := by
  rw [present_fst]; exact h.nodup.filter _

open Polynomial in
/-- Opening the slices of all active parties at degree 2f gives the machine's result. -/
theorem open_result (hs : SetupOk st) {A : Finset F} (hA : Many st A) (p : open.Points) (Y : F → Option (Columns st → F))
    (hY : ∀ j, (Y j).isSome → j ∈ A) (h : Decodes p (width st) fun j => (Y j).map List.ofFn) (d need : Usize)
    (hd : d.val = 2 * st.f.val) (hn : need.val = #A) :
    open.Points.open p d need ⦃ o => o.map words = (result (τ := types st) A Y).map fun z => residues (List.ofFn z) ⦄ := by
  obtain ⟨a1, a2, a3, a4, -⟩ := hA.sizes hs
  have := hs.2.2.1
  refine spec_mono (Session.Proof.opening.1 p d need) fun o ho => ?_
  rw [if_pos (h.decodable (by omega) (by omega)), h.2.2.1, h.2.2.2, h.1, hn, hd] at ho
  refine Eq.trans ho ?_
  have nd : ((present (rising univ) fun j => (Y j).map List.ofFn).map (·.1)).Nodup := present_nodup' (rising_rises _) _
  generalize hl : present (rising univ) (fun j => (Y j).map List.ofFn) = l at nd ⊢
  have ml (y : F × List F) : y ∈ l ↔ (Y y.1).map List.ofFn = some y.2 := by rw [← hl, mem_present, mem_rising]; simp
  have xs : ∀ j, j ∈ l.map (·.1) ↔ (Y j).isSome := fun j => by
    rw [← hl, present_fst, List.mem_filter, mem_rising]; simp
  have st' : ∀ j z, Y j = some z → ∀ c : Columns st, sent (l.map (·.1)) (l.map (·.2)) c.val j = z c := fun j z e c => by
    obtain ⟨i, hi, ei⟩ := List.getElem_of_mem ((ml (j, List.ofFn z)).2 (by rw [e]; rfl))
    have := Dec.sent_at nd (l.map (·.2)) c i (by simpa using hi)
    rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, ei] at this
    rw [this, cell, List.getD_eq_getElem (l.map _) _ (by simpa using hi), List.getElem_map, ei]
    simp
  have sub : ∀ act, act.Sublist (List.range (l.map (·.1)).length) → pointsOf (l.map (·.1)) act ⊆ A := fun act ha j hj => by
    obtain ⟨i, hi, e⟩ := Dec.mem_points.1 hj
    have hi' : i < (l.map (·.1)).length := by simpa using ha.subset hi
    rw [List.getD_eq_getElem _ _ hi'] at e
    exact hY j ((xs j).1 (e ▸ List.getElem_mem hi'))
  by_cases k : ∃ W : F → Columns st → F, Low (2 * st.f.val) W ∧ ∀ j ∈ A, Y j = some (W j)
  · obtain ⟨W, hL, hW⟩ := k
    rw [_root_.Seed.Phase.result_eq (τ := types st) (show 2 * st.f.val < #A by omega) hL hW]
    obtain ⟨g, hg⟩ := hL
    let Q (c : Columns st) : F[X] := ∑ i ∈ range (2 * st.f.val + 1), monomial i (g i c)
    have q1 : ∀ c, (Q c).natDegree ≤ 2 * st.f.val := fun c => natDegree_sum_le_of_forall_le _ _ fun i hi =>
      (natDegree_monomial_le _).trans (by have := mem_range.1 hi; omega)
    have q2 : ∀ c x, (Q c).eval x = W x c := fun c x => by
      rw [hg, eval_finset_sum, Finset.sum_apply]
      exact sum_congr rfl fun i _ => by simp [mul_comm]
    have ex : (l.map (·.1)).toFinset = A := by
      ext j; rw [List.mem_toFinset, xs]; exact ⟨hY j, fun a => by rw [hW j a]; rfl⟩
    have lx : (l.map (·.1)).length = #A := by rw [← ex, List.toFinset_card_of_nodup nd]
    obtain ⟨act, ha, -⟩ := agreed_complete (2 * st.f.val) #A (width st) _ (l.map (·.2)) A nd (by omega) ex.ge le_rfl (by omega)
      fun c hc => ⟨Q ⟨c, hc⟩, q1 _, fun j hj => by rw [q2]; exact (st' j _ (hW j hj) ⟨c, hc⟩).symm⟩
    obtain ⟨b1, -, b3⟩ := agreed_sound _ _ _ _ _ nd (by omega) act ha
    rw [Option.mem_def.1 ha, Option.map_some, Option.map_some]
    congr 2
    refine List.ext_getElem (by simp [valueAt]) fun c h1 h2 => ?_
    have hc : c < width st := by simpa using h2
    rw [← List.getD_eq_getElem _ 0 h1, (b3 c hc).2 (Q ⟨c, hc⟩) (q1 _) fun j hj => by
      rw [q2]; exact (st' j _ (hW j (sub act b1 hj)) ⟨c, hc⟩).symm, q2, List.getElem_ofFn]
  · rw [result, if_neg k]
    cases ha : agreed (2 * st.f.val) #A (l.map (·.1)) (l.map (·.2)) (width st) with
    | none => rfl
    | some act =>
      obtain ⟨b1, b2, b3⟩ := agreed_sound _ _ _ _ _ nd (by omega) act ha
      have e : pointsOf (l.map (·.1)) act = A := eq_of_subset_of_card_le (sub act b1) b2
      choose P p1 p2 using fun c : Columns st => (b3 c.val c.isLt).1
      refine absurd ⟨fun x c => (P c).eval x, ⟨fun i c => (P c).coeff i, fun x => funext fun c => ?_⟩, fun j hj => ?_⟩ k
      · beta_reduce
        rw [eval_eq_sum_range' (Nat.lt_succ_of_le (p1 c)), Finset.sum_apply]
        exact sum_congr rfl fun i _ => by simp [mul_comm]
      · obtain ⟨i, hi, e'⟩ := Dec.mem_points.1 (e ▸ hj : j ∈ pointsOf (l.map (·.1)) act)
        have hi' : i < (l.map (·.1)).length := by simpa using b1.subset hi
        rw [List.getD_eq_getElem _ _ hi'] at e'
        obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 ((xs j).1 (e' ▸ List.getElem_mem hi'))
        rw [hz]
        exact congrArg some (funext fun c => by beta_reduce; rw [p2 c j (e ▸ hj), st' j z hz])

end Refine.Seed.Batch.Proof
