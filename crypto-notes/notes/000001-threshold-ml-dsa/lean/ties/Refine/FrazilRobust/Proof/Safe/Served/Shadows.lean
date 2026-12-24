import Refine.FrazilRobust.Proof.Safe.Served.Sheets
/-! # The rows of (Z1) and of a dispute -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.FrazilRobust.Proof.Served
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.key (Group)
open seed_engine (Abort)
open seed_engine.keys (Keys Terms)
open Common (Bytes)
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Batch Refine.SeedEngineFirm
open seed_engine.program (Plan Wire Public)
open seed_engine.relay (Relay)
open seed_engine.firm.account.sheet (Sheet)
open seed_engine.firm.dispute (Search)
open frazil.batch (Lift Kits)
open frazil_robust.batch (Layout Opening)
open frazil_robust.watch (Watch Next Inquiry)
variable [X : Ext] {aes : Cipher} {g : Group} {t : Terms} {j : ℕ}

omit X in
theorem small_counts {y : Tale} {n} (h : y.Sized g n) : y.released ≤ y.masked ∧ y.masked ≤ 16 ∧ y.steps.length ≤ 32 := by
  have (k) (hk : k ≤ y.steps.length) : y.releasedIn k ≤ y.maskedIn k ∧ k ≤ y.maskedIn k + y.releasedIn k := by
    induction k with
    | zero => simp [Tale.releasedIn]
    | succ k ih =>
      have a := ih (by omega)
      have b := h.counts.2.1 (y.steps[k], k) (List.mk_mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hk))
      simp only [Tale.releasedIn, Tale.maskedIn, List.take_succ_eq_append_getElem hk, List.map_append, List.sum_append, List.map_singleton,
        List.sum_singleton] at a b ⊢
      omega
  have := this _ le_rfl
  have := h.counts.2.2.1
  unfold Tale.released Tale.masked at *
  omega
omit X in
theorem sheaves_small {y : Tale} {n} (h : y.Sized g n) (p k) : (y.sheaves p k).length ≤ 1200 ∧ ∀ b ∈ y.sheaves p k, (Tale.guarded b).length ≤ 16 := by
  obtain ⟨a, b, c⟩ := small_counts h
  have each (s) (m : s ∈ y.steps.zipIdx) : s.1.released ≤ 16 ∧ s.1.masked ≤ 16 := by
    have m := (List.mem_zipIdx' m).2 ▸ List.getElem_mem _
    have u := List.single_le_sum (l := y.steps.map (·.released)) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem m)
    have v := List.single_le_sum (l := y.steps.map (·.masked)) (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem m)
    simp only [Tale.released, Tale.masked, Tale.releasedIn, Tale.maskedIn, List.take_length] at a b
    omega
  unfold Tale.sheaves
  refine ⟨?_, List.forall_mem_cons.2 ⟨Nat.zero_le _, List.forall_mem_flatMap.2 fun s m b k => ?_⟩⟩
  · refine (Nat.succ_le_succ (flat_le (k := 34) fun s m => ?_)).trans (by simp only [List.length_zipIdx]; omega)
    have := each s m
    simp only [List.length_append, List.length_map, List.length_range']
    split_ifs <;> simp <;> omega
  · have := each s m
    simp only [List.mem_append, List.mem_map, List.mem_ite_nil_right, List.mem_singleton] at k
    rcases k with ((⟨-, rfl⟩ | ⟨-, rfl⟩) | ⟨_, -, rfl⟩) | ⟨_, -, rfl⟩ <;> simp [Tale.guarded, this]
omit X in
theorem same_length {α : Type} (l : List (α × α)) : (l.map (·.2)).length = (l.map (·.1)).length := by simp
variable (out : Outside aes) (hg : FirmGroup g) (ht : Valid t) (hj : j < 32)
include out hg ht hj
theorem lanes_ends (y i v sums) : Ends (lanesShadow g t j y i v sums) fun x => Shadowed t j x.2 := by
  refine (Ends.plainly (Q := fun _ => True) fun _ _ => trivial).bind fun d _ => (Ends.test _ _).bind fun _ k => ?_
  have : sums.length ≤ 9 := by have := hg.row.f_le; rw [k.2, hg.row.lanes]; omega
  refine (sheet_ends (c := sums.length) out.1.words ht hj (by simp; omega) fun e m n s h hn => ?_).bind fun s hs => .pure hs
  rw [List.mem_singleton.1 m]
  have := vec_F (m := degreeOf t) (k := degreeOf t) (l := sums.map (-·)) (by simp; omega)
  rw [List.length_map] at this
  exact plain_ends out.1.words ht h hn (.inl ⟨_, this⟩)
omit hg in
theorem dispute_ends {y : Tale} {n} (h : y.Sized g n) (x sent ψ) : Ends (disputeShadow g t j y x sent ψ) fun z => Shadowed t j z.2 := by
  obtain ⟨a, b⟩ := sheaves_small h g.profile x.height
  have k1 := flat_le (k := 2) (l := y.sheaves g.profile x.height) (f := y.rightsTold g.profile) fun b _ => by
    unfold Tale.rightsTold; split_ifs <;> simp
  have k2 := flat_le b
  refine (Ends.test _ _).bind fun _ _ => (Ends.some (weights_some out.2.2.1 ..)).bind fun w _ => ?_
  refine (sheet_ends (c := 2 ^ 15) out.1.words ht hj ?_ fun e m n s h hn => ?_).bind fun s hs => .pure hs
  · unfold bothRows; split <;> simp
  simp only [bothRows, List.mem_cons, List.mem_ite_nil_right, List.not_mem_nil, or_false] at m
  rcases m with rfl | ⟨-, rfl⟩
  · refine (row_ends out.1.words ht h ?_ (vec_K ?_) (same_length _ ▸ vec_K ?_) (vec_K (l := [_]) (by simp))).mono fun _ q => q.mono ?_ <;>
      simp only [List.length_map] <;> omega
  · refine (row_ends out.1.words ht h ?_ (vec_six ?_) (same_length _ ▸ vec_six ?_) (vec_six (l := [_]) (by simp))).mono fun _ q => q.mono ?_ <;>
      simp only [List.length_map] <;> omega

end Refine.FrazilRobust.Proof.Served
