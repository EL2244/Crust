import Refine.OutsideTables.Proof.Batch.Forms
/-! # The work between two rounds -/
noncomputable section
namespace Refine.OutsideTables.Proof.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order)
open frazil.batch (Lift Nonces Kits Layout)
open outside_tables.key (Share)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open Refine.SeedEngine.Large (P Fp)
open Refine.Frazil (Source Loose Admits Sized planes places deg ringBits madeKits inSlot)
open Refine.Frazil.Proof hiding rows_holds numbers_holds orders_holds
open Refine.Frazil.Batch hiding worked Drawn IsMade Starts Steps Finishes form_nonces_spec cover_spec nonces_spec kits_spec AfterNonces AfterKits begin_spec keys_loop rest_spec all_odd_spec attempt_spec kit_spec kit_loop_spec made_spec attempts_loop kits_loop
open Refine.Frazil.Script renaming vec → toVec
set_option linter.unusedSimpArgs false
variable {p : Profile} {o : Order} {L : Layout} {r : Run} [X : Ext]

/-- The state after some due slots of nonces. -/
def AfterNonces (p : Profile) (o : Order) (r : Run) (B : batch.Batch) (due : List (frazil.batch.Nonces × ℕ))
    (res : core.result.Result Unit seed_engine.Abort) (B' : batch.Batch) : Prop :=
  Like r B'.run ∧ B' = { B with run := B'.run, x := ⟨toVec (B.x.val.val ++ (due.takeWhile fun x => ¬ OddAt r x).map (kept p o r))⟩ } ∧
    if ∃ x ∈ due, OddAt r x then res = .Err .Test else res = .Ok () ∧ B'.run = (due.map (both p o r)).foldl give B.run
theorem nonces_spec (B : batch.Batch) (m : Usize) (row : Loose p) (plain : ¬ Frazil.Redraws p) (ho : Admits p o) (hm : m.val = deg p) (hB : B.layout = L)
    (hL : Laid p o L r.plan) (hT : Took p o L r) (hl : Like r B.run) (hx : B.x.val.val.length < 2 ^ 30) :
    batch.Batch.nonces B m ⦃ res B' => AfterNonces p o r B (dueNonces L r) res B' ⦄ := by
  subst hB
  have k9 : B.layout.nonces.val.length ≤ 128 := by have := hL.shaped.slots.1; have := ho.1; omega
  unfold batch.Batch.nonces batch.Batch.nonces_loop
  refine index_loop _ (fun k (s : batch.Batch × _) => AfterNonces p o r B
    ((B.layout.nonces.val.zipIdx.take k).filter fun x => (node r.plan x.1.x.val).ready = r.done) s.2 s.1) _ _ _ _ (by simp)
    ⟨hl, by simp, by simp⟩ ?_ ?_
  · rintro s it it' ⟨B', res⟩ hs e ⟨l', eB, h⟩
    have hs : s.val < B.layout.nonces.val.length := by simpa using hs
    dsimp only at l' eB h
    have eL : B'.layout = B.layout := by rw [eB]
    simp only [batch.Batch.nonces_loop.body, e, bind_tc_ok, batch.Batch.nonces_after, Run.impl.done, Run.impl.plan]
    rw [filter_take hs]
    split at h
    · rename_i odd
      subst h
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok]
      refine ⟨_, rfl, l', by rw [takeWhile_stop odd]; exact eB, (if_pos ?_).mpr rfl⟩
      obtain ⟨x, hx, ox⟩ := odd
      exact ⟨x, List.mem_append_left _ hx, ox⟩
    rename_i even
    obtain ⟨rfl, hr⟩ := h
    rw [takeWhile_all even] at eB
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_assoc_eq]
    step as ⟨n, en⟩
    have en : n = B.layout.nonces.val[s.val] := by simp only [en, eL]
    obtain ⟨gx, -, -⟩ := hL.nonces _ (zip_mem hs)
    step with ready_spec B'.run.plan n.x (by rw [l'.plan, en]; exact (given_lt gx).1) as ⟨t, ht⟩
    rw [l'.plan, en] at ht
    rw [l'.done, ht]
    by_cases due : (node r.plan B.layout.nonces.val[s.val].x.val).ready = r.done
    · have lx : B'.x.val.val = B.x.val.val ++ ((B.layout.nonces.val.zipIdx.take s.val).filter fun x =>
          (node r.plan x.1.x.val).ready = r.done).map (kept p o r) := by
        rw [eB]
        refine toVec_val ?_
        have := (List.length_filter_le (fun x : frazil.batch.Nonces × ℕ => decide ((node r.plan x.1.x.val).ready = r.done))
          (B.layout.nonces.val.zipIdx.take s.val)).trans (List.length_take_le _ _)
        rw [List.length_append, List.length_map]; omega
      have lx' : B'.x.val.val.length < 2 ^ 31 := by
        have := (List.length_filter_le (fun x : frazil.batch.Nonces × ℕ => decide ((node r.plan x.1.x.val).ready = r.done))
          (B.layout.nonces.val.zipIdx.take s.val)).trans (List.length_take_le _ _)
        rw [lx, List.length_append, List.length_map]; omega
      rw [if_pos due.symm, if_pos (decide_eq_true due)]
      step with form_nonces_spec B' s m row plain ho hm eL hL hT l' hs (List.mem_filter.2 ⟨zip_mem hs, decide_eq_true due⟩) lx' as ⟨res, B2, h2⟩
      refine ⟨_, rfl, ?_⟩
      by_cases odd : OddAt r (B.layout.nonces.val[s.val], s.val)
      · obtain ⟨rfl, rfl⟩ := (if_pos odd).mp h2
        refine ⟨l', ?_, (if_pos ⟨_, List.mem_append_right _ (List.mem_singleton_self _), odd⟩).mpr rfl⟩
        rw [List.takeWhile_append_of_pos fun x hx => by simpa using fun c => even ⟨x, hx, c⟩]
        simpa [odd] using eB
      · obtain ⟨rfl, l2, e2⟩ := (if_neg odd).mp h2
        have none : ¬ ∃ x ∈ ((B.layout.nonces.val.zipIdx.take s.val).filter fun x => (node r.plan x.1.x.val).ready = r.done) ++
            [(B.layout.nonces.val[s.val], s.val)], OddAt r x := by
          rintro ⟨x, hx, ox⟩
          rcases List.mem_append.1 hx with hx | hx
          exacts [even ⟨x, hx, ox⟩, odd (List.mem_singleton.1 hx ▸ ox)]
        refine ⟨l2, ?_, (if_neg none).mpr ⟨rfl, ?_⟩⟩
        · rw [takeWhile_all none, List.map_append, ← List.append_assoc, ← lx]
          conv_lhs => rw [e2, eB]
          rw [e2, eB]
          rfl
        · rw [List.map_append, List.foldl_append, ← hr, e2]; rfl
    · rw [if_neg (Ne.symm due), if_neg (by simpa using due), List.append_nil]
      simp only [bind_tc_ok, spec_ok]
      exact ⟨_, rfl, l', by rw [takeWhile_all even]; exact eB, (if_neg even).mpr ⟨rfl, hr⟩⟩
  · rintro it it' ⟨B', res⟩ e h
    simp only [batch.Batch.nonces_loop.body, e, bind_tc_ok, spec_ok]
    rw [List.take_of_length_le (by simp)] at h
    exact ⟨_, rfl, h⟩

/-- The state after some due slots of kits. -/
def AfterKits (p : Profile) (o : Order) (r : Run) (B : batch.Batch) (due : List (Kits × ℕ))
    (res : core.result.Result Unit seed_engine.Abort) (B' : batch.Batch) : Prop :=
  Like r B'.run ∧ B' = { B with run := B'.run } ∧
    if ∃ x ∈ due, OddIn r (ofKits x.1) then res = .Err .Test else res = .Ok () ∧ B'.run = (due.map (covered p o (asDrawn B.drawn) r)).foldl give B.run
theorem kits_spec (B : batch.Batch) (row : Loose p) (hB : B.layout = L) (hd : Planed p o B.drawn)
    (hL : Laid p o L r.plan) (hT : Took p o L r) (hl : Like r B.run) :
    batch.Batch.kits B ⦃ res B' => AfterKits p o r B (dueKits L r) res B' ⦄ := by
  subst hB
  unfold batch.Batch.kits batch.Batch.kits_loop
  refine index_loop _ (fun k (s : batch.Batch × _) => AfterKits p o r B
    ((B.layout.kits.val.zipIdx.take k).filter fun x => (node r.plan x.1.covered.val).ready = r.done) s.2 s.1) _ _ _ _ (by simp)
    ⟨hl, rfl, by simp⟩ ?_ ?_
  · rintro s it it' ⟨B', res⟩ hs e ⟨l', eB, h⟩
    have hs : s.val < B.layout.kits.val.length := by simpa using hs
    dsimp only at l' eB h
    have eL : B'.layout = B.layout := by rw [eB]
    have eD : B'.drawn = B.drawn := by rw [eB]
    simp only [batch.Batch.kits_loop.body, e, bind_tc_ok, batch.Batch.cover_after, Run.impl.done, Run.impl.plan]
    rw [filter_take hs]
    split at h
    · rename_i odd
      subst h
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok]
      refine ⟨_, rfl, l', eB, (if_pos ?_).mpr rfl⟩
      obtain ⟨x, hx, ox⟩ := odd
      exact ⟨x, List.mem_append_left _ hx, ox⟩
    rename_i even
    obtain ⟨rfl, hr⟩ := h
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_assoc_eq]
    step as ⟨n, en⟩
    have en : n = B.layout.kits.val[s.val] := by simp only [en, eL]
    have gx := hL.kits _ (zip_mem hs)
    step with ready_spec B'.run.plan n.covered (by rw [l'.plan, en]; exact (given_lt gx).1) as ⟨t, ht⟩
    rw [l'.plan, en] at ht
    rw [l'.done, ht]
    by_cases due : (node r.plan B.layout.kits.val[s.val].covered.val).ready = r.done
    · rw [if_pos due.symm, if_pos (decide_eq_true due)]
      step with cover_spec B' s row eL (eD ▸ hd) hL hT l' hs (List.mem_filter.2 ⟨zip_mem hs, decide_eq_true due⟩) as ⟨res, B2, h2⟩
      refine ⟨_, rfl, ?_⟩
      by_cases odd : OddIn r (ofKits B.layout.kits.val[s.val])
      · obtain ⟨rfl, rfl⟩ := (if_pos odd).mp h2
        exact ⟨l', eB, (if_pos ⟨_, List.mem_append_right _ (List.mem_singleton_self _), odd⟩).mpr rfl⟩
      · obtain ⟨rfl, l2, e2⟩ := (if_neg odd).mp h2
        refine ⟨l2, by rw [e2]; rw [eB], (if_neg ?_).mpr ⟨rfl, ?_⟩⟩
        · rintro ⟨x, hx, ox⟩
          rcases List.mem_append.1 hx with hx | hx
          · exact even ⟨x, hx, ox⟩
          · rw [List.mem_singleton.1 hx] at ox; exact odd ox
        · rw [List.map_append, List.foldl_append, ← hr, e2, eD]; rfl
    · rw [if_neg (Ne.symm due), if_neg (by simpa using due), List.append_nil]
      simp only [bind_tc_ok, spec_ok]
      exact ⟨_, rfl, l', eB, (if_neg even).mpr ⟨rfl, hr⟩⟩
  · rintro it it' ⟨B', res⟩ e h
    simp only [batch.Batch.kits_loop.body, e, bind_tc_ok, spec_ok]
    rw [List.take_of_length_le (by simp)] at h
    exact ⟨_, rfl, h⟩

end Refine.OutsideTables.Proof.Batch
