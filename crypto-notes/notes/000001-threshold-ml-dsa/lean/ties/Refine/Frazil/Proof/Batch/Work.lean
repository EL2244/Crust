import Refine.Frazil.Proof.Batch.Forms
/-! # The work between two rounds, a step and the start -/
noncomputable section
namespace Refine.Frazil.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Classical
open frazil.profile (Profile)
open frazil.items (Order Made)
open frazil.key (Share)
open frazil.batch (Lift Nonces Kits Layout)
open seed_engine.program (Plan Wire Public)
open seed_engine.run (Run)
open seed_engine.store (Data)
open Refine.Frazil.Script (word)
open Refine.SeedEngine.Large (P)
open _root_.MoulinTables.Two (near)
open Refine.Frazil.Proof
open Refine.Frazil.Script renaming vec → toVec
variable {p : Profile} {o : Order} {L : Layout} {r : Run}

theorem filter_take {α : Type} {l : List α} {i : ℕ} (h : i < l.length) (P : α × ℕ → Bool) :
    (l.zipIdx.take (i + 1)).filter P = (l.zipIdx.take i).filter P ++ if P (l[i], i) then [(l[i], i)] else [] := by
  rw [zip_take h, List.filter_append]
  congr 1
  split <;> simp [*]
theorem takeWhile_all {α : Type} {l : List α} {P : α → Prop} (h : ¬ ∃ x ∈ l, P x) : l.takeWhile (fun x => ¬ P x) = l :=
  List.takeWhile_eq_self_iff.2 fun x hx => by simpa using fun c => h ⟨x, hx, c⟩
theorem takeWhile_stop {α : Type} {l : List α} {P : α → Prop} (h : ∃ x ∈ l, P x) (m : List α) :
    (l ++ m).takeWhile (fun x => ¬ P x) = l.takeWhile fun x => ¬ P x := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    by_cases c : P a
    · simp [c]
    · obtain ⟨x, hx, px⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact absurd px c
      · simp only [List.cons_append, List.takeWhile_cons, c, not_false_eq_true, decide_true, if_true, ih ⟨x, hx, px⟩]

variable [X : Ext]
/-- The state after some due slots of nonces. -/
def AfterNonces (p : Profile) (o : Order) (r : Run) (B : batch.Batch) (due : List (Nonces × ℕ))
    (res : core.result.Result Unit seed_engine.Abort) (B' : batch.Batch) : Prop :=
  Like r B'.run ∧ B' = { B with run := B'.run, x := ⟨toVec (B.x.val.val ++ (due.takeWhile fun x => ¬ OddAt r x).map (kept p o r))⟩ } ∧
    if ∃ x ∈ due, OddAt r x then res = .Err .Test else res = .Ok () ∧ B'.run = (due.map (both p o r)).foldl give B.run
section
variable {B B' : batch.Batch} {s : ℕ} {res}
/-- The slots before s that are due. -/
abbrev dueBefore (B : batch.Batch) (r : Run) (s : ℕ) := (B.layout.nonces.val.zipIdx.take s).filter fun x => (node r.plan x.1.x.val).ready = r.done
omit X in
theorem AfterNonces.refused (h : AfterNonces p o r B (dueBefore B r s) (.Err .Test) B') (hs : s < B.layout.nonces.val.length)
    (odd : ∃ x ∈ dueBefore B r s, OddAt r x) : AfterNonces p o r B (dueBefore B r (s + 1)) (.Err .Test) B' := by
  rw [dueBefore, filter_take hs]
  refine ⟨h.1, by rw [takeWhile_stop odd]; exact h.2.1, (if_pos ?_).mpr rfl⟩
  obtain ⟨x, hx, ox⟩ := odd
  exact ⟨x, List.mem_append_left _ hx, ox⟩
omit X in
theorem AfterNonces.later (h : AfterNonces p o r B (dueBefore B r s) res B') (hs : s < B.layout.nonces.val.length)
    (due : (node r.plan B.layout.nonces.val[s].x.val).ready ≠ r.done) : AfterNonces p o r B (dueBefore B r (s + 1)) res B' := by
  rw [dueBefore, filter_take hs, if_neg (by simpa using due), List.append_nil]; exact h
omit X in
theorem AfterNonces.points (h : AfterNonces p o r B (dueBefore B r s) res B') (hL : Laid p o B.layout r.plan) (ho : Admits p o)
    (even : ¬ ∃ x ∈ dueBefore B r s, OddAt r x) (hx : B.x.val.val.length < 2 ^ 30) :
    B'.x.val.val = B.x.val.val ++ (dueBefore B r s).map (kept p o r) ∧ (dueBefore B r s).length ≤ 128 := by
  have k9 : B.layout.nonces.val.length ≤ 128 := by have := hL.shaped.slots.1; have := ho.1; omega
  have le : (dueBefore B r s).length ≤ 128 := (List.length_filter_le _ _).trans ((List.length_take_le' _ _).trans (by simpa using k9))
  refine ⟨?_, le⟩
  rw [h.2.1, takeWhile_all even]
  exact toVec_val (by rw [List.length_append, List.length_map]; omega)
omit X in
theorem AfterNonces.short (h : AfterNonces p o r B (dueBefore B r s) res B') (hL : Laid p o B.layout r.plan) (ho : Admits p o)
    (even : ¬ ∃ x ∈ dueBefore B r s, OddAt r x) (hx : B.x.val.val.length < 2 ^ 30) : B'.x.val.val.length < 2 ^ 31 := by
  obtain ⟨a, b⟩ := h.points hL ho even hx
  rw [a, List.length_append, List.length_map]; omega
omit X in
theorem AfterNonces.formed (h : AfterNonces p o r B (dueBefore B r s) (.Ok ()) B') (hL : Laid p o B.layout r.plan) (ho : Admits p o)
    (hs : s < B.layout.nonces.val.length) (even : ¬ ∃ x ∈ dueBefore B r s, OddAt r x) (hx : B.x.val.val.length < 2 ^ 30)
    (due : (node r.plan B.layout.nonces.val[s].x.val).ready = r.done) {B2} (h2 : let x := (B.layout.nonces.val[s], s)
      if OddAt r x then res = .Err .Test ∧ B2 = B' else res = .Ok () ∧ Like r B2.run ∧
        B2 = { B' with run := give B'.run (both p o r x), x := ⟨toVec (B'.x.val.val ++ [kept p o r x])⟩ }) :
    AfterNonces p o r B (dueBefore B r (s + 1)) res B2 := by
  have lx := (h.points hL ho even hx).1
  obtain ⟨l', eB, hr⟩ := h
  replace hr := ((if_neg even).mp hr).2
  rw [takeWhile_all even] at eB
  rw [dueBefore, filter_take hs, if_pos (decide_eq_true due)]
  by_cases odd : OddAt r (B.layout.nonces.val[s], s)
  · obtain ⟨rfl, rfl⟩ := (if_pos odd).mp h2
    refine ⟨l', ?_, (if_pos ⟨_, List.mem_append_right _ (List.mem_singleton_self _), odd⟩).mpr rfl⟩
    rw [List.takeWhile_append_of_pos fun x hx => by simpa using fun c => even ⟨x, hx, c⟩]
    simpa [odd] using eB
  · obtain ⟨rfl, l2, e2⟩ := (if_neg odd).mp h2
    have none : ¬ ∃ x ∈ dueBefore B r s ++ [(B.layout.nonces.val[s], s)], OddAt r x := by
      rintro ⟨x, hx, ox⟩
      rcases List.mem_append.1 hx with hx | hx
      exacts [even ⟨x, hx, ox⟩, odd (List.mem_singleton.1 hx ▸ ox)]
    refine ⟨l2, ?_, (if_neg none).mpr ⟨rfl, ?_⟩⟩
    · rw [takeWhile_all none, List.map_append, ← List.append_assoc, ← lx]
      conv_lhs => rw [e2, eB]
      rw [e2, eB]
      rfl
    · rw [List.map_append, List.foldl_append, ← hr, e2]; rfl
end
theorem nonces_spec (B : batch.Batch) (m : Usize) (row : Loose p) (hr : ¬ Redraws p) (ho : Admits p o) (hm : m.val = deg p) (hB : B.layout = L)
    (hL : Laid p o L r.plan) (hT : Took p o L r) (hl : Like r B.run) (hx : B.x.val.val.length < 2 ^ 30) :
    batch.Batch.nonces B m ⦃ res B' => AfterNonces p o r B (dueNonces L r) res B' ⦄ := by
  subst hB
  unfold batch.Batch.nonces batch.Batch.nonces_loop
  refine index_loop _ (fun k (s : batch.Batch × _) => AfterNonces p o r B (dueBefore B r k) s.2 s.1) _ _ _ _ (by simp) ⟨hl, by simp [dueBefore], by simp [dueBefore]⟩ ?_ ?_
  · rintro s it it' ⟨B', res⟩ hs e h
    dsimp only at h
    have hs : s.val < B.layout.nonces.val.length := by simpa using hs
    have eL : B'.layout = B.layout := by rw [h.2.1]
    simp only [batch.Batch.nonces_loop.body, e, bind_tc_ok, batch.Batch.nonces_after, Run.impl.done, Run.impl.plan]
    by_cases odd : ∃ x ∈ dueBefore B r s.val, OddAt r x
    · obtain rfl : res = .Err .Test := (if_pos odd).mp h.2.2
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, passed_on, spec_ok]
      exact ⟨_, rfl, h.refused hs odd⟩
    obtain rfl : res = .Ok () := ((if_neg odd).mp h.2.2).1
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, bind_assoc_eq]
    step as ⟨n, en⟩
    have en : n = B.layout.nonces.val[s.val] := by simp only [en, eL]
    obtain ⟨gx, -, -⟩ := hL.nonces _ (zip_mem hs)
    step with ready_spec B'.run.plan n.x (by rw [h.1.plan, en]; exact (given_lt gx).1) as ⟨t, ht⟩
    rw [h.1.plan, en] at ht
    rw [h.1.done, ht]
    by_cases due : (node r.plan B.layout.nonces.val[s.val].x.val).ready = r.done
    · rw [if_pos due.symm]
      step with form_nonces_spec B' s m row hr ho hm eL hL hT h.1 hs (List.mem_filter.2 ⟨zip_mem hs, decide_eq_true due⟩) (h.short hL ho odd hx) as ⟨res, B2, h2⟩
      exact ⟨_, rfl, h.formed hL ho hs odd hx due h2⟩
    · rw [if_neg (Ne.symm due)]
      simp only [bind_tc_ok, spec_ok]
      exact ⟨_, rfl, h.later hs due⟩
  · rintro it it' ⟨B', res⟩ e h
    simp only [batch.Batch.nonces_loop.body, e, bind_tc_ok, spec_ok]
    rw [dueBefore, List.take_of_length_le (by simp)] at h
    exact ⟨_, rfl, h⟩

/-- The state after some due slots of kits. -/
def AfterKits (p : Profile) (o : Order) (r : Run) (B : batch.Batch) (due : List (Kits × ℕ))
    (res : core.result.Result Unit seed_engine.Abort) (B' : batch.Batch) : Prop :=
  Like r B'.run ∧ B' = { B with run := B'.run } ∧
    if ∃ x ∈ due, OddIn r (ofKits x.1) then res = .Err .Test else res = .Ok () ∧ B'.run = (due.map (covered p o B.drawn r)).foldl give B.run
theorem kits_spec (B : batch.Batch) (row : Loose p) (hB : B.layout = L) {σ : Source} (hσ : σ.deg = deg p) (hd : σ.Drew p o B.drawn)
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
      step with cover_spec B' s row eL hσ (eD ▸ hd) hL hT l' hs (List.mem_filter.2 ⟨zip_mem hs, decide_eq_true due⟩) as ⟨res, B2, h2⟩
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

end Refine.Frazil.Batch
