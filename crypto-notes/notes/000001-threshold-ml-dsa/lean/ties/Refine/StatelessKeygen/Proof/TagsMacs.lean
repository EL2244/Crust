import Refine.StatelessKeygen.Proof.TagsMacsBase
/-! # kd, names and pair keys -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives)
open Check

section
variable [Outside] {E : Setting} (law : Laws E.toCalls)
include law
theorem ending_spec (purpose lambda) (replies : Slice (alloc.vec.Vec U32)) (hπ : bytes purpose.val = E.π)
    (hr : ∀ v ∈ replies.val, Low v.val) : keygen.ending purpose lambda replies ⦃ r =>
      let o := vectors replies.val; let kd := E.kd (bytes lambda.val) o
      if RepliesFit o then ∃ a b, r = some (a, b) ∧ bytes a.val = kd ∧
        bytes b.val = E.finalBody kd (rhoOf (o[2]!.drop 5635)) o[3]! ∧ b.val.length = 128
      else r = none ⦄ := by
  unfold keygen.ending
  step as ⟨b, eb⟩
  refine Check.choose (fun c => ?_) fun c => (spec_ok _).2 (by simp only [if_neg (mt eb.2 c)])
  have fit := eb.1 c
  have l : replies.val.length = 4 := by simpa [vectors] using congrArg List.length fit
  have sizes (k : ℕ) (hk : k < replies.val.length) : (replies.val[k]).val.length = [5635, 5635, 5655, 1536][k]'(by simpa [l] using hk) := by
    have := congrArg (·[k]?) fit
    simpa [vectors, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem 
      (show k < [5635, 5635, 5655, 1536].length by simpa [l] using hk)] using this
  have small (k : ℕ) (hk : k < replies.val.length) : (replies.val[k]).val.length ≤ 2 ^ 14 := by
    rw [sizes k hk]; rw [l] at hk; interval_cases k <;> simp
  have at' (k : ℕ) (hk : k < replies.val.length) : (vectors replies.val)[k]! = vals (replies.val[k]).val := by
    simp [vectors, hk]
  step with first_digest_spec law purpose lambda hπ as ⟨kd0, e0⟩
  step with first_view_spec law kd0 0#u32 rfl as ⟨v, ev⟩
  have views : keygen.ending_loop ⟨0#usize, replies.len⟩ replies v ⦃ u =>
      bytes u.val = (vectors replies.val).foldl E.nextView (bytes v.val) ⦄ := by
    unfold keygen.ending_loop
    refine index_loop _ (fun k (u : Std.Array U8 64#usize) =>
      bytes u.val = (vectors (replies.val.take k)).foldl E.nextView (bytes v.val)) _ _ _ _ (by simp) rfl ?_ ?_
    · intro k it it' u hk e h
      have hk : k.val < replies.val.length := by simpa using hk
      simp only [keygen.ending_loop.body, e, bind_tc_ok]
      step as ⟨x, ex⟩
      step with next_view_spec law u x.deref (by rw [deref_val, ex]; exact hr _ (List.getElem_mem _))
        (by rw [deref_val, ex]; exact small _ hk) as ⟨u', eu⟩
      exact ⟨_, rfl, by rw [eu, h, take_next _ hk, deref_val, ex, vectors, vectors, List.map_append, List.foldl_append]; rfl⟩
    · intro it it' u e h
      simp only [keygen.ending_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
  step with views as ⟨u, eu⟩
  step with final_digest_spec law kd0 u as ⟨kd, ekd⟩
  have ekd : bytes kd.val = E.kd (bytes lambda.val) (vectors replies.val) := by rw [ekd, eu, ev, e0]; rfl
  step as ⟨x2, e2⟩
  have n2 : x2.val.length = 5655 := by rw [e2]; exact sizes 2 (by omega)
  rw [values_eq]
  step as ⟨s, es⟩
  step with rho_of_spec s (fun y hy => hr x2 (e2 ▸ List.getElem_mem _) y (List.mem_of_mem_drop (es ▸ hy))) as ⟨a, ea⟩
  step as ⟨x3, e3⟩
  step with final_body_spec law kd a x3.deref (by rw [deref_val, e3]; exact small 3 (by omega)) as ⟨z, lz, ez⟩
  rw [if_pos fit]
  refine ⟨kd, z, rfl, ekd, ?_, lz⟩
  rw [ez (by rw [deref_val, e3]; exact hr _ (List.getElem_mem _)), ekd, ea, es, deref_val, at' 2 (by omega), at' 3 (by omega),
    e2, e3]
  simp [vals]
theorem pair_names_spec (kd0) (me : Usize) (sigma parts) (d : Disk) (f : Final) (hk : bytes kd0.val = f.kd0)
    (hme : me.val = d.me) (hσ : bytes sigma.val = d.σ) (hp : toParts parts = d.parts) :
    keygen.pair_names kd0 me sigma parts ⦃ r => strings r.val = four (E.pairName d f) ⦄ := by
  have p4 := parties
  unfold keygen.pair_names keygen.pair_names_loop
  refine index_loop _ (fun k (o : Std.Array (Std.Array U8 64#usize) 4#usize) => ∀ i < 4,
    bytes (o.val[i]!).val = if i < k then E.pairName d f i else zeros 64) _ _ _ _ (by simp)
    (fun i hi => ?_) ?_ ?_
  · have : (Array.repeat 4#usize link.UNNAMED).val[i]! = link.UNNAMED := by interval_cases i <;> simp
    rw [this, if_neg (by simp)]; unfold link.UNNAMED; rfl
  · intro j it it' o hj e h
    rw [p4] at hj
    have skip (c : E.pairName d f j.val = zeros 64) (i : ℕ) (hi : i < 4) :
        bytes (o.val[i]!).val = if i < j.val + 1 then E.pairName d f i else zeros 64 := by
      rw [h i hi]
      by_cases k : i = j.val
      · rw [k, if_neg (by omega), if_pos (by omega), c]
      · exact if_congr (by omega) rfl rfl
    simp only [keygen.pair_names_loop.body, e, bind_tc_ok]
    step with read_array parts j hj as ⟨x, _, _, ex⟩
    have px : d.parts j.val = x.map toPart := by rw [← hp]; simp [toParts, ex]
    rcases x with _ | x
    · exact (spec_ok _).2 ⟨_, rfl, skip (by simp [Setting.pairName, Setting.partsOf, px])⟩
    refine Check.choose (fun c => ?_) fun c => (spec_ok _).2 ⟨_, rfl, skip (by
      rw [Setting.pairName, Setting.partsOf, if_pos (by scalar_tac)]; rfl)⟩
    step with part_spec law sigma j as ⟨m, em⟩
    refine spec_bind (Pₘ := fun a => bytes a.val = E.pairName d f j.val) ?_ fun a ea => ?_
    · rw [Setting.pairName, Setting.partsOf, if_neg (show ¬ j.val = d.me by scalar_tac), px, ← hme, ← hσ, ← em, ← hk]
      refine Check.choose (fun k => spec_mono (pair_name_spec law _ _ _) fun r er => ?_) fun k =>
        spec_mono (pair_name_spec law _ _ _) fun r er => ?_
      · rw [er]; simp [toPart, show me.val < j.val from k]
      · rw [er]; simp [toPart, show ¬ me.val < j.val from k]
    step as ⟨o', eo⟩
    step as ⟨_⟩
    refine ⟨_, rfl, fun i hi => ?_⟩
    rw [eo, Std.Array.set_val_eq, Nunatak.set_at _ _ _ _ (by simpa using hj)]
    by_cases k : i = j.val
    · rw [if_pos k, ea, k, if_pos (by omega)]
    · rw [if_neg k, h i hi]; exact if_congr (by omega) rfl rfl
  · intro it it' o e h
    simp only [keygen.pair_names_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, four_ext (by simp) fun i hi => ?_⟩
    rw [strings_getElem! (by simpa using hi), h i hi, if_pos (by omega)]
theorem signing_pairs_spec (disk : keygen.disk.Disk) (kd0 kd) (f : Final) (h0 : bytes kd0.val = f.kd0)
    (hk : bytes kd.val = f.kd) (hme : disk.me.val < 4) :
    keygen.signing_pairs disk kd0 kd ⦃ r => toKeys r = E.signingPair (toDisk disk) f ⦄ := by
  have p4 := parties
  unfold keygen.signing_pairs
  step with pair_keys_spec law kd0 disk.me disk.sigma disk.parts as ⟨pair, ep⟩
  have : keygen.signing_pairs_loop ⟨0#usize, params.PARTIES⟩ kd pair (Array.repeat 4#usize none) ⦃ o =>
      toKeys o = fun i => (toKeys pair i).map (E.key · "signing-pair" f.kd) ⦄ := by
    unfold keygen.signing_pairs_loop
    refine index_loop _ (fun k (o : Std.Array (Option (Std.Array U8 32#usize)) 4#usize) => ∀ i,
      toKeys o i = if i < k then (toKeys pair i).map (E.key · "signing-pair" f.kd) else none) _ _ _ _ (by simp)
      (fun i => ?_) ?_ ?_
    · rcases Nat.lt_or_ge i 4 with hi | hi
      · interval_cases i <;> simp [toKeys]
      · simp [toKeys, List.getElem?_eq_none, hi]
    · intro j it it' o hj e h
      rw [p4] at hj
      simp only [keygen.signing_pairs_loop.body, e, bind_tc_ok]
      step with read_array pair j hj as ⟨x, _, _, ex⟩
      rcases x with _ | x
      · refine (spec_ok _).2 ⟨_, rfl, fun i => ?_⟩
        rw [h i]
        by_cases k : i = j.val
        · rw [k, if_neg (by omega), if_pos (by omega), keys_at _ ex]; rfl
        · exact if_congr (by omega) rfl rfl
      dsimp only
      step as ⟨s, es⟩
      step with signing_key_spec law x kd s (by rw [es]; simp) as ⟨a, ea⟩
      step as ⟨o', eo⟩
      refine ⟨_, rfl, fun i => ?_⟩
      by_cases k : i = j.val
      · rw [k, if_pos (by omega), keys_at _ ex, keys_at o' (x := some a) (by rw [eo]; simp [hj]), Option.map_some,
          ea "signing-pair" (by rw [es]; rfl), hk]; rfl
      · rw [if_congr (show i < j.val + 1 ↔ i < j.val by omega) rfl rfl, ← h i, eo]
        simp [toKeys, List.getElem?_set_ne (Ne.symm k)]
    · intro it it' o e h
      simp only [keygen.signing_pairs_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, funext fun i => ?_⟩
      rw [h i, p4]
      split_ifs with c
      · rfl
      · simp [toKeys, List.getElem?_eq_none (show pair.val.length ≤ i by simp; omega)]
  step with this as ⟨o, eo⟩
  step as ⟨_⟩
  rw [eo, ep, h0]; rfl
end

end Refine.StatelessKeygen
