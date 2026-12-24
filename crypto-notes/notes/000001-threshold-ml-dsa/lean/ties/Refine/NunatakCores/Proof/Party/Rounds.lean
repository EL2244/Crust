import Refine.NunatakCores.Proof.Items.Write
import Refine.NunatakCores.Proof.Party.Fit
import Refine.NunatakCores.Proof.Profile.Facts
import Refine.SeedEngine.Proof.Name
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.party (Party Approval)
open nunatak_cores.profile (Profile)
open Refine.SeedEngine.Batch (listed)
open seed_engine (Abort)
open Common (Bytes)

theorem FitParty.idle {P : Party} (h : FitParty P) : FitParty { P with work := none } :=
  ⟨h.share, h.keys, h.layer, h.limits, h.pool, fun _ e => by cases e⟩
theorem FitMemory.empty (p : Profile) (j : ℕ) : FitMemory p j ⟨[], []⟩ :=
  ⟨by simp [Memory.Apart, Memory.names, Memory.keys], by simp, by simp⟩
theorem mem_carriedAt {o : items.Order} {a : List (Option Ident)} (ha : a ∈ named o) {i : ℕ} {y : Ident} (e : a[i]? = some (some y)) :
    (y, i) ∈ carriedAt o ∧ y ∈ carried o :=
  ⟨List.mem_flatMap.2 ⟨a, ha, List.mem_filterMap.2 ⟨(some y, i), List.mem_zipIdx_iff_getElem?.2 e, rfl⟩⟩,
    List.reduceOption_mem_iff.2 (List.mem_flatten.2 ⟨a, ha, List.mem_of_getElem? e⟩)⟩

theorem FitMemory.pass {p j} {m : Memory pool.Flight} {o made} (h : FitMemory p j m) (ho : Ordered p o)
    (hw : ∀ x ∈ carriedAt o, m.Serve o.signers.val x) (hm : FitMade p j o made) (hn : New m o (bytes made.digest.val)) :
    FitMemory p j (m.pass o made) := by
  replace hn : ∀ x ∈ m.names ++ m.keys ++ m.attempts.flatMap (·.names) ++ carried o, x.1 ≠ bytes made.digest.val := fun x hx e =>
    (List.mem_append.1 hx).elim (fun c => hn.1 ⟨x, c, e⟩) fun c => hn.2 (mem_firsts.2 (List.mem_map.2 ⟨x, c, e⟩))
  refine ⟨Memory.pass_apart h.apart o made (fun x hx => hn x (by simp only [List.mem_append] at hx ⊢; tauto)) hm.apart.1,
    fun k hk => ?_, fun a ha => ?_⟩
  · obtain ⟨k', c | ⟨x, hx, rfl⟩, -, e, -⟩ := m.pass_items o made k hk <;> rw [e]
    exacts [h.items k' c, (hm.items x hx).1]
  rcases m.pass_attempts o made a ha with c | ⟨x, hx, rfl⟩
  · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h.attempts a c
    refine ⟨h1, h2, h3, h4, fun y hy k hk e => ?_, h6⟩
    obtain ⟨k', c' | ⟨x, hx, rfl⟩, e1, e2, -⟩ := m.pass_items o made k hk
    · rw [e2]; exact h5 y hy k' c' (e1 ▸ e)
    · refine absurd (by rw [← e, e1]) (hn y.1 ?_)
      simp only [List.mem_append, List.mem_flatMap]
      exact .inl (.inr ⟨a, c, List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.1 hy)⟩)
  have hx' := List.mem_zipIdx_iff_getElem?.1 hx
  have lt : x.2 < (named o).length := (List.getElem?_eq_some_iff.1 hx').1.trans_le hm.attempts.1
  obtain ⟨f1, f2⟩ := hm.attempts.2 x.1 (List.mem_of_getElem? hx')
  have hp : (named o).getD x.2 [] ∈ named o := by rw [List.getD_eq_getElem _ _ lt]; exact List.getElem_mem lt
  have len := ho.parts _ hp
  refine ⟨f2, ho.approvers, f1, by simpa [Memory.fresh, namesOf] using len, fun y hy k hk e => ?_, fun _ e => by cases e⟩
  have hy := List.mem_zipIdx_iff_getElem?.1 hy
  simp only [Memory.fresh, namesOf, List.getElem?_mapIdx, Option.map_eq_some_iff] at hy ⊢
  obtain ⟨z, hz, ez⟩ := hy
  have lt' := (List.getElem?_eq_some_iff.1 hz).1
  obtain ⟨k', c' | ⟨w, hw', rfl⟩, e1, e2, -⟩ := m.pass_items o made k hk
  · cases z with
    | some y' => rw [e2]; exact hw _ (mem_carriedAt hp hz).1 k' c' (by rw [← e1, e, ← ez]; rfl)
    | none =>
      refine absurd (by rw [← e1, e, ← ez]; rfl) (hn k'.id ?_)
      simp only [List.mem_append]
      exact .inl (.inl (.inl (List.mem_map_of_mem c')))
  · cases z with
    | some y' =>
      refine absurd (by rw [show y' = y.1 from ez, ← e, e1]) (hn y' ?_)
      exact List.mem_append_right _ (mem_carriedAt hp hz).2
    | none =>
      obtain ⟨-, g1, g2⟩ := hm.items w hw'
      have : w.1.val = x.2 * (1 + p.stages.val) + y.2 := by
        have := congrArg Prod.snd (e1.symm.trans (e.trans ez.symm))
        rw [← len]; exact this
      rw [e2]
      refine ⟨?_, congrArg _ g1⟩
      show w.2.part.val = _
      rw [g2, this, Nat.mul_add_mod', Nat.mod_eq_of_lt (by omega)]

theorem abandon_spec {P : Party} (h : FitParty P) : Party.abandon P ⦃ Failed P ⦄ := by
  unfold Party.abandon
  refine spec_bind (pools_holds _ id P.pool P.limits).2.2.2.2.2.1 fun pl e => (spec_ok _).2 ⟨rfl, e, ?_⟩
  exact h.idle.below (e ▸ Memory.fail_below _)
theorem discard_spec {P : Party} (h : FitParty P) : Party.discard P ⦃ P' => With { P with work := none } P' ⟨[], []⟩ ⦄ := by
  unfold Party.discard
  refine spec_bind (pools_holds _ id P.pool P.limits).2.2.2.2.2.2.1 fun pl e => (spec_ok _).2 ⟨rfl, e, ?_⟩
  exact ⟨h.share, h.keys, h.layer, h.limits, e ▸ FitMemory.empty _ _, fun _ e => by cases e⟩

variable [X : nunatak_cores.Ext]
theorem rounds_holds : Rounds := by
  intro W P b h
  refine ⟨abandon_spec h, discard_spec h, fun e => ⟨?_, ?_, ?_⟩, fun B o e => ⟨?_, fun x B' hx => ?_, fun x hx => ?_⟩⟩
  · simp [Party.step, e]
  · cases P; cases e; simp [Party.verdict, core.option.Option.take]
  · simp [Party.waits_for_verdict, e]
  · simp [Party.waits_for_verdict, e]
  · have h' : FitParty { P with work := some ⟨some B', o⟩ } := ⟨h.share, h.keys, h.layer, h.limits, h.pool, fun w hw => by
      cases hw; exact ⟨rfl, (h.work _ e).2⟩⟩
    simp only [Party.step, e, hx, bind_tc_ok]
    cases x with
    | Ok v => simpa [core.result.Result.is_err] using h'
    | Err y =>
      refine spec_bind (core.result.Result.is_err_spec _) fun c hc => ?_
      rw [if_pos (by simpa using hc)]
      exact spec_bind (abandon_spec h') fun P' f => (spec_ok _).2 ⟨rfl, f⟩
  · cases x with
    | Err y =>
      simp only [Party.verdict, e, core.option.Option.take, uncurry_apply_pair, hx, bind_tc_ok, Party.end]
      try simp only [hx, bind_tc_ok]
      refine spec_bind (pools_holds _ id P.pool P.limits).2.2.2.2.2.1 fun pl e => (spec_ok _).2 ⟨rfl, rfl, e, ?_⟩
      exact h.idle.below (e ▸ Memory.fail_below _)
    | Ok made =>
      intro hm h1 h2
      obtain ⟨-, ho, hw⟩ := h.work _ e
      have := h.row.block_eq
      have := hm.apart.2
      simp only [Party.verdict, e, core.option.Option.take, uncurry_apply_pair, hx, bind_tc_ok, Party.end]
      try simp only [hx, bind_tc_ok]
      have used (c : ¬ New (memory id P.pool) o (bytes made.digest.val)) : (do
          let pl ← pool.Pool.fail P.pool P.limits
          ok ((core.result.Result.Err Abort.Used : core.result.Result Unit Abort), { P with work := none, pool := pl })) ⦃ r P' =>
          if New (memory id P.pool) o (bytes made.digest.val) then r = .Ok () ∧ With { P with work := none } P' ((memory id P.pool).pass o made)
          else r = .Err .Used ∧ Failed P P' ⦄ := by
        refine spec_bind (pools_holds _ id P.pool P.limits).2.2.2.2.2.1 fun pl e => (spec_ok _).2 ?_
        rw [uncurry'_pair, if_neg c]
        exact ⟨rfl, rfl, e, h.idle.below (e ▸ Memory.fail_below _)⟩
      refine spec_bind (knowing_holds _ id P.pool made.digest) fun k hk => ?_
      split
      · exact used fun c => c.1 (hk.1 ‹_›)
      have n1 := mt hk.2 ‹_›
      refine spec_bind (batches_spec W o (ho.count.2.trans_lt (by norm_num)) fun a ha => by rw [ho.parts a ha]; omega) fun v hv => ?_
      have mem : made.digest ∈ v.val ↔ bytes made.digest.val ∈ batchesOf o := by
        rw [← hv]; exact (List.mem_map_of_injective digest_inj).symm
      simp only [contains_eq _ digest_eq, bind_tc_ok, deref_val, decide_eq_true_eq, mem]
      split
      · exact used fun c => c.2 ‹_›
      have hn : New (memory id P.pool) o (bytes made.digest.val) := ⟨n1, ‹_›⟩
      refine spec_bind (((pools_holds _ id P.pool P.limits).2.2.2.2.2.2.2.2 o ho.count.2 fun a ha => by rw [ho.parts a ha]; omega).2
        made hm.attempts.1 (by omega) (by omega)) fun pl e => (spec_ok _).2 ?_
      rw [uncurry'_pair, if_pos hn]
      exact ⟨rfl, rfl, e, h.share, h.keys, h.layer, h.limits, e ▸ h.pool.pass ho hw hm hn, fun _ e => by cases e⟩

end Refine.NunatakCores
