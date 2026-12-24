import Refine.Graupel.Proof.Nonces
/-! # B3 and B4: the call commit_nonces -/
noncomputable section
namespace Refine.Graupel
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Common Rust graupel _root_.Graupel Refine.GraupelFhe Finset
variable (C : Setting) (s : State C.E) (r : ℕ)

/-- What the model makes at each attempt of the batch. -/
def Setting.madeAt (string : Seed) (t : Task) (rid coin : Digest) : ByAttempt (Kept C.E × Digest × Rounded) :=
  fun a => if t.Has a then some (C.made string t.signers rid coin a) else none

theorem step_coinOpeners (hs : s.secrets = C.p) {t string tid own L} (h : s.run r = .coinOpened t string tid own L)
    (hL : On (· ∈ t.signers) L) (o : ByParty Opener) (ho : On (· ∈ t.signers) o) (coin rid : Digest)
    (hcoin : coin = C.O (.coin tid L (t.signers.sort.map fun j => (C.O (.coinCommit tid j ((o j).getD 0))).2)))
    (hrid : rid = C.F.hash (.blocks (C.F.hash (.batch tid L coin))
      ((List.range (t.extra + 1)).map fun j => C.F.hash (.block (C.blockOf coin j))))) :
    C.step s r (.coinOpeners o) =
      if o C.p.id = some own ∧ (∀ j, ∀ v ∈ o j, L j = some (C.O (.coinCommit tid j v)).1) ∧
          (∀ j < t.extra.val + 1, C.E.passes (C.blockOf coin j)) ∧ s.batch rid = none then
        (.commitments rid fun a => (C.madeAt string t rid coin a).map (·.2), (s.put r (.bound rid)).store rid
          (.committed t fun a => (C.madeAt string t rid coin a).map fun v => (v.1, v.2.1)))
      else (.dropped, s.put r .idle) := by
  obtain ⟨p, run, batch⟩ := s
  obtain rfl : p = C.p := hs
  dsimp only at h
  simp only [Setting.step, _root_.Graupel.step, h]
  by_cases h1 : o C.p.id = some own
  swap
  · rw [if_pos (fun a => h1 a.2), if_neg (fun a => h1 a.1)]; rfl
  have e : value (answers C.O C.F C.p.keys) 0 (openAll t.signers (fun j o => oracle (.coinCommit tid j o)) L o) =
      if ∀ j, ∀ v ∈ o j, L j = some (C.O (.coinCommit tid j v)).1 then
        some fun j => (o j).map fun v => (C.O (.coinCommit tid j v)).2 else none := by
    rw [value_openAll _ _ _ _ _ _ _ _ hL ho]; congr
  rw [if_neg (not_not.2 ⟨ho, h1⟩), value_bind, e]
  by_cases h2 : ∀ j, ∀ v ∈ o j, L j = some (C.O (.coinCommit tid j v)).1
  swap
  · rw [if_neg h2, if_neg (fun a => h2 a.2.1)]; rfl
  have ep : (t.signers.sort.map fun j => ((o j).map fun v => (C.O (.coinCommit tid j v)).2).getD 0) =
      t.signers.sort.map fun j => (C.O (.coinCommit tid j ((o j).getD 0))).2 :=
    List.map_congr_left fun j hj => by
      obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 ((ho j).2 (by simpa using hj))
      rw [hv]; rfl
  have ec : value (answers C.O C.F C.p.keys) 0 (oracle (.coin tid L
      (t.signers.sort.map fun j => ((o j).map fun v => (C.O (.coinCommit tid j v)).2).getD 0))) = coin := by
    rw [hcoin, ← ep]; rfl
  have eb : (List.ofFn fun b : Fin (t.extra + 1) => C.E.eval C.p.table (value (answers C.O C.F C.p.keys) 0
      (oracle (.streams (value (answers C.O C.F C.p.keys) 0 (oracle (.blockId coin (b.castLE t.extra.2)))))))) =
      (List.range (t.extra + 1)).map (C.blockOf coin) := by
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    have hj : j < t.extra + 1 := by simpa using h1
    have := t.extra.2
    rw [List.getElem_ofFn, List.getElem_map, List.getElem_range, Setting.blockOf,
      show Fin.ofNat 8 j = Fin.castLE t.extra.2 ⟨j, hj⟩ from Fin.ext (Nat.mod_eq_of_lt (by omega))]
    rfl
  rw [if_pos h2]
  simp only [value_bind, value_each, value_mapM, value_hash]
  rw [ec, eb]
  have er : C.F.hash (.blocks (C.F.hash (.batch tid L coin)) (((List.range (t.extra + 1)).map (C.blockOf coin)).map
      fun a => C.F.hash (.block a))) = rid := by rw [List.map_map]; exact hrid.symm
  simp only [er]
  have ey : value (answers C.O C.F C.p.keys) 0 (forEach (fun a : Attempt =>
      ((List.range (t.extra + 1)).map (C.blockOf coin))[a.val / 7]?) (commitW C.p t.signers string rid)) =
      C.madeAt string t rid coin := by
    rw [value_forEach]
    funext a
    rw [Setting.madeAt]
    split
    · rename_i ha
      have : a.val / 7 < t.extra + 1 := by unfold Task.Has at ha; omega
      rw [List.getElem?_map, List.getElem?_range this, Option.map_some, Option.map_some, Setting.made,
        show Fin.ofNat 56 a.val = a from Fin.ext (Nat.mod_eq_of_lt a.2)]
    · rename_i ha
      rw [List.getElem?_eq_none (by unfold Task.Has at ha; simp; omega)]; rfl
  have hall : (∀ b ∈ (List.range (t.extra + 1)).map (C.blockOf coin), C.E.passes b) ↔
      ∀ j < t.extra.val + 1, C.E.passes (C.blockOf coin j) := by
    simp only [List.forall_mem_map, List.mem_range]
  by_cases h3 : (∀ j < t.extra.val + 1, C.E.passes (C.blockOf coin j)) ∧ batch rid = none
  · rw [if_pos ⟨hall.2 h3.1, h3.2⟩, if_pos ⟨h1, h2, h3⟩, value_bind, ey]; rfl
  · rw [if_neg fun a => h3 ⟨hall.1 a.1, a.2⟩, if_neg fun a => h3 a.2.2]; rfl

theorem entries_has {β : Type} (t : Task) (f : ℕ → β) :
    entries (fun a : Attempt => if t.Has a then some (f a) else none) = (List.range (7 * (t.extra + 1))).map f := by
  have := t.extra.2
  have h : On (· ∈ ({a | t.Has a} : Finset Attempt)) fun a : Attempt => if t.Has a then some (f a) else none :=
    fun a => by by_cases e : t.Has a <;> simp [e]
  refine List.ext_getElem? fun k => ?_
  by_cases hk : k < 7 * (t.extra + 1)
  · have ha : t.Has ⟨k, by omega⟩ := hk
    have e := entries_place h (j := ⟨k, by omega⟩) (by simpa using ha)
    rw [place_has ha, if_pos ha] at e
    rw [List.getElem?_map, List.getElem?_range hk]; exact e
  · rw [List.getElem?_eq_none (by rw [entries_length h, card_has]; omega), List.getElem?_eq_none (by simp; omega)]

set_option linter.constructorNameAsVariable false in
theorem commitsNonces' (hs : s.secrets = C.p) : C.CommitsNonces s r := by
  intro st x t string tid own L hrun hst
  rw [hrun] at hst
  obtain ⟨hsg, rfl, hL, hcm, hop⟩ := hst
  have hbig := usize_big
  have hex := t.extra.2
  have hob : bytes (alloc.vec.Vec.deref st.opener.val).val = List.ofFn own := by rw [Rust.deref_val]; exact hop
  have hcl := check_list_own C st.signer x (alloc.vec.Vec.deref st.opener.val) t string 48 hsg
    (by rw [Slice.length, ← bytes_length, hob, List.length_ofFn]) (by norm_num)
  have htb : party.Signer.check_table st.signer C.table = .ok (.Ok ()) := by
    obtain ⟨y, e, hy⟩ := spec_imp_exists (check_table_spec st.signer C.table)
    rw [e, hy, if_pos hsg.2.2.2.2.2.2.1.symm]
  refine ⟨fun o ho hx => ?_, fun hx => ?_⟩
  swap
  · unfold party.CoinOpened.commit_nonces
    simp only [htb, core.result.Result.Insts.CoreOpsTry.branch, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
    apply spec_bind hcl; rintro _ rfl
    simp [hx, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  intro y
  have hy := step_coinOpeners C s r hs hrun hL o ho
  change ∀ coin rid, _ → _ → y = _ at hy
  clear_value y
  have hxl : x.length = 48 * #t.signers := by rw [Slice.length, ← bytes_length, hx, row_length, entries_length ho]
  obtain ⟨v, hv⟩ : ∃ v, o C.p.id = some v := Option.isSome_iff_exists.1 ((ho _).2 hsg.2.1)
  have key : (x.val.drop (48 * place t.signers C.p.id)).take 48 = (alloc.vec.Vec.deref st.opener.val).val ↔
      o C.p.id = some own := by
    rw [hv, Option.some_inj, ← bytes_inj, bytes_take, bytes_drop, hx,
      row_piece _ _ v (by rw [entries_place ho hsg.2.1, hv]), hob]
    exact ⟨fun e => List.ofFn_injective e, fun e => e ▸ rfl⟩
  unfold party.CoinOpened.commit_nonces
  simp only [htb, core.result.Result.Insts.CoreOpsTry.branch, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  apply spec_bind hcl; rintro _ rfl
  rw [if_neg (not_not.2 hxl)]
  by_cases h1 : o C.p.id = some own
  swap
  · rw [if_neg (mt key.1 h1), hy _ _ rfl rfl, if_neg fun a => h1 a.1]
    simp [h1, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  rw [if_pos (key.2 h1)]
  simp only [bind_tc_ok]
  have hcm' : bytes (alloc.vec.Vec.deref st.commitments).val = row (entries L) := by rw [Rust.deref_val]; exact hcm
  apply spec_bind (coin_spec C st.signer.task _ x t L o hsg.1 hL ho hcm' hx); intro out hout
  by_cases h2 : ∀ j, ∀ v ∈ o j, L j = some (C.O (.coinCommit (dig st.signer.task.id) j v)).1
  swap
  · rw [if_neg h2] at hout; subst hout
    rw [hy _ _ rfl rfl, if_neg fun a => h2 a.2.1]
    have : ∃ j, ∃ v ∈ o j, L j ≠ some (C.O (.coinCommit (dig st.signer.task.id) j v)).1 := by
      by_contra a; exact h2 fun j v hv => by_contra fun b => a ⟨j, v, hv, b⟩
    simp only [if_neg (not_not.2 h1), if_pos this]
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  rw [if_pos h2] at hout
  obtain ⟨coin, rfl, hcoin⟩ := hout
  simp only [bind_tc_ok]
  apply spec_bind (hash_session_spec C st.signer.task.id _ _ coin L
    (by rw [Rust.deref_val, support_of_on hL]; exact hsg.1.2.1) hcm'); intro sid hsid
  have hn : st.signer.task.blocks.val = t.extra + 1 := hsg.1.1
  apply spec_bind (loop0_spec C coin st.signer.task.blocks (by omega)); rintro ⟨tb, bl⟩ ⟨rfl, hbl, hbh⟩
  rw [hn] at hbl hbh
  dsimp only at hbl hbh
  simp only [Std.uncurry_apply_pair]
  apply spec_bind (batch_id_spec C st.signer sid (alloc.vec.Vec.deref bl) (dig coin) (t.extra + 1) (by omega)
    (by rw [Rust.deref_val]; exact hbl) (by rw [Rust.deref_val]; exact hbh)); intro out hout
  by_cases h3 : ∀ j < t.extra.val + 1, C.E.passes (C.blockOf (dig coin) j)
  swap
  · rw [if_neg h3] at hout; subst hout
    rw [hy _ _ hcoin rfl, if_neg fun a => h3 a.2.2.1]
    have : ¬ ∃ j, ∃ v ∈ o j, L j ≠ some (C.O (.coinCommit (dig st.signer.task.id) j v)).1 :=
      fun ⟨j, v, hv, b⟩ => b (h2 j v hv)
    simp only [if_neg (not_not.2 h1), if_neg this]
    simp [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  rw [if_pos h3] at hout
  obtain ⟨rid, rfl, hrid⟩ := hout
  rw [hsid] at hrid
  replace hy := hy _ _ hcoin hrid
  simp only [bind_tc_ok]
  have hlen : (alloc.vec.Vec.len bl).val = t.extra + 1 := by simpa using hbl
  have hA : graupel_fhe.generator.ATTEMPTS.val = 7 := by simp [graupel_fhe.generator.ATTEMPTS]
  apply spec_bind (Usize.mul_spec (by rw [hA, hlen]; omega)); intro m _
  apply spec_bind (loop1_spec C st.signer t string rid (dig coin) bl _ m hsg (by omega) (hbl.trans hlen.symm)
    (by rw [hlen]; exact hbh))
  rintro ⟨ow, ent⟩ ⟨g1, g2, g3, g4⟩
  rw [hlen] at g1 g2 g3 g4
  dsimp only at g1 g2 g3 g4
  have l3 : ent.commitments.val.length = 64 * (7 * (t.extra + 1)) := by
    rw [← bytes_length, g3, flatMap_const_length (n := 64) fun _ => List.length_ofFn, List.length_range]
  have l4 : ent.hidden.val.length = 2688 * (7 * (t.extra + 1)) := by
    rw [← bytes_length, g4, flatMap_const_length (n := 2688) fun _ => by
      rw [pack_length, vals, List.length_ofFn]; norm_num [size_16383], List.length_range]
  simp only [Std.uncurry_apply_pair, lift, bind_tc_ok]
  apply spec_bind (to_vec_spec _); intro m0 hm0
  rw [to_slice_val] at hm0
  have l0 : m0.val.length = 64 := by rw [hm0]; exact rid.property
  apply spec_bind (extend_spec _ _ (by rw [Rust.deref_val, l0, l3]; omega)); intro m1 hm1
  rw [Rust.deref_val] at hm1
  apply spec_bind (extend_spec _ _ (by rw [Rust.deref_val, hm1, List.length_append, l0, l3, l4]; omega)); intro m2 hm2
  rw [Rust.deref_val] at hm2
  simp only [spec_ok]
  split
  swap
  · rename_i h4; rw [hy, if_neg fun a => h4 a.2.2.2]
  rename_i h4
  have em := entries_has t (C.made string t.signers (dig rid) (dig coin))
  change entries (C.madeAt string t (dig rid) (dig coin)) = _ at em
  rw [hy, if_pos ⟨h1, h2, h3, h4⟩]
  refine ⟨?_, by simp only [State.store, State.put, Function.update_self], ?_⟩
  · simp only [reply]
    rw [entries_map, em, hm2, hm1, hm0, bytes_append, bytes_append, g3, g4, ofFn_fixed 64 rid.val rid.property, row]
    simp only [List.flatMap_map, List.map_map]
    rfl
  · simp only [State.store, Function.update_self, Setting.Bound]
    refine ⟨string, hsg, fun a => ?_, g1, fun a v hv => ?_, ?_⟩
    · rw [Option.isSome_map, Setting.madeAt]; split <;> simp [*]
    · obtain ⟨w, hw, rfl⟩ := Option.mem_map.1 hv
      rw [Setting.madeAt] at hw
      split at hw
      · rename_i ha
        obtain rfl := Option.some_inj.1 hw
        have := g2 a ha
        rwa [show Fin.ofNat 56 a.val = a from Fin.ext (Nat.mod_eq_of_lt a.2)] at this
      · simp at hw
    · rw [entries_map, em, g3, row]
      simp only [List.flatMap_map, List.map_map]
      rfl
end Refine.Graupel
