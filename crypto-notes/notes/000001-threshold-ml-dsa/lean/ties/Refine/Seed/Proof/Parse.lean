import Refine.Seed.Statement.Parse
import Refine.Seed.Proof.Tree
import Refine.Seed.Proof.Log

/-! # Heads, rows and tables read from bytes -/

namespace Refine.Seed.Proof.Parse

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Rust Result ControlFlow Trees

theorem digest_val : wire.DIGEST.val = 48 := by unfold wire.DIGEST; rfl
@[step] theorem coin_spec : setup.COIN ⦃ r => r.val = 246 ⦄ := by
  unfold setup.COIN
  have w := Trees.width_val; have t := Trees.tail_val
  step*
@[step] theorem head_len_spec : table.HEAD ⦃ r => r.val = 545 ⦄ := by
  unfold table.HEAD
  have d := digest_val
  step*

theorem setOf_le (b : List U8) (a : ℕ) : ∀ j ∈ setOf b a, 1 ≤ j ∧ j ≤ 128 := fun j hj => by
  obtain ⟨i, hi, e⟩ := List.mem_filterMap.1 hj
  split at e
  · cases e; simp at hi; omega
  · cases e

theorem head_from_bytes (st : setup.Setup) (b : Slice U8) (hst : SetupOk st) :
    table.Head.from_bytes st b ⦃ r => r.map headView = headOf st b.val ∧ ∀ hd ∈ r, hd.sid = st.sid ∧ HeadOk st hd ⦄ := by
  have := usize_big
  have d := digest_val
  obtain ⟨hn4, hn128, hf, ht, hp⟩ := hst
  unfold table.Head.from_bytes
  step*
  · have hl : b.val.length ≠ 545 := by scalar_tac
    simp [headOf, hl]
  have hl : b.val.length = 545 := by scalar_tac
  rw [array_ne]
  simp only [bind_tc_ok]
  by_cases hs : a = st.sid
  · rw [if_neg (by simp [hs])]
    have hs' : Rust.nats (b.val.take 48) = Rust.nats st.sid.val := by rw [← hs, a_post, List.drop_zero]
    step*
    have i2v : i2.val = 96 := by rw [i2_post, d]
    rw [i2v] at o_post
    cases o with
    | none =>
      simp only [branch_none, bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
        spec_ok, Option.map_none] at o_post ⊢
      split at o_post
      · exact absurd o_post (by simp)
      · rename_i hx
        simp [headOf, hl, hs', hx]
    | some val =>
      simp only [Option.map_some] at o_post
      split at o_post
      · rename_i hx
        have hv : Rust.nats val.val = setOf b.val 96 := Option.some.inj o_post
        simp only [branch_some, bind_tc_ok]
        step*
        have i4v : i4.val = 112 := by rw [i4_post, i3_post, d]
        rw [i4v] at o1_post
        cases o1 with
        | none =>
          simp only [branch_none, bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
            spec_ok, Option.map_none] at o1_post ⊢
          split at o1_post
          · exact absurd o1_post (by simp)
          · rename_i hy
            simp [headOf, hl, hs', hy]
        | some val1 =>
          simp only [Option.map_some] at o1_post
          split at o1_post
          · rename_i hy
            have hv1 : Rust.nats val1.val = setOf b.val 112 := Option.some.inj o1_post
            simp only [branch_some, bind_tc_ok]
            step*
            have hmiss : Rust.nats missing.val = (List.range' 1 st.n.val).filter (fun j => j ∉ setOf b.val 96) := by
              rw [missing_post, Rust.deref_val, hv]
            have hme : missing.val = [] ↔ (List.range' 1 st.n.val).filter (fun j => j ∉ setOf b.val 96) = [] := by
              rw [← hmiss]; simp [Rust.nats]
            apply spec_bind (Pₘ := fun w : Usize => w.val = if missing.val = [] then 0 else 2 * st.f.val + 1)
            · split
              · rename_i hb; simp only [spec_ok]
                rw [if_pos (by simpa [b1_post] using hb)]; rfl
              · rename_i hb
                have hne : ¬ missing.val = [] := by simpa [b1_post] using hb
                step*
            intro wanted hw
            have hw' : wanted.val = (if (List.range' 1 st.n.val).filter (fun j => j ∉ setOf b.val 96) = [] then 0
                else 2 * st.f.val + 1) := by
              by_cases hc : missing.val = []
              · rw [hw, if_pos hc, if_pos (hme.mp hc)]
              · rw [hw, if_neg hc, if_neg (mt hme.mpr hc)]
            have hdl : (setOf b.val 96).length = val.length := by rw [← hv]; simp [Rust.nats]
            have hhl : (setOf b.val 112).length = val1.length := by rw [← hv1]; simp [Rust.nats]
            split
            · rename_i hlt
              simp only [spec_ok, Option.map_none]
              refine ⟨?_, by simp⟩
              have : ¬ st.t.val ≤ (setOf b.val 96).length := by rw [hdl]; scalar_tac
              dsimp only [headOf]
              rw [if_neg (fun h => this h.2.2.2.2.1)]
            split
            · rename_i hne
              simp only [spec_ok, Option.map_none]
              refine ⟨?_, by simp⟩
              have : ¬ (setOf b.val 112).length = (if (List.range' 1 st.n.val).filter (fun j => j ∉ setOf b.val 96) = [] then 0 else 2 * st.f.val + 1) := by
                rw [hhl, ← hw']; simpa using hne
              dsimp only [headOf]
              rw [if_neg (fun h => this h.2.2.2.2.2)]
            rename_i hge hwe
            step*
            · rw [i11_post]; unfold packedLen; scalar_tac
            have hs1 : Rust.nats s1.val = Rust.nats ((b.val.drop 128).take 369) := by
              rw [s1_post, i10_post, i9_post, i8_post, i7_post, d]; simp [List.slice]
            rw [hs1, i11_post] at o2_post
            have hcond : b.val.length = 545 ∧ Rust.nats (b.val.take 48) = Rust.nats st.sid.val ∧
                (∀ x ∈ setOf b.val 96, x ≤ st.n.val) ∧ (∀ x ∈ setOf b.val 112, x ≤ st.n.val) ∧
                st.t.val ≤ (setOf b.val 96).length ∧
                (setOf b.val 112).length = (if (List.range' 1 st.n.val).filter (fun j => j ∉ setOf b.val 96) = []
                  then 0 else 2 * st.f.val + 1) :=
              ⟨hl, hs', hx, hy, by rw [hdl]; scalar_tac, by rw [hhl, ← hw']; simpa using hwe⟩
            cases o2 with
            | none =>
              simp only [branch_none, bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
                spec_ok, Option.map_none] at o2_post ⊢
              refine ⟨?_, by simp⟩
              dsimp only [headOf]
              rw [if_pos hcond, ← o2_post, Option.map_none]
            | some val2 =>
              simp only [Option.map_some] at o2_post
              simp only [branch_some, bind_tc_ok]
              step*
              have hsm : ∀ x ∈ Rust.nats ((b.val.drop 128).take 369), x < 256 := fun x hx => by
                obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.hBounds
              obtain ⟨-, hcl, hcr⟩ := Refine.Seed.Proof.unpack12_some hsm o2_post.symm
              have hmv : Rust.nats missing.val = (List.range' 1 st.n.val).filter (fun j => j ∉ Rust.nats val.val) := by
                rw [missing_post, Rust.deref_val]
              refine ⟨?_, ?_⟩
              · dsimp only [headOf]
                rw [if_pos hcond, ← o2_post, Option.map_some, Option.map_some]
                simp only [headView, Option.some.injEq, Prod.mk.injEq]
                refine ⟨by rw [run_post, d], hv, hmiss, hv1, trivial, by rw [capsules_post, i13_post, i12_post, d]⟩
              · rintro hd hmem
                obtain rfl := Option.mem_some_iff.mp hmem
                refine ⟨rfl, ?_, ?_, hmv, ?_, ?_, ?_, ?_, ?_, ?_⟩
                · have : (Rust.nats val.val).Pairwise (· < ·) := hv ▸ Trees.setOf_rising _ _
                  simpa [Rust.nats, List.pairwise_map] using this
                · intro j hj
                  have hj' : j.val ∈ setOf b.val 96 := hv ▸ List.mem_map_of_mem (f := fun x : U16 => x.val) hj
                  exact ⟨(setOf_le _ _ _ hj').1, hx _ hj'⟩
                · have : (Rust.nats val1.val).Pairwise (· < ·) := hv1 ▸ Trees.setOf_rising _ _
                  simpa [Rust.nats, List.pairwise_map] using this
                · intro j hj
                  have hj' : j.val ∈ setOf b.val 112 := hv1 ▸ List.mem_map_of_mem (f := fun x : U16 => x.val) hj
                  exact ⟨(setOf_le _ _ _ hj').1, hy _ hj'⟩
                · show st.t.val ≤ val.val.length; scalar_tac
                · show val1.val.length = _
                  have e1 : val1.val.length = wanted.val := by simpa using hwe
                  rw [e1, hw]
                  simp only [List.length_eq_zero_iff]
                · show val2.val.length = 246
                  simpa [Rust.nats] using hcl
                · intro x hx'
                  exact hcr x.val (List.mem_map_of_mem (f := fun y : U16 => y.val) hx')
          · exact absurd o1_post (by simp)
      · exact absurd o_post (by simp)
  · rw [if_pos (by simp [hs])]
    have hs' : Rust.nats (b.val.take 48) ≠ Rust.nats st.sid.val := by
      intro e; apply hs
      apply Std.Array.ext
      rw [a_post, List.drop_zero]
      exact Refine.Seed.Proof.nats_injective e
    simp [headOf, hs']

theorem head_to_bytes (hd : table.Head) (hdl : ∀ j ∈ hd.dealers.val, 1 ≤ j.val ∧ j.val ≤ 128)
    (hhl : ∀ j ∈ hd.helpers.val, 1 ≤ j.val ∧ j.val ≤ 128) (hc : ∀ x ∈ hd.coin.val, x.val < 4096)
    (hcl : hd.coin.length ≤ 2 ^ 20) :
    table.Head.to_bytes hd ⦃ v => Rust.nats v.val = headBytes hd ⦄ := by
  have := usize_big
  have hpl : packedLen hd.coin.length ≤ 2 ^ 21 := by unfold packedLen; omega
  have l48 : ∀ a : Std.Array U8 48#usize, a.val.length = 48 := fun a => by simp
  have l16 : ∀ a : Std.Array U8 16#usize, a.val.length = 16 := fun a => by simp
  unfold table.Head.to_bytes
  step*
  · simpa [Rust.deref_val] using hdl
  · rw [out1_post, out_post, s_post, s1_post, s3_post, to_slice_val, to_slice_val, to_slice_val]
    simp only [List.length_append, l48, l16]; scalar_tac
  · simpa [Rust.deref_val] using hhl
  · rw [out2_post, out1_post, out_post, s_post, s1_post, s3_post, s5_post]
    simp only [to_slice_val, List.length_append, l48, l16]; scalar_tac
  · simpa [Rust.deref_val] using hc
  · show out3.val.length + _ ≤ _
    rw [out3_post, out2_post, out1_post, out_post, s_post, s1_post, s3_post, s5_post]
    simp only [to_slice_val, List.length_append, l48, l16, Slice.length, Rust.deref_val]
    have : packedLen hd.coin.val.length ≤ 2 ^ 21 := hpl
    scalar_tac
  · have e4 := congrArg List.length out4_post
    simp only [nats_length, List.length_append, pack12_length] at e4
    rw [e4, out3_post, out2_post, out1_post, out_post, s_post, s1_post, s3_post, s5_post, s7_post]
    simp only [to_slice_val, List.length_append, l48, l16, Slice.length, Rust.deref_val]
    have : packedLen hd.coin.val.length ≤ 2 ^ 21 := hpl
    scalar_tac
  · rw [v_post, nats_append, out4_post, out3_post, out2_post, out1_post, out_post, s_post, s1_post, s3_post, s5_post,
      s7_post]
    simp only [to_slice_val, nats_append, a_post, a1_post, Rust.deref_val, headBytes, List.append_assoc]

theorem seg {x y z : List ℕ} {k m : ℕ} (hx : x.length = k) (hy : y.length = m) : ((x ++ (y ++ z)).drop k).take m = y := by
  rw [List.drop_left' hx, List.take_left' hy]

theorem head_round_trip (st : setup.Setup) (hd : table.Head) (b : List U8) (hst : SetupOk st) (hh : HeadOk st hd)
    (hsid : hd.sid = st.sid) (hb : Rust.nats b = headBytes hd) : headOf st b = some (headView hd) := by
  obtain ⟨hn4, hn128, hf, ht, hp⟩ := hst
  obtain ⟨hdr, hdw, hmis, hhr, hhw, htl, hhl, hcl, hcr⟩ := hh
  have l48 : ∀ a : Std.Array U8 48#usize, (Rust.nats a.val).length = 48 := fun a => by simp [Rust.nats]
  have lD := Trees.setBytes_length (Rust.nats hd.dealers.val)
  have lH := Trees.setBytes_length (Rust.nats hd.helpers.val)
  have lC : (pack12 (Rust.nats hd.coin.val)).length = 369 := by
    rw [Refine.Seed.Proof.pack12_length]; simp [Rust.nats, hcl, packedLen]
  have hlen : b.length = 545 := by
    have := congrArg List.length hb
    simp only [Rust.nats, List.length_map] at this
    rw [this]; simp only [headBytes, List.length_append, lD, lH, lC]; simp [Rust.nats]
  have hsl : ∀ k m, Rust.nats ((b.drop k).take m) = ((headBytes hd).drop k).take m := fun k m => by
    rw [← hb]; simp [Rust.nats, List.map_take, List.map_drop]
  have hnb : ∀ k m, ((Rust.nats b).drop k).take m = Rust.nats ((b.drop k).take m) := fun k m => by
    simp [Rust.nats, List.map_take, List.map_drop]
  have e0 : headBytes hd = Rust.nats hd.sid.val ++ (Rust.nats hd.run.val ++ (setBytes (Rust.nats hd.dealers.val) ++
      (setBytes (Rust.nats hd.helpers.val) ++ (pack12 (Rust.nats hd.coin.val) ++ Rust.nats hd.capsules.val)))) := by
    simp [headBytes]
  have sSid : Rust.nats (b.take 48) = Rust.nats hd.sid.val := by
    have := hsl 0 48; simp only [List.drop_zero] at this; rw [this, e0, List.take_left' (l48 _)]
  have sRun : Rust.nats ((b.drop 48).take 48) = Rust.nats hd.run.val := by
    rw [hsl, e0]; exact seg (l48 _) (l48 _)
  have sD : ((Rust.nats b).drop 96).take 16 = setBytes (Rust.nats hd.dealers.val) := by
    rw [hnb, hsl, e0, ← List.append_assoc]; exact seg (by simp [l48]) lD
  have sH : ((Rust.nats b).drop 112).take 16 = setBytes (Rust.nats hd.helpers.val) := by
    rw [hnb, hsl, e0, ← List.append_assoc, ← List.append_assoc]; exact seg (by simp [l48, lD]) lH
  have sC : Rust.nats ((b.drop 128).take 369) = pack12 (Rust.nats hd.coin.val) := by
    rw [hsl, e0, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]; exact seg (by simp [l48, lD, lH]) lC
  have sK : Rust.nats ((b.drop 497).take 48) = Rust.nats hd.capsules.val := by
    rw [hsl, e0, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc, ← List.append_assoc]
    have := seg (x := Rust.nats hd.sid.val ++ Rust.nats hd.run.val ++ setBytes (Rust.nats hd.dealers.val) ++
      setBytes (Rust.nats hd.helpers.val) ++ pack12 (Rust.nats hd.coin.val)) (y := Rust.nats hd.capsules.val) (z := []) (k := 497) (m := 48)
      (by simp [l48, lD, lH, lC]) (l48 _)
    simpa using this
  have hD : setOf b 96 = Rust.nats hd.dealers.val := by
    refine (Proof.sets_match.2 _ b 96 ?_ ?_ sD)
    · simpa [Rust.nats, List.pairwise_map] using hdr
    · intro j hj; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj; have := hdw x hx; omega
  have hH : setOf b 112 = Rust.nats hd.helpers.val := by
    refine (Proof.sets_match.2 _ b 112 ?_ ?_ sH)
    · simpa [Rust.nats, List.pairwise_map] using hhr
    · intro j hj; obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj; have := hhw x hx; omega
  have hU : unpack12 (Rust.nats ((b.drop 128).take 369)) 246 = some (Rust.nats hd.coin.val) := by
    rw [sC]
    have := Refine.Seed.Proof.unpack12_pack12 (Rust.nats hd.coin.val) (fun x hx => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact hcr y hy)
    simpa [Rust.nats, hcl] using this
  have hmE : hd.missing.length = 0 ↔ (List.range' 1 st.n.val).filter (fun j => j ∉ Rust.nats hd.dealers.val) = [] := by
    rw [← hmis]; simp [Rust.nats]
  dsimp only [headOf]
  rw [hD, hH, if_pos, hU, Option.map_some]
  · simp only [headView, Option.some.injEq, Prod.mk.injEq]
    exact ⟨sRun, trivial, hmis.symm, trivial, trivial, sK⟩
  · refine ⟨hlen, by rw [sSid, hsid], ?_, ?_, ?_, ?_⟩
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hdw y hy).2
    · intro x hx; obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx; exact (hhw y hy).2
    · simpa [Rust.nats] using htl
    · have : (Rust.nats hd.helpers.val).length = hd.helpers.length := by simp [Rust.nats]
      rw [this, hhl]
      by_cases hc : hd.missing.length = 0
      · rw [if_pos hc, if_pos (hmE.mp hc)]
      · rw [if_neg hc, if_neg (mt hmE.mpr hc)]

theorem row_places_spec : RowPlaces := by
  intro t st view hp
  unfold table.Table.place_of
  apply spec_bind (row_spec st.plan view hp)
  intro o ho
  cases o with
  | none =>
    simp only [Option.map_none] at ho
    rw [← ho]
    simp [branch_none, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual]
  | some u =>
    simp only [Option.map_some] at ho
    rw [← ho]
    have hu1 : 1 ≤ u.val := ((Proof.layout st.plan hp).1 view.val u.val ho.symm).1
    simp only [branch_some, bind_tc_ok, Option.bind_some]
    split
    · step*
      rw [if_pos (by scalar_tac)]
      simp [i1_post]
    · simp only [spec_ok, Option.map_none]
      rw [if_neg (by scalar_tac)]

theorem dig_iff {a b : Std.Array U8 48#usize} : dig a = dig b ↔ a = b := Log.Proof.dig_inj

/-- The digest of a well-formed head. -/
theorem head_id_of [varve.Ext] {H : Digests} (hH : DigestsAre H) {st : setup.Setup} {hd : table.Head} (hst : SetupOk st)
    (hh : HeadOk st hd) : ∃ d, table.head_id hd = .ok d ∧ dig d = H.root (headBytes hd) 0 := by
  obtain ⟨-, hdw, -, -, hhw, -, -, hcl, hcr⟩ := hh
  obtain ⟨v, hv, e⟩ := spec_imp_exists (head_to_bytes hd
    (fun j hj => ⟨(hdw j hj).1, (hdw j hj).2.trans hst.2.1⟩) (fun j hj => ⟨(hhw j hj).1, (hhw j hj).2.trans hst.2.1⟩)
    (fun x hx => (hcr x hx).trans (by norm_num)) (by omega))
  exact e ▸ spec_imp_exists (head_id_spec hH hd v hv)

theorem row_from_path [varve.Ext] (H : Digests) (hH : DigestsAre H) (st : setup.Setup) (root : Std.Array U8 48#usize)
    (hd : table.Head) (u : Usize) (leaf : Slice U8) (path : Slice (Std.Array U8 48#usize)) (hst : SetupOk st)
    (hh : HeadOk st hd) :
    table.Row.from_path st root hd u leaf path ⦃ r => r.map (fun rw => (rw.u.val, Rust.nats rw.values.val)) =
      (rowOf H st (dig root) hd u.val leaf.val (path.val.map dig)).map (u.val, ·) ∧ ∀ rw ∈ r, OfHead st hd rw ⦄ := by
  have := usize_big
  obtain ⟨d, ed, -⟩ := head_id_of hH hst hh
  have hs : Sized st hd := Proof.rows_mean.2 st hd hst hh
  have hp := hs.1
  have hr : rowsOf st.plan ≤ 2 ^ 21 := by have ⟨_, _, _, _⟩ := hp; unfold rowsOf; omega
  unfold table.Row.from_path
  split
  · simp only [spec_ok, Option.map_none]
    refine ⟨?_, nofun⟩
    unfold rowOf; rw [if_neg (by scalar_tac)]; rfl
  step as ⟨i, hi⟩
  split
  · simp only [spec_ok, Option.map_none]
    refine ⟨?_, nofun⟩
    unfold rowOf; rw [if_neg (by scalar_tac)]; rfl
  rw [array_ne]; simp only [bind_tc_ok]
  split
  · rename_i hne
    simp only [spec_ok, Option.map_none]
    refine ⟨?_, nofun⟩
    unfold rowOf; rw [if_neg (by simp at hne; tauto)]; rfl
  rename_i hu1 hu2 hsid
  have hsid' : hd.sid = st.sid := by simpa using hsid
  apply spec_bind (leaf_len_spec st hd u hs)
  intro l hl
  have hll := leafLen_le hs u.val
  apply spec_bind (unpack_spec leaf l (by rw [hl]; unfold packedLen; scalar_tac))
  intro o ho
  have hcond : 1 ≤ u.val ∧ u.val ≤ rowsOf st.plan ∧ hd.sid = st.sid := ⟨by scalar_tac, by scalar_tac, hsid'⟩
  cases o with
  | none =>
    simp only [branch_none, bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
      spec_ok, Option.map_none] at ho ⊢
    refine ⟨?_, nofun⟩
    unfold rowOf; rw [if_pos hcond, hl] at *; rw [← ho]; rfl
  | some vs =>
    simp only [Option.map_some] at ho
    simp only [branch_some, bind_tc_ok]
    have hsm : ∀ x ∈ Rust.nats leaf.val, x < 256 := fun x hx => by
      obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.hBounds
    rw [hl] at ho
    obtain ⟨hpk, hvl, hvr⟩ := Refine.Seed.Proof.unpack12_some hsm ho.symm
    have hvl' : vs.length = leafLen st hd u.val := by simpa [Rust.nats] using hvl
    apply spec_bind (row_new_spec st hd u vs d hs ed)
    intro o1 ho1
    rw [if_pos ⟨by scalar_tac, by scalar_tac, hvl'⟩] at ho1
    subst ho1
    simp only [branch_some, bind_tc_ok]
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    have hpkb : Packable { u := u, values := vs, head := d } := ⟨fun x hx => hvr x.val (List.mem_map_of_mem (f := fun y : U16 => y.val) hx),
      by show packedLen vs.val.length ≤ _; rw [show vs.val.length = vs.length from rfl, hvl']; unfold packedLen; scalar_tac⟩
    apply spec_bind (digest_spec hH _ hd.run hpkb)
    intro a ha
    apply spec_bind (climb_spec hH i2 i3 a path (by rw [hi2]; omega) (by rw [hi3]; omega))
    intro o2 ho2
    rw [hi2, hi3, ha] at ho2
    cases o2 with
    | none =>
      simp only [branch_none, bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
        spec_ok, Option.map_none] at ho2 ⊢
      refine ⟨?_, nofun⟩
      unfold rowOf; rw [if_pos hcond, ← ho, Option.bind_some]
      simp only [leafOf] at ho2
      rw [← ho2]; rfl
    | some top =>
      simp only [Option.map_some, leafOf] at ho2
      simp only [branch_some, bind_tc_ok]
      obtain ⟨hdr, hdw, -, hhr, hhw, -, -, hcl, hcr⟩ := hh
      obtain ⟨v, hv, hvb⟩ := spec_imp_exists (head_to_bytes hd
        (fun j hj => ⟨(hdw j hj).1, (hdw j hj).2.trans hst.2.1⟩) (fun j hj => ⟨(hhw j hj).1, (hhw j hj).2.trans hst.2.1⟩)
        (fun x hx => (hcr x hx).trans (by norm_num)) (by rw [show hd.coin.length = hd.coin.val.length from rfl] at hcl ⊢; omega))
      apply spec_bind (table_root_spec hH hd top v hv)
      intro a1 ha1
      rw [hvb] at ha1
      rw [array_eq]; simp only [bind_tc_ok]
      unfold rowOf; rw [if_pos hcond, ← ho, Option.bind_some, ← ho2, Option.bind_some]
      by_cases he : a1 = root
      · rw [if_pos (by simpa using he)]
        rw [if_pos (by rw [← ha1, he])]
        simp [OfHead, hsid', ed]
      · rw [if_neg (by simpa using he)]
        rw [if_neg (by rw [← ha1]; exact fun e => he (dig_iff.mp e))]
        simp

theorem ite_some {α : Type} {c : Prop} [Decidable c] {x : Option α} {y : α} (h : (if c then x else none) = some y) :
    c ∧ x = some y := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact ⟨hc, h⟩
  · rw [if_neg hc] at h; cases h

theorem drop_split (L : List ℕ) (a b : ℕ) : L.drop a = (L.drop a).take b ++ L.drop (a + b) := by
  rw [← List.drop_drop, List.take_append_drop]

theorem split545 (L : List ℕ) (h : L.length = 545) :
    L = L.take 48 ++ (L.drop 48).take 48 ++ (L.drop 96).take 16 ++ (L.drop 112).take 16 ++ (L.drop 128).take 369 ++
      (L.drop 497).take 48 := by
  have e5 : (L.drop 497).take 48 = L.drop 497 := List.take_of_length_le (by simp [h])
  conv_lhs => rw [← List.take_append_drop 48 L, drop_split L 48 48, drop_split L 96 16, drop_split L 112 16,
    drop_split L 128 369, ← e5]
  simp only [List.append_assoc]

theorem headOf_bytes (st : setup.Setup) (b : List U8) (hd : table.Head) (h : headOf st b = some (headView hd))
    (hsid : hd.sid = st.sid) : Rust.nats b = headBytes hd := by
  dsimp only [headOf] at h
  obtain ⟨⟨hl, hs, -, -, -, -⟩, h⟩ := ite_some h
  obtain ⟨cv, hcv, e⟩ := Option.map_eq_some_iff.mp h
  simp only [headView, Prod.mk.injEq] at e
  obtain ⟨eRun, eD, -, eH, eC, eK⟩ := e
  have hsm : ∀ x ∈ Rust.nats ((b.drop 128).take 369), x < 256 := fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.hBounds
  obtain ⟨hpk, -, -⟩ := Refine.Seed.Proof.unpack12_some hsm hcv
  have hnb : ∀ k m, Rust.nats ((b.drop k).take m) = ((Rust.nats b).drop k).take m := fun k m => by
    simp [Rust.nats, List.map_take, List.map_drop]
  have hlen : (Rust.nats b).length = 545 := by simp [Rust.nats, hl]
  rw [split545 _ hlen]
  have sD := (Proof.sets_match.1 b 96).2.2 (by rw [hl]; omega)
  have sH := (Proof.sets_match.1 b 112).2.2 (by rw [hl]; omega)
  unfold headBytes
  rw [hsid, ← hs, ← eRun, ← eD, ← eH, ← eC, ← eK, sD, sH, hpk]
  simp [Rust.nats, List.map_take, List.map_drop]

theorem dig_of_take (a : Std.Array U8 48#usize) (l : List U8) (h : Rust.nats a.val = Rust.nats (l.take 48))
    (hl : 48 ≤ l.length) : dig a = fun i => Rust.byte (l.getD i.val 0#u8) := by
  have e : a.val = l.take 48 := Refine.Seed.Proof.nats_injective h
  funext i
  simp only [dig, e]
  congr 1
  have hi := i.isLt
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hi, List.getD_eq_getElem?_getD]
  rfl

theorem headOf_digs (st : setup.Setup) (b : List U8) (hd : table.Head) (h : headOf st b = some (headView hd)) :
    b.length = 545 ∧ Rust.nats ((b.drop 48).take 48) = Rust.nats hd.run.val ∧
      Rust.nats ((b.drop 497).take 48) = Rust.nats hd.capsules.val := by
  dsimp only [headOf] at h
  obtain ⟨⟨hl, -⟩, h⟩ := ite_some h
  obtain ⟨cv, -, e⟩ := Option.map_eq_some_iff.mp h
  simp only [headView, Prod.mk.injEq] at e
  exact ⟨hl, e.1, e.2.2.2.2.2⟩

theorem table_from_bytes [varve.Ext] (H : Digests) (hH : DigestsAre H) (st : setup.Setup) (root : Std.Array U8 48#usize)
    (b : Slice U8) (hst : SetupOk st) (hbl : 2 * b.length ≤ Usize.max) :
    table.Table.from_bytes st root b ⦃ r => r.map (fun t => (headView t.head, Rust.nats t.capsules.val,
      t.rows.val.map fun rw => Rust.nats rw.values.val)) = tableOf H st (dig root) b.val ∧
      ∀ t ∈ r, (t.head.sid = st.sid ∧ ∀ rw ∈ t.rows.val, dig rw.head = H.root (headBytes t.head) 0) ∧
        t.rows.val.map (·.u.val) = List.range' 1 (rowsOf st.plan) ∧
        t.tree.val.map dig = nodesOf H.node (t.rows.val.map (leafOf H (dig t.head.run))) ⦄ := by
  have := usize_big
  have d := digest_val
  unfold table.Table.from_bytes
  apply spec_bind head_len_spec
  intro i1 hi1
  split
  · rename_i hlt
    simp only [spec_ok, Option.map_none]
    refine ⟨?_, by simp⟩
    unfold tableOf
    have : headOf st (b.val.take 545) = none := by
      dsimp only [headOf]; rw [if_neg]; rintro ⟨h, -⟩; simp at h; scalar_tac
    rw [this]; rfl
  apply spec_bind head_len_spec
  intro i2 hi2
  step as ⟨s, hs⟩
  apply spec_bind (head_from_bytes st s hst)
  rintro o ⟨ho, hok⟩
  have hsv : s.val = b.val.take 545 := by rw [hs]; simp [hi2]
  rw [hsv] at ho
  cases o with
  | none =>
    simp only [branch_none, bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
      spec_ok, Option.map_none] at ho ⊢
    refine ⟨?_, by simp⟩
    unfold tableOf; rw [← ho]; rfl
  | some hd =>
    simp only [Option.map_some] at ho
    obtain ⟨hsid, hh⟩ := hok hd rfl
    simp only [branch_some, bind_tc_ok]
    have hbytes : Rust.nats (b.val.take 545) = headBytes hd := headOf_bytes st _ hd ho.symm hsid
    have hsz : Sized st hd := Proof.rows_mean.2 st hd hst hh
    have hmL : hd.missing.length ≤ 128 := hsz.2.2.2.1
    have hhL : hd.helpers.length ≤ 128 := hsz.2.2.2.2
    have hcap : wire.CAPSULE.val = 1568 := by unfold wire.CAPSULE; rfl
    have hlen545 : 545 ≤ b.val.length := by scalar_tac
    unfold tableOf
    rw [← ho, Option.bind_some]
    simp only [headView, Rust.nats_length]
    have e1 : hd.missing.len.val = hd.missing.length := by simp [alloc.vec.Vec.len]
    have e2 : hd.helpers.len.val = hd.helpers.length := by simp [alloc.vec.Vec.len]
    step as ⟨i4, hi4⟩
    step as ⟨i6, hi6⟩
    · rw [hi4, hcap, e1, e2]
      have : 1568 * hd.missing.length * hd.helpers.length ≤ 1568 * 128 * 128 := by
        apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hmL) hhL
      omega
    apply spec_bind head_len_spec
    intro i7 hi7
    have hbig : 1568 * hd.missing.length * hd.helpers.length ≤ 1568 * 128 * 128 :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hmL) hhL
    step as ⟨at', hat⟩
    have hatv : at'.val = 545 + 1568 * hd.missing.length * hd.helpers.length := by
      rw [hat, hi7, hi6, hi4, hcap, e1, e2]
    obtain ⟨-, hRun, hCap⟩ := headOf_digs st _ hd ho.symm
    have hRun' : dig hd.run = fun i => Rust.byte ((b.val.drop 48).getD i.val 0#u8) := by
      apply dig_of_take _ _ _ (by simp; omega)
      rw [← hRun]; congr 1; rw [List.drop_take]; simp [List.take_take]
    have hCap' : dig hd.capsules = fun i => Rust.byte ((b.val.drop 497).getD i.val 0#u8) := by
      apply dig_of_take _ _ _ (by simp; omega)
      rw [← hCap]; congr 1; rw [List.drop_take]; simp [List.take_take]
    split
    · rename_i hlt
      simp only [spec_ok, Option.map_none]
      refine ⟨?_, by simp⟩
      rw [if_neg (by rintro ⟨h1, -⟩; scalar_tac)]
    rename_i hge
    apply spec_bind head_len_spec
    intro i9 hi9
    step as ⟨s1, hs1⟩
    have hs1v : Rust.nats s1.val = Rust.nats ((b.val.drop 545).take (545 + 1568 * hd.missing.length * hd.helpers.length - 545)) := by
      rw [hs1, hi9, hatv]; simp [List.slice, Rust.nats, List.map_take, List.map_drop]
    apply spec_bind (((Proof.rows).2.2.2.2.2 H hH).2.1 s1)
    intro a ha
    rw [hs1v] at ha
    rw [array_ne]; simp only [bind_tc_ok]
    have hlf : (fun u => 21 * hd.dealers.val.length + padLen st.plan u * (hd.dealers.val.length - st.t.val) +
        (padLen st.plan u + 21) * hd.missing.val.length * hd.helpers.val.length) = leafLen st hd := by
      funext u; simp [leafLen, ownLen]
    by_cases hac : a = hd.capsules
    · rw [if_neg (by simpa using hac)]
      have hcapc : H.capsules (Rust.nats ((b.val.drop 545).take (545 + 1568 * hd.missing.length * hd.helpers.length - 545))) =
          fun i => Rust.byte ((b.val.drop 497).getD i.val 0#u8) := by rw [← ha, hac, hCap']
      rw [if_pos ⟨by scalar_tac, hcapc⟩, hlf]
      have hatl : at'.val ≤ b.length := by scalar_tac
      obtain ⟨d0, ed, ed'⟩ := head_id_of hH hst hh
      apply spec_bind (rows_of_spec st hd b at' d0 hsz ed hbl hatl)
      rintro o1 ⟨hrok, ho1⟩
      rw [hatv] at ho1
      have hsm : ∀ x ∈ Rust.nats b.val, x < 256 := fun x hx => by
        obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx; exact y.hBounds
      cases o1 with
      | none =>
        simp only [branch_none, bind_tc_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual,
          spec_ok, Option.map_none] at ho1 ⊢
        refine ⟨?_, by simp⟩
        rw [← ho1]; rfl
      | some val1 =>
        obtain ⟨rows, en⟩ := val1
        simp only [Option.map_some] at ho1
        simp only [branch_some, bind_tc_ok]
        have hiff := (Trees.rowsFrom_iff (leafLen st hd) (Rust.nats b.val) hsm (rowsOf st.plan) 1
          (545 + 1568 * hd.missing.length * hd.helpers.length) _ en.val (by simp [Rust.nats]; scalar_tac)).1 ho1.symm
        obtain ⟨hus, -, -, -, -⟩ := hiff
        have hrl : rows.length = rowsOf st.plan := by
          have := congrArg List.length hus; simpa using this
        have hpk : ∀ rw ∈ rows.val, Packable rw := fun rw hrw => by
          obtain ⟨-, -, hred, hl⟩ := (hrok _ rfl rw hrw).1
          refine ⟨hred, ?_⟩
          rw [hl, show rw.u.val = rw.u.val from rfl]
          have := leafLen_le hsz rw.u.val
          have hll : leafLen st hd rw.u.val = 21 * hd.dealers.length + padLen st.plan rw.u.val * (hd.dealers.length - st.t.val) +
            (padLen st.plan rw.u.val + 21) * hd.missing.length * hd.helpers.length := by simp [leafLen, ownLen]
          rw [← hll]; unfold packedLen; scalar_tac
        have hrr : rowsOf st.plan ≤ 2 ^ 21 := by have ⟨_, _, _, _⟩ := hsz.1; unfold rowsOf; omega
        apply spec_bind head_len_spec
        intro i10 hi10
        step as ⟨s2, hs2⟩
        step as ⟨v, hv⟩
        apply spec_bind (table_new_spec hH hd v rows (by omega) hpk)
        rintro t ⟨hth, htc, htr, htt⟩
        have hleaves : (List.map (fun r : ℕ × List ℕ => H.leaf (fun i => Rust.byte ((b.val.drop 48).getD i.val 0#u8)) (r.1 % 2 ^ 32)
            (pack12 r.2)) (rows.val.map fun rw => (rw.u.val, Rust.nats rw.values.val))) =
            rows.val.map (leafOf H (dig hd.run)) := by
          rw [hRun']; simp [leafOf, List.map_map, Function.comp_def]
        have hcapv : Rust.nats v.val = Rust.nats ((b.val.drop 545).take (545 + 1568 * hd.missing.length * hd.helpers.length - 545)) := by
          rw [hv, hs2, hi10, hatv]; simp [List.slice, Rust.nats, List.map_take, List.map_drop]
        have htl : 2 ≤ t.tree.length := by
          have e := congrArg List.length htt
          simp only [List.length_map, nodesOf, List.length_range] at e
          have := widthOf_pos rows.val.length
          show 2 ≤ t.tree.val.length
          rw [e]; omega
        rw [← ho1, Option.bind_some]
        split
        · rename_i hen
          obtain ⟨hdr, hdw, -, hhr, hhw, -, -, hcl, hcr⟩ := hh
          obtain ⟨w, hw, hwb⟩ := spec_imp_exists (head_to_bytes hd
            (fun j hj => ⟨(hdw j hj).1, (hdw j hj).2.trans hst.2.1⟩) (fun j hj => ⟨(hhw j hj).1, (hhw j hj).2.trans hst.2.1⟩)
            (fun x hx => (hcr x hx).trans (by norm_num)) (by rw [show hd.coin.length = hd.coin.val.length from rfl] at hcl ⊢; omega))
          apply spec_bind (root_spec hH t w htl (by rw [hth]; exact hw))
          intro a1 ha1
          rw [array_eq]; simp only [bind_tc_ok]
          rw [htt, hwb, ← hbytes, ← hleaves] at ha1
          have hen' : en.val = b.val.length := by scalar_tac
          by_cases hr : a1 = root
          · rw [if_pos (by simpa using hr)]
            simp only [spec_ok, Option.map_some]
            rw [if_pos ⟨hen', by rw [← ha1, hr]⟩]
            refine ⟨?_, ?_⟩
            · rw [hth, htc, htr, hcapv]; simp [List.map_map, Function.comp_def]
            · rintro t' ht'
              obtain rfl := Option.mem_some_iff.mp ht'
              refine ⟨by rw [hth, hsid], fun rw hrw => by rw [hth, (hrok _ rfl rw (htr ▸ hrw)).2, ed'], by rw [htr]; simpa [List.map_map, Function.comp_def] using hus, by rw [htt, hth, htr]⟩
          · rw [if_neg (by simpa using hr)]
            simp only [spec_ok, Option.map_none]
            refine ⟨?_, by simp⟩
            rw [if_neg]
            rintro ⟨-, h⟩; apply hr; rw [← dig_iff, ha1, h]
        · rename_i hne
          simp only [spec_ok, Option.map_none]
          refine ⟨?_, by simp⟩
          rw [if_neg]
          rintro ⟨h, -⟩; apply hne; scalar_tac
    · rw [if_pos (by simpa using hac)]
      simp only [spec_ok, Option.map_none]
      refine ⟨?_, by simp⟩
      rw [if_neg]
      rintro ⟨-, h2⟩; apply hac; rw [← dig_iff, ha, h2, hCap']

theorem key_zero : key (Std.Array.repeat 32#usize 0#u8) = 0 := by
  funext i; fin_cases i <;> rfl

theorem capsule_keys_spec [varve.Ext] (K : Kems) (hK : KemsAre K) (dk caps : Slice U8) (first count : Usize)
    (hf : 1568 * (first.val + count.val) ≤ caps.length) (hc : first.val + count.val ≤ 2 ^ 20) :
    table.capsule_keys dk caps first count ⦃ r => r.val.map (fun z => key z.val) =
      (List.range' first.val count.val).map fun h =>
        (K.decaps (Rust.nats dk.val) (Rust.nats ((caps.val.drop (1568 * h)).take 1568))).getD 0 ⦄ := by
  have := usize_big
  have hcap : wire.CAPSULE.val = 1568 := by unfold wire.CAPSULE; rfl
  unfold table.capsule_keys table.capsule_keys_loop
  step as ⟨e, he⟩
  refine range_loop _ (first.val + count.val) (fun k (keys : alloc.vec.Vec (zeroize.Zeroizing (Std.Array U8 32#usize))) =>
      first.val ≤ k ∧ keys.val.map (fun z => key z.val) = (List.range' first.val (k - first.val)).map fun h =>
        (K.decaps (Rust.nats dk.val) (Rust.nats ((caps.val.drop (1568 * h)).take 1568))).getD 0)
    _ _ _ (by simp [he]) (by simp) (by simp [alloc.vec.Vec.new]) ?_ ?_
  · rintro i it it' keys hi enx ⟨hi1, hI⟩
    unfold table.capsule_keys_loop.body
    simp only [enx, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    step as ⟨a2, ha2⟩
    step as ⟨s, hs⟩
    apply spec_bind (hK.2.2 dk s)
    intro o ho
    have hd2 : a2.val - a.val = 1568 := by rw [ha2, ha1, ha, hcap]; ring_nf; omega
    have hsv : Rust.nats s.val = Rust.nats ((caps.val.drop (1568 * i.val)).take 1568) := by
      rw [hs, List.slice, hd2, ha, hcap]
    rw [hsv] at ho
    have hr : i.val + 1 - first.val = (i.val - first.val) + 1 := by omega
    have hr2 : first.val + (i.val - first.val) = i.val := by omega
    have hkl : keys.val.length = i.val - first.val := by have := congrArg List.length hI; simpa using this
    cases o with
    | none =>
      simp only [Option.map_none] at ho
      step*
      refine ⟨keys1, rfl, by omega, ?_⟩
      rw [keys1_post, List.map_append, hI, hr, List.range'_concat, List.map_append]
      simp only [List.map_cons, List.map_nil, Nat.mul_one, Nat.one_mul, hr2, List.append_cancel_left_eq, List.cons.injEq, and_true]
      rw [← ho]; simp [z_post, key_zero]
    | some k =>
      simp only [Option.map_some] at ho
      step*
      refine ⟨keys1, rfl, by omega, ?_⟩
      rw [keys1_post, List.map_append, hI, hr, List.range'_concat, List.map_append]
      simp only [List.map_cons, List.map_nil, Nat.mul_one, Nat.one_mul, hr2, List.append_cancel_left_eq, List.cons.injEq, and_true]
      rw [← ho]; simp
  · rintro it keys enx ⟨h1, hI⟩
    unfold table.capsule_keys_loop.body
    simp only [enx, bind_tc_ok, spec_ok]
    refine ⟨keys, rfl, ?_⟩
    rw [hI, Nat.add_sub_cancel_left]

theorem kem_seed_spec [varve.Ext] (K : Kems) (hK : KemsAre K) (me : setup.Identity) :
    setup.Identity.kem_seed me ⦃ z => Rust.nats z.val.val = K.kemSeed (Rust.nats me.secret.val) ⦄ := by
  unfold setup.Identity.kem_seed
  apply spec_bind (hK.1 me.secret)
  intro k hk
  step*

theorem voter_new [varve.Ext] (H : Digests) (K : Kems) (hH : DigestsAre H) (hK : KemsAre K) (me : setup.Identity)
    (j : U16) (hd : table.Head) (c : Slice U8) (hm : hd.missing.length ≤ 128) (hh : hd.helpers.length ≤ 128) :
    table.Voter.new me j hd c ⦃ r => r.map (fun v => (v.j, key v.secret.val, v.keys.val.map fun z => key z.val)) =
      (if c.length = 1568 * hd.missing.length * hd.helpers.length ∧ H.capsules (Rust.nats c.val) = dig hd.capsules then
        some (j, key me.own, match hd.missing.val.idxOf? j with
          | some a => (List.range hd.helpers.length).map fun h =>
              (K.decaps (K.expanded (K.kemSeed (Rust.nats me.secret.val)))
                (Rust.nats ((c.val.drop (1568 * (a * hd.helpers.length + h))).take 1568))).getD 0
          | none => [])
      else none) ∧ ∀ v ∈ r, v.sid = hd.sid ∧ v.run = hd.run ⦄ := by
  have := usize_big
  have hcap : wire.CAPSULE.val = 1568 := by unfold wire.CAPSULE; rfl
  have e1 : hd.missing.len.val = hd.missing.length := by simp [alloc.vec.Vec.len]
  have e2 : hd.helpers.len.val = hd.helpers.length := by simp [alloc.vec.Vec.len]
  unfold table.Voter.new
  have hb : 1568 * hd.missing.length * hd.helpers.length ≤ 1568 * 128 * 128 :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) hh
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hi3v : i3.val = 1568 * hd.missing.length * hd.helpers.length := by rw [hi3, hi2, hcap, e1, e2]
  split
  · rename_i hlen
    have hcl : c.length = 1568 * hd.missing.length * hd.helpers.length := by rw [← hi3v]; scalar_tac
    apply spec_bind (((Proof.rows).2.2.2.2.2 H hH).2.1 c)
    intro a ha
    rw [array_ne]; simp only [bind_tc_ok]
    by_cases hac : a = hd.capsules
    · rw [if_neg (by simpa using hac)]
      rw [if_pos ⟨hcl, by rw [← ha, hac]⟩]
      apply spec_bind (Trees.place_spec hd.missing.deref j)
      intro o ho
      rw [Rust.deref_val] at ho
      cases o with
      | none =>
        simp only [Option.map_none] at ho
        simp only [bind_tc_ok]
        step*
        simp [← ho, z_post, alloc.vec.Vec.new]
      | some at' =>
        simp only [Option.map_some] at ho
        have hat : at'.val < hd.missing.length := by
          have := List.idxOf?_eq_some_iff.mp ho.symm
          simpa using this.1
        apply spec_bind (Pₘ := fun (keys : alloc.vec.Vec (zeroize.Zeroizing (Std.Array U8 32#usize))) =>
          keys.val.map (fun z => key z.val) = (List.range' (at'.val * hd.helpers.length) hd.helpers.length).map fun h =>
            (K.decaps (K.expanded (K.kemSeed (Rust.nats me.secret.val))) (Rust.nats ((c.val.drop (1568 * h)).take 1568))).getD 0)
        · apply spec_bind (kem_seed_spec K hK me)
          intro z hz
          step as ⟨a1, ha1⟩
          apply spec_bind (hK.2.1 a1)
          intro z1 hz1
          step as ⟨v, hv⟩
          have : at'.val * hd.helpers.length ≤ 128 * 128 := Nat.mul_le_mul (by omega) hh
          step as ⟨i4, hi4⟩
          have hmul : (at'.val + 1) * hd.helpers.length ≤ hd.missing.length * hd.helpers.length :=
            Nat.mul_le_mul_right _ hat
          refine spec_mono (capsule_keys_spec K hK v.deref c i4 hd.helpers.len ?_ ?_) fun r hr => ?_
          · rw [hi4, e2, hcl]; nlinarith
          · rw [hi4, e2]; nlinarith
          rw [hr, hi4, e2, Rust.deref_val]
          have : Rust.nats v.val = K.expanded (K.kemSeed (Rust.nats me.secret.val)) := by
            rw [hv, hz1, ha1, hz]
          rw [this]
        intro keys hkeys
        step*
        refine ⟨?_, by rintro _ ⟨rfl⟩; exact ⟨rfl, rfl⟩⟩
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, z_post, ← ho, hkeys, true_and]
        rw [List.range'_eq_map_range, List.map_map]
        rfl
    · rw [if_pos (by simpa using hac)]
      simp only [spec_ok, Option.map_none]
      refine ⟨?_, nofun⟩
      rw [if_neg]
      rintro ⟨-, h⟩; apply hac; rw [← Log.Proof.dig_inj, ha, h]
  · rename_i hne
    simp only [spec_ok, Option.map_none]
    refine ⟨?_, nofun⟩
    rw [if_neg]
    rintro ⟨h, -⟩; apply hne; scalar_tac

theorem padded_spec (st : setup.Setup) (b : Slice U8) (hst : SetupOk st) (hb : b.length ≤ 2 ^ 20) :
    table.padded st b ⦃ r => Rust.nats r.val = Rust.nats b.val ++ List.replicate (16 + 32 * (st.f.val + 1) - b.length) 0 ⦄ := by
  have := usize_big
  have hkey : wire.KEY.val = 32 := by unfold wire.KEY; rfl
  obtain ⟨hn4, hn128, hf, ht, hp⟩ := hst
  have hfl : st.f.val ≤ 43 := by omega
  have hbl : b.length = b.val.length := rfl
  generalize hL : 16 + 32 * (st.f.val + 1) = L
  unfold table.padded table.padded_loop
  step as ⟨j0, hj0⟩
  step as ⟨j1, hj1⟩
  step as ⟨j2, hj2⟩
  refine spec_bind (extend_spec _ b (by simp [alloc.vec.Vec.with_capacity])) fun out hout => ?_
  replace hout : out.val = b.val := by simpa [alloc.vec.Vec.with_capacity] using hout
  refine loop.spec_decr_nat (fun o : alloc.vec.Vec U8 => L - o.val.length)
    (fun o => b.val.length ≤ o.val.length ∧ o.val.length ≤ max b.val.length L ∧
      o.val = b.val ++ List.replicate (o.val.length - b.val.length) 0#u8) _ _ _ ?_
    ⟨by rw [hout], by rw [hout]; omega, by rw [hout]; simp⟩
  rintro o ⟨h1, h2, h3⟩
  unfold table.padded_loop.body
  step*
  · have hi2v : i3.val = 32 * i2.val := by have e := i3_post; rw [hkey] at e; exact e
    have hi3v : i4.val = L := by rw [← hL]; omega
    have hlt0 : o.len.val < i4.val := ‹o.len < i4›
    have hlt : o.val.length < L := by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hlt0; omega
    rw [out1_post]; simp only [List.length_append, List.length_singleton]
    refine ⟨by omega, by omega, ?_, by omega⟩
    rw [show o.val.length + 1 - b.val.length = (o.val.length - b.val.length) + 1 by omega, List.replicate_succ',
      ← List.append_assoc, ← h3]
  · have hi2v : i3.val = 32 * i2.val := by have e := i3_post; rw [hkey] at e; exact e
    have hi3v : i4.val = L := by rw [← hL]; omega
    have hge0 : ¬ o.len.val < i4.val := ‹¬ o.len < i4›
    have hge : L ≤ o.val.length := by simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hge0; omega
    have heq : o.val.length - b.val.length = L - b.val.length := by
      rcases le_total b.val.length L with hc | hc
      · rw [max_eq_right hc] at h2; omega
      · rw [max_eq_left hc] at h2; omega
    rw [h3, Rust.nats_append, hbl, heq]
    simp [Rust.nats]

theorem unpadded_spec (st : setup.Setup) (hd : table.Head) (j : U16) (b : Slice U8) (hst : SetupOk st)
    (hb : b.length ≤ 2 ^ 20) :
    table.unpadded st hd j b ⦃ r => r.map (fun y => Rust.nats y.val) =
      let l := if j ∈ hd.dealers.val then 32 else 16 + 32 * (st.f.val + 1)
      if l ≤ b.length ∧ Rust.nats b.val = Rust.nats (b.val.take l) ++ List.replicate (16 + 32 * (st.f.val + 1) - l) 0
      then some (Rust.nats (b.val.take l)) else none ⦄ := by
  have := usize_big
  have hkey : wire.KEY.val = 32 := by unfold wire.KEY; rfl
  have hfl : st.f.val ≤ 43 := by obtain ⟨_, _, hf, _, _⟩ := hst; omega
  unfold table.unpadded
  apply spec_bind (Trees.place_spec hd.dealers.deref j)
  intro o ho
  rw [Rust.deref_val] at ho
  have hmem : o.isSome ↔ j ∈ hd.dealers.val := by
    rw [← Option.isSome_map (f := fun x : Usize => x.val), ho, List.isSome_idxOf?]
  simp only [core.option.Option.is_some]
  apply spec_bind (Pₘ := fun x : setup.Setup × Usize => x.1 = st ∧
    x.2.val = if j ∈ hd.dealers.val then 32 else 16 + 32 * (st.f.val + 1))
  · by_cases hs : o.isSome = true
    · simp only [hs, ↓reduceIte, spec_ok]
      exact ⟨trivial, by rw [if_pos (hmem.mp hs), hkey]⟩
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      have hnm : ¬ j ∈ hd.dealers.val := fun h => hs (hmem.mpr h)
      step*
      all_goals (try (refine ⟨rfl, ?_⟩; rw [if_neg hnm]; scalar_tac))
  rintro ⟨st2, len⟩ ⟨hst2, hlen⟩
  simp only at hst2 hlen
  subst hst2
  generalize hl : (if j ∈ hd.dealers.val then 32 else 16 + 32 * (st2.f.val + 1)) = l at hlen ⊢
  have hlL : l ≤ 16 + 32 * (st2.f.val + 1) := by rw [← hl]; split <;> omega
  show (if b.len < len then ok none else _) ⦃ _ ⦄
  by_cases hlt : b.len < len
  · simp only [hlt, ↓reduceIte, spec_ok, Option.map_none]
    rw [if_neg (by rintro ⟨h, -⟩; scalar_tac)]
  simp only [hlt, ↓reduceIte]
  have hge' : l ≤ b.val.length := by scalar_tac
  step as ⟨s1, hs1⟩
  have hs1v : s1.val = b.val.take l := by rw [hs1, hlen]; simp [List.slice]
  have hs1l : s1.val.length = l := by rw [hs1v]; simp; omega
  apply spec_bind (padded_spec st2 s1 hst (by show s1.val.length ≤ _; omega))
  intro v hv
  apply spec_bind (Log.Proof.same_spec v.deref b)
  intro c hc
  rw [Rust.deref_val] at hc
  have hvb : Rust.nats v.val = Rust.nats (b.val.take l) ++ List.replicate (16 + 32 * (st2.f.val + 1) - l) 0 := by
    rw [hv, hs1v, show s1.length = l from hs1l]
  by_cases hcc : c = true
  · simp only [hcc, ↓reduceIte]
    have hve : v.val = b.val := hc.mp hcc
    step as ⟨s3, hs3⟩
    step as ⟨v1, hv1⟩
    simp only [spec_ok, Option.map_some]
    rw [if_pos ⟨by scalar_tac, by rw [← hvb, hve]⟩, hv1, hs3, hlen]
    simp [List.slice]
  · simp only [hcc, Bool.false_eq_true, ↓reduceIte, spec_ok, Option.map_none]
    rw [if_neg]
    rintro ⟨-, h⟩
    apply hcc
    exact hc.mpr (Refine.Seed.Proof.nats_injective (hvb.trans h.symm))

end Refine.Seed.Proof.Parse

namespace Refine.Seed.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Parse

theorem heads : Heads :=
  ⟨fun hd h1 h2 h3 h4 => head_to_bytes hd h1 h2 h3 h4, fun st b hst => head_from_bytes st b hst,
    fun st hd b hst hh hs hb => head_round_trip st hd b hst hh hs hb⟩

theorem reading [varve.Ext] : Reading := fun H hH =>
  ⟨fun st root hd u leaf path hst hh => row_from_path H hH st root hd u leaf path hst hh,
    fun st root b hst hb => table_from_bytes H hH st root b hst hb⟩

theorem voting [varve.Ext] : Voting := fun H K hH hK =>
  ⟨fun me j hd c hm hh => voter_new H K hH hK me j hd c hm hh, fun st b hst hb => padded_spec st b hst hb,
    fun st hd j b hst hb => unpadded_spec st hd j b hst hb⟩

theorem row_places : RowPlaces := row_places_spec

end Refine.Seed.Proof
