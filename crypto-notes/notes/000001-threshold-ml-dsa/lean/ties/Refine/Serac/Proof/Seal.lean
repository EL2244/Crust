import Refine.Serac.Statement.Seal
import Refine.Serac.Proof.Profile.Calls
import Refine.SeedEngine.Proof.Tags
import Refine.SeedEngine.Proof.Fq.Residues
/-! # Seals on the top and the stages -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Refine.SeedEngine.Proof.Tags (plus byte_xor bytes_at xor_at set_at ext_at)
open Refine.SeedEngine.Batch (listed)
open Refine.NunatakCores (keyBytes Pads)
open Common (Bytes)
open Refine.Mldsa (Gives read squeeze_spec)
namespace Sealing

theorem seals_eq (p : profile.Profile) (i : Usize) : sealed.Profile.seals p i = ok (decide (SealsAt p i.val)) := by
  unfold sealed.Profile.seals SealsAt
  rw [kindEq_eq]
  by_cases a : p.sealed <;> by_cases b : p.kind = .Second <;> simp [a, b]
theorem covered_length (S d i j t b) : (covered S d i j t b).length = b.length := by simp [covered, xorBytes, Mldsa.read]
theorem stepTag_length (k kid d i a b) : (stepTag k kid d i a b).length = 32 := by simp [stepTag, short, Mldsa.read]

theorem tail_mut (v : alloc.vec.Vec U8) (a : Usize) (ha : a.val ≤ v.val.length) :
    alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice U8) v ⟨a⟩ ⦃ s back => s.val = v.val.drop a.val ∧
      ∀ s' : Slice U8, s'.val.length = v.val.length - a.val → (back s').val = v.val.take a.val ++ s'.val ⦄ := by
  unfold alloc.vec.Vec.index_mut
  refine spec_bind (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨a⟩ v.slice ha) ?_
  rintro ⟨s, back⟩ ⟨e, -, eb⟩
  refine (spec_ok _).2 ⟨e, fun s' ls => ?_⟩
  have : (⟨back s'⟩ : alloc.vec.Vec U8).val = v.val.setSlice! a.val s'.val := eb s'
  have m : min s'.val.length (v.val.length - a.val) = s'.val.length := by omega
  rw [this]
  simp only [List.setSlice!, m, List.take_length]
  rw [List.drop_of_length_le (by omega), List.append_nil]
theorem add_spec (b : Slice U8) (pad : zeroize.Zeroizing (alloc.vec.Vec U8)) (h : pad.val.val.length = b.val.length) :
    sealed.cover_loop ⟨0#usize, b.len⟩ b pad ⦃ r => bytes r.val = xorBytes (bytes b.val) (bytes pad.val.val) ⦄ := by
  unfold sealed.cover_loop
  refine index_loop _ (fun k (x : Slice U8) => x.val.length = b.val.length ∧ ∀ i < b.val.length, (bytes x.val)[i]! =
    if i < k then plus (bytes b.val)[i]! (bytes pad.val.val)[i]! else (bytes b.val)[i]!) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' x hi e ⟨h1, h2⟩
    have hi : i.val < b.val.length := by simpa using hi
    simp only [sealed.cover_loop.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨u, hu⟩
    step as ⟨v, hv⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, h1], fun j hj => ?_⟩
    rw [hy, Slice.set_val_eq, set_at _ _ _ _ (by omega), byte_xor, hv, hu, ← bytes_at, ← bytes_at, h2 _ hi, h2 _ hj, if_neg (lt_irrefl _)]
    by_cases c : j = i.val
    · rw [if_pos c, if_pos (by omega), c]
    · rw [if_neg c]
      exact if_congr (by omega) rfl rfl
  · rintro it it' x e ⟨h1, h2⟩
    simp only [sealed.cover_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ext_at (by simp [xorBytes, h1, h]) fun i hi => ?_⟩
    have hi : i < b.val.length := by simpa [h1] using hi
    rw [h2 i hi, if_pos (by simpa using hi), xor_at (by simpa) (by simpa [h])]
theorem cover_spec (L : view.Limits) (S : U32) (d : Array U8 64#usize) (i j : Usize) (tags b : Slice U8) :
    sealed.cover L (S, d) i j tags b ⦃ r => bytes r.val = covered S.val (bytes d.val) i.val j.val (bytes tags.val) (bytes b.val) ⦄ := by
  unfold sealed.cover rule.SEALS view.Limits.holds
  simp only [lift, bind_tc_ok]
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 b.len rfl as ⟨v, hv, lv⟩
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step as ⟨_, _⟩
  simp only [if_true, bind_tc_ok]
  have four := u32_to_le S
  generalize core.num.U32.to_le_bytes S = s at four
  step as ⟨a0, e0⟩
  step as ⟨a1, e1⟩
  step as ⟨a2, e2⟩
  step as ⟨a3, e3⟩
  step as ⟨t, et, _⟩
  step with oracle_spec "serac/seal" _ (by unfold Label; decide) as ⟨st, G⟩
  step with squeeze_spec st _ G as ⟨_, p, p1, p2, _⟩
  have lv : v.val.length = b.val.length := by simpa using lv
  refine spec_mono (add_spec b ⟨⟨p⟩⟩ (p1.trans lv)) fun r hr => ?_
  have head : bytes [a0, a1, a2, a3] = le 4 S.val := by
    have ls : s.val.length = 4 := s.property
    rw [← four, e0, e1, e2, e3]
    exact congrArg bytes (List.ext_getElem ls.symm fun i _ h => by rw [ls] at h; interval_cases i <;> rfl)
  rw [hr, covered, bytes_length, ← head, ← Setup.byte_cast, ← Setup.byte_cast, vec_mk_val, p2, show v.slice.val.length = _ from lv]
  simp [joined, Rust.parts, et, Array.make]
theorem tag_spec (st : sign.Step) (kid : Array U8 64#usize) (key : Array U8 32#usize) (i a b : Usize) :
    sealed.Step.tag st kid key i a b ⦃ r => bytes r.val = stepTag (bytes key.val) (bytes kid.val) (bytes st.d.val) i.val a.val b.val ⦄ := by
  unfold sealed.Step.tag
  simp only [lift, bind_tc_ok]
  refine spec_mono (short_spec key "serac/seal-tag" _ (by unfold Label; decide)) fun r hr => ?_
  rw [hr, stepTag, ← Setup.byte_cast, ← Setup.byte_cast, ← Setup.byte_cast]
  simp [joined, Rust.parts, Array.make]

/-- The other signers, as the code lists them. -/
theorem others_eq (sh : key.Share) (layer S d) (hm : sh.me.val < 32) {i : U32} {U : U32} (hU : U.val = S) (hi : i.val = 2 ^ sh.me.val) :
    listed (U &&& ~~~i).val = (padsOf sh layer S d).others := by
  have e := Residue.members_without U hm hi
  rw [padsOf, Pads.others, listed, listed, List.filter_filter, ← hU]
  refine List.filter_congr fun l hl => ?_
  have hl := List.mem_range.1 hl
  have := Finset.ext_iff.1 e l
  simp only [mem_members, Finset.mem_erase, hl, true_and] at this
  rw [Bool.eq_iff_iff, this]; simp
theorem key_at {layer : Slice (Array U8 32#usize)} {l : ℕ} (h : l < layer.val.length) : (keyBytes layer.val)[l]! = bytes layer.val[l].val := by
  simp [keyBytes, h]
theorem take_next {all : alloc.vec.Vec Usize} {i : ℕ} (hi : i < all.val.length) :
    (nats all.val).take (i + 1) = (nats all.val).take i ++ [all.val[i].val] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hi)]; simp [nats]

theorem seal_spec (W : Words64) {sh layer L} (st : sign.Step) (i start : Usize) (out : alloc.vec.Vec U8) (h : Signer sh layer L st.signers.val)
    (ho : out.val.length < 2 ^ 59) (hs : start.val ≤ out.val.length) : sealed.Step.seal st sh layer L i (out, start) ⦃ r =>
      bytes r.val = (bytes out.val).take start.val ++
        sealMessage sh (keyBytes layer.val) st.signers.val (bytes st.d.val) i.val ((bytes out.val).drop start.val) ⦄ := by
  have big := usize_max W
  have z := h.share.group.row.sizes
  have me := h.share.me
  unfold sealed.Step.seal sealMessage
  simp only [seals_eq, bind_tc_ok, h.limits.profile, decide_eq_true_eq]
  split
  swap
  · simp
  step with Deal.one_shl sh.me (by omega) as ⟨one, e1⟩
  simp only [lift, bind_tc_ok]
  step with Batch.Proof.members_spec as ⟨all, ha⟩
  rw [others_eq sh (keyBytes layer.val) _ (bytes st.d.val) (by omega) rfl e1] at ha
  rw [← ha]
  have few : all.val.length ≤ 32 := by
    rw [← nats_length, ha]; exact (List.length_filter_le ..).trans ((List.length_filter_le ..).trans (by simp))
  have inside {k : ℕ} (hk : k < all.val.length) : all.val[k].val < layer.val.length := by
    have : all.val[k].val ∈ (padsOf sh (keyBytes layer.val) st.signers.val (bytes st.d.val)).others := ha ▸ List.mem_map_of_mem (List.getElem_mem hk)
    exact h.layer ▸ h.signs.1.lt (NunatakCores.Proof.mem_listed.1 (List.mem_of_mem_filter this))
  step as ⟨n, _⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  unfold sealed.Step.seal_loop0
  refine spec_bind (index_loop _ (fun k (x : zeroize.Zeroizing (alloc.vec.Vec U8)) => x.val.val.length = 32 * k ∧ bytes x.val.val =
    ((nats all.val).take k).flatMap fun l => stepTag (keyBytes layer.val)[l]! (bytes sh.group.kid.val) (bytes st.d.val) i.val l sh.me.val)
    (fun x => bytes x.val.val = (nats all.val).flatMap fun l => stepTag (keyBytes layer.val)[l]! (bytes sh.group.kid.val) (bytes st.d.val) i.val l sh.me.val)
    _ _ _ (by simp) (by simp) ?_ ?_) fun tags ht => ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    have hk : k.val < all.val.length := by simpa using hk
    have := inside hk
    simp only [sealed.Step.seal_loop0.body, e, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, uncurry_apply_pair]
    step as ⟨l, hl⟩
    subst hl
    step as ⟨key, hkey⟩
    step as ⟨l, hl⟩
    step with tag_spec as ⟨t, ht⟩
    step with extend_spec x.val t.to_slice (by simp; omega) as ⟨y, hy⟩
    exact ⟨_, rfl, by simp [hy, h1]; omega, by simp [hy, h2, take_next hk, ht, hl, hkey, keyBytes, this]⟩
  · rintro it it' x e ⟨-, h2⟩
    simp only [sealed.Step.seal_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at h2⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with tail_mut out start hs as ⟨s, back, es, hback⟩
  step with cover_spec as ⟨c, hc⟩
  have lc : c.val.length = out.val.length - start.val := by
    rw [← bytes_length, hc, covered_length, es]; simp
  have lb := hback c lc
  unfold sealed.Step.seal_loop1
  refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec U8) => x.val.length = out.val.length + 32 * k ∧ bytes x.val = bytes (back c).val ++
    ((nats all.val).take k).flatMap fun l => stepTag (keyBytes layer.val)[l]! (bytes sh.group.kid.val) (bytes st.d.val) i.val sh.me.val l)
    (fun x => out.val.length ≤ x.val.length ∧ bytes x.val = bytes (back c).val ++
      (nats all.val).flatMap fun l => stepTag (keyBytes layer.val)[l]! (bytes sh.group.kid.val) (bytes st.d.val) i.val sh.me.val l)
    _ _ _ (by simp) ⟨by simp [lb, lc]; omega, by simp⟩ ?_ ?_) fun y ⟨ly, hy⟩ => ?_
  · rintro k it it' x hk e ⟨h1, h2⟩
    have hk : k.val < all.val.length := by simpa using hk
    have := inside hk
    simp only [sealed.Step.seal_loop1.body, e, bind_tc_ok, lift]
    step as ⟨l, hl⟩
    subst hl
    step as ⟨key, hkey⟩
    step as ⟨l, hl⟩
    step with tag_spec as ⟨t, ht⟩
    step with extend_spec x t.to_slice (by simp; omega) as ⟨y, hy⟩
    exact ⟨_, rfl, by simp [hy, h1]; omega, by simp [hy, h2, take_next hk, ht, hl, hkey, keyBytes, this]⟩
  · rintro it it' x e ⟨h1, h2⟩
    simp only [sealed.Step.seal_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by omega, by rwa [List.take_of_length_le (by simp)] at h2⟩
  step as ⟨_, _⟩
  step
  rw [hy, lb, bytes_append, hc, deref_val, ht, es]
  simp [bytes, List.map_take, List.map_drop]

theorem open_spec (W : Words64) {L p} (S : U32) (d) (i : Usize) (answers : Slice (alloc.vec.Vec U8)) (row : Row p) (hL : IsLimits L p)
    (hS : Chosen p S.val) (la : answers.val.length = T p) (long : ∀ a ∈ answers.val, sealBytes p i.val ≤ a.val.length) :
    sealed.open L (S, d) i answers ⦃ r => strings r.val = unsealAll p S.val (bytes d.val) i.val (strings answers.val) ⦄ := by
  have big := usize_max W
  have z := row.sizes
  unfold sealed.open unsealAll
  simp only [seals_eq, bind_tc_ok, hL.profile, decide_eq_true_eq]
  split
  swap
  · exact spec_mono (alloc.slice.Slice.to_vec_spec _ answers fun x _ => vec_clone x) fun r hr => by rw [hr]; rfl
  rw [sealBytes, if_pos ‹_›] at long ⊢
  step with Batch.Proof.members_spec as ⟨all, ha⟩
  have len : all.val.length = T p := by rw [← nats_length, ha, hS.length]
  step as ⟨t1, e1⟩
  step as ⟨tail, et⟩
  have et : tail.val = 32 * (T p - 1) := by rw [et, e1]; simp [len]
  rw [← et] at long ⊢
  have get {l : ℕ} (hl : l < T p) : (strings answers.val)[l]! = bytes (answers.val[l]'(la ▸ hl)).val := by simp [strings, la, hl]
  generalize hF : (fun (j : ℕ) (a : Bytes) => covered S.val (bytes d.val) i.val (listed S.val)[j]!
    (((List.range (strings answers.val).length).erase j).flatMap fun l => ((strings answers.val)[l]!.drop
      ((strings answers.val)[l]!.length - tail.val + 32 * if l < j then j - 1 else j)).take 32) (a.take (a.length - tail.val))) = F
  unfold sealed.open_loop0
  refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => strings o.val = (List.range k).map fun j => F j (strings answers.val)[j]!)
    _ _ _ _ (by simp) (by simp [strings]) ?_ ?_
  · rintro j it it' o hj e ho
    have hj : j.val < T p := by simpa [len] using hj
    have lo : o.val.length = j.val := by simpa [strings] using congrArg List.length ho
    simp only [sealed.open_loop0.body, e, bind_tc_ok]
    unfold sealed.open_loop0_loop0
    refine spec_bind (index_loop _ (fun k (x : alloc.vec.Vec U8) => x.val.length ≤ 32 * k ∧ bytes x.val = ((List.range k).erase j.val).flatMap fun l =>
      ((strings answers.val)[l]!.drop ((strings answers.val)[l]!.length - tail.val + 32 * if l < j.val then j.val - 1 else j.val)).take 32)
      (fun x => bytes x.val = ((List.range (T p)).erase j.val).flatMap fun l =>
        ((strings answers.val)[l]!.drop ((strings answers.val)[l]!.length - tail.val + 32 * if l < j.val then j.val - 1 else j.val)).take 32)
      _ _ _ (by simp) (by simp) ?_ ?_) fun tags ht => ?_
    · rintro l it it' x hl e ⟨h1, h2⟩
      have hl : l.val < T p := by simpa [len] using hl
      simp only [sealed.open_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
      split
      · have ne : l.val ≠ j.val := by scalar_tac
        have := long _ (List.getElem_mem (la ▸ hl))
        have cap := (answers.val[l.val]'(la ▸ hl)).property
        step as ⟨v, hv⟩
        subst hv
        step as ⟨a1, b1⟩
        step as ⟨a2, b2⟩
        have b2 : a2.val = if l.val < j.val then 1 else 0 := by
          rw [b2]; split
          · rw [decide_eq_true (by scalar_tac)]; simp
          · rw [decide_eq_false (by scalar_tac)]; simp
        have : a2.val ≤ j.val := by rw [b2]; split <;> omega
        step as ⟨a3, b3⟩
        have b3 : a3.val = if l.val < j.val then j.val - 1 else j.val := by rw [b3, b2]; split <;> omega
        have : a3.val + 1 < T p := by rw [b3]; split <;> omega
        step as ⟨a4, b4⟩
        have b1 : a1.val = (answers.val[l.val]'(la ▸ hl)).val.length - tail.val := by simpa using b1
        step as ⟨a5, b5⟩
        step as ⟨v, hv⟩
        subst hv
        step as ⟨a6, b6⟩
        step as ⟨s, es, ls⟩
        have ls : s.val.length = 32 := by simpa [b6] using ls
        step with extend_spec x s (by omega) as ⟨y, hy⟩
        refine ⟨_, rfl, by simp [hy]; omega, ?_⟩
        have next : (List.range (l.val + 1)).erase j.val = (List.range l.val).erase j.val ++ [l.val] := by
          simp [List.range_succ, List.nodup_range.erase_eq_filter, (List.range_succ ▸ List.nodup_range (n := l.val + 1)).erase_eq_filter, ne]
        rw [hy, bytes_append, h2, next, List.flatMap_append, List.flatMap_singleton, get hl, bytes_length, ← b1, ← b3, ← b4, ← b5, es]
        simp [List.slice, b6, bytes, List.map_take, List.map_drop]
      · have ne : l.val = j.val := by scalar_tac
        refine (spec_ok _).2 ⟨_, rfl, by omega, ?_⟩
        rw [h2, List.range_succ, ne, List.erase_append_right _ (by simp), List.erase_of_not_mem (by simp)]
        simp
    · rintro it it' x e ⟨-, h2⟩
      simp only [sealed.open_loop0_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa [len] using h2⟩
    have := long _ (List.getElem_mem (la ▸ hj))
    step as ⟨v, hv⟩
    subst hv
    step as ⟨v, hv⟩
    subst hv
    step as ⟨a1, b1⟩
    step as ⟨s, es, _⟩
    step as ⟨plain, ep⟩
    step as ⟨m, em⟩
    simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
    step with cover_spec as ⟨c, hc⟩
    step as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    have : m.val = (listed S.val)[j.val]! := by rw [← ha, em, getElem!_pos (nats all.val) _ (by simpa [len] using hj)]; simp [nats]
    rw [ho', strings, List.map_append, ← strings, ho, List.range_succ, List.map_append, ← hF]
    simp only [List.map_cons, List.map_nil, vec_mk_val, hc, deref_val, ht, this, get hj, show (strings answers.val).length = T p by simp [strings, la]]
    simp [show plain.slice.val = plain.val from rfl, ep, es, b1, bytes, List.map_take]
  · rintro it it' o e ho
    simp only [sealed.open_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have l : (strings answers.val).length = T p := by simp [strings, la]
    rw [ho]
    exact List.ext_getElem (by simp [len, l]) fun k a b => by simp [show k < (strings answers.val).length by simpa using b]
end Sealing

/-- The bytes of a message with no tags. -/
def bare (p : profile.Profile) (parts : List Part) (step j : ℕ) : ℕ :=
  if step = 0 then ((parts.filter (·.2.2.testBit j)).map (topBytes p)).sum
  else if step ≤ stages p then (opened parts j * 23 + 7) / 8 + if step = stages p then 7 + (if p.kind = .First then 64 * f p else 0) else 0
  else 133 * (f p + 1) + 3680
theorem sentBytes_eq (p parts step j) : sentBytes p parts step j = sealBytes p step + bare p parts step j := rfl
theorem unsealAll_lengths {p S d i} {answers all : List _} {g : ℕ → ℕ} (h : answers.map List.length = all.map fun j => sealBytes p i + g j) :
    (unsealAll p S d i answers).map List.length = all.map g := by
  have len : answers.length = all.length := by simpa using congrArg List.length h
  unfold unsealAll
  dsimp only
  split
  · refine List.ext_getElem (by simp [len]) fun k a b => ?_
    have := congrArg (·[k]!) h
    have hk : k < all.length := by simpa using b
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (len ▸ hk),
      Option.map_some, Option.getD_some] at this
    simp [Sealing.covered_length, this]
  · simpa [sealBytes, *] using h
/-- seal, on a message b that was appended to out. -/
theorem sealed_spec (W : Words64) {sh layer L} {st : sign.Step} (h : Signer sh layer L st.signers.val) (i : Usize)
    {out o : alloc.vec.Vec U8} {b} (e : bytes o.val = bytes out.val ++ b) (ho : out.val.length < 2 ^ 58)
    (hb : b.length < 2 ^ 58) : sealed.Step.seal st sh layer L i (o, out.len) ⦃ r =>
      bytes r.val = bytes out.val ++ sealMessage sh (keyBytes layer.val) st.signers.val (bytes st.d.val) i.val b ⦄ := by
  have l := congrArg List.length e
  simp only [bytes_length, List.length_append] at l
  have es : out.len.val = out.val.length := by simp
  refine spec_mono (Sealing.seal_spec W st i _ o h (by omega) (by omega)) fun r hr => ?_
  rw [hr, e, es, ← bytes_length, List.take_left, List.drop_left]
theorem sealBytes_le {p : profile.Profile} (h : Row p) (i : ℕ) : sealBytes p i ≤ 512 := by
  have := h.sizes
  unfold sealBytes; split <;> omega
theorem sealMessage_off {sh : key.Share} {i} (h : ¬ SealsAt sh.group.profile i) (layer S d b) : sealMessage sh layer S d i b = b := if_neg h

theorem seals_holds : Seals := fun W => ⟨fun _ _ _ st i start out => Sealing.seal_spec W st i start out,
  fun _ _ S d i answers => Sealing.open_spec W S d i answers⟩

end Refine.Serac.Proof
