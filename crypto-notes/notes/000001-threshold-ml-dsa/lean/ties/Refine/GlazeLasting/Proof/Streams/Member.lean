import Refine.GlazeLasting.Proof.Use.Streams
import Refine.GlazeLasting.Proof.Use.Group
import Refine.GlazeLasting.Proof.Use.Arith
import Refine.GlazeJoined.Proof.Base.Key
import Refine.GlazeJoined.Proof.Sizes
/-! # Members, and the keys of pairs -/
noncomputable section
namespace Refine.GlazeLasting.Streams
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Mldsa (read Gives)
open Glaze (Words64 stream cshake strs text draw_new_spec fill_spec back_val strs_index)
open GlazeJoined (zeros)

theorem tested_spec (key : Array U8 64#usize) (i t : Usize) (p : Slice (Array U8 32#usize)) : member.Member.tested key i t p ⦃ r =>
    let μ : Member := ⟨bytes key.val, i.val, t.val, strs p.val⟩
    Alike IsMember r (do need μ.Sized .Task; need (zeros 32 ∉ μ.pairs ∧ μ.pairs.Nodup) .Task; pure μ) ⦄ := by
  have l : (strs p.val).length = p.val.length := by simp [strs]
  unfold member.Member.tested
  refine spec_bind (Pₘ := fun (b : Bool) => b = true ↔ Member.Sized ⟨bytes key.val, i.val, t.val, strs p.val⟩) ?_ fun b hb => ?_
  · have := most_parties_val
    simp only [Member.Sized, l]
    split_ifs <;> simp only [spec_ok, decide_eq_true_iff, Bool.false_eq_true, false_iff] <;> scalar_tac
  simp only [check_eq, bind_tc_ok]
  by_cases c : Member.Sized ⟨bytes key.val, i.val, t.val, strs p.val⟩
  swap
  · have : b = false := by simpa [c] using hb
    simp [this, need, c, Alike, core.result.Result.Insts.CoreOpsTry.branch, Bind.bind, Except.bind,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  have few : p.val.length ≤ 32 := l ▸ c.2.2.2.1
  have all : member.Member.tested_loop ⟨0#usize, p.len⟩ (alloc.vec.Vec.with_capacity Usize p.len) ⦃ r => nats r.val = List.range p.val.length ⦄ := by
    unfold member.Member.tested_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec Usize) => nats r.val = List.range k) _ _ _ _ (by simp) rfl ?_ ?_
    · intro j it it' r hj e hr
      have : r.val.length = j.val := by rw [← nats_length, hr, List.length_range]
      have := usize_big
      have : j.val < 32 := by simp at hj; omega
      simp only [member.Member.tested_loop.body, e, bind_tc_ok]
      step as ⟨r', hr'⟩
      exact ⟨_, rfl, by rw [hr', nats_append, hr, List.range_succ]; rfl⟩
    · intro it it' r e hr
      simp only [member.Member.tested_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨r, rfl, by simpa using hr⟩
  simp only [hb.2 c, if_true, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  refine spec_bind all fun a ha => spec_bind (Glaze.Start.pairs_apart_spec p _ _) fun b1 h1 => ?_
  have o : Glaze.others (strs p.val) (nats (alloc.vec.Vec.deref a).val) core.num.Usize.MAX.val = strs p.val := by
    have := usize_big
    rw [deref_val, ha, Glaze.others, List.filter_eq_self.2 fun j hj => by
      have := List.mem_range.1 hj; simp only [core.num.Usize.MAX, decide_eq_true_iff]; exact ⟨by scalar_tac, by omega⟩, ← l]
    exact List.ext_getElem (by simp) fun j h1 h2 => by simp [h2]
  rw [o] at h1
  by_cases d : zeros 32 ∉ strs p.val ∧ (strs p.val).Nodup
  · simp only [h1.2 d, if_true, bind_tc_ok]
    step as ⟨v, hv⟩
    · exact fun x _ => array_clone x
    step as ⟨z, hz⟩
    simp only [need, c, d, if_true, not_false_eq_true, and_self]
    exact ⟨by rw [hz, hv]; rfl, c⟩
  · have : b1 = false := by rw [← Bool.not_eq_true, h1]; exact d
    simp only [this, need, c, d, if_true, if_false, Bool.false_eq_true, bind_tc_ok]
    simp [Alike, Bind.bind, Except.bind, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

theorem of_spec' [Ext] {g A Φ} (K : glaze_joined.keys.Key) (ν) (h : Built g A Φ) :
    member.Member.of g K ⦃ r => Alike IsMember r (Member.of (GlazeJoined.setting g A Φ) (GlazeJoined.keyWith K ν)) ⦄ := by
  unfold member.Member.of Member.of
  refine spec_bind (h.serves K) fun b hb => ?_
  replace hb : b = true ↔ (GlazeJoined.keyWith K ν).Serves (GlazeJoined.setting g A Φ) := hb
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (GlazeJoined.bare_spec g.row.form)
  have lv : g.row.form.level = 192#u8 := UScalar.eq_of_val_eq h.row.2.2
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, glaze_joined.keys.Key.Insts.CoreOpsDerefDerefKeyParts.deref, bind_tc_ok,
    ec, hc.2 h.row.2.1, lv, if_true, decide_true, check_eq]
  cases b
  · have n : ¬ (GlazeJoined.keyWith K ν).Serves (GlazeJoined.setting g A Φ) := by simpa using hb
    simp [need, n, Alike, core.result.Result.Insts.CoreOpsTry.branch, Bind.bind, Except.bind,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · simp only [if_true, bind_tc_ok, core.result.Result.Insts.CoreOpsTry.branch, need, hb.1 rfl]
    exact spec_mono (tested_spec _ _ _ _) fun r hr => by rw [deref_val] at hr; exact hr

theorem bare_spec' [Ext] (g) (K : glaze_joined.keys.Key) (b) (h : K.serves g = .ok b) (n : ¬ Bare g.row.form) : member.Member.of g K = .ok (.Err .Task) := by
  unfold member.Member.of
  obtain ⟨c, ec, hc⟩ := spec_imp_exists (GlazeJoined.bare_spec g.row.form)
  have lv : c = true → g.row.form.level ≠ 192#u8 := fun x e => n ⟨hc.1 x, by rw [e]; rfl⟩
  simp only [glaze_joined.keys.Group.Insts.CoreOpsDerefDerefGroupParts.deref, bind_tc_ok, h, ec, check_eq]
  cases b <;> cases c <;> simp [lv, core.result.Result.Insts.CoreOpsTry.branch, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]

variable {m : member.Member} {μ : Member}
theorem pairs_eq (h : IsMember m μ) : μ.pairs = strs m.pairs.val.val ∧ μ.pairs.length = m.pairs.val.val.length := by rw [h.1]; simp [strs]
theorem parties_spec' (h : IsMember m μ) : m.parties ⦃ r => r.val = μ.pairs.length ⦄ := by
  unfold member.Member.parties
  step as ⟨v, hv⟩
  rw [(pairs_eq h).2, hv]; simp
theorem pair_spec' (j : Usize) (h : IsMember m μ) (hj : j.val < μ.pairs.length) : m.pair j ⦃ r => bytes r.val = μ.pairs[j.val]! ⦄ := by
  unfold member.Member.pair
  have := (pairs_eq h).2
  step as ⟨v, hv⟩
  subst hv
  step as ⟨a, ha⟩
  rw [(pairs_eq h).1, strs_index _ _ (by omega), ha]
theorem le_cast (k : Usize) : le 1 k.val = [byte (UScalar.cast .U8 k)] := by
  simp only [le, List.range_one, List.map_cons, List.map_nil, pow_zero, Nat.div_one]
  congr 1; apply Fin.ext; simp [UScalar.cast_val_eq]
theorem digest_spec' (h : IsMember m μ) : m.digest ⦃ r => bytes r.val.val = μ.digest ⦄ := by
  obtain ⟨e, l⟩ := pairs_eq h
  have few := h.2.2.2.2.1
  have big := usize_big
  have all (z : zeroize.Zeroizing (alloc.vec.Vec U8)) (hz : z.val.val = []) : member.Member.digest_loop ⟨0#usize, m.pairs.val.len⟩ m.pairs z ⦃ r =>
      bytes r.val.val = μ.pairs.flatten ∧ r.val.val.length = 32 * μ.pairs.length ⦄ := by
    unfold member.Member.digest_loop
    refine index_loop _ (fun k (r : zeroize.Zeroizing (alloc.vec.Vec U8)) => bytes r.val.val = (μ.pairs.take k).flatten ∧ r.val.val.length = 32 * k)
      _ _ _ _ (by simp) (by simp [hz]) ?_ ?_
    · intro j it it' r hj ej ⟨h1, h2⟩
      have hj : j.val < m.pairs.val.val.length := by simpa using hj
      simp only [member.Member.digest_loop.body, ej, bind_tc_ok, lift, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
        zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
      step as ⟨a, ha⟩
      step as ⟨v, hv⟩
      refine ⟨_, rfl, ?_, by simp [hv, h2]; omega⟩
      rw [List.take_succ_eq_append_getElem (by omega), List.flatten_append, ← h1]
      simp [hv, e, strs, ha]
    · intro it it' r ej ⟨h1, h2⟩
      simp only [member.Member.digest_loop.body, ej, bind_tc_ok]
      exact (spec_ok _).2 ⟨r, rfl, by rw [h1, List.take_of_length_le (by simp [l])], by simpa [l] using h2⟩
  unfold member.Member.digest
  simp only [lift, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
  step as ⟨n, hn⟩
  step as ⟨z, hz⟩
  refine spec_bind (all z (by rw [hz]; rfl)) fun a ⟨h1, h2⟩ => ?_
  refine spec_bind (draw_new_spec (spells _ (by simp)) _ (by simp; omega)) fun d hd => ?_
  step with Glaze.key_spec d hd as ⟨k, d', hk⟩
  step as ⟨r, hr⟩
  rw [hr, hk, Member.digest, ← h1, h.1]
  simp [parts, le_cast, Array.make]

/-- The key under a label of the pair with party j. -/
theorem derived {β : Type} {s l} (hs : Spells s l) (h : IsMember m μ) (j : Usize) (hj : j.val < μ.pairs.length) (k : glaze.draw.Draw → Result β) (post : β → Prop)
    (hk : ∀ d, Gives d (stream cshake l [μ.pairs[j.val]!]) 0 → k d ⦃ post ⦄) :
    (do let a ← member.Member.pair m j
        let d ← glaze.draw.Draw.new s (Array.to_slice (Array.make 1#usize [Array.to_slice a]))
        k d) ⦃ post ⦄ :=
  spec_bind (pair_spec' j h hj) fun a ha => spec_bind (draw_new_spec hs _ (by simp)) fun d hd => hk d (by simpa [parts, ha, Array.make] using hd)
theorem among_le {set : List ℕ} (h : IsMember m μ) (a : μ.Among set) : set.length ≤ 32 := by
  have := (List.Pairwise.nodup a.1).length_le_of_subset (l₂ := List.range 32) fun j hj => List.mem_range.2 ((a.2.1 j hj).trans_le h.2.2.2.2.1)
  simpa using this
theorem new_spec' (set : Slice Usize) (h : IsMember m μ) (a : μ.Among (nats set.val)) : pairs.Pairs.new m set ⦃ r => PairsIs r (.of μ (nats set.val)) ⦄ := by
  have few : set.val.length ≤ 32 := by simpa using among_le h a
  have own : m.party.val = μ.party := by rw [h.1]
  have at' (l : ℕ) (hl : l < set.val.length) : (nats set.val)[l]! = set.val[l].val := by rw [getElem!_pos _ l (by simpa using hl)]; simp [nats]
  unfold pairs.Pairs.new pairs.Pairs.new_loop
  step as ⟨v, hv, lv⟩
  · exact array_clone _
  step as ⟨z, hz⟩
  refine spec_bind (Pₘ := fun q => strs q.1.val.val = μ.keysOn "glaze-lasting/pair" (nats set.val) ∧ q.2.val = (nats set.val).idxOf μ.party) ?_ ?_
  · refine index_loop _ (fun k (q : zeroize.Zeroizing (alloc.vec.Vec (Array U8 32#usize)) × Usize) => q.1.val.val.length = set.val.length ∧
      (∀ l < set.val.length, bytes q.1.val.val[l]!.val = if l < k ∧ (nats set.val)[l]! ≠ μ.party then
        read (stream cshake "glaze-lasting/pair" [μ.pairs[(nats set.val)[l]!]!]) 0 32 else zeros 32) ∧
      ((nats set.val).idxOf μ.party < k → q.2.val = (nats set.val).idxOf μ.party)) _ _ _ _ (by simp) ⟨by simp [hz, hv], fun l hl => by
        rw [if_neg (by simp), hz, hv, getElem!_pos _ l (by simpa using hl), List.getElem_replicate, Array.repeat_val]; decide, by simp⟩ ?_ ?_
    · rintro l it it' ⟨ks, pl⟩ hl e ⟨g1, g2, g3⟩
      dsimp only at g1 g2 g3
      have hl : l.val < set.val.length := by simpa using hl
      simp only [pairs.Pairs.new_loop.body, e, bind_tc_ok, lift, member.Member.impl.party, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
      step as ⟨i, hi⟩
      have ei : (nats set.val)[l.val]! = i.val := by rw [at' _ hl, hi]
      have first : (nats set.val).idxOf μ.party = l.val ↔ i.val = μ.party := by
        have nd := List.Pairwise.nodup a.1
        have hl' : l.val < (nats set.val).length := by simpa using hl
        rw [← ei, getElem!_pos (nats set.val) l.val hl']
        exact ⟨fun e => by simp [← e], fun e => by rw [← e]; exact nd.idxOf_getElem _ hl'⟩
      split
      · next c =>
        have c : i.val = μ.party := by rw [c, own]
        refine (spec_ok _).2 ⟨_, rfl, g1, fun j hj => ?_, fun _ => (first.2 c).symm⟩
        rw [g2 j hj]
        refine if_congr ⟨fun x => ⟨by omega, x.2⟩, fun x => ⟨?_, x.2⟩⟩ rfl rfl
        by_contra n
        exact x.2 (by rw [show j = l.val by omega, ei, c])
      · next c =>
        have c : i.val ≠ μ.party := fun e => c (UScalar.eq_of_val_eq (e.trans own.symm))
        step as ⟨i', hi'⟩
        obtain rfl : i' = i := hi'.trans hi.symm
        refine derived (spells _ (by simp)) h i' (a.2.1 _ (by rw [← ei, getElem!_pos _ _ (by simpa using hl)]; exact List.getElem_mem _)) _ _ fun d hd => ?_
        step as ⟨x, back, hx, hb⟩
        simp only [Array.to_slice_mut]
        step with fill_spec d _ hd as ⟨d', y, y1, y2, y3⟩
        have ly : y.val.length = 32 := by simpa using y1
        refine ⟨_, rfl, by simp [hb, g1], fun j hj => ?_, fun x => g3 (by have := mt first.1 c; omega)⟩
        show bytes (back _).val[j]!.val = _
        rw [hb, alloc.vec.Vec.set_val_eq]
        by_cases d : j = l.val
        · rw [d, getElem!_pos (List.set _ _ _) _ (by simp; omega), List.getElem_set_self, back_val (N := 32#usize) _ y ly, y2, ei, if_pos ⟨by omega, c⟩]
          simp
        · rw [show (ks.val.val.set l.val _)[j]! = ks.val.val[j]! by simp [List.getElem!_eq_getElem?_getD, Ne.symm d], g2 j hj]
          exact if_congr (by constructor <;> exact fun x => ⟨by omega, x.2⟩) rfl rfl
    · rintro it it' ⟨ks, pl⟩ e ⟨g1, g2, g3⟩
      simp only [pairs.Pairs.new_loop.body, e, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simpa [strs, Member.keysOn] using g1) fun j h1 h2 => ?_,
        g3 (by simpa using List.idxOf_lt_length_of_mem a.2.2)⟩
      have hj : j < set.val.length := by simpa [Member.keysOn] using h2
      have := g2 j hj
      rw [getElem!_pos _ j (by dsimp only at g1 ⊢; omega), getElem!_pos (nats set.val) j (by simpa using hj)] at this
      simp only [strs, Member.keysOn, List.getElem_map, this]
      split_ifs <;> simp_all
  · rintro ⟨ks, pl⟩ ⟨g1, g2⟩
    step as ⟨v1, h1⟩
    have e : nats v1.val = nats set.val := by rw [h1]; rfl
    refine ⟨by simp only [Pairs.of, e, ← g1, ← g2], a.1, fun j hj => (a.2.1 j hj).trans_le h.2.2.2.2.1, by simpa [Pairs.of] using few,
      List.idxOf_lt_length_of_mem a.2.2, by simp [Pairs.of, Member.keysOn]⟩
theorem channel_keys_spec' (set : Slice Usize) (h : IsMember m μ) (a : μ.Among (nats set.val)) :
    pairs.Pairs.channel_keys m set ⦃ r => text r = (μ.keysOn "glaze-joined/engine-pair" (nats set.val)).flatten ⦄ := by
  have few : set.val.length ≤ 32 := by simpa using among_le h a
  have own : m.party.val = μ.party := by rw [h.1]
  have big := usize_big
  have len (k : ℕ) (hk : k ≤ set.val.length) : (μ.keysOn "glaze-joined/engine-pair" ((nats set.val).take k)).flatten.length = 32 * k := by
    rw [List.length_flatten, List.sum_eq_card_nsmul _ 32 fun x hx => ?_]
    · simp [Member.keysOn]; omega
    · simp only [Member.keysOn, List.map_map, List.mem_map, Function.comp] at hx
      obtain ⟨j, -, rfl⟩ := hx
      split <;> simp [zeros, Mldsa.read]
  unfold pairs.Pairs.channel_keys pairs.Pairs.channel_keys_loop
  step as ⟨n, hn⟩
  step as ⟨v, hv, lv⟩
  simp only [moulin_core.secret.Secret.new, bind_tc_ok]
  refine index_loop _ (fun k (r : alloc.vec.Vec U8) => bytes r.val =
    (μ.keysOn "glaze-joined/engine-pair" ((nats set.val).take k)).flatten ++ zeros (32 * (set.val.length - k))) _ _ _ _ (by simp) ?_ ?_ ?_
  · simp [hv, hn, Member.keysOn, zeros, bytes]; exact .inr rfl
  · intro l it it' r hl e g
    have hl : l.val < set.val.length := by simpa using hl
    have lr : r.val.length = 32 * set.val.length := by rw [← bytes_length, g, List.length_append, len _ hl.le]; simp [zeros]; omega
    simp only [pairs.Pairs.channel_keys_loop.body, e, bind_tc_ok, lift, member.Member.impl.party, moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨i, hi⟩
    have t : (nats set.val).take (l.val + 1) = (nats set.val).take l.val ++ [i.val] := by
      rw [List.take_succ_eq_append_getElem (by simpa using hl)]; simp [nats, hi]
    have z : zeros (32 * (set.val.length - l.val)) = zeros 32 ++ zeros (32 * (set.val.length - (l.val + 1))) := by
      simp only [zeros, List.replicate_append_replicate]; congr 1; omega
    split
    · next c =>
      have c : i.val ≠ μ.party := fun e => by simp [← own, ← UScalar.eq_equiv] at e; simp [e] at c
      step as ⟨i', hi'⟩
      obtain rfl : i' = i := hi'.trans hi.symm
      refine derived (spells _ (by simp)) h i' (a.2.1 _ (List.mem_of_mem_take (t ▸ List.mem_append_right _ (.head _)))) _ _ fun d hd => ?_
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨x, back, hx, lx, hb⟩
      step with fill_spec d _ hd as ⟨d', y, y1, y2, y3⟩
      have ly : y.val.length = 32 := by simp only [Slice.length] at *; omega
      refine ⟨_, rfl, ?_⟩
      show bytes (back y).val = _
      rw [hb, t, Member.keysOn, List.map_append, List.flatten_append, ← Member.keysOn,
        show (r.setSlice! i3.val y.val).val = r.val.take i3.val ++ y.val ++ r.val.drop (i3.val + 32) by
          simp [alloc.vec.Vec.setSlice!, List.setSlice!, ly, show r.slice.val = r.val from rfl, show min 32 (r.val.length - i3.val) = 32 by omega, List.take_of_length_le ly.le]]
      have e1 : bytes (r.val.take i3.val) = (μ.keysOn "glaze-joined/engine-pair" ((nats set.val).take l.val)).flatten := by
        rw [bytes_take, g, List.take_left' (by rw [len _ hl.le, h3])]
      have e2 : bytes (r.val.drop (i3.val + 32)) = zeros (32 * (set.val.length - (l.val + 1))) := by
        rw [bytes_drop, g, z, ← List.append_assoc, List.drop_left' (by rw [List.length_append, len _ hl.le, h3]; simp [zeros])]
      simp only [bytes_append, e1, e2, y2,
        show x.length = 32 by omega, List.map_cons, List.map_nil, if_neg c, List.flatten_cons, List.flatten_nil, List.append_nil]
    · next c =>
      have c : i.val = μ.party := by rw [← own]; simpa [← UScalar.eq_equiv] using c
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [g, t, z]; simp [Member.keysOn, c]
  · intro it it' r e g
    simp only [pairs.Pairs.channel_keys_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, by rw [text, g, List.take_of_length_le (by simp)]; simp [zeros]⟩

end Refine.GlazeLasting.Streams
