import Refine.Yedoma.Statement.Request
import Refine.Yedoma.Proof.Profile
import Refine.Yedoma.Proof.Pool.Finds
import Refine.Yedoma.Proof.Sorting.Shapes
import Refine.SeedEngine.Proof.Name
import Refine.Mldsa.Main
/-! # Requests of runs, and what all know of an attempt -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Classical
open Refine.SeedEngine (Matches Words64 orOrder)
open Refine.SeedEngine (digest Label)

namespace Req
theorem wide (h64 : Words64) : Usize.max = 2 ^ 64 - 1 := by simp [Usize.max, Usize.numBits, show System.Platform.numBits = 64 from h64]
theorem bytes_tagOf (b : Common.Bytes) : bytes (tagOf b).val = List.ofFn (fix 64 b) := bytes_arr 64#usize _
theorem tag_eq {a : Tag} {b : Common.Bytes} (h : bytes a.val = b.take 64) : a = tagOf b := by
  have hl : 64 ≤ b.length := by have := congrArg List.length h; simp at this; omega
  refine Std.Array.ext _ _ (bytes_injective ?_)
  rw [h, bytes_tagOf]
  refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
  have : i < b.length := by simp at h1; omega
  rw [List.getElem_take, List.getElem_ofFn]
  simp [fix, this]
theorem tagOf_bytes (a : Tag) : tagOf (bytes a.val) = a := (tag_eq (by rw [List.take_of_length_le (by simp)])).symm
theorem append_spec (h64 : Words64) (out : alloc.vec.Vec U8) (s : Slice U8) (h : out.val.length + s.val.length < 2 ^ 62) :
    alloc.vec.Vec.extend_from_slice core.clone.CloneU8 out s ⦃ r => bytes r.val = bytes out.val ++ bytes s.val ∧
      r.val.length = out.val.length + s.val.length ⦄ :=
  spec_mono (extend_spec' core.clone.CloneU8 (fun _ => rfl) out s (by rw [wide h64]; omega)) fun r hr => by simp [hr]
theorem le_cast (n : Usize) : [byte (UScalar.cast .U8 n)] = le 1 n.val := by simp [le, byte_cast]
theorem le_two (n : Usize) : bytes (core.num.U16.to_le_bytes (UScalar.cast .U16 n)).val = le 2 n.val := by
  rw [u16_to_le, UScalar.cast_val_eq]
  simp only [le, List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil, pow_zero, Nat.div_one, pow_one]
  congr 2 <;> (apply Fin.ext; simp [Fin.ofNat]; try omega)
theorem le_four {x : U32} {a : Array U8 4#usize} (ha : a.val = x.bv.toLEBytes.map (UScalar.mk (ty := .U8))) : bytes a.val = le 4 x.val := by
  rw [ha]; exact toLE_bytes 4 x.bv
end Req
open Req

@[step] theorem cut_spec (h64 : Words64) (total i count : Usize) (ht : total.val < lanes) (hi : i.val ≤ count.val) (hc : count.val < lanes) :
    sign.cut total i count ⦃ r => r.val = cut total.val i.val count.val ⦄ := by
  have := wide h64
  unfold sign.cut cut
  simp only [lanes] at ht hc
  split
  · rw [spec_ok, if_pos (by simp_all)]
  · have ne : i.val ≠ count.val := by scalar_tac
    have : total.val * i.val ≤ 2 ^ 24 * 2 ^ 24 := Nat.mul_le_mul ht.le (by omega)
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    have : b.val ≤ a.val := hb ▸ Nat.div_le_self _ _
    step as ⟨d, hd⟩
    rw [if_neg ne, hd, hc, hb, ha]
theorem put_shorts_spec (h64 : Words64) (out : alloc.vec.Vec U8) (l : Slice items.Name) (h : out.val.length < 2 ^ 40)
    (hl : l.val.length < lanes) : sign.put_shorts out l ⦃ r => bytes r.val = bytes out.val ++ (l.val.map Name.of).flatMap Name.short ∧
      r.val.length = out.val.length + 10 * l.val.length ⦄ := by
  unfold sign.put_shorts sign.put_shorts_loop
  simp only [lanes] at hl
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ ((l.val.take k).map Name.of).flatMap Name.short ∧
    o.val.length = out.val.length + 10 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [sign.put_shorts_loop.body, e, bind_tc_ok]
    step as ⟨n, hn⟩
    step with Proof.put_short_spec h64 o n (by omega) as ⟨o1, h3⟩
    refine ⟨_, rfl, by rw [h3, h1, List.take_succ_eq_append_getElem hi, hn, List.map_append, List.flatMap_append]; simp, ?_⟩
    have := congrArg List.length h3
    simp [Name.short, Name.of] at this
    omega
  · intro it it' o e h
    simp only [sign.put_shorts_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem put_names_spec (h64 : Words64) (out : alloc.vec.Vec U8) (l : Slice items.Name) (h : out.val.length < 2 ^ 40)
    (hl : l.val.length < lanes) : sign.put_names out l ⦃ r => bytes r.val = bytes out.val ++ (l.val.map Name.of).flatMap Name.full ∧
      r.val.length = out.val.length + 66 * l.val.length ⦄ := by
  unfold sign.put_names sign.put_names_loop
  simp only [lanes] at hl
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => bytes o.val = bytes out.val ++ ((l.val.take k).map Name.of).flatMap Name.full ∧
    o.val.length = out.val.length + 66 * k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e ⟨h1, h2⟩
    have hi : i.val < l.val.length := by simpa using hi
    simp only [sign.put_names_loop.body, e, bind_tc_ok]
    step as ⟨n, hn⟩
    step as ⟨s, hs⟩
    step with append_spec h64 o s (by simp [hs]; omega) as ⟨o1, h3, l3⟩
    step as ⟨n1, hn1⟩
    step as ⟨i1, hi1⟩
    step as ⟨a, ha⟩
    step as ⟨s1, hs1⟩
    step with append_spec h64 o1 s1 (by simp [hs1, hs, l3]; omega) as ⟨o2, h4, l4⟩
    refine ⟨_, rfl, ?_, by simp [l4, l3, hs, hs1]; omega⟩
    have : bytes s1.val = le 2 n1.index.val := by rw [← le_two, ← hi1, hs1]; simp [ha, core.num.U16.to_le_bytes]
    rw [h4, h3, h1, this, List.take_succ_eq_append_getElem hi, hs, hn1, hn, List.map_append, List.flatMap_append]
    simp [Name.full, Name.of]
  · intro it it' o e h
    simp only [sign.put_names_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
@[step] theorem start_spec (h64 : Words64) (x : sign.Request) (ha : x.attempts.val.length < lanes) (hg : x.gates.val.length < lanes) :
    sign.Request.start x ⦃ r => bytes r.val = (Request.of x).start ⦄ := by
  have := wide h64
  have ha' := ha
  simp only [lanes] at ha'
  unfold sign.Request.start
  step as ⟨y, hy⟩
  step as ⟨a, ea⟩
  step as ⟨s, es⟩
  step with append_spec h64 (alloc.slice.Slice.into_vec y) s (by simp [es, hy, alloc.slice.Slice.into_vec]) as ⟨o1, h1, l1⟩
  step as ⟨a1, ea1⟩
  step as ⟨s1, es1⟩
  simp [es, hy, alloc.slice.Slice.into_vec] at l1 h1
  step with append_spec h64 o1 s1 (by simp [es1, l1]) as ⟨o2, h2, l2⟩
  simp [es1, l1] at l2 h2
  step as ⟨i, ei⟩
  step as ⟨o3, h3⟩
  step as ⟨s2, es2⟩
  step with append_spec h64 o3 s2 (by simp [es2, h3, l2]) as ⟨o4, h4, l4⟩
  simp [es2, h3, l2] at l4 h4
  step as ⟨s3, es3⟩
  step with append_spec h64 o4 s3 (by simp [es3, l4]) as ⟨o5, h5, l5⟩
  simp [es3, l4] at l5 h5
  step as ⟨i2, e2⟩
  step as ⟨i4, e4⟩
  step as ⟨s4, es4⟩
  step with append_spec h64 o5 s4 (by simp [es4, l5]) as ⟨o6, h6, l6⟩
  simp [es4, l5] at l6 h6
  step with put_shorts_spec h64 o6 x.attempts.deref (by omega) (by simpa using ha) as ⟨o7, h7, l7⟩
  refine spec_mono (put_shorts_spec h64 o7 x.gates.deref (by simp at l7; omega) (by simpa using hg)) fun r hr => ?_
  rw [hr.1, h7, h6, h5, h4, h2, h1, le_four ea, le_four ea1, Request.start, Request.of]
  dsimp only
  rw [← ei, le_one]
  simp [e2, e4, party.START, byte_cast, alloc.vec.Vec.deref, le]; rfl
@[step] theorem run_name_spec (h64 : Words64) (x : sign.Request) (ha : x.attempts.val.length < lanes) (hg : x.gates.val.length < lanes)
    (kid setup : Tag) : sign.Request.name x kid setup ⦃ r => bytes r.val = (Request.of x).runName kid setup ⦄ := by
  have := wide h64
  have ha' := ha
  have hg' := hg
  simp only [lanes] at ha' hg'
  unfold sign.Request.name
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨s, es⟩
  step with append_spec h64 (alloc.vec.Vec.with_capacity U8 i4) s (by simp [es, alloc.vec.Vec.with_capacity]) as ⟨o1, h1, l1⟩
  simp [es, alloc.vec.Vec.with_capacity] at l1 h1
  step as ⟨s1, es1⟩
  step with append_spec h64 o1 s1 (by simp [es1, l1]) as ⟨o2, h2, l2⟩
  simp [es1, l1] at l2 h2
  step as ⟨a, ea⟩
  step as ⟨s2, es2⟩
  step with append_spec h64 o2 s2 (by simp [es2, l2]) as ⟨o3, h3, l3⟩
  simp [es2, l2] at l3 h3
  step as ⟨a1, ea1⟩
  step as ⟨s3, es3⟩
  step with append_spec h64 o3 s3 (by simp [es3, l3]) as ⟨o4, h4, l4⟩
  simp [es3, l3] at l4 h4
  step as ⟨s4, es4⟩
  step with append_spec h64 o4 s4 (by simp [es4, l4]) as ⟨o5, h5, l5⟩
  simp [es4, l4] at l5 h5
  step as ⟨s5, es5⟩
  step with append_spec h64 o5 s5 (by simp [es5, l5]) as ⟨o6, h6, l6⟩
  simp [es5, l5] at l6 h6
  step as ⟨i5, e5⟩
  step as ⟨i7, e7⟩
  step as ⟨i9, e9⟩
  step as ⟨s6, es6⟩
  step with append_spec h64 o6 s6 (by simp [es6, l6]) as ⟨o8, h8, l8⟩
  simp [es6, l6] at l8 h8
  simp only [lift, bind_tc_ok]
  generalize ez : core.option.Option.unwrap_or x.approved _ = z
  have hz : z = x.approved.getD (tagOf []) := by
    rw [← ez]
    cases x.approved
    · exact Std.Array.ext _ _ (bytes_injective (by rw [Option.getD_none, bytes_tagOf]; rfl))
    · rfl
  step with append_spec h64 o8 z.to_slice (by simp [l8]) as ⟨o9, h9, l9⟩
  simp [l8] at l9 h9
  step with put_names_spec h64 o9 x.attempts.deref (by omega) (by simpa using ha) as ⟨o10, h10, l10⟩
  step with put_names_spec h64 o10 x.gates.deref (by simp at l10; omega) (by simpa using hg) as ⟨o11, h11, l11⟩
  unfold _root_.seed_engine.name.run
  step as ⟨p, hp⟩
  refine spec_mono (SeedEngine.Proof.digest_spec "seed-engine/run" p (by unfold Label; decide)) fun r hr => ?_
  rw [hr, Request.runName, hp]
  congr 1
  have : SeedEngine.joined (Array.make 1#usize [o11.deref]).to_slice = bytes o11.val := by simp [SeedEngine.joined, parts]
  rw [this, h11, h10, h9, h8, h6, h5, h4, h3, h2, h1, le_four ea, le_four ea1, Request.of, hz]
  dsimp only
  rw [← e5, le_one]
  simp [e7, e9, byte_cast, le]
@[step] theorem head_spec (h64 : Words64) (b : Slice U8) :
    sign.Head.of b ⦃ r => Matches (Head.of · = ·) r (Head.decode (bytes b.val)) ⦄ := by
  have := wide h64
  have hh : party.HEAD.val = 140 := by simp [party.HEAD]
  have hm : profile.MOST_AT_ONCE.val = 16 := by simp [profile.MOST_AT_ONCE]
  unfold sign.Head.of Head.decode
  dsimp only
  split
  · rw [spec_ok, if_neg (by simp; scalar_tac)]; rfl
  have hl : 140 ≤ b.val.length := by scalar_tac
  have rd : ∀ i (h : i < b.val.length), (bytes b.val)[i]!.val = b.val[i].val := fun i h => by simp [bytes, h]
  rw [rd 138 (by omega), rd 139 (by omega), rd 9 (by omega)]
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨c, ec⟩
  step as ⟨i3, e3⟩
  step as ⟨i4, e4⟩
  step as ⟨g, eg⟩
  have ec : c.val = b.val[138].val := by simp [ec, e2, e1, hh]
  have eg : g.val = b.val[139].val := by simp [eg, e4, e3, hh]
  have : c.val < 256 ∧ g.val < 256 := ⟨ec ▸ b.val[138].hBounds, eg ▸ b.val[139].hBounds⟩
  step as ⟨i5, e5⟩
  step as ⟨i7, e7⟩
  step as ⟨i8, e8⟩
  step as ⟨i9, e9⟩
  rw [← ec, ← eg, ← e5]
  split
  · rw [spec_ok, if_neg (by simp; scalar_tac)]; rfl
  rw [if_pos (by simp; scalar_tac)]
  step*
  refine congrArg₂ (fun r k => Head.mk r k c.val g.val) ?_ (by simp_all [UScalar.eq_equiv])
  have four : ∀ (k : ℕ) (h : k + 3 < b.val.length), core.num.U32.from_le_bytes (Array.make 4#usize [b.val[k], b.val[k + 1], b.val[k + 2], b.val[k + 3]]) =
      word32 (number (((bytes b.val).drop k).take 4)) := fun k h => by
    rw [← word32_of_val (core.num.U32.from_le_bytes _), u32_from_le, ← bytes_drop, ← bytes_take]
    congr 3
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    have : i < 4 := by simpa using h1
    interval_cases i <;> simp
  simp only [Request.of, Request.mk.injEq]
  refine ⟨?_, ?_, tag_eq ?_, tag_eq ?_, trivial, by simp, by simp⟩
  · rw [← four 1 (by omega)]; subst_vars; exact UScalar.eq_of_val_eq (congrArg BitVec.toNat ‹online.bv = _›)
  · rw [← four 5 (by omega)]; subst_vars; exact UScalar.eq_of_val_eq (congrArg BitVec.toNat ‹approvers.bv = _›)
  all_goals simp_all [← bytes_drop, ← bytes_take, List.slice]
theorem Req.slots_eq (a b : ℕ) : (List.range (max a b + 1)).filter (fun s => s = 0 ∨ s = a ∨ s = b) =
    [0] ++ (if 0 < min a b then [min a b] else []) ++ if min a b < max a b then [max a b] else [] := by
  refine List.Perm.eq_of_pairwise (le := (· < ·)) (fun _ _ _ _ x y => by omega) (List.pairwise_lt_range.filter _) ?_
    ((List.perm_ext_iff_of_nodup (List.nodup_range.filter _) ?_).2 fun x => ?_)
  all_goals split <;> split <;> simp <;> omega
@[step] theorem facts_slots_spec (x : sign.Facts) : sign.Facts.slots x ⦃ r => nats r.val = (Facts.of x).slots ⦄ := by
  unfold sign.Facts.slots
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  have e : (Facts.of x).long = (a.val, b.val) := by simp [Facts.of, nats, ea, eb]
  rw [Facts.slots, e, slots_eq]
  apply spec_bind (Pₘ := fun r : Usize => r.val = min a.val b.val)
  · split <;> (rw [spec_ok]; scalar_tac)
  intro low hl
  apply spec_bind (Pₘ := fun r : Usize => r.val = max a.val b.val)
  · split <;> (rw [spec_ok]; scalar_tac)
  intro high hh
  dsimp only
  rw [← hl, ← hh]
  step as ⟨y, hy⟩
  apply spec_bind (Pₘ := fun r : alloc.vec.Vec Usize => nats r.val = [0] ++ if 0 < low.val then [low.val] else [])
  · split
    · step as ⟨o, ho⟩
      · simp [hy, alloc.slice.Slice.into_vec]; scalar_tac
      rw [if_pos (by scalar_tac), ho]; simp [hy, alloc.slice.Slice.into_vec, nats]
    · rw [spec_ok, if_neg (by scalar_tac)]; simp [hy, alloc.slice.Slice.into_vec, nats]
  intro o ho
  have : o.val.length ≤ 2 := by have := congrArg List.length ho; split at this <;> simp [nats] at this <;> omega
  split
  · step as ⟨r, hr⟩
    rw [← ho, if_pos (by scalar_tac), hr]; simp [nats]
  · rw [spec_ok, ← ho, if_neg (by scalar_tac), List.append_nil]
@[step] theorem held_in_spec (h64 : Words64) (x : sign.Facts) (c : profile.Profile) (part s : Usize) (h : (Profile.of c).Valid)
    (hp : part.val < 3) (hi : (Facts.of x).index[part.val]! < 2 ^ 32) :
    sign.Facts.held_in x c part s ⦃ r => nats r.val = (Facts.of x).heldIn (.of c) part.val s.val ⦄ := by
  unfold sign.Facts.held_in sign.Facts.held_in_loop
  step as ⟨k, ek⟩
  have ek : k = partKind part.val := by
    rw [ek]; obtain ⟨p, hp'⟩ : ∃ p, part.val = p := ⟨_, rfl⟩
    simp only [hp'] at hp ⊢
    interval_cases p <;> simp [sign.PARTS, partKind]
  step with Proof.shape_spec as ⟨sh, es⟩
  have e1 : sh.slots.val = (shape (partKind part.val)).slots := by rw [← ek, ← es]; rfl
  have e2 : sh.slots.val ≤ 26 := by rw [e1]; cases partKind part.val <;> decide
  have e3 : (Facts.of x).index[part.val]! = (x.index.val[part.val]'(by simpa using hp)).val := by simp [Facts.of, nats, hp]
  rw [Facts.heldIn, ← e1]
  refine index_loop _ (fun n (o : alloc.vec.Vec Usize) => nats o.val = (List.range n).filter fun j =>
    (Profile.of c).shortSlot (Facts.of x).index[part.val]! j = s.val) _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro j it it' o hj e ho
    simp only [sign.Facts.held_in_loop.body, e, bind_tc_ok]
    step as ⟨i, ei⟩
    step with short_slot_spec h64 c h.slots.1 i j (by rw [ei, ← e3]; omega) as ⟨i1, h1⟩
    have hl : o.val.length ≤ j.val := by
      have := congrArg List.length ho
      simpa [nats, this] using (this ▸ List.length_filter_le _ _ : (nats o.val).length ≤ (List.range j.val).length)
    rw [List.range_succ, List.filter_append, ← ho, e3, ← ei]
    split <;> rename_i q
    · step as ⟨o1, h2⟩
      exact ⟨_, rfl, by simp [h2, nats, ← h1, q]⟩
    · exact (spec_ok _).2 ⟨_, rfl, by simpa [← h1, UScalar.eq_equiv] using q⟩
  · intro it it' o e ho
    simp only [sign.Facts.held_in_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
@[step] theorem digests_spec {g G} (h : IsGroup g G) (ctx message : Slice U8) :
    party.digests g ctx message ⦃ r => r = digests G (bytes ctx.val) (bytes message.val) ⦄ := by
  unfold party.digests digests
  step with Mldsa.mu_spec as ⟨o, h1, h2⟩
  cases o with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok]
    rw [if_neg (by simpa using h1)]
  | some mu =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨s, es⟩
    step as ⟨p, ep⟩
    step with SeedEngine.Proof.digest_spec "yedoma/message" p (by unfold Label; decide) as ⟨a, ha⟩
    have e : SeedEngine.joined p = le 1 0 ++ le 1 (bytes ctx.val).length ++ bytes ctx.val ++ bytes message.val := by
      simp [SeedEngine.joined, parts, ep, es, ei, byte_cast, le]; rfl
    rw [if_pos (by simpa using h1), ← e, ← ha, tagOf_bytes, e, ← h.2, ← h.1.key.2, bytes_length]
    exact congrArg (fun x => some (x, a)) ((tagOf_bytes mu).symm.trans (congrArg tagOf (h2 mu rfl)))
@[step] theorem approval_spec {g G} (h : IsGroup g G) (ctx message : Slice U8) : party.Approval.new g ctx message ⦃ r =>
    r.map Approval.of = (digests G (bytes ctx.val) (bytes message.val)).map fun x => ⟨G.kid, tagOf G.tr, x.1, x.2⟩ ⦄ := by
  unfold party.Approval.new
  step with digests_spec h as ⟨o, ho⟩
  rw [← ho, ← h.2, ← h.1.key.2, tagOf_bytes]
  rcases o with _ | ⟨mu, m⟩ <;> simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, Approval.of, Group.of]

theorem Proof.onRequests : OnRequests := fun h64 => ⟨head_spec h64, fun x a g => ⟨start_spec h64 x a g, run_name_spec h64 x a g⟩,
  cut_spec h64, fun x => ⟨facts_slots_spec x, held_in_spec h64 x⟩, fun _ _ h c m => ⟨digests_spec h c m, approval_spec h c m⟩⟩

end Refine.Yedoma
