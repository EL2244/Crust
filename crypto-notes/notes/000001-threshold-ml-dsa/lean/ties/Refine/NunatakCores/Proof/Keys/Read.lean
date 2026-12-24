import Refine.NunatakCores.Proof.Keys.Group
import Refine.NunatakCores.Proof.Keys.Secret
/-! # A share from its vectors and from its stored form -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.key (Group Share)
open nunatak_cores.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix IsSecret Gives used matrixOf read)

open Keys Secret
namespace Secret
theorem reds_iff {v : List Mldsa.Poly} {n : ℕ} (h : v.length = n) : AllRed v n ↔ Reds v := by
  subst h
  refine ⟨fun h a ha => Residue.red_of fun j hj => ?_, fun h => ⟨le_rfl, fun i hi j _ => ?_⟩⟩
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
    have := h.2 i hi j (hj.trans_eq v[i].property)
    rwa [getElem!_pos v i hi] at this
  · rw [getElem!_pos v i hi]; exact Residue.red_get (h _ (List.getElem_mem hi)) j
theorem bytesF_flat {v : List seed_engine.fq.F} (h : RedF v) : bytesF v = flat (N := 11#usize) v := by
  rw [bytesF, elsF, List.flatMap_map]
  exact List.flatMap_congr fun a ha => fBytes_elF (h a ha)
/-- The seven parts of the vectors, by place. -/
theorem seven (b : Bytes) (w n : ℕ) (h : b.length = 11 * 736 + 32 * (256 + w) + 32 * n * (512 + w)) :
    b = cut b 0 (736 * 5) ++ cut b 3680 (736 * 6) ++ cut b 8096 (32 * 256) ++ cut b 16288 (32 * w) ++
      cut b (16288 + 32 * w) (32 * (n * 256)) ++ cut b (16288 + 32 * w + 32 * (n * 256)) (32 * (n * w)) ++
      cut b (16288 + 32 * w + 32 * (n * 256) + 32 * (n * w)) (32 * (n * 256)) := by
  have e : b = cut b 0 (736 * 5 + 736 * 6 + 32 * 256 + 32 * w + 32 * (n * 256) + 32 * (n * w) + 32 * (n * 256)) := by
    rw [cut, List.drop_zero, List.take_of_length_le (by rw [h]; ring_nf; omega)]
  conv_lhs => rw [e]
  rw [cut_add, cut_add, cut_add, cut_add, cut_add, cut_add]
  simp only [Nat.reduceMul, Nat.reduceAdd, zero_add]
theorem parts {sh : Share} (h : FitShare sh) {a b c d e f g : Bytes} (E : vectors sh = a ++ b ++ c ++ d ++ e ++ f ++ g)
    (la : a.length = 736 * 5) (lb : b.length = 736 * 6) (lc : c.length = 32 * 256) (ld : d.length = 32 * allWords sh.group.profile)
    (le : e.length = 32 * (sh.group.profile.n.val * 256)) (lf : f.length = 32 * (sh.group.profile.n.val * allWords sh.group.profile)) :
    flat sh.s1.val = a ∧ flat sh.s2.val = b ∧ flat (N := 11#usize) sh.tag.val = c ∧ bytesK sh.bit_tag.val = d ∧
      flat (N := 11#usize) sh.tags.val = e ∧ bytesK sh.bit_tags.val = f ∧ flat (N := 11#usize) sh.sigmas.val = g := by
  have l1 := polyBytes_length sh.s1.val
  have l2 := polyBytes_length sh.s2.val
  have l3 := bytesF_length h.tag.2
  have l4 := bytesK_length sh.bit_tag.val
  have l5 := bytesF_length h.tags.2
  have l6 := bytesK_length sh.bit_tags.val
  rw [h.s1.1] at l1; rw [h.s2.1] at l2; rw [h.tag.1] at l3; rw [h.bitTag] at l4; rw [h.tags.1] at l5; rw [h.bitTags] at l6
  unfold vectors at E
  obtain ⟨E, e7⟩ := List.append_inj E (by simp only [List.length_append]; omega)
  obtain ⟨E, e6⟩ := List.append_inj E (by simp only [List.length_append]; omega)
  obtain ⟨E, e5⟩ := List.append_inj E (by simp only [List.length_append]; omega)
  obtain ⟨E, e4⟩ := List.append_inj E (by simp only [List.length_append]; omega)
  obtain ⟨E, e3⟩ := List.append_inj E (by simp only [List.length_append]; omega)
  obtain ⟨e1, e2⟩ := List.append_inj E (by omega)
  rw [bytesF_flat h.tag.2] at e3; rw [bytesF_flat h.tags.2] at e5; rw [bytesF_flat h.sigmas.2] at e7
  exact ⟨e1, e2, e3, e4, e5, e6, e7⟩
theorem vectors_inj {sh sh' : Share} (h : FitShare sh) (h' : FitShare sh') (eg : sh.group = sh'.group) (e : vectors sh = vectors sh') :
    sh.s1 = sh'.s1 ∧ sh.s2 = sh'.s2 ∧ sh.tag = sh'.tag ∧ sh.bit_tag = sh'.bit_tag ∧ sh.tags = sh'.tags ∧ sh.bit_tags = sh'.bit_tags ∧
      sh.sigmas = sh'.sigmas := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := parts h e (by rw [polyBytes_length, h'.s1.1]) (by rw [polyBytes_length, h'.s2.1])
    (by rw [bytesF_length h'.tag.2, h'.tag.1]) (by rw [bytesK_length, h'.bitTag, eg])
    (by rw [bytesF_length h'.tags.2, h'.tags.1, eg, mul_comm 256]) (by rw [bytesK_length, h'.bitTags, eg])
  rw [bytesF_flat h'.tag.2] at e3; rw [bytesF_flat h'.tags.2] at e5; rw [bytesF_flat h'.sigmas.2] at e7
  refine ⟨alloc.vec.Vec.ext _ _ ?_, alloc.vec.Vec.ext _ _ ?_, alloc.vec.Vec.ext _ _ ?_, alloc.vec.Vec.ext _ _ (bytesK_inj e4),
    alloc.vec.Vec.ext _ _ ?_, alloc.vec.Vec.ext _ _ (bytesK_inj e6), alloc.vec.Vec.ext _ _ ?_⟩
  · exact flat_inj ((reds_iff h.s1.1).1 h.s1.2) ((reds_iff h'.s1.1).1 h'.s1.2) (h.s1.1.trans h'.s1.1.symm) e1
  · exact flat_inj ((reds_iff h.s2.1).1 h.s2.2) ((reds_iff h'.s2.1).1 h'.s2.2) (h.s2.1.trans h'.s2.1.symm) e2
  · exact flat_inj (N := 11#usize) h.tag.2 h'.tag.2 (h.tag.1.trans h'.tag.1.symm) e3
  · exact flat_inj (N := 11#usize) h.tags.2 h'.tags.2 (h.tags.1.trans (eg ▸ h'.tags.1.symm)) e5
  · exact flat_inj (N := 11#usize) h.sigmas.2 h'.sigmas.2 (h.sigmas.1.trans (eg ▸ h'.sigmas.1.symm)) e7
theorem front_length {sh : Share} (h : FitShare sh) : (front sh).length = 4678 + vectorBytes sh.group.profile := by
  have : sh.own.val.length = 32 := sh.own.property
  simp only [front, List.length_append, groupBytes_length h.group, le_length, bytes_length, vectors_length h, Store.originBytes_length, this]; omega
theorem pieces (l : List U8) (h : 4742 ≤ l.length) : l = l.take 4580 ++ [l[4580]!] ++ l.slice 4581 4613 ++ l.slice 4613 (l.length - 129) ++
    l.slice (l.length - 129) (l.length - 64) ++ l.drop (l.length - 64) := by
  have one (i : ℕ) (hi : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]!] := by
    rw [List.take_succ_eq_append_getElem hi, getElem!_pos l i hi]
  have run (i j : ℕ) (hij : i ≤ j) : l.take j = l.take i ++ l.slice i j := by
    rw [List.slice, ← List.take_add, Nat.add_sub_cancel' hij]
  rw [← one 4580 (by omega), ← run _ _ (by omega), ← run _ _ (by omega), ← run _ _ (by omega), List.take_append_drop]
theorem held {l : List U8} {sh : Share} (h : Holds (bytes l) sh) : 4742 ≤ l.length ∧ groupBytes sh.group = bytes (l.take 4580) ∧
    sh.me.val = (l[4580]!).val ∧ vectors sh = bytes (l.slice 4613 (l.length - 129)) ∧
    originBytes sh.origin = bytes (l.slice (l.length - 129) (l.length - 64)) := by
  obtain ⟨f, e⟩ := h
  have lt : sh.setup.val.length = 64 := sh.setup.property
  have len := congrArg List.length e
  rw [storedShare, List.length_append, front_length f, bytes_length, bytes_length, lt] at len
  have hl : 4742 ≤ l.length := by omega
  have p := congrArg bytes (pieces l hl)
  simp only [bytes_append, bytes_cons, bytes_nil, ← le_one] at p
  obtain ⟨e, -⟩ := List.append_inj' (e.symm.trans p) (by simp [lt]; omega)
  unfold front at e
  obtain ⟨e, e5⟩ := List.append_inj' e (by simp [Store.originBytes_length, List.slice]; omega)
  have o : sh.own.val.length = 32 := sh.own.property
  obtain ⟨e, e4⟩ := List.append_inj e (by simp [groupBytes_length f.group, List.slice]; omega)
  obtain ⟨e, -⟩ := List.append_inj e (by simp [groupBytes_length f.group]; omega)
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp [groupBytes_length f.group]; omega)
  have m := f.me
  have n := (sizes f.group.row).2.1
  exact ⟨hl, e1, Store.le_one_inj (by omega) (l[4580]!).hBounds e2, e4, e5⟩
theorem names_take (l : List U8) : NamesRow (bytes (l.take 4580)) ↔ NamesRow (bytes l) := by
  simp [NamesRow, bytes_take, List.take_take]
theorem names_group {g : Group} (h : FitGroup g) : NamesRow (groupBytes g) :=
  ⟨_, h.row, by simp [groupBytes, groupWith, List.append_assoc, profileBytes_length]⟩
end Secret

variable (W : Words64)
include W
theorem of_vectors_spec (g : Group) (me : Usize) (own : Array U8 32#usize) (b : Slice U8) (h : FitGroup g) :
    Share.of_vectors g me own b ⦃ r => match r with
    | .Ok sh => FitShare sh ∧ sh.group = g ∧ sh.me = me ∧ sh.own = own ∧ sh.origin = .Run ∧ vectors sh = bytes b.val
    | .Err e => e = .Malformed ∧ ¬ ∃ sh, FitShare sh ∧ sh.group = g ∧ sh.me = me ∧ vectors sh = bytes b.val ⦄ := by
  unfold Share.of_vectors
  refine all_words W h.row _ _ fun w hw => ?_
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨sh, f, e1, e2, _⟩ => ?_⟩
    have := f.me
    rw [e1, e2] at this
    scalar_tac
  have lt : me.val < g.profile.n.val := by scalar_tac
  step with vector_bytes_spec W g.profile h.row as ⟨len, hlen⟩
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨sh, f, e1, _, e3⟩ => ?_⟩
    have := vectors_length f
    rw [e3, e1, bytes_length] at this
    scalar_tac
  have hb : b.val.length = vectorBytes g.profile := by scalar_tac
  obtain ⟨-, hn, -, -, -, hwords⟩ := sizes h.row
  have big := umax W
  have hs := slots_val
  have hp := poly_val
  rw [vectorBytes, ← hw] at hb
  rw [← hw] at hwords
  have nw : g.profile.n.val * w.val ≤ 31 * 400 := Nat.mul_le_mul hn hwords
  have hb' : b.val.length = 16288 + 32 * w.val + 32 * (g.profile.n.val * 256) + 32 * (g.profile.n.val * w.val) +
      32 * (g.profile.n.val * 256) := by rw [hb]; ring
  step as ⟨a0, e0⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  step as ⟨a4, e4⟩
  step as ⟨i4, e5⟩
  step as ⟨i5, e6⟩
  rw [hs] at e6
  step as ⟨i6, e7⟩
  step as ⟨i7, e8⟩
  step as ⟨a5, e9⟩
  step with secret_polys_spec W b 0#usize 5#usize 0#u32 (by simp; omega) as ⟨v1, o1, l1, r1⟩
  step as ⟨a1, e10⟩
  step with secret_polys_spec W b a1 6#usize o1 (by simp; omega) as ⟨v2, o2, l2, r2⟩
  step with secret_f_spec W b a0 key.SLOTS o2 (by omega) as ⟨v3, o3, l3, r3⟩
  step as ⟨i9, e11⟩
  step as ⟨a3, e12⟩
  step with secret_k_spec b a3 w (by omega) as ⟨v4, l4, r4⟩
  step as ⟨i11, e13⟩
  rw [hs] at e13
  step with secret_f_spec W b a4 i11 o3 (by omega) as ⟨v5, o5, l5, r5⟩
  step as ⟨i12, e14⟩
  step with secret_k_spec b a5 i12 (by omega) as ⟨v6, l6, r6⟩
  step as ⟨i13, e15⟩
  have : i13.val * w.val = 32 * (g.profile.n.val * w.val) := by rw [e15]; ring
  step as ⟨i14, e16⟩
  step as ⟨a6, e17⟩
  step as ⟨i16, e18⟩
  rw [hs] at e18
  step with secret_f_spec W b a6 i16 o5 (by omega) as ⟨v7, o7, l7, r7⟩
  have sv := seven (bytes b.val) w.val g.profile.n.val (by simpa using hb)
  rw [show a1.val = 3680 by omega] at r2
  rw [show a0.val = 8096 by omega, hs] at r3
  rw [show a3.val = 16288 by omega] at r4
  rw [show a4.val = 16288 + 32 * w.val by omega, e13] at r5
  rw [show a5.val = 16288 + 32 * w.val + 32 * (g.profile.n.val * 256) by omega, e14] at r6
  rw [show a6.val = 16288 + 32 * w.val + 32 * (g.profile.n.val * 256) + 32 * (g.profile.n.val * w.val) by omega, e18] at r7
  simp only [ct.open, bind_tc_ok]
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨sh, f, e1, _, ev⟩ => ?_⟩
    subst e1
    have c {a n : ℕ} (h : a + n ≤ b.val.length) : (cut (bytes b.val) a n).length = n := cut_length (by simpa using h)
    obtain ⟨p1, p2, p3, -, p5, -, p7⟩ := parts f (ev.trans sv) (c (by omega)) (c (by omega)) (c (by omega)) (hw ▸ c (by omega)) (c (by omega))
      (hw ▸ c (by omega))
    have z1 := r1.2 rfl _ f.s1.1 ((reds_iff f.s1.1).1 f.s1.2) p1
    have z2 := r2.2 z1 _ f.s2.1 ((reds_iff f.s2.1).1 f.s2.2) p2
    have z3 := r3.2 z2 _ f.tag.1 f.tag.2 p3
    have z5 := r5.2 z3 _ (f.tags.1.trans (mul_comm ..)) f.tags.2 p5
    have z7 := r7.2 z5 _ (f.sigmas.1.trans (mul_comm ..)) f.sigmas.2 p7
    exact bne_iff_ne.1 ‹(o7 != 0#u32) = true› (UScalar.eq_of_val_eq z7)
  · have z7 : o7.val = 0 := by
      by_contra c
      exact ‹¬ (o7 != 0#u32) = true› (bne_iff_ne.2 fun e => c (e ▸ rfl))
    obtain ⟨z5, k7, p7⟩ := r7.1 z7
    obtain ⟨z3, k5, p5⟩ := r5.1 z5
    obtain ⟨z2, k3, p3⟩ := r3.1 z3
    obtain ⟨z1, k2, p2⟩ := r2.1 z2
    obtain ⟨-, k1, p1⟩ := r1.1 z1
    refine (spec_ok _).2 ⟨⟨h, lt, ⟨l1, (reds_iff l1).2 k1⟩, ⟨l2, (reds_iff l2).2 k2⟩, ⟨l3.trans hs, k3⟩, l4.trans hw,
      ⟨by dsimp only; omega, k5⟩, by dsimp only; rw [l6, e14, hw], by dsimp only; omega, k7⟩, rfl, rfl, rfl, rfl, ?_⟩
    rw [sv, vectors]
    dsimp only
    rw [bytesF_flat k3, bytesF_flat k5, bytesF_flat k7, p3, p5, p7, r4, r6]
    exact congrArg₂ (· ++ · ++ _ ++ _ ++ _ ++ _ ++ _) p1 p2
theorem holds_inj {b : Bytes} {sh sh' : Share} (h : Holds b sh) (h' : Holds b sh') : sh = sh' := by
  obtain ⟨f, e⟩ := h
  obtain ⟨f', e'⟩ := h'
  obtain ⟨e, et⟩ := List.append_inj' (e.symm.trans e') (by simp)
  unfold front at e
  obtain ⟨e, e5⟩ := List.append_inj' e (by simp [Store.originBytes_length])
  have o : sh.own.val.length = 32 := sh.own.property
  have o' : sh'.own.val.length = 32 := sh'.own.property
  obtain ⟨e, e4⟩ := List.append_inj e (by simp [groupBytes_length f.group, groupBytes_length f'.group])
  obtain ⟨e, e3⟩ := List.append_inj e (by simp [groupBytes_length f.group, groupBytes_length f'.group])
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp [groupBytes_length f.group, groupBytes_length f'.group])
  have eg := group_inj W f.group f'.group e1
  have m := f.me
  have m' := f'.me
  have n := (sizes f.group.row).2.1
  have n' := (sizes f'.group.row).2.1
  have em := Store.le_one_inj (by omega) (by omega) e2
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := vectors_inj f f' eg e4
  have eo := Store.originBytes_inj e5
  have es : sh.setup = sh'.setup := Aeneas.Std.Array.ext _ _ (bytes_injective et)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := sh
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := sh'
  dsimp only at *
  rw [eg, UScalar.eq_of_val_eq em, v1, v2, v3, v4, v5, v6, v7, Aeneas.Std.Array.ext _ _ (bytes_injective e3), es, eo]
theorem share_decode_spec (b : Slice U8) : Share.decode b ⦃ r => match r with
    | .Ok sh => Holds (bytes b.val) sh
    | .Err e => e = (if 4742 ≤ b.val.length ∧ ¬ NamesRow (bytes b.val) then .Order else .Malformed) ∧
        ¬ ∃ sh, Holds (bytes b.val) sh ⦄ := by
  have big := umax W
  unfold Share.decode
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  split
  · have c : ¬ 4742 ≤ b.val.length := by scalar_tac
    exact (spec_ok _).2 ⟨(if_neg fun h => c h.1).symm, fun ⟨sh, h⟩ => c (held h).1⟩
  have hl : 4742 ≤ b.val.length := by scalar_tac
  step as ⟨i6, e6⟩
  step as ⟨s, hs, ls⟩
  have hs : s.val = b.val.take 4580 := by rw [hs, e6]; simp [List.slice]
  step with group_decode_spec W s as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    obtain ⟨h1, h2⟩ := hr
    rw [hs] at h1 h2
    refine (spec_ok _).2 ⟨?_, fun ⟨sh, h⟩ => h2 ⟨_, h.1.group, (held h).2.1⟩⟩
    rw [h1, names_take]
    exact if_congr ⟨fun c => ⟨hl, c.2⟩, fun c => ⟨by simp; omega, c.2⟩⟩ rfl rfl
  | Ok g =>
    obtain ⟨fg, eg⟩ := hr
    rw [hs] at eg
    have nr : NamesRow (bytes b.val) := (names_take _).1 (eg ▸ names_group fg)
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, zeroize.Zeroizing.new, lift, Array.to_slice_mut, uncurry_apply_pair,
      zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref]
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨s2, hs2, l2⟩
    step as ⟨s3, e3⟩
    subst s3
    step as ⟨i11, e11⟩
    step as ⟨m, em⟩
    have em : m = b.val[4580]! := by rw [em, getElem!_pos _ _ (by omega)]; simp only [e11]
    step as ⟨z, ez⟩
    have ez : z.val = b.val.length - 129 := by simpa using ez
    step as ⟨i14, e14⟩
    step as ⟨i15, e15⟩
    step as ⟨s4, hs4, l4⟩
    rw [show i15.val = 4613 by omega, ez] at hs4
    rw [show i8.val = 4581 by omega, show i10.val = 4613 by omega] at hs2
    have eo := Array.from_slice_val (Array.repeat 32#usize 0#u8) s2 (by scalar_tac)
    step with of_vectors_spec W g _ _ s4 fg as ⟨r1, hr1⟩
    cases r1 with
    | Err e =>
      simp only [bind_tc_ok, Take.passed_on]
      obtain ⟨h1, h2⟩ := hr1
      refine (spec_ok _).2 ⟨h1.trans (if_neg fun c => c.2 nr).symm, fun ⟨sh, h⟩ => h2 ⟨sh, h.1, ?_, ?_, ?_⟩⟩
      · exact group_inj W h.1.group fg ((held h).2.1.trans eg.symm)
      · exact UScalar.eq_of_val_eq (by rw [(held h).2.2.1, U8.cast_Usize_val_eq, em])
      · rw [(held h).2.2.2.1, hs4]
    | Ok sh =>
      obtain ⟨f, g1, g2, g3, g4, g5⟩ := hr1
      have p := congrArg bytes (pieces b.val hl)
      simp only [bytes_append, bytes_cons, bytes_nil, ← le_one] at p
      rw [← eg, ← g1, ← hs2, ← eo, ← g3, ← hs4, ← g5, ← em, ← U8.cast_Usize_val_eq m, ← g2] at p
      simp only [bind_tc_ok]
      have lb : b.val.length ≤ Usize.max := b.property
      have zb : z.val + (65#usize : Usize).val ≤ Usize.max := by rw [show (65#usize : Usize).val = 65 from rfl]; omega
      step as ⟨i16, e16⟩
      step as ⟨s5, hs5, l5⟩
      rw [show i16.val = b.val.length - 64 by omega, ez] at hs5
      refine spec_bind (Store.origin_decode_spec s5) fun r2 hr2 => ?_
      cases r2 with
      | Err e =>
        simp only [bind_tc_ok, Take.passed_on]
        exact (spec_ok _).2 ⟨hr2.1.trans (if_neg fun c => c.2 nr).symm, fun ⟨x, h⟩ => hr2.2 ⟨_, hs5 ▸ (held h).2.2.2.2⟩⟩
      | Ok o =>
        simp only [bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair]
        step as ⟨i17, e17⟩
        step as ⟨s6, hs6, l6⟩
        have l64 : s6.val.length = 64 := by rw [hs6, List.length_drop]; omega
        step with core.slice.Slice.copy_from_slice.step_spec _ sh.setup.to_slice s6 (by show sh.setup.to_slice.val.length = s6.val.length; rw [l64]; simp) as ⟨s7, e7⟩
        subst s7
        have eb := Array.from_slice_val sh.setup s6 l64
        rw [show i17.val = b.val.length - 64 by omega] at hs6
        refine ⟨⟨f.group, f.me, f.s1, f.s2, f.tag, f.bitTag, f.tags, f.bitTags, f.sigmas⟩, ?_⟩
        have ho : originBytes o = bytes s5.val := hr2
        rw [p, ← hs5, ← ho, ← hs6, storedShare, front, eb]; rfl

end Refine.NunatakCores.Proof
