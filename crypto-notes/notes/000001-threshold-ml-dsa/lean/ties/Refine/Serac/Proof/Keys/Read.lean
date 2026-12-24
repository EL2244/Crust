import Refine.Serac.Proof.Keys.Group
import Refine.Serac.Proof.Keys.Place
import Refine.SeedEngine.Proof.PadsPrimes
/-! # A share from its vectors and from its stored form -/
noncomputable section
namespace Refine.Serac.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust serac Refine.SeedEngine Refine.SeedEngine.Proof Classical
open serac.profile (Profile Kind)
open Common (Bytes)
open serac.key (Group Share Place)
open Refine.NunatakCores (polyBytes bytesF bytesK publicKey deg Serves)
open Fips204 (Rq ml65 real expandA)
open Refine.Mldsa (vq AllRed IsMatrix used matrixOf read)
open Refine.NunatakCores.Proof.Keys (umax pack_length slots_val polyBytes_length bytesF_length bytesK_length push_byte full_slice append_loop grown publicKey_length publicKey_take reds polyBytes_flat matrix_eq)
variable {p : Profile}
open Refine.NunatakCores.Proof.Secret (cut cut_length cut_add reds_iff bytesF_flat bytesK_inj Reds)
open Keys Packed

namespace Keys
theorem rows_words {N : Usize} {v : List (Array U32 N)} : Ranged q N.val (rowsOf v) ↔ Reds v := by
  simp only [Ranged, rowsOf, List.forall_mem_map, Reds, Red, nats, List.length_map]
  exact forall₂_congr fun a _ => and_iff_right a.property
theorem rows_f {v : List seed_engine.fq.F} : Ranged q 11 (rowsOf (N := 11#usize) v) ↔ RedF v := rows_words (N := 11#usize)
theorem rows_planes {n : ℕ} {v : List (alloc.vec.Vec U64)} : Ranged (2 ^ 17) n (planes v) ↔ ∀ x ∈ v, x.val.length = n ∧ Under 17 x.val := by
  simp only [Ranged, planes, List.forall_mem_map, Under, nats, List.length_map]
theorem rows_one {l : List U64} : Ranged wideP 128 [nats l] ↔ l.length = 128 ∧ RedP l := by
  simp only [Ranged, List.forall_mem_singleton, RedP, nats, List.forall_mem_map, List.length_map]
theorem polyBytes_eq (v : List Mldsa.Poly) : polyBytes v = glued 23 (rowsOf v) := by simp [polyBytes, glued, rowsOf, List.flatMap_map]
theorem bytesF_eq {v : List seed_engine.fq.F} (h : RedF v) : bytesF v = glued 23 (rowsOf (N := 11#usize) v) := by
  rw [bytesF_flat h]; simp [NunatakCores.Proof.Secret.flat, glued, rowsOf, List.flatMap_map]
theorem rings_eq (v : List (alloc.vec.Vec U64)) : (v.flatMap fun x => pack 17 (nats x.val)) = glued 17 (planes v) := by
  simp [glued, planes, List.flatMap_map]
theorem gamma_eq (l : List ℕ) : pack 49 l = glued 49 [l] := by simp [glued]
theorem nats_injective {ty} : Function.Injective (nats (ty := ty)) := List.map_injective_iff.2 fun _ _ => UScalar.eq_of_val_eq
theorem words_inj {N : Usize} {a b : List (Array U32 N)} (e : rowsOf a = rowsOf b) : a = b :=
  List.map_injective_iff.2 (fun _ _ h => Std.Array.ext _ _ (nats_injective h)) e
theorem planes_inj {a b : List (alloc.vec.Vec U64)} (e : planes a = planes b) : a = b :=
  List.map_injective_iff.2 (fun _ _ h => alloc.vec.Vec.ext _ _ (nats_injective h)) e
/-- The nine parts of the vectors, for r bytes of rings, e = 0 or 1 own tag keys and n holders with tag keys. -/
theorem nine (b : Bytes) (r e n : ℕ) (h : b.length = 8880 + r + 8960 * e + 17152 * n) :
    b = cut b 0 (736 * 5) ++ cut b 3680 (736 * 6) ++ cut b 8096 r ++ cut b (8096 + r) 784 ++ cut b (8880 + r) (32 * (e * 256)) ++
      cut b (8880 + r + 8192 * e) (32 * (e * 24)) ++ cut b (8880 + r + 8960 * e) (32 * (n * 256)) ++
      cut b (8880 + r + 8960 * e + 8192 * n) (32 * (n * 24)) ++ cut b (8880 + r + 8960 * e + 8960 * n) (32 * (n * 256)) := by
  have k : b = cut b 0 (736 * 5 + 736 * 6 + r + 784 + 32 * (e * 256) + 32 * (e * 24) + 32 * (n * 256) + 32 * (n * 24) + 32 * (n * 256)) := by
    rw [cut, List.drop_zero, List.take_of_length_le (by omega)]
  conv_lhs => rw [k]
  rw [cut_add, cut_add, cut_add, cut_add, cut_add, cut_add, cut_add, cut_add]
  rw [show 0 + (736 * 5 + 736 * 6 + r) = 8096 + r by omega, show 0 + (736 * 5 + 736 * 6 + r + 784) = 8880 + r by omega,
    show 0 + (736 * 5 + 736 * 6 + r + 784 + 32 * (e * 256)) = 8880 + r + 8192 * e by omega,
    show 0 + (736 * 5 + 736 * 6 + r + 784 + 32 * (e * 256) + 32 * (e * 24)) = 8880 + r + 8960 * e by omega,
    show 0 + (736 * 5 + 736 * 6 + r + 784 + 32 * (e * 256) + 32 * (e * 24) + 32 * (n * 256)) = 8880 + r + 8960 * e + 8192 * n by omega,
    show 0 + (736 * 5 + 736 * 6 + r + 784 + 32 * (e * 256) + 32 * (e * 24) + 32 * (n * 256) + 32 * (n * 24)) =
      8880 + r + 8960 * e + 8960 * n by omega]
theorem pieces_of {sh : Share} (h : FitShare sh) {a b c d e g i j k : Bytes} (E : vectors sh = a ++ b ++ c ++ d ++ e ++ g ++ i ++ j ++ k)
    (la : a.length = 736 * 5) (lb : b.length = 736 * 6) (lc : c.length = slots sh.group.profile * (deg sh.group.profile.cores * 2720))
    (ld : d.length = 784) (le : e.length = 32 * (min 1 (tagged sh.group.profile) * 256)) (lg : g.length = 32 * (min 1 (tagged sh.group.profile) * 24))
    (li : i.length = 32 * (tagged sh.group.profile * 256)) (lj : j.length = 32 * (tagged sh.group.profile * 24)) :
    glued 23 (rowsOf sh.s1.val) = a ∧ glued 23 (rowsOf sh.s2.val) = b ∧ glued 17 (planes sh.ring.val) = c ∧
      glued 49 [nats sh.gamma.val] = d ∧ glued 23 (rowsOf (N := 11#usize) sh.tag.1.val) = e ∧ bytesK sh.tag.2.val = g ∧
      glued 23 (rowsOf (N := 11#usize) sh.tags.1.val) = i ∧ bytesK sh.tags.2.val = j ∧
      glued 23 (rowsOf (N := 11#usize) sh.sigmas.val) = k := by
  have l1 := polyBytes_length sh.s1.val
  have l2 := polyBytes_length sh.s2.val
  have l3 := rings_length fun x hx => (h.ring.2 x hx).1
  have l4 := pack_length 49 (nats sh.gamma.val)
  have l5 := bytesF_length h.tag.2.1
  have l6 := bytesK_length sh.tag.2.val
  have l7 := bytesF_length h.tags.2.1
  have l8 := bytesK_length sh.tags.2.val
  rw [h.s1.1] at l1; rw [h.s2.1] at l2; rw [h.ring.1, ← lc] at l3; rw [nats_length, h.gamma.1] at l4
  rw [h.tag.1, ← le] at l5; rw [h.tag.2.2, ← lg] at l6; rw [h.tags.1, ← li] at l7; rw [h.tags.2.2, ← lj] at l8
  unfold vectors at E
  obtain ⟨E, e9⟩ := List.append_inj E (by simp only [List.length_append]; omega)
  obtain ⟨E, e8⟩ := List.append_inj E (by simp only [List.length_append]; omega)
  obtain ⟨E, e7⟩ := List.append_inj E (by simp only [List.length_append]; omega)
  obtain ⟨E, e6⟩ := List.append_inj E (by simp only [List.length_append]; omega)
  obtain ⟨E, e5⟩ := List.append_inj E (by simp only [List.length_append]; omega)
  obtain ⟨E, e4⟩ := List.append_inj E (by simp only [List.length_append]; omega)
  obtain ⟨E, e3⟩ := List.append_inj E (by simp only [List.length_append]; omega)
  obtain ⟨e1, e2⟩ := List.append_inj E (by omega)
  rw [bytesF_eq h.tag.2.1] at e5; rw [bytesF_eq h.tags.2.1] at e7; rw [bytesF_eq h.sigmas.2] at e9
  exact ⟨polyBytes_eq _ ▸ e1, polyBytes_eq _ ▸ e2, rings_eq _ ▸ e3, gamma_eq _ ▸ e4, e5, e6, e7, e8, e9⟩
theorem q_le : q ≤ 2 ^ 23 := by decide
theorem vectors_inj {sh sh' : Share} (h : FitShare sh) (h' : FitShare sh') (eg : sh.group = sh'.group) (e : vectors sh = vectors sh') :
    sh.s1 = sh'.s1 ∧ sh.s2 = sh'.s2 ∧ sh.ring = sh'.ring ∧ sh.gamma = sh'.gamma ∧ sh.tag = sh'.tag ∧ sh.tags = sh'.tags ∧ sh.sigmas = sh'.sigmas := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := pieces_of h e (by rw [polyBytes_length, h'.s1.1]) (by rw [polyBytes_length, h'.s2.1])
    (by rw [rings_length fun x hx => (h'.ring.2 x hx).1, h'.ring.1, eg]) (by rw [pack_length, nats_length, h'.gamma.1])
    (by rw [bytesF_length h'.tag.2.1, h'.tag.1, eg]) (by rw [bytesK_length, h'.tag.2.2, eg])
    (by rw [bytesF_length h'.tags.2.1, h'.tags.1, eg]) (by rw [bytesK_length, h'.tags.2.2, eg])
  rw [bytesF_eq h'.tag.2.1] at e5; rw [bytesF_eq h'.tags.2.1] at e7; rw [bytesF_eq h'.sigmas.2] at e9
  rw [polyBytes_eq] at e1 e2; rw [rings_eq] at e3; rw [gamma_eq] at e4
  have same {N : Usize} {a b : alloc.vec.Vec (Array U32 N)} (ha : Reds a.val) (hb : Reds b.val) (l : a.val.length = b.val.length)
      (e : glued 23 (rowsOf a.val) = glued 23 (rowsOf b.val)) : a = b :=
    alloc.vec.Vec.ext _ _ (words_inj (glued_inj q_le (rows_words.2 ha) (rows_words.2 hb) (by simpa [rowsOf] using l) e))
  refine ⟨same ((reds_iff h.s1.1).1 h.s1.2) ((reds_iff h'.s1.1).1 h'.s1.2) (h.s1.1.trans h'.s1.1.symm) e1,
    same ((reds_iff h.s2.1).1 h.s2.2) ((reds_iff h'.s2.1).1 h'.s2.2) (h.s2.1.trans h'.s2.1.symm) e2, ?_, ?_,
    Prod.ext (same (N := 11#usize) h.tag.2.1 h'.tag.2.1 (h.tag.1.trans (eg ▸ h'.tag.1.symm)) e5) (alloc.vec.Vec.ext _ _ (bytesK_inj e6)),
    Prod.ext (same (N := 11#usize) h.tags.2.1 h'.tags.2.1 (h.tags.1.trans (eg ▸ h'.tags.1.symm)) e7) (alloc.vec.Vec.ext _ _ (bytesK_inj e8)),
    same (N := 11#usize) h.sigmas.2 h'.sigmas.2 (h.sigmas.1.trans (eg ▸ h'.sigmas.1.symm)) e9⟩
  · exact alloc.vec.Vec.ext _ _ (planes_inj (glued_inj le_rfl (rows_planes.2 h.ring.2) (rows_planes.2 (eg ▸ h'.ring.2))
      (by simpa [planes] using h.ring.1.trans (eg ▸ h'.ring.1.symm)) e3))
  · exact alloc.vec.Vec.ext _ _ (nats_injective (List.cons.inj (glued_inj (by decide) (rows_one.2 h.gamma) (rows_one.2 h'.gamma) rfl e4)).1)
theorem pieces (l : List U8) (h : 4807 ≤ l.length) : l = l.take 4645 ++ [l[4645]!] ++ l.slice 4646 4678 ++ l.slice 4678 (l.length - 129) ++
    l.drop (l.length - 129) := by
  have one (i : ℕ) (hi : i < l.length) : l.take (i + 1) = l.take i ++ [l[i]!] := by
    rw [List.take_succ_eq_append_getElem hi, getElem!_pos l i hi]
  have run (i j : ℕ) (hij : i ≤ j) : l.take j = l.take i ++ l.slice i j := by
    rw [List.slice, ← List.take_add, Nat.add_sub_cancel' hij]
  rw [← one 4645 (by omega), ← run _ _ (by omega), ← run _ _ (by omega), List.take_append_drop]
/-- The last 129 bytes of the stored form. -/
def tail (sh : Share) : Bytes := originBytes sh.origin ++ bytes sh.keys.val
theorem tail_length (sh : Share) : (tail sh).length = 129 := by simp [tail, Store.originBytes_length]
theorem tail_inj {sh sh' : Share} (e : tail sh = tail sh') : sh.origin = sh'.origin ∧ sh.keys = sh'.keys := by
  obtain ⟨e1, e2⟩ := List.append_inj e (by simp [Store.originBytes_length])
  exact ⟨Store.originBytes_inj e1, Std.Array.ext _ _ (bytes_injective e2)⟩
theorem stored_eq (sh : Share) : storedShare sh = groupBytes sh.group ++ le 1 sh.me.val ++ bytes sh.own.val ++ vectors sh ++ tail sh := by
  simp only [storedShare, shareBody, tail, List.append_assoc]
theorem stored_parts {sh : Share} (f : FitShare sh) {a b c d e : Bytes} (E : storedShare sh = a ++ b ++ c ++ d ++ e) (la : a.length = 4645)
    (lb : b.length = 1) (lc : c.length = 32) (le' : e.length = 129) :
    groupBytes sh.group = a ∧ le 1 sh.me.val = b ∧ bytes sh.own.val = c ∧ vectors sh = d ∧ tail sh = e := by
  rw [stored_eq] at E
  obtain ⟨E, e5⟩ := List.append_inj' E ((tail_length _).trans le'.symm)
  obtain ⟨E, e4⟩ := List.append_inj E (by simp [groupBytes_length f.group, la, lb, lc])
  obtain ⟨E, e3⟩ := List.append_inj E (by simp [groupBytes_length f.group, la, lb])
  obtain ⟨e1, e2⟩ := List.append_inj E (by simp [groupBytes_length f.group, la])
  exact ⟨e1, e2, e3, e4, e5⟩
theorem held {l : List U8} {sh : Share} (f : FitShare sh) (e : storedShare sh = bytes l) : 4807 ≤ l.length ∧
    groupBytes sh.group = bytes (l.take 4645) ∧ sh.me.val = (l[4645]!).val ∧ vectors sh = bytes (l.slice 4678 (l.length - 129)) ∧
    tail sh = bytes (l.drop (l.length - 129)) := by
  have len := congrArg List.length e
  rw [stored_length f, bytes_length] at len
  have hl : 4807 ≤ l.length := by omega
  have p := congrArg bytes (pieces l hl)
  simp only [bytes_append, bytes_cons, bytes_nil, ← le_one] at p
  obtain ⟨e1, e2, -, e4, e5⟩ := stored_parts f (e.trans p) (by simp; omega) (by simp) (by simp [List.slice]; omega) (by simp; omega)
  have m := f.me
  have n := f.group.row.sizes
  exact ⟨hl, e1, Store.le_one_inj (by omega) (l[4645]!).hBounds e2, e4, e5⟩
theorem names_take (l : List U8) : NamesRow (bytes (l.take 4645)) ↔ NamesRow (bytes l) := by
  simp [NamesRow, bytes_take, List.take_take]
end Keys

@[step] theorem of_vectors_spec (W : Words64) (g : Group) (j : Usize) (b : Slice U8) (h : FitGroup g) : Share.of_vectors g j b ⦃ r => match r with
    | .Ok sh => FitShare sh ∧ sh.group = g ∧ sh.me = j ∧ vectors sh = bytes b.val ∧ bytes sh.own.val = List.replicate 32 0 ∧
        sh.origin = .Run ∧ bytes sh.keys.val = List.replicate 64 0
    | .Err e => e = .Malformed ∧ ¬ ∃ sh, FitShare sh ∧ sh.group = g ∧ sh.me = j ∧ vectors sh = bytes b.val ⦄ := by
  unfold Share.of_vectors
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨sh, f, e1, e2, _⟩ => ?_⟩
    have : sh.me.val < sh.group.profile.cores.n.val := f.me
    rw [e1, e2] at this
    scalar_tac
  have lt : j.val < g.profile.cores.n.val := by scalar_tac
  step with vector_bytes_spec W h.row as ⟨len, hlen⟩
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨sh, f, e1, _, e3⟩ => ?_⟩
    have := vectors_length f
    rw [e3, e1, bytes_length] at this
    scalar_tac
  have hb : b.val.length = vectorBytes g.profile := by scalar_tac
  have big := umax W
  have hs := slots_val; have hw := Keys.words_val; have hg := gamma_val; have hN := nonce_val
  have ht := tagged_le h.row
  have hd := deg_le h.row
  obtain ⟨R, hR⟩ : ∃ R, R = deg g.profile.cores * 2720 * slots g.profile := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e, e = min 1 (tagged g.profile) := ⟨_, rfl⟩
  have hb : b.val.length = 8880 + R + 8960 * e + 17152 * tagged g.profile := by rw [hb, vectorBytes, ← he, mul_comm (slots _), ← hR]; omega
  simp only [show Place.Insts.CoreDefaultDefault.default = ok ⟨0#usize, 0#u64⟩ from rfl, bind_tc_ok]
  step with tagged_spec h.row as ⟨n, hn⟩
  step with polys_spec W ⟨0#usize, 0#u64⟩ b 5#usize (by simp; omega) as ⟨v1, a1, l1, p1, r1⟩
  have p1 : a1.at.val = 3680 := p1
  step with polys_spec W a1 b 6#usize (by simp; omega) as ⟨v2, a2, l2, p2, r2⟩
  have p2 : a2.at.val = 8096 := by rw [p2, p1]
  step with NunatakCores.Proof.small_spec' h.row.cores as ⟨E, hE⟩
  have hE := hE.2.1
  step as ⟨i2, e2⟩
  rw [hE, hN] at e2
  step with rings_spec W a2 b g.profile.cores.slots i2 (w := deg g.profile.cores * 2720) (by omega) (by omega) (by rw [← hR]; omega)
    as ⟨v3, a3, l3, p3, r3⟩
  rw [← hR, p2] at p3 r3
  step with alloc.vec.from_elem_spec core.clone.CloneU64 0#u64 deposits.GAMMA rfl as ⟨z, _, hz⟩
  have hz : z.slice.val.length = 128 := hz.trans hg
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  step with Pads.prime_spec as ⟨P, hP⟩
  step with values_spec W a3 b z.slice 49#usize P (n := 784) (by rw [hz]; rfl) (by omega) (by omega) (by simp) (by rw [hP]; decide) (by omega)
    as ⟨a4, v4, l4, p4, _, r4⟩
  rw [hz] at l4 r4
  rw [hP, ← Pads.wideP_val, p3] at r4
  have each := (spec_ok _).1 (each_spec n)
  rw [hn, ← he] at each
  step as ⟨i5, e5⟩
  rw [each, hs] at e5
  step with f_spec W a4 b i5 (by omega) as ⟨v5, a5, l5, p5, r5⟩
  step as ⟨i7, e7⟩
  rw [each, hw] at e7
  step with k_spec a5 b i7 (by omega) as ⟨v6, a6, l6, p6, o6, r6⟩
  step as ⟨i8, e8⟩
  rw [hn, hs] at e8
  step with f_spec W a6 b i8 (by omega) as ⟨v7, a7, l7, p7, r7⟩
  step as ⟨i9, e9⟩
  rw [hn, hw] at e9
  step with k_spec a7 b i9 (by omega) as ⟨v8, a8, l8, p8, o8, r8⟩
  step as ⟨i10, e10⟩
  rw [hn, hs] at e10
  step with f_spec W a8 b i10 (by omega) as ⟨v9, a9, l9, p9, r9⟩
  have sv := nine (bytes b.val) R e (tagged g.profile) (by simpa using hb)
  rw [p1] at r2
  rw [show a4.at.val = 8880 + R by omega, e5] at r5
  rw [show a5.at.val = 8880 + R + 8192 * e by omega, e7] at r6
  rw [show a6.at.val = 8880 + R + 8960 * e by omega, e8, o6] at r7
  rw [show a7.at.val = 8880 + R + 8960 * e + 8192 * tagged g.profile by omega, e9] at r8
  rw [show a8.at.val = 8880 + R + 8960 * e + 8960 * tagged g.profile by omega, e10, o8] at r9
  simp only [ct.open, bind_tc_ok]
  split
  · refine (spec_ok _).2 ⟨rfl, fun ⟨sh, f, e1, _, ev⟩ => ?_⟩
    subst e1
    have c {a n : ℕ} (h : a + n ≤ b.val.length) : (cut (bytes b.val) a n).length = n := cut_length (by simpa using h)
    obtain ⟨q1, q2, q3, q4, q5, -, q7, -, q9⟩ := pieces_of f (ev.trans sv) (c (by omega)) (c (by omega))
      ((c (by omega)).trans (hR.trans (mul_comm ..))) (c (by omega)) (he ▸ c (by omega)) (he ▸ c (by omega)) (c (by omega)) (c (by omega))
    have z1 := r1.2 rfl _ (by simpa [rowsOf] using f.s1.1) (rows_words.2 ((reds_iff f.s1.1).1 f.s1.2)) q1
    have z2 := r2.2 z1 _ (by simpa [rowsOf] using f.s2.1) (rows_words.2 ((reds_iff f.s2.1).1 f.s2.2)) q2
    have z3 := r3.2 z2 _ (by simpa [planes] using f.ring.1) (rows_planes.2 (e2 ▸ f.ring.2)) q3
    have z4 := r4.2 z3 _ rfl (rows_one.2 f.gamma) q4
    have z5 := r5.2 z4 _ ((List.length_map _).trans (he ▸ f.tag.1)) (rows_f.2 f.tag.2.1) q5
    have z7 := r7.2 z5 _ ((List.length_map _).trans f.tags.1) (rows_f.2 f.tags.2.1) q7
    have z9 := r9.2 z7 _ ((List.length_map _).trans f.sigmas.1) (rows_f.2 f.sigmas.2) q9
    exact bne_iff_ne.1 ‹(a9.over != 0#u64) = true› (UScalar.eq_of_val_eq z9)
  · have z9 : a9.over.val = 0 := by
      by_contra c
      exact ‹¬ (a9.over != 0#u64) = true› (bne_iff_ne.2 fun e => c (e ▸ rfl))
    obtain ⟨z7, k9, q9⟩ := r9.1 z9
    obtain ⟨z5, k7, q7⟩ := r7.1 z7
    obtain ⟨z4, k5, q5⟩ := r5.1 z5
    obtain ⟨z3, k4, q4⟩ := r4.1 z4
    obtain ⟨z2, k3, q3⟩ := r3.1 z3
    obtain ⟨z1, k2, q2⟩ := r2.1 z2
    obtain ⟨-, k1, q1⟩ := r1.1 z1
    have k5 := rows_f.1 k5
    have k7 := rows_f.1 k7
    have k9 := rows_f.1 k9
    refine (spec_ok _).2 ⟨⟨h, lt, ⟨l1, (reds_iff l1).2 (rows_words.1 k1)⟩, ⟨l2, (reds_iff l2).2 (rows_words.1 k2)⟩,
      ⟨l3, e2 ▸ rows_planes.1 k3⟩, rows_one.1 k4, ⟨he ▸ l5.trans e5, k5, he ▸ l6.trans e7⟩, ⟨l7.trans e8, k7, l8.trans e9⟩, l9.trans e10, k9⟩,
      rfl, rfl, ?_, by simp [bytes]; rfl, rfl, by simp [bytes]; rfl⟩
    rw [sv, vectors]
    dsimp only
    rw [bytesF_eq k5, bytesF_eq k7, bytesF_eq k9, polyBytes_eq, polyBytes_eq, rings_eq, gamma_eq, q2, q3, q5, q7, q9, r6, r8]
    exact congrArg₂ (· ++ _ ++ _ ++ · ++ _ ++ _ ++ _ ++ _ ++ _) q1 q4
theorem stored_inj (W : Words64) {sh sh' : Share} (h : FitShare sh) (h' : FitShare sh') (e : storedShare sh = storedShare sh') : sh = sh' := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := stored_parts h (e.trans (stored_eq _)) (groupBytes_length h'.group) (by simp) (by simp) (tail_length _)
  have eg := group_inj W h.group h'.group e1
  have m := h.me
  have m' := h'.me
  have n := h.group.row.sizes
  have n' := h'.group.row.sizes
  have em := Store.le_one_inj (by omega) (by omega) e2
  obtain ⟨v1, v2, v3, v4, v5, v6, v7⟩ := vectors_inj h h' eg e4
  obtain ⟨es, ek⟩ := tail_inj e5
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := sh
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _⟩ := sh'
  dsimp only at *
  rw [eg, UScalar.eq_of_val_eq em, v1, v2, v3, v4, v5, v6, v7, Aeneas.Std.Array.ext _ _ (bytes_injective e3), es, ek]
@[step] theorem share_decode_spec (W : Words64) (b : Slice U8) : Share.decode b ⦃ r => match r with
    | .Ok sh => FitShare sh ∧ storedShare sh = bytes b.val
    | .Err e => e = (if 4807 ≤ b.val.length ∧ ¬ NamesRow (bytes b.val) then .Order else .Malformed) ∧
        ¬ ∃ sh, FitShare sh ∧ storedShare sh = bytes b.val ⦄ := by
  have big := umax W
  unfold Share.decode
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  split
  · have c : ¬ 4807 ≤ b.val.length := by scalar_tac
    exact (spec_ok _).2 ⟨(if_neg fun h => c h.1).symm, fun ⟨sh, f, h⟩ => c (held f h).1⟩
  have hl : 4807 ≤ b.val.length := by scalar_tac
  step as ⟨i6, e6⟩
  step as ⟨s, hs, ls⟩
  have hs : s.val = b.val.take 4645 := by rw [hs, e6]; simp [List.slice]
  step with group_decode_spec W s as ⟨r, hr⟩
  cases r with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
    obtain ⟨h1, h2⟩ := hr
    rw [hs] at h1 h2
    refine (spec_ok _).2 ⟨?_, fun ⟨sh, f, h⟩ => h2 ⟨_, f.group, (held f h).2.1⟩⟩
    rw [h1, names_take]
    exact if_congr ⟨fun c => ⟨hl, c.2⟩, fun c => ⟨by simp; omega, c.2⟩⟩ rfl rfl
  | Ok g =>
    obtain ⟨fg, eg⟩ := hr
    rw [hs] at eg
    have nr : NamesRow (bytes b.val) := (names_take _).1 (eg ▸ names_group fg)
    have bad : seed_engine.Abort.Malformed = if 4807 ≤ b.val.length ∧ ¬ NamesRow (bytes b.val) then .Order else .Malformed :=
      (if_neg fun c => c.2 nr).symm
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair]
    step as ⟨z, ez⟩
    have ez : z.val = b.val.length - 129 := by simpa using ez
    step as ⟨i11, e11⟩
    step as ⟨m, em⟩
    have em : m = b.val[4645]! := by rw [em, getElem!_pos _ _ (by omega)]; simp only [e11]
    step as ⟨i14, e14⟩
    step as ⟨i15, e15⟩
    step as ⟨s4, hs4, l4⟩
    rw [show i15.val = 4678 by omega, ez] at hs4
    step with of_vectors_spec W g _ s4 fg as ⟨r1, hr1⟩
    cases r1 with
    | Err e =>
      simp only [bind_tc_ok, Take.passed_on]
      obtain ⟨h1, h2⟩ := hr1
      refine (spec_ok _).2 ⟨h1.trans bad, fun ⟨sh, f, h⟩ => h2 ⟨sh, f, ?_, ?_, ?_⟩⟩
      · exact group_inj W f.group fg ((held f h).2.1.trans eg.symm)
      · exact UScalar.eq_of_val_eq (by rw [(held f h).2.2.1, U8.cast_Usize_val_eq, em])
      · rw [(held f h).2.2.2.1, hs4]
    | Ok sh =>
      obtain ⟨f, g1, g2, g5, -⟩ := hr1
      simp only [bind_tc_ok]
      step as ⟨i7, e7⟩
      step as ⟨i8, e8⟩
      step as ⟨i9, e9⟩
      step as ⟨i10, e10⟩
      step as ⟨s2, hs2, l2⟩
      step as ⟨s3, e3⟩
      subst s3
      rw [show i8.val = 4646 by omega, show i10.val = 4678 by omega] at hs2
      have eo := Array.from_slice_val sh.own s2 (by scalar_tac)
      have p := congrArg bytes (pieces b.val hl)
      simp only [bytes_append, bytes_cons, bytes_nil, ← le_one] at p
      rw [← eg, ← g1, ← hs2, ← eo, ← hs4, ← g5, ← em, ← U8.cast_Usize_val_eq m, ← g2] at p
      have lb : b.val.length ≤ Usize.max := b.property
      have zb : z.val + (65#usize : Usize).val ≤ Usize.max := by rw [show (65#usize : Usize).val = 65 from rfl]; omega
      step as ⟨i17, e17⟩
      step as ⟨s5, hs5, l5⟩
      rw [show i17.val = b.val.length - 64 by omega, ez] at hs5
      have dr : b.val.drop (b.val.length - 129) = s5.val ++ b.val.drop (b.val.length - 64) := by
        rw [hs5, List.slice, show b.val.length - 64 = b.val.length - 129 + (b.val.length - 64 - (b.val.length - 129)) by omega, ← List.drop_drop]
        simp
      have l5 : s5.val.length = 65 := by rw [hs5, List.slice, List.length_take, List.length_drop]; omega
      refine spec_bind (Store.origin_decode_spec s5) fun r2 hr2 => ?_
      cases r2 with
      | Err e =>
        simp only [bind_tc_ok, Take.passed_on]
        refine (spec_ok _).2 ⟨hr2.1.trans bad, fun ⟨u, fu, h⟩ => hr2.2 ⟨u.origin, ?_⟩⟩
        have t := (held fu h).2.2.2.2
        rw [dr, bytes_append, tail] at t
        exact (List.append_inj t (by simp [Store.originBytes_length, l5])).1
      | Ok o =>
        simp only [bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair]
        step as ⟨i18, e18⟩
        step as ⟨s6, hs6, l6⟩
        have l64 : s6.val.length = 64 := by rw [hs6, List.length_drop]; omega
        step with core.slice.Slice.copy_from_slice.step_spec _ sh.keys.to_slice s6
          (by show sh.keys.to_slice.val.length = s6.val.length; rw [l64]; simp) as ⟨s7, e7⟩
        subst s7
        have eb := Array.from_slice_val sh.keys s6 l64
        rw [show i18.val = b.val.length - 64 by omega] at hs6
        refine ⟨FitShare.with' f _ _ _, ?_⟩
        have ho : originBytes o = bytes s5.val := hr2
        rw [p, dr, bytes_append, ← ho, ← hs6, ← eb, stored_eq]; rfl

end Refine.Serac.Proof
