import Refine.FrazilRobust.Proof.Audit.Sets
/-! # Openings in bytes -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Values
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group)
open frazil.sources (Want)
open frazil_robust.commit (At)
open Common (Bytes Vec)
open Refine.Mldsa (Gives)
open Rust.Scalar Refine.SeedEngine.Proof Refine.Frazil.Proof.Commit
open Refine.SeedEngine.Proof.Roots (sget vget vmut set_same set_other)
open Refine.SeedEngine.Proof.Gr (nats_at aget each_loop mask_spec)
open seed_engine (Abort)
open frazil_robust.letter (Reader)
open Refine.SeedEngine.Batch.Proof.Codes (unpack_some unpack_pack unpackQ_some unpackQ_pack unpackBits_some chunks chunk_length kBytes_kOf)
variable {p : Profile}

/-- The fields of o stand in b one after another, for t keys and c centres in part 0. -/
structure Laid (t c : ℕ) (b : Bytes) (o : Shown) : Prop where
  salt : 32 ≤ b.length ∧ b.take 32 = o.salt
  keys : 32 * t ≤ (b.drop 32).length ∧ elementsIn ((b.drop 32).take (32 * t)) = o.keys
  first : (c * 17 + 7) / 8 ≤ ((b.drop 32).drop (32 * t)).length ∧ unpack 17 c (((b.drop 32).drop (32 * t)).take ((c * 17 + 7) / 8)) = some o.first
  second : 3072 ≤ (((b.drop 32).drop (32 * t)).drop ((c * 17 + 7) / 8)).length ∧
    unpack 16 1536 ((((b.drop 32).drop (32 * t)).drop ((c * 17 + 7) / 8)).take 3072) = some o.second
  mask : unpackQ 1280 ((((b.drop 32).drop (32 * t)).drop ((c * 17 + 7) / 8)).drop 3072) = some o.mask

theorem laid_iff {x : Site} {j : ℕ} {b : Bytes} {o : Shown} : Laid p.t.val (x.sent 0 j) b o ↔ o.Fits p x j ∧ o.bytes = b := by
  constructor
  · rintro ⟨⟨l1, e1⟩, ⟨l2, e2⟩, ⟨-, e3⟩, ⟨-, e4⟩, e5⟩
    obtain ⟨-, a1, a2, a3⟩ := unpack_some e3
    obtain ⟨-, b1, b2, b3⟩ := unpack_some e4
    obtain ⟨-, c1, c2, c3⟩ := unpackQ_some e5
    have l2 : ((b.drop 32).take (32 * p.t.val)).length = 32 * p.t.val := by rw [List.length_take]; omega
    refine ⟨⟨⟨by rw [← e1, List.length_take]; omega, by rw [← e2, elementsIn_length, l2]; omega⟩, ⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩, ?_⟩
    rw [Shown.bytes, a3, b3, c3, ← e1, ← e2, flat_elements l2]
    simp only [List.append_assoc, List.take_append_drop]
  · rintro ⟨⟨⟨l1, l2⟩, ⟨a1, a2⟩, ⟨b1, b2⟩, c1, c2⟩, e⟩
    simp only [Shown.bytes, List.append_assoc] at e
    obtain ⟨s1, s2, e⟩ := cut l1 e
    obtain ⟨k1, k2, e⟩ := cut (n := 32 * p.t.val) (by rw [(chunkK _).1, l2]) e.symm
    obtain ⟨f1, f2, e⟩ := cut (n := (x.sent 0 j * 17 + 7) / 8) (by rw [pack_length, a1]) e.symm
    obtain ⟨g1, g2, e⟩ := cut (n := 3072) (by rw [pack_length, b1]) e.symm
    exact ⟨⟨s1, s2⟩, ⟨k1, by rw [k2, elements_flat]⟩, ⟨f1, by rw [f2, ← a1, unpack_pack a2]⟩, ⟨g1, by rw [g2, ← b1, unpack_pack b2]⟩,
      by rw [e, ← c1, unpackQ_pack c2]⟩
theorem Laid.same {t c b} {o o' : Shown} (h : Laid t c b o) (h' : Laid t c b o') : o = o' := by
  obtain ⟨_, _, _, _, _⟩ := o
  obtain ⟨_, _, _, _, _⟩ := o'
  simp only [Shown.mk.injEq]
  exact ⟨h.salt.2.symm.trans h'.salt.2, h.keys.2.symm.trans h'.keys.2, Option.some.inj (h.first.2.symm.trans h'.first.2),
    Option.some.inj (h.second.2.symm.trans h'.second.2), Option.some.inj (h.mask.symm.trans h'.mask)⟩
theorem shown_some {x : Site} {j : ℕ} {b : Bytes} {o : Shown} (h : Laid p.t.val (x.sent 0 j) b o) : shownOf p x j b = some o := by
  have e : ∃ o : Shown, o.Fits p x j ∧ o.bytes = b := ⟨o, laid_iff.1 h⟩
  rw [shownOf, dif_pos e, (laid_iff.2 e.choose_spec).same h]
theorem shown_none {x : Site} {j : ℕ} {b : Bytes} (h : ∀ o, ¬ Laid p.t.val (x.sent 0 j) b o) :
    (ok (.Err .Malformed) : Result (core.result.Result audit.Opening Abort)) ⦃ r => Matches (shownIn · = ·) r (orElse .Malformed (shownOf p x j b)) ⦄ :=
  (spec_ok _).2 (Take.refuse (dif_neg fun ⟨o, ho⟩ => h o (laid_iff.2 ho)))

theorem opening_bytes (W : Words64) (hp : Robust p) (a : At) (j : Usize) (hj : j.val < 32) :
    audit.Opening.bytes p a j ⦃ r => r.val = openingSize p (siteIn a) j.val ⦄ := by
  have := hp.numbers
  have := sent_le (siteIn a) j.val
  have := usize_big
  unfold audit.Opening.bytes openingSize
  refine spec_bind (size_spec p 1#usize (by simp)) fun t ht => ?_
  replace ht : t.val = p.t.val := ht.trans hp.panels.2.2
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  refine spec_bind (places_spec a 0#usize j (by simp) hj) fun n hn => ?_
  replace hn : n.val = (siteIn a).sent 0 j.val := hn
  refine spec_bind (SeedEngine.Proof.bytes_spec W n 17#usize (by omega) (by simp)) fun b hb => ?_
  replace hb : b.val = (n.val * 17 + 7) / 8 := hb
  step as ⟨i5, e5⟩
  refine spec_bind (Frazil.Proof.places_spec 1#usize (by simp)) fun m hm => ?_
  replace hm : m.val = 1536 := hm
  refine spec_bind (SeedEngine.Proof.bytes_spec W m 16#usize (by omega) (by simp)) fun c hc => ?_
  replace hc : c.val = (m.val * 16 + 7) / 8 := hc
  step as ⟨i8, e8⟩
  step as ⟨r, hr⟩
  omega

theorem opening_take (W : Words64) (hp : Robust p) (a : At) (j : Usize) (hj : j.val < 32) (b : Slice U8) :
    audit.Opening.take p a j b ⦃ r => Matches (shownIn · = ·) r (orElse .Malformed (shownOf p (siteIn a) j.val (bytes b.val))) ⦄ := by
  have := hp.numbers
  have := sent_le (siteIn a) j.val
  have := usize_big
  unfold audit.Opening.take
  refine spec_bind (places_spec a 0#usize j (by simp) hj) fun n hn => ?_
  replace hn : n.val = (siteIn a).sent 0 j.val := hn
  simp only [lift, Array.to_slice_mut, bind_tc_ok, Std.uncurry_apply_pair]
  obtain ⟨l, e⟩ | ⟨y, r1, e, l1, hy, h1⟩ := take_rest 0#usize b 32#usize ⟨by simp, List.drop_zero⟩ <;>
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, branch_ok, branch_err, residual_err]
  · exact shown_none fun o h => absurd h.salt.1 (not_le.2 l)
  have ly : y.val.length = 32 := by rw [← bytes_length, hy, List.length_take]; exact min_eq_left l1
  refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ y (by simp [Slice.length, ly])) fun s hs => ?_
  refine spec_bind (size_spec p 1#usize (by simp)) fun t ht => ?_
  replace ht : t.val = p.t.val := ht.trans hp.panels.2.2
  step as ⟨i1, e1⟩
  rw [ht] at e1
  obtain ⟨l, e⟩ | ⟨y2, r2, e, l2, hy2, h2⟩ := take_rest r1 b i1 h1 <;>
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, branch_ok, branch_err, residual_err]
  · exact shown_none fun o h => absurd h.keys.1 (not_le.2 (e1 ▸ l))
  refine spec_bind (elements_spec y2) fun keys hk => ?_
  refine spec_bind (SeedEngine.Proof.bytes_spec W n 17#usize (by omega) (by simp)) fun i2 e2 => ?_
  replace e2 : i2.val = ((siteIn a).sent 0 j.val * 17 + 7) / 8 := hn ▸ e2
  rw [e1] at l2 hy2 h2
  obtain ⟨l, e⟩ | ⟨y3, r3, e, l3, hy3, h3⟩ := take_rest r2 b i2 h2 <;>
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, branch_ok, branch_err, residual_err]
  · exact shown_none fun o h => absurd h.first.1 (not_le.2 (e2 ▸ l))
  rw [e2] at l3 hy3 h3
  refine spec_bind (take_wide_spec W y3 n 17#usize (by omega) (by simp)) fun r hr => ?_
  rw [hy3, hn] at hr
  obtain ⟨rfl, u⟩ | ⟨v3, u3, rfl, q3, hv3⟩ := Take.cases hr <;> simp only [bind_tc_ok, branch_ok, branch_err, residual_err]
  · exact shown_none fun o h => nomatch u.symm.trans h.first.2
  refine spec_bind (Frazil.Proof.places_spec 1#usize (by simp)) fun m hm => ?_
  replace hm : m.val = 1536 := hm
  refine spec_bind (SeedEngine.Proof.bytes_spec W m 16#usize (by omega) (by simp)) fun i4 e4 => ?_
  replace e4 : i4.val = 3072 := by rw [e4, hm]; rfl
  obtain ⟨l, e⟩ | ⟨y4, r4, e, l4, hy4, h4⟩ := take_rest r3 b i4 h3 <;>
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, branch_ok, branch_err, residual_err]
  · exact shown_none fun o h => absurd h.second.1 (not_le.2 (e4 ▸ l))
  rw [e4] at l4 hy4 h4
  refine spec_bind (Frazil.Proof.places_spec 1#usize (by simp)) fun m' hm' => ?_
  replace hm' : m'.val = 1536 := hm'
  refine spec_bind (take_wide_spec W y4 m' 16#usize (by omega) (by simp)) fun r hr => ?_
  rw [hy4, hm'] at hr
  obtain ⟨rfl, u⟩ | ⟨v4, u4, rfl, q4, hv4⟩ := Take.cases hr <;> simp only [bind_tc_ok, branch_ok, branch_err, residual_err]
  · exact shown_none fun o h => nomatch u.symm.trans h.second.2
  refine spec_bind (rest_spec r4 b h4.1) fun y5 hy5 => spec_bind (Frazil.Proof.places_spec 0#usize (by simp)) fun k hk' => ?_
  replace hk' : k.val = 1280 := hk'
  refine spec_bind (take_residues_spec W y5 k (by omega)) fun r hr => ?_
  rw [hy5, bytes_drop, h4.2, hk'] at hr
  obtain ⟨rfl, u⟩ | ⟨v5, u5, rfl, q5, hv5⟩ := Take.cases hr <;> simp only [bind_tc_ok, branch_ok, branch_err, residual_err]
  · exact shown_none fun o h => nomatch u.symm.trans h.mask
  subst hv3 hv4 hv5
  refine (spec_ok _).2 (Take.accept (b := shownIn _) (shown_some ?_) rfl)
  refine ⟨⟨l1, ?_⟩, ⟨l2, ?_⟩, ⟨l3, q3⟩, ⟨l4, q4⟩, q5⟩
  · exact hy.symm.trans (congrArg bytes (by rw [Array.from_slice_val _ _ (by rw [hs]; simpa using ly), hs]))
  · exact (congrArg elementsIn hy2).symm.trans hk.symm

theorem shown_length {x : Site} {j : ℕ} {o : Shown} (h : o.Fits p x j) : o.bytes.length = openingSize p x j := by
  simp only [Shown.bytes, List.length_append, pack_length, (chunkK _).1, h.keys.1, h.keys.2, h.values.1.1, h.values.2.1.1, h.values.2.2.1, openingSize]
  omega
theorem mod_self {l : List ℕ} {m : ℕ} (h : ∀ x ∈ l, x < m) : l.map (· % m) = l :=
  (List.map_congr_left fun x hx => Nat.mod_eq_of_lt (h x hx)).trans (List.map_id _)

theorem put_under (W : Words64) (out : alloc.vec.Vec U8) (v : alloc.vec.Vec U64) (n : Usize) {w c : ℕ} (hn : n.val = w) (hw : w ≤ 32) (hc : c ≤ 2 ^ 12)
    (ho : out.val.length < 2 ^ 60) (h : Bounded c (2 ^ w) (nats v.val)) : seed_engine.wire.put_wide out v.deref n ⦃ r =>
      bytes r.val = bytes out.val ++ pack w (nats v.val) ∧ r.val.length ≤ out.val.length + 2 ^ 20 ⦄ := by
  have l : v.val.length = c := by simpa using h.1
  refine spec_mono (put_wide_spec W out _ n ho (by rw [deref_val]; omega) (by omega)) fun r hr => ?_
  rw [deref_val, hn, mod_self h.2] at hr
  have := Nat.mul_le_mul hc hw
  exact ⟨hr, by rw [← bytes_length, hr, List.length_append, pack_length, h.1, bytes_length]; omega⟩

theorem opening_put (W : Words64) (hp : Robust p) {x : Site} {j : ℕ} (o : audit.Opening) (out : alloc.vec.Vec U8) (h : (shownIn o).Fits p x j)
    (ho : out.val.length < 2 ^ 50) : audit.Opening.put o out ⦃ r => bytes r.val = bytes out.val ++ (shownIn o).bytes ⦄ := by
  have := hp.numbers
  have := sent_le x j
  have big := usize_max W
  obtain ⟨⟨-, lk⟩, ha, hb, c1, c2⟩ := h
  simp only [shownIn, elsK, List.length_map, nats_length] at lk c1 c2
  unfold audit.Opening.put
  simp only [lift, bind_tc_ok, aget o.centres 0#usize (by simp), aget o.centres 1#usize (by simp)]
  refine spec_bind (extend_spec out _ (by simp; omega)) fun o1 h1 => ?_
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U8 => bytes r.val = bytes o1.val ++ (elsK o.keys.val).flatMap kBytes) ?_ fun o2 h2 => ?_
  · have l1 : o1.val.length = out.val.length + 32 := by simp [h1]
    unfold audit.Opening.put_loop
    refine index_loop _ (fun k (z : alloc.vec.Vec U8) => bytes z.val = bytes o1.val ++ (elsK (o.keys.val.take k)).flatMap kBytes) _ _ _ _
      (by simp) (by simp [elsK]) ?_ ?_
    · rintro i it it' z hi nx hz
      have hi : i.val < o.keys.val.length := by simpa using hi
      have l : z.val.length ≤ o1.val.length + 32 * i.val := by rw [← bytes_length, hz, List.length_append, (chunkK _).1]; simp [elsK]
      simp only [audit.Opening.put_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget o.keys i hi]
      refine spec_bind (encodeK_spec _ z (by omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, hv.trans ?_⟩
      rw [hz, take_next hi, elsK, elsK, List.map_append, List.flatMap_append]; simp
    · rintro it it' z nx hz
      simp only [audit.Opening.put_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using hz⟩
  have l2 : o2.val.length = out.val.length + 32 + 32 * p.t.val := by
    rw [← bytes_length, h2, List.length_append, (chunkK _).1]; simp [elsK, h1, lk]
  refine spec_bind (put_under W o2 _ 17#usize rfl (by simp) (by omega) (by omega) ha) fun o3 ⟨h3, l3⟩ => ?_
  refine spec_bind (put_under W o3 _ 16#usize rfl (by simp) (by omega) (by omega) hb) fun o4 ⟨h4, l4⟩ => ?_
  refine spec_mono (put_values_spec W o4 _ 23#usize (by omega) (by rw [deref_val]; omega) (by simp) fun c hc =>
    (c2 _ (List.mem_map_of_mem (by simpa using hc))).trans (by decide)) fun r hr => ?_
  rw [hr, h4, h3, h2, h1, bytes_append, deref_val, to_slice_val]
  simp only [List.append_assoc, Shown.bytes]; rfl

theorem openings : Openings := fun W _ a j hp hj => ⟨opening_bytes W hp a j hj, opening_take W hp a j hj,
  fun _ h => ⟨shown_length h, shown_some (laid_iff.2 ⟨h, rfl⟩)⟩, fun o out => opening_put W hp o out⟩

end Refine.FrazilRobust.Proof.Values
