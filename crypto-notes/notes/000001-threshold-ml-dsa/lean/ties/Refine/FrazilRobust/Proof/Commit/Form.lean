import Refine.FrazilRobust.Proof.Commit.Terms
import Refine.Frazil.Proof.Draw
/-! # A member's Commit, its leaf and its root -/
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
variable {p : Profile}

theorem chunk {α β : Type} (f : α → List β) (k : ℕ) (x : List α) (h : ∀ a ∈ x, (f a).length = k) :
    (x.flatMap f).length = k * x.length ∧ ∀ i (hi : i < x.length), ((x.flatMap f).drop (k * i)).take k = f x[i] := by
  induction x with
  | nil => simp
  | cons a x ih =>
    have l := h a List.mem_cons_self
    obtain ⟨h1, h2⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    refine ⟨by rw [List.flatMap_cons, List.length_append, l, h1, List.length_cons]; ring, fun i hi => ?_⟩
    rcases i with _ | i
    · simp [← l]
    · rw [List.flatMap_cons, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' l]
      exact h2 i (by simpa using hi)
theorem chunkK (x : List K) : (x.flatMap kBytes).length = 32 * x.length ∧ ∀ i (hi : i < x.length), ((x.flatMap kBytes).drop (32 * i)).take 32 = kBytes x[i] :=
  chunk kBytes 32 x fun _ _ => le_length ..

theorem cover_all_spec (a : At) (j : Usize) (hj : j.val < 32 ∧ (siteIn a).members.testBit j.val) (keys : Slice U8) {ks : List K}
    (hk : bytes keys.val = ks.flatMap kBytes) (lk : ks.length = ((siteIn a).others j.val).length + 1) (u v : Slice U32)
    (hx : Both (siteIn a) j.val (nats u.val, nats v.val)) {y}
    (e : (((siteIn a).others j.val).zip ks.tail).foldlM ((siteIn a).cover j.val) (nats u.val, nats v.val) = some y) :
    At.cover_all a j keys u v ⦃ u' v' => (nats u'.val, nats v'.val) = y ∧ Both (siteIn a) j.val y ⦄ := by
  have big := usize_big
  have lo := others_le (siteIn a) j.val
  have lb : keys.val.length = 32 * ks.length := by rw [← bytes_length, hk, (chunkK ks).1]
  unfold At.cover_all
  refine others_spec a j hj.1 _ _ fun o ho => ?_
  have lv : o.val.length = ((siteIn a).others j.val).length := by rw [← ho, nats_length]
  refine spec_bind (Frazil.Proof.places_spec 1#usize (by simp)) fun n hn => ?_
  step as ⟨pad, _, lp⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  unfold At.cover_all_loop
  refine index_loop _ (fun k (z : Slice U32 × Slice U32 × zeroize.Zeroizing (alloc.vec.Vec U32)) => z.2.2.val.val.length = 1536 ∧
    Both (siteIn a) j.val (nats z.1.val, nats z.2.1.val) ∧ ((((siteIn a).others j.val).zip ks.tail).drop k).foldlM ((siteIn a).cover j.val)
      (nats z.1.val, nats z.2.1.val) = some y) _ _ _ _ (by simp) ⟨lp.trans hn, hx, e⟩ ?_ ?_
  · rintro i it it' ⟨u1, v1, d⟩ hi nx ⟨h1, h2, h3⟩
    have hi : i.val < o.val.length := by simpa using hi
    rw [List.drop_eq_getElem_cons (by simp; omega), List.foldlM_cons, List.getElem_zip, List.getElem_tail] at h3
    obtain ⟨z, hz, h3⟩ := Option.bind_eq_some_iff.1 h3
    have mem := (others_mem (ho ▸ at_mem hi)).2
    have el : ((siteIn a).others j.val)[i.val]'(by omega) = (o.val[i.val]!).val := by rw [← nats_at, ho, getElem!_pos]
    simp only [At.cover_all_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, vget o i hi, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut,
      Draw.mut_eq]
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨s, hs, _⟩
    refine spec_bind (cover_both_spec (k := ks[i.val + 1]'(by omega)) (y := z) a j _ hj (Frazil.Proof.mem_rising.1 mem) s ?_ d.val.slice u1 v1 h1 h2
      (el ▸ hz)) fun ⟨pad', u', v'⟩ ⟨g1, g2, g3⟩ => (spec_ok _).2 ⟨_, rfl, g1, g2 ▸ g3, g2 ▸ h3⟩
    rw [hs, List.slice, bytes_take, bytes_drop, hk, e4, e3, show i6.val - 32 * (i.val + 1) = 32 by omega, (chunkK ks).2]
  · rintro it it' ⟨u1, v1, d⟩ nx ⟨-, h2, h3⟩
    simp only [At.cover_all_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    rw [List.drop_of_length_le (by simp; omega)] at h3
    have := Option.some.inj h3
    exact (spec_ok _).2 ⟨_, rfl, this, this ▸ h2⟩

theorem encoded_spec (keys : Slice seed_engine.k.K) (h : keys.val.length ≤ 32) :
    commit.encoded keys ⦃ r => bytes r.val.val = (elsK keys.val).flatMap kBytes ⦄ := by
  have big := usize_big
  unfold commit.encoded
  step as ⟨n⟩
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  unfold commit.encoded_loop
  refine index_loop _ (fun k (z : zeroize.Zeroizing (alloc.vec.Vec U8)) => bytes z.val.val = (elsK (keys.val.take k)).flatMap kBytes) _ _ _ _
    (by simp) rfl ?_ ?_
  · rintro i it it' z hi nx hz
    have hi : i.val < keys.val.length := by simpa using hi
    have l : z.val.val.length ≤ 32 * i.val := by rw [← bytes_length, hz, (chunkK _).1]; simp [elsK]
    simp only [commit.encoded_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step as ⟨k, hk⟩
    refine spec_bind (encodeK_spec k z.val (by omega)) fun v hv => (spec_ok _).2 ⟨_, rfl, hv.trans ?_⟩
    rw [hz, List.take_add_one, List.getElem?_eq_getElem hi, hk, elsK, elsK, List.map_append, List.flatMap_append]; simp
  · rintro it it' z nx hz
    simp only [commit.encoded_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hz⟩

theorem image_spec (g : Group) (hg : FirmGroup g) (μ : Slice U32) (hx : Sized 1280 q μ.val) : commit.image g μ ⦃ r => r.val.val.length = 6 ∧
    nats (r.val.val.flatMap (·.val)) = List.ofFn fun i => ((matrix g).app (asVec (nats μ.val)) i).val ⦄ := by
  let sh : frazil.key.Share := ⟨g, 0#usize, .repeat _ 0#u8, .new _, .new _, .new _, .repeat _ 0#u8⟩
  have := Frazil.Proof.Commit.image_spec sh ⟨0#usize, .repeat _ (.new _), ⟨μ⟩, .new _, none⟩ (hg.mono hg.row.served) hx
  rw [show commit.image g μ = frazil.commit.image g μ by
    unfold commit.image frazil.commit.image frazil.key.Group.matrix; simp only [bind_tc_ok] <;> rfl]
  rwa [show alloc.vec.Vec.deref (⟨μ⟩ : alloc.vec.Vec U32) = μ from Slice.ext _ _ (deref_val _)] at this

theorem leaf_spec (a : At) (j : Usize) (salt message : Slice U8) :
    At.leaf a j salt message ⦃ r => bytes r.val = (siteIn a).leaf j.val (bytes salt.val) (bytes message.val) ⦄ := by
  simp only [At.leaf, lift, bind_tc_ok]
  refine spec_mono (digest_spec "frazil-robust/leaf" _ ⟨by decide +kernel, by decide +kernel⟩) fun r hr => ?_
  rw [hr, Site.leaf, ← Frazil.Proof.cast8]
  simp [joined, parts, Array.make, Frazil.Proof.cast16, siteIn]
theorem root_spec (W : Words64) (rid : Digest) (j : Usize) (l : Slice Digest) (h : l.val.length < 2 ^ 32) :
    commit.root rid j l ⦃ r => bytes r.val = rootOf (bytes rid.val) j.val (l.val.map (bytes ·.val)) ⦄ := by
  have := usize_max W
  have len : (l.val.flatMap (·.val)).length = 64 * l.val.length := (chunk (fun d : Digest => d.val) 64 l.val fun d _ => d.property).1
  simp only [commit.root, lift, bind_tc_ok, core.slice.SliceArray.as_flattened]
  rw [dif_pos (len.trans_le (by omega)), bind_tc_ok]
  refine spec_mono (digest_spec "frazil-robust/root" _ ⟨by decide +kernel, by decide +kernel⟩) fun r hr => ?_
  rw [hr, rootOf, ← Frazil.Proof.cast8]
  simp [joined, parts, Array.make, bytes, List.flatMap, List.map_flatten, Function.comp_def]

theorem pack_length (w : ℕ) (l : List ℕ) : (pack w l).length = (l.length * w + 7) / 8 := le_length ..
theorem Sized.low {n : ℕ} {l : List U32} (h : Sized n q l) : Low l := low_of fun y hy => by obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy; exact h.2 z hz

theorem commits [Ext] : Commits := by
  intro aes R
  refine ⟨leaf_spec, root_spec R.words, fun g a j first second μ keys b hg hx hm hj h1 h2 hμ hk e => ?_⟩
  have hp := hg.row
  have sz := hp.numbers
  have dg := digits_le hp
  have big := usize_big
  have W := R.words
  obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.1 e
  have lo : ((siteIn a).others j.val).length + 1 = g.profile.t.val := by
    have : card (siteIn a).members = panelSize g.profile 1 := hx.panels.2.1
    rw [Site.others, List.length_erase_of_mem (Frazil.Proof.mem_rising.2 ⟨hj, hm⟩), ← card]
    rw [hp.panels.2.2] at this
    omega
  have s1 : (siteIn a).sent 1 j.val = 1536 := if_pos hm
  unfold At.form
  simp only [lift, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (encoded_spec keys (by omega)) fun key hkey => ?_
  have lkey : key.val.val.length = 32 * g.profile.t.val := by rw [← bytes_length, hkey, (chunkK _).1, elsK, List.length_map, hk]
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (Draw.Add.to_index key.val 32#usize (by rw [lkey]; simp; omega)) fun s hs => ?_
  have es : bytes s.val = kBytes (elsK keys.val)[0]! := by
    have l : 0 < (elsK keys.val).length := by simp [elsK]; omega
    rw [hs, bytes_take, hkey, getElem!_pos (elsK keys.val) 0 l]; exact (chunkK _).2 0 l
  refine spec_bind (digest_spec "frazil-robust/seed" _ ⟨by decide +kernel, by decide +kernel⟩) fun seed hseed => ?_
  replace hseed : bytes seed.val = digest "frazil-robust/seed" (kBytes (elsK keys.val)[0]! ++ (siteIn a).rid ++ le 2 (siteIn a).index ++ le 1 j.val) := by
    rw [hseed, ← Frazil.Proof.cast8, ← es]
    simp [joined, parts, Array.make, Frazil.Proof.cast16, siteIn]
  refine spec_bind (image_spec g hg μ hμ) fun m ⟨lm, eim⟩ => ?_
  refine spec_bind (terms_spec R hp a 0#usize j (by simp) hj first μ seed h1 ⟨hμ.1, Sized.low hμ⟩) fun u hu => ?_
  have lf := (Frazil.Proof.View.flat_get m.val.val).1
  simp only [core.slice.SliceArray.as_flattened]
  rw [dif_pos (by rw [deref_val, lf]; omega), bind_tc_ok]
  refine spec_bind (terms_spec R hp a 1#usize j (by simp) hj second _ seed (s1 ▸ h2) ⟨by rw [Slice.from_val, deref_val, lf, lm]; rfl, low_of fun y hy => by
      rw [Slice.from_val, deref_val, eim] at hy
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      exact ZMod.val_lt _⟩) fun v hv => ?_
  rw [Slice.from_val, deref_val, eim, hseed] at hv
  rw [hseed] at hu
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair, tops_eq]
  have red (l : List ℕ) (f : ℕ → Fq) : ∀ z ∈ l.map fun i => (f i).val, z < q := fun z hz => by
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hz; exact ZMod.val_lt _
  refine spec_bind (cover_all_spec (y := y) a j ⟨hj, hm⟩ _ (by rw [deref_val]; exact hkey) (by simp [elsK]; omega) u.val.slice v.val.slice
    (by show Both _ _ (nats u.val.val, nats v.val.val); rw [hu, hv]; exact ⟨by simp [Site.terms], (List.length_map _).trans (List.length_range.trans s1), red _ _, red _ _⟩)
    (by show List.foldlM _ (nats u.val.val, nats v.val.val) _ = _; rw [hu, hv]; exact hy)) fun ⟨u', v'⟩ ⟨ey, l1, l2, b1, b2⟩ => ?_
  obtain rfl : (nats u'.val, nats v'.val) = y := ey
  have s0 := sent_le (siteIn a) j.val
  refine spec_bind (tops_spec v' _ (by omega) b2) fun t ht => spec_bind (bytes_spec W hp a j hj) fun n hn => ?_
  have : n.val ≤ 2 ^ 20 := by
    have := Nat.mul_le_mul_left 1536 dg.2
    rw [hn, Site.size]; show ((siteIn a).sent 0 j.val * 23 + 7) / 8 + _ ≤ _; omega
  step as ⟨n8⟩
  simp only [nats_length] at l1 l2
  refine spec_bind (put_values_spec W _ _ 23#usize (by simp) (by simp; omega) (by simp) fun c hc =>
    (b1 _ (List.mem_map_of_mem (by simpa using hc))).trans (by decide)) fun o ho => ?_
  have lo : o.val.length = (u'.val.length * 23 + 7) / 8 := by simpa [pack_length] using congrArg List.length ho
  refine spec_bind (put_values_spec W o _ g.profile.digits (by omega) (by rw [deref_val, vec_mk_val, ← nats_length, ht]; simp; omega) (by omega) fun c hc => ?_)
    fun o' ho' => (spec_ok _).2 ⟨?_, ?_⟩
  · have hc : c.val ∈ nats t.val := List.mem_map_of_mem (by simpa using hc)
    rw [ht] at hc
    obtain ⟨d, hd, e⟩ := List.mem_map.1 hc
    rw [← e]
    exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm q]; exact Nat.mul_lt_mul_of_pos_left (b2 d hd) (Nat.two_pow_pos _))
  · show bytes o'.val = _
    rw [ho', ho]
    simp only [deref_val, vec_mk_val, ht, with_capacity_val, bytes_nil, List.nil_append]; rfl
  · rw [List.length_append, pack_length, pack_length, List.length_map, nats_length, nats_length, l1, l2]; rfl

end Refine.FrazilRobust.Proof.Values
