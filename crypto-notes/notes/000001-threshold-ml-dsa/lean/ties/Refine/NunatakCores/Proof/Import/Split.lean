import Refine.NunatakCores.Proof.Import.Take
import Refine.NunatakCores.Proof.Import.Values
import Refine.NunatakCores.Proof.Import.Points
import Refine.NunatakCores.Proof.Import.PointsK
import Refine.NunatakCores.Proof.Import.String
/-! # The owner's split -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Proof Classical
open nunatak_cores.key (Group Share)
open nunatak_cores.profile (Profile)
open seed_engine (Abort)
open Common (Bytes)
open Fips204 (Rq ml65 real expandA skDecode power2Round modq matrixVectorNTT ntt intt)
open Refine.Mldsa (vq AllRed IsMatrix IsSecret Gives used matrixOf read)

open Keys Points
namespace Points
theorem flat_length (l : List seed_engine.fq.F) : (l.flatMap (nats ·.val)).length = 11 * l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.flatMap_cons, List.length_append, ih, nats_length, a.property, List.length_cons]; show 11 + _ = _; omega
theorem elementsF_flat (l : List seed_engine.fq.F) : elementsF (l.flatMap (nats ·.val)) = elsF l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have la : (nats a.val).length = 11 := by rw [nats_length]; exact a.property
    rw [elementsF, flat_length, Nat.mul_div_cancel_left _ (by norm_num), List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map,
      List.flatMap_cons]
    rw [elementsF, flat_length, Nat.mul_div_cancel_left _ (by norm_num)] at ih
    refine List.cons_eq_cons.2 ⟨by rw [Nat.mul_zero, List.drop_zero, List.take_left' la]; rfl, ?_⟩
    refine Eq.trans (List.map_congr_left fun i _ => ?_) ih
    rw [Function.comp, Nat.mul_succ, Nat.add_comm, ← List.drop_drop, List.drop_left' la]
theorem red_of_nats {l : List U32} {m : List ℕ} {f : ℕ → ℕ → Fq} (h : nats l = m.mapIdx fun a x => (f a x).val) : Red l := fun x hx => by
  have : x.val ∈ nats l := List.mem_map_of_mem hx
  rw [h] at this
  obtain ⟨i, hi, e⟩ := List.mem_mapIdx.1 this
  exact e ▸ ZMod.val_lt _

/-- The share of holder j has these own tag keys and these points, and b is its string. -/
def Handed (g : Group) (id : Bytes) (tags : List seed_engine.fq.F) (bitTags : List seed_engine.k.K) (points : List (alloc.vec.Vec U32))
    (bitPoints : List (alloc.vec.Vec seed_engine.k.K)) (j : ℕ) (b : zeroize.Zeroizing (alloc.vec.Vec U8)) : Prop :=
  ∃ sh : Share, FitShare sh ∧ sh.group = g ∧ sh.me.val = j ∧ sh.tag.val = (tags.drop (256 * j)).take 256 ∧
    sh.bit_tag.val = (bitTags.drop (j * allWords g.profile)).take (allWords g.profile) ∧ sh.bit_tags.val = (bitPoints[j]!).val ∧
    residuesOf sh = nats (points[j]!).val ∧ bytes b.val.val = sentString sh id
theorem strings_spec (W : Words64) (g : Group) (h : FitGroup g) (n w : Usize) (id : Array U8 64#usize) (tags : alloc.vec.Vec seed_engine.fq.F)
    (bitTags : alloc.vec.Vec seed_engine.k.K) (points : alloc.vec.Vec (alloc.vec.Vec U32))
    (bitPoints : alloc.vec.Vec (alloc.vec.Vec seed_engine.k.K)) (out : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8)))
    (hn : n = g.profile.n) (hw : w.val = allWords g.profile) (ho : out.val = [])
    (h1 : tags.val.length = 256 * n.val ∧ RedF tags.val) (h2 : bitTags.val.length = n.val * w.val)
    (h3 : points.val.length = n.val ∧ ∀ j < n.val, (points.val[j]!).val.length = 2816 * (1 + 2 * n.val) ∧ Red (points.val[j]!).val)
    (h4 : bitPoints.val.length = n.val ∧ ∀ j < n.val, (bitPoints.val[j]!).val.length = n.val * w.val) :
    nunatak_cores.import.split_loop ⟨0#usize, n⟩ g.profile g.holders g.kid g.pk g.tr g.a g.t id w tags bitTags points bitPoints out ⦃ r =>
      r.val.length = n.val ∧ ∀ j (hj : j < r.val.length), Handed g (bytes id.val) tags.val bitTags.val points.val bitPoints.val j r.val[j] ⦄ := by
  unfold nunatak_cores.import.split_loop
  subst hn
  obtain ⟨-, s1, -, -, -, s2⟩ := sizes h.row
  have := umax W
  have sv := slots_val
  refine index_loop _ (fun k (r : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U8))) => r.val.length = k ∧
    ∀ j (hj : j < r.val.length), Handed g (bytes id.val) tags.val bitTags.val points.val bitPoints.val j r.val[j]) _ _ _ _ (by simp)
    ⟨by simp [ho], fun j hj => by simp [ho] at hj⟩ ?_ ?_
  · rintro k it it' r hk e ⟨a1, a2⟩
    simp only [nunatak_cores.import.split_loop.body, e, bind_tc_ok]
    have b1 := Nat.mul_le_mul_right w.val (show k.val + 1 ≤ g.profile.n.val from hk)
    have b2 := Nat.mul_le_mul s1 (hw ▸ s2 : w.val ≤ 400)
    have b3 : (k.val + 1) * w.val = k.val * w.val + w.val := by ring
    step with Usize.mul_spec (x := k) (y := key.SLOTS) (by rw [sv]; omega) as ⟨i0, e0⟩
    step as ⟨i1, e1⟩
    step with Usize.mul_spec (x := i1) (y := key.SLOTS) (by rw [sv]; omega) as ⟨i2, e2⟩
    rw [sv] at e0 e2
    step with alloc.vec.Vec.index_Range_spec tags ⟨i0, i2⟩ (by show i0.val ≤ i2.val; omega) (by have := h1.1; show i2.val ≤ tags.val.length; omega) as ⟨tag, ht, lt⟩
    step with Usize.mul_spec (x := k) (y := w) (by omega) as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    step with Usize.mul_spec (x := i4) (y := w) (by rw [e4]; omega) as ⟨i5, e5⟩
    rw [e4] at e5
    step with alloc.vec.Vec.index_Range_spec bitTags ⟨i3, i5⟩ (by show i3.val ≤ i5.val; omega) (by show i5.val ≤ bitTags.val.length; omega) as ⟨bt, hb, lb⟩
    step as ⟨v1, hv1⟩
    step as ⟨v2, hv2⟩
    rw [← getElem!_pos _ k.val] at hv1 hv2
    have ht' : tag.val = (tags.val.drop (256 * k.val)).take 256 := by
      rw [ht, List.slice, show i2.val - i0.val = 256 by omega, e0, Nat.mul_comm]
    have hb' : bt.val = (bitTags.val.drop (k.val * allWords g.profile)).take (allWords g.profile) := by
      rw [hb, List.slice, show i5.val - i3.val = w.val by omega, e3, hw]
    step with string_spec W g k id tag bt v2.deref v1.deref h hk
      ⟨by rw [ht', List.length_take, List.length_drop]; omega, fun x hx => h1.2 x (List.mem_of_mem_drop (List.mem_of_mem_take (ht' ▸ hx)))⟩
      (by rw [hb', List.length_take, List.length_drop, ← hw]; omega) (by rw [deref_val, hv1]; exact h3.2 _ hk)
      (by rw [deref_val, hv2, ← hw]; exact h4.2 _ hk) as ⟨sh, z, c1, c2, c3, c4, c5, c6, c7, c8⟩
    step as ⟨r', hr⟩
    refine ⟨_, rfl, by simp [hr, a1], fun j hj => ?_⟩
    simp only [hr] at hj ⊢
    by_cases c : j < r.val.length
    · rw [List.getElem_append_left c]; exact a2 j c
    · have : j = k.val := by simp at hj; omega
      subst this
      rw [List.getElem_append_right (by omega), List.getElem_singleton]
      exact ⟨sh, c1, c2, by rw [c3], c4.trans ht', c5.trans hb', by rw [c6, deref_val, hv2], by rw [c7, deref_val, hv1], c8⟩
  · rintro it it' r e h
    simp only [nunatak_cores.import.split_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
end Points

theorem splits_holds : Splits := by
  intro W p terms kems owner setup fresh kept few
  have skl : (Refine.Mldsa.par .MlDsa65).skLen = 4032 := by decide
  obtain ⟨r0, e0, h0⟩ := spec_imp_exists (secret_key_spec kept)
  refine ⟨fun h => ?_, fun ⟨h, h1, h2⟩ hi => ?_, fun ⟨h, h1, h2⟩ hi => ?_⟩
  · unfold nunatak_cores.import.split
    simp only [uncurry_apply_pair]
    step with valid' W p as ⟨b, hb⟩
    split
    swap
    · exact (spec_ok _).2 rfl
    step with fits' p terms as ⟨b1, hb1⟩
    split
    swap
    · exact (spec_ok _).2 rfl
    rw [lists_eq W _ few, bind_tc_ok, if_neg fun c => h ⟨hb.1 ‹_›, hb1.1 ‹_›, of_decide_eq_true c⟩]
    exact (spec_ok _).2 rfl
  · unfold nunatak_cores.import.split
    simp only [uncurry_apply_pair]
    step with valid' W p as ⟨b, hb⟩
    rw [if_pos (hb.2 h)]
    step with fits' p terms as ⟨b1, hb1⟩
    rw [if_pos (hb1.2 h1), lists_eq W _ few, bind_tc_ok, if_pos (decide_eq_true h2), e0, bind_tc_ok]
    cases r0 with
    | Err e =>
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
      exact (spec_ok _).2 (by rw [h0.1])
    | Ok sk =>
      obtain ⟨u, eb, ls⟩ := h0
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      step with Refine.Mldsa.sk_decode_spec .MlDsa65 sk (by omega) as ⟨x, hx⟩
      step with group_of_spec p terms.holders x (bytes sk.val) h (by simpa using ls) hx as ⟨r, hr⟩
      cases r with
      | Ok g => exact absurd ⟨u, eb ▸ hr.1⟩ hi
      | Err e =>
        simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, Take.passed_on]
        exact (spec_ok _).2 (by rw [hr.1])
  · cases r0 with
    | Err e => exact absurd hi h0.2
    | Ok sk =>
    obtain ⟨-, eb, ls⟩ := h0
    replace hi := hi.2
    rw [← eb] at hi ⊢
    obtain ⟨x, ex, hx⟩ := spec_imp_exists (Refine.Mldsa.sk_decode_spec .MlDsa65 sk (by omega))
    obtain ⟨r, er, hr⟩ := spec_imp_exists (group_of_spec p terms.holders x (bytes sk.val) h (by simpa using ls) hx)
    cases r with
    | Err e => exact absurd hi hr.2
    | Ok g =>
    obtain ⟨-, hg, hz⟩ := hr
    refine ⟨g, hg, fun D hD => ?_⟩
    obtain ⟨fit, rfl, -⟩ := hg
    obtain ⟨⟨tg, a⟩, d1, d3⟩ := Option.bind_eq_some_iff.1 hD
    obtain ⟨⟨ab, b⟩, d2, rfl⟩ := Option.map_eq_some_iff.1 d3
    clear hD d3
    dsimp only at d2
    obtain ⟨s0, s1, -, -, -, s2⟩ := sizes h
    have := umax W
    have sv := slots_val
    have b2 := Nat.mul_le_mul s1 s2
    unfold nunatak_cores.import.split
    simp only [uncurry_apply_pair]
    step with valid' W g.profile as ⟨ok', hb⟩
    rw [if_pos (hb.2 h)]
    step with fits' g.profile terms as ⟨b1, hb1⟩
    rw [if_pos (hb1.2 h1), lists_eq W _ few, bind_tc_ok, if_pos (decide_eq_true h2), e0]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    rw [ex, bind_tc_ok, er]
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, lift, Array.to_slice_mut, uncurry_apply_pair,
      alloc.vec.Vec.deref_mut]
    step with group_encode_spec W g fit as ⟨v, hv⟩
    step with oracle_spec "nunatak-cores/split" _ ⟨by decide +kernel, by decide +kernel⟩ as ⟨st, hs⟩
    have ej : joined (Array.make 5#usize [fresh.to_slice, owner.to_slice, setup.to_slice, v.deref, sk]).to_slice =
        bytes fresh.val ++ bytes owner.val ++ bytes setup.val ++ groupZero g ++ bytes sk.val := by
      simp [joined, parts, Array.make, hv, groupBytes, groupZero, hz]
    rw [ej] at hs
    generalize oracle "nunatak-cores/split" (bytes fresh.val ++ bytes owner.val ++ bytes setup.val ++ groupZero g ++ bytes sk.val) = t at *
    step with squeeze_array st _ hs as ⟨st1, y, hy, hs1⟩
    generalize (Array.repeat 64#usize 0#u8).from_slice y = id at *
    step as ⟨id', hid⟩
    subst hid
    step with kid_spec W owner setup id'.to_slice g fit as ⟨kid, hk⟩
    refine all_words W h _ _ fun w hw => ?_
    step with Usize.mul_spec (x := g.profile.n) (y := key.SLOTS) (by rw [sv]; omega) as ⟨n1, e1⟩
    rw [sv] at e1
    step with alloc.vec.from_elem_spec seed_engine.fq.F.Insts.CoreCloneClone seed_engine.fq.F.ZERO n1 rfl as ⟨tags0, _, l1⟩
    step with Usize.mul_spec (x := g.profile.n) (y := w) (by rw [hw]; omega) as ⟨n2, e2⟩
    step with alloc.vec.from_elem_spec seed_engine.k.K.Insts.CoreCloneClone seed_engine.k.K.ZERO n2 rfl as ⟨bits0, _, l2⟩
    have l1 : tags0.slice.val.length = 256 * g.profile.n.val := by rw [Nat.mul_comm, ← e1]; exact l1
    have l2 : bits0.slice.val.length = g.profile.n.val * allWords g.profile := by rw [← hw, ← e2]; exact l2
    step with draw_f_spec st1 tags0.slice hs1 (by rw [l1, ← Nat.mul_assoc]; exact d1) as ⟨st2, tags, t1, t2, t3, hs2⟩
    step with draw_k_spec st2 bits0.slice hs2 as ⟨st3, bits, k1, hs3⟩
    rw [l1] at t1
    rw [l2] at k1 hs3
    have lb : bits.val.length = g.profile.n.val * allWords g.profile := by simpa [elsK] using congrArg List.length k1
    step with values_spec W x (alloc.vec.Vec.deref ⟨tags⟩) (bytes sk.val) hx (by rw [deref_val]; exact t3)
      (by rw [deref_val, vec_mk_val]; omega) as ⟨z, z1, z2, z3⟩
    have z2 : z.val.length = 2816 + 22 * tags.val.length := by rw [z2, deref_val]; rfl
    have z3 : nats z.val = atZero (bytes sk.val) tg := by rw [z3, deref_val, ← t2]; rfl
    have lz : z.val.length = 2816 * (1 + 2 * g.profile.n.val) := by omega
    step with share_residues_spec W z.deref g.profile.f g.profile.n st3 (by rw [deref_val]; exact z1) (by omega) s1 hs3
      (by rw [deref_val, lz]; exact d2) as ⟨points, st4, p1, hs4, p2⟩
    step with share_k_spec W (alloc.vec.Vec.deref ⟨bits⟩) g.profile st4 h (by rw [deref_val]; exact lb) hs4 as ⟨bp, st5, q1, q2⟩
    simp only [deref_val, show (⟨bits⟩ : alloc.vec.Vec seed_engine.k.K).val = bits.val from rfl] at p2 q2
    have fit' : FitGroup { g with kid := kid } := ⟨fit.row, fit.t, fit.pk, fit.tr, fit.matrix, fit.spare⟩
    step with strings_spec W { g with kid := kid } fit' g.profile.n w id' ⟨tags⟩ ⟨bits⟩ points bp (alloc.vec.Vec.with_capacity _ g.profile.n) rfl hw rfl ⟨t1, t3⟩ (by rw [hw]; exact lb)
      ⟨p1, fun j hj => by
        rw [getElem!_pos _ j (by omega)]
        have := p2 j (by omega)
        exact ⟨by rw [← nats_length, this, List.length_mapIdx, nats_length, lz], red_of_nats this⟩⟩
      ⟨q1, fun j hj => by rw [getElem!_pos _ j (by omega), (q2 j (by omega)).1, lb, hw]⟩ as ⟨all, a1, a2⟩
    step with wipe (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) (fun _ => ⟨_, rfl⟩) z
    step with wipe (zeroize.Zeroize.Blanket seed_engine.fq.F.Insts.ZeroizeDefaultIsZeroes) f_returns ⟨tags⟩
    step with wipe (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes) k_returns ⟨bits⟩
    step with wipe (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes))
      (vec_returns _ fun _ => ⟨_, rfl⟩) points
    step with wipe (alloc.vec.Vec.Insts.ZeroizeZeroize (zeroize.Zeroize.Blanket seed_engine.k.K.Insts.ZeroizeDefaultIsZeroes))
      (vec_returns _ k_returns) bp
    refine ⟨all, rfl, a1, fun j hj => ?_⟩
    obtain ⟨sh, c1, c2, c3, c4, c5, c6, c7, c8⟩ := a2 j hj
    have hj' : j < g.profile.n.val := by omega
    have pr : sh.group.profile = g.profile := by rw [c2]
    have b1 := Nat.mul_le_mul_right (allWords g.profile) (show j + 1 ≤ g.profile.n.val from hj')
    rw [Nat.add_mul, Nat.one_mul] at b1
    rw [hy] at c8
    refine ⟨sh, by rw [c2], ⟨c1, c3, ?_, ?_, ?_, ?_, ?_⟩, c8⟩
    · rw [to_slice_val] at hk
      rw [c2, ← hy]; exact hk
    · rw [c4, ← t2, elementsF_flat, elsF, elsF, List.map_take, List.map_drop]; rfl
    · rw [c5, pr, elsK, List.map_take, List.map_drop]
      show ((elsK bits.val).drop _).take _ = _
      rw [k1]
      refine List.ext_getElem (by simp; omega) fun i _ _ => ?_
      simp
    · dsimp only
      rw [c7, getElem!_pos _ j (by omega), p2 j (by omega), ← z3, nats_length, pr]
    · dsimp only
      rw [pr, c6, getElem!_pos _ j (by omega)]
      intro u hu c hc e l1 l2
      have := words_mono g.profile (show c + 1 ≤ g.profile.slots.val from hc)
      have b3 := Nat.mul_le_mul_right (allWords g.profile) (show u + 1 ≤ g.profile.n.val from hu)
      rw [Nat.add_mul, Nat.one_mul] at b3
      have inside : u * allWords g.profile + e < g.profile.n.val * allWords g.profile := by unfold allWords at *; omega
      rw [(q2 j (by omega)).2 u hu c hc e l1 l2, ← elsK_getD _ (by omega), k1, lb]
      simp [inside]

end Refine.NunatakCores.Proof
