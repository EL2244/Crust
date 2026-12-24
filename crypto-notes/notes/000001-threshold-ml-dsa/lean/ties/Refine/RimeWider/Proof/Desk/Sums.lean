import Refine.RimeWider.Proof.Desk.Early
/-! # The sums of the responses, and Combine -/
noncomputable section
namespace Refine.RimeWider.Desks
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)
open AllLive.Tie (fill_list slice_index vec_index vec_range fqs_apply)
open Refine.Mldsa (rq vq vi centre1)

theorem add_mod_q_spec (x z : Slice Poly) (hx : AllRed x.val 5) (hl : z.val.length = 5) (hz : AllRed z.val 5) :
    coordinator.add_mod_q x z ⦃ y => y.val.length = 5 ∧ AllRed y.val 5 ∧ fqs 5 y.val = fqs 5 z.val + fqs 5 x.val ⦄ := by
  unfold coordinator.add_mod_q coordinator.add_mod_q_loop
  refine spec_mono (fill_list (·.val) _ (fun l (u : Poly) => Red u ∧ rq u = Vector.zipWith (· + ·) (rq z.val[l]!) (rq x.val[l]!))
    _ _ z (by simp) (by simp) ?_ ?_) fun y h => ?_
  · intro i it it' s _ hi e ls _ h2
    have hi' : i.val < 5 := by simpa [hl] using hi
    have := hx.1
    unfold coordinator.add_mod_q_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, back, ha, hback⟩
    rw [← getElem!_pos, h2 _ (.inr le_rfl)] at ha
    refine spec_bind (slice_index x i (by omega)) fun b hb =>
      spec_bind (Refine.Mldsa.add_assign_spec a b (ha ▸ hz.2 _ hi') (hb ▸ hx.2 _ hi')) fun u ⟨u1, u2⟩ => (spec_ok _).2 ?_
    exact ⟨back u, u, u1, by rw [u2, ha, hb], by rw [hback]; simp, rfl⟩
  · intro it it' s e
    simp [coordinator.add_mod_q_loop.body, e]
  · have k (l : ℕ) (hl' : l < 5) := h.2.1 l (Nat.zero_le _) (by simpa [hl] using hl')
    refine ⟨h.1.trans hl, ⟨(h.1.trans hl).ge, fun l hl' => (k l hl').1⟩, funext fun i => ?_⟩
    have := i.isLt
    rw [fqs_apply, (k _ (by omega)).2, Vector.getElem_zipWith, ← fqs_apply, ← fqs_apply]; rfl
/-- The m-th response in b has its values below q. -/
def Narrow (m : ℕ) (b : Bytes) : Prop := ∀ p < 1280, unpackAt b (3680 * m) 23 p < q
theorem add_responses_spec (signers : Slice U16) (vs : Values) (m : Usize) (z : Slice Poly) {S : Parties}
    (hs : nats signers.val = members S) (h0 : 0 ∉ members S) (lv : vs.val.length = (members S).length) (hm : m.val < 2)
    (fit : ∀ j (hj : j < vs.val.length), 3680 * (m.val + 1) ≤ vs.val[j].val.length) (hl : z.val.length = 5) (hz : AllRed z.val 5) :
    coordinator.add_responses signers vs m z ⦃ first y =>
      first.val = ((members S).find? fun i => ¬ Narrow m.val (valueOf S (owned vs.val) i)).getD 0 ∧ y.val.length = 5 ∧ AllRed y.val 5 ∧
      (first.val = 0 → fqs 5 y.val = fqs 5 z.val + ((owned vs.val).map (unpackQ 5 · (3680 * m.val) 23)).sum) ⦄ := by
  have big := usize_big
  unfold coordinator.add_responses coordinator.add_responses_loop
  refine index_loop _ (fun n (s : Slice Poly × U16) =>
    s.2.val = firstN (members S) (fun i => ¬ Narrow m.val (valueOf S (owned vs.val) i)) n ∧ s.1.val.length = 5 ∧ AllRed s.1.val 5 ∧
    (s.2.val = 0 → fqs 5 s.1.val = fqs 5 z.val + (((owned vs.val).take n).map (unpackQ 5 · (3680 * m.val) 23)).sum)) _ _ _ _ (by simp)
    ⟨rfl, hl, hz, fun _ => (add_zero _).symm⟩ ?_ ?_
  · rintro j it it' ⟨s, first⟩ hj e ⟨f, l, red, val⟩
    have hj : j.val < vs.val.length := by simpa using hj
    have hn : j.val < (members S).length := lv ▸ hj
    have lj := fit _ hj
    dsimp only at f l red val
    unfold coordinator.add_responses_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨v, hv⟩
    have ev : valueOf S (owned vs.val) (members S)[j.val] = bytes v.val := by rw [valueOf_get S _ hn, owned_get _ hj, hv]
    rw [← hv] at lj
    step as ⟨c, hc⟩
    refine spec_bind (Usize.mul_spec (by rw [hc]; omega)) fun a ha => ?_
    step as ⟨m1, hm1⟩
    step as ⟨c', hc'⟩
    refine spec_bind (Usize.mul_spec (by rw [hc']; omega)) fun b hb => ?_
    rw [hc] at ha; rw [hc', hm1] at hb
    refine spec_bind (vec_range v a b (by omega) (by omega)) fun t ht => ?_
    have five : s.len.val = 5 := by simp [l]
    refine spec_bind (take_spec t 23#u32 _ (by decide) (by decide) (by
      rw [ht, List.length_take, List.length_drop, five]; show 32 * 23 * 5 ≤ _; omega)) fun x ⟨x1, _, x3⟩ => ?_
    rw [five] at x1 x3
    have ex (p : ℕ) (hp : p < 1280) : word x.val p = unpackAt (bytes v.val) (3680 * m.val) 23 p := by
      rw [x3 _ hp, ht, bytes_take, bytes_drop, AllLive.Tie.unpackAt_take _ _ _ _ _ (by show _ + 23 * _ ≤ _; omega),
        AllLive.Tie.unpackAt_drop, ha]; rfl
    refine spec_bind (below_q_spec _) fun ok' hok => ?_
    rw [deref_val, x1] at hok
    have wide : AllRed x.val 5 ↔ Narrow m.val (bytes v.val) :=
      ⟨fun h p hp => ex p hp ▸ AllLive.Tie.word_lt h hp, fun h => AllLive.Tie.allRed_of x1.ge fun p hp => (ex p hp).trans_lt (h p hp)⟩
    split <;> rename_i c
    · have rx := hok.1 c
      refine spec_bind (add_mod_q_spec _ s (by rw [deref_val]; exact rx) l red) fun y ⟨y1, y2, y3⟩ =>
        (spec_ok _).2 ⟨_, rfl, ?_, y1, y2, fun z0 => ?_⟩
      · rw [firstN_succ h0 _ hn, ← f, ev, decide_eq_false (not_not.2 (wide.1 rx))]
        show first.val = if _ then 0 else _; split <;> omega
      · refine y3.trans ?_
        have ex' : fqs 5 x.val = unpackQ 5 (bytes v.val) (3680 * m.val) 23 := funext fun i => congrArg Nat.cast (ex i.val i.isLt)
        rw [val z0, deref_val, take_succ_owned _ hj, List.map_append, List.sum_append, add_assoc, ex', hv]; simp
    · have bad : ¬ Narrow m.val (bytes v.val) := fun k => c (hok.2 (wide.2 k))
      have nz : (members S)[j.val] ≠ 0 := fun k => h0 (k ▸ List.getElem_mem hn)
      refine note_spec signers hs first j hn (fun f => cont (it', s, f)) fun y hy => ⟨_, rfl, ?_, l, red, fun z0 => ?_⟩
      · rw [firstN_succ h0 _ hn, ← f, ev, if_pos (decide_eq_true bad)]; exact hy
      · exact absurd z0 (by show y.val ≠ 0; rw [hy]; split <;> omega)
  · rintro it it' ⟨s, first⟩ e ⟨f, l, red, val⟩
    unfold coordinator.add_responses_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [List.take_of_length_le (by simp [owned_length])] at val
    exact ⟨_, rfl, by rw [← firstN_all _ _ (n := vs.len.val) (by simp [lv])]; exact f, l, red, val⟩
theorem less_fraction_spec {φ : Fns} {y : group.Group} {g : Group} (hg : IsGroup φ y g) (c : Poly) (hc : Red c) (h1 : ∀ k, |chal c k| ≤ 1)
    (z : Slice Poly) (hl : z.val.length = 5) (hz : AllRed z.val 5) : coordinator.less_fraction y c z
      ⦃ w => w.val.length = 5 ∧ AllRed w.val 5 ∧ fqs 5 w.val = fqs 5 z.val - scale (chal c) g.fraction ⦄ := by
  obtain ⟨lf, rf, ef⟩ := hg.fraction
  unfold coordinator.less_fraction coordinator.less_fraction_loop
  rw [L_val]
  refine spec_mono (fill_list (·.val) _ (fun l (u : Poly) => Red u ∧ ∀ p : Fin (5 * 256), p.val / 256 = l →
    ((u.val[p.val % 256]!).val : Fq) = fqs 5 z.val p - scale (chal c) (fqs 5 y.fraction.val) p)
    _ _ z (by simp) (by simp [hl]) ?_ ?_) fun w h => ?_
  · intro i it it' s _ hi e ls _ h2
    have hi' : i.val < 5 := hi
    unfold coordinator.less_fraction_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, back, ha, hback⟩
    rw [← getElem!_pos, h2 _ (.inr le_rfl)] at ha
    refine spec_bind (vec_index y.fraction i (by omega)) fun b hb =>
      spec_bind (times_challenge_spec c b hc h1 (hb ▸ rf.2 _ hi')) fun t ⟨t1, t2⟩ =>
      spec_bind (Refine.Mldsa.sub_assign_spec a t (ha ▸ hz.2 _ hi') t1) fun u ⟨u1, u2⟩ => (spec_ok _).2 ?_
    refine ⟨back u, u, u1, fun p hp => ?_, by rw [hback]; simp, rfl⟩
    have k := congrArg (·[p.val % 256]'(Nat.mod_lt _ (by decide))) u2
    simp only [rq, Vector.getElem_zipWith, Vector.getElem_ofFn] at k
    rw [k, t2 y.fraction.val p (by rw [hb, hp]), ha, ← hp]; rfl
  · intro it it' s e
    simp [coordinator.less_fraction_loop.body, e]
  · have k (l : ℕ) (hl' : l < 5) := h.2.1 l (Nat.zero_le _) hl'
    refine ⟨h.1.trans hl, ⟨(h.1.trans hl).ge, fun l hl' => (k l hl').1⟩, funext fun i => ?_⟩
    have := i.isLt
    rw [← ef]; exact (k _ (by omega)).2 i rfl
theorem whole_spec (c : Poly) (hc : Red c) :
    coordinator.whole c ⦃ b => b = true ↔ (Finset.univ.filter fun k => chal c k ≠ 0).card = 49 ⦄ := by
  unfold coordinator.whole coordinator.whole_loop
  refine spec_bind (index_loop _ (fun n (x : I128) => x.val = ((Finset.range n).filter fun k => (c.val[k]!).val ≠ 0).card)
    (fun x : I128 => x.val = ((Finset.range 256).filter fun k => (c.val[k]!).val ≠ 0).card) _ _ _ (by simp) rfl ?_ ?_) fun n hn => ?_
  · intro j it it' x hj e hx
    have hj : j.val < 256 := hj
    have few : ((Finset.range j.val).filter fun k => (c.val[k]!).val ≠ 0).card ≤ j.val := (Finset.card_filter_le ..).trans (by simp)
    unfold coordinator.whole_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, Std.lift]
    refine spec_bind (Refine.Mldsa.read_spec c j (by simpa using hj)) fun w hw => ?_
    have one : (core.convert.num.FromI128Bool.from (w != 0#u32)).val = if w.val ≠ 0 then 1 else 0 := by
      unfold core.convert.num.FromI128Bool.from
      split <;> rename_i k
      · rw [if_pos (by scalar_tac)]; rfl
      · rw [if_neg (by scalar_tac)]; rfl
    refine spec_bind (I128.add_spec (by rw [one, hx]; split <;> scalar_tac) (by rw [one, hx]; split <;> scalar_tac)) fun s hs =>
      (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [hs, one, hx, Finset.range_add_one, Finset.filter_insert, ← hw]
    split
    · rw [Finset.card_insert_of_notMem (by simp)]; push_cast; rfl
    · simp
  · intro it it' x e hx
    unfold coordinator.whole_loop.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hx⟩
  · have same : (Finset.univ.filter fun k => chal c k ≠ 0).card = ((Finset.range 256).filter fun k => (c.val[k]!).val ≠ 0).card := by
      rw [Finset.card_filter, Finset.card_filter, Finset.sum_range]
      refine Finset.sum_congr rfl fun k _ => if_congr (not_congr ?_) rfl rfl
      have := hc k.val k.isLt
      unfold chal modpm q at *
      split <;> omega
    have tau : params.TAU.val = 49 := by unfold params.TAU; rfl
    rw [spec_ok, same, decide_eq_true_eq]
    exact ⟨fun h => by rw [h, tau] at hn; omega, fun h => IScalar.eq_of_val_eq (by rw [hn, h, tau]; rfl)⟩
theorem combine_spec {φ : Fns} {y : group.Group} {g : Group} (hg : IsGroup φ y g) {x : all_live.steer.Pick} {p : Picked}
    (hx : IsPick x p) (z : Slice Poly) (hz : AllRed z.val 5) :
    coordinator.combine y x z ⦃ o => Option.Rel Same o (g.combine φ p (fqs 5 z.val)) ⦄ := by
  unfold coordinator.combine Group.combine
  step as ⟨sl, hsl⟩
  step as ⟨sig, hsig⟩
  have ls : sig.val.length = 3309 := by rw [hsig, List.length_replicate, hsl]; rfl
  refine spec_bind (whole_spec _ hx.c.1) fun b hb => ?_
  rw [hx.c.2] at hb
  split <;> rename_i c
  swap
  · rw [spec_ok, if_neg fun k => c (hb.2 k)]; exact .none
  rw [if_pos (hb.1 c)]
  simp only [bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  have key := hg.key
  have set := hg.set
  generalize y.key = k at key set
  obtain ⟨set', a, t1, tr⟩ := k
  obtain rfl : set' = .MlDsa65 := set
  refine spec_bind (Refine.Mldsa.assemble_for_spec ⟨.MlDsa65, a, t1, tr⟩ (hat (g.A φ)) x.c _ z _ sig.slice key hx.c.1) ?_
  rintro ⟨done, out⟩ ⟨h1, -, h3⟩
  have l48 : x.hash.val.length = 48 := by simp
  have l4 : Fips204.ml65.lambda / 4 = 48 := by decide
  have ec : centre1 (rq x.c) = Vector.ofFn p.c := by
    rw [← hx.c.2, ← AllLive.Tie.chal_get _ hx.c.1]; exact (Vector.ofFn_getElem ..).symm
  have e : Refine.Mldsa.assembleOn Fips204.ml65 (hat (g.A φ)) (.ofFn p.c) g.pk p.ct (polys (fqs 5 z.val))
      (polys fun i => ((p.C.w1 p.j i).val : ℤ)) = Refine.Mldsa.assembleOn Fips204.ml65 (hat (g.A φ)) (centre1 (rq x.c)) g.pk
      ((bytes x.hash.to_slice.val).take (Fips204.ml65.lambda / 4)) (vq z.val 5) (vi x.w1.deref.val 6) := by
    rw [ec, to_slice_val, List.take_of_length_le (by rw [bytes_length]; omega), hx.hash, AllLive.Tie.vq_polys, deref_val, hx.w1.2.2]
  rw [e]
  simp only [uncurry_apply_pair]
  cases done with
  | true => rw [if_pos rfl, spec_ok]; erw [h3 rfl]; exact .some rfl
  | false =>
    rw [if_neg (by simp), spec_ok]
    erw [Option.not_isSome_iff_eq_none.1 fun k => Bool.false_ne_true (h1.2 ⟨?_, ls.trans (show Fips204.ml65.sigLen = 3309 from rfl).symm, hz, ?_, k⟩)]
    · exact .none
    · rw [to_slice_val, l48]; exact l4.le
    · rw [deref_val, hx.w1.1]; exact le_rfl
end Refine.RimeWider.Desks
