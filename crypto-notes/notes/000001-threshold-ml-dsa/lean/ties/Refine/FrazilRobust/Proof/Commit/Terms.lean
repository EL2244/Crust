import Refine.FrazilRobust.Proof.Commit.Sites
/-! # Terms and pads -/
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

theorem cover_eq : @commit.cover = @frazil.commit.cover := rfl
theorem tops_eq : @commit.tops = @frazil.commit.tops := rfl
theorem middle_eq : @commit.middle = @frazil.commit.middle := rfl
theorem draw_eq [X : Ext] (hp : Robust p) : commit.draw p = frazil.commit.draw (X := X.toFrazil) p := by
  unfold commit.draw frazil.commit.draw; rw [hp.sizes.2.2.2]

theorem rounded_spec (a : U64) (e : I64) (n : Usize) (h1 : 16 ≤ n.val) (h2 : n.val ≤ 17) (ha : a.val < 2 ^ n.val) (he : |e.val| < 2 ^ 45) :
    commit.rounded a e n ⦃ r => r.val < q ∧ (r.val : Fq) = rounding n.val a.val e.val ⦄ := by
  have := Frazil.Proof.Commit.rounded_spec a e n h1 (by omega) he
  obtain ⟨m, em, hm⟩ := spec_imp_exists (mask_spec n (by omega))
  have : a &&& m = a := UScalar.eq_of_val_eq (by rw [and_low hm, Nat.mod_eq_of_lt ha])
  unfold commit.rounded
  simp_all only [frazil.commit.rounded, lift, bind_tc_ok, Nat.mod_eq_of_lt]

theorem put_terms_spec (u : Slice U64) (d : Slice I64) (v : Slice U32) (count n : Usize) (w : U32) (out : alloc.vec.Vec U32) (ho : out.val = [])
    (hn : 16 ≤ n.val ∧ n.val ≤ 17) (hu : Sized count.val (2 ^ n.val) u.val) (hv : count.val ≤ v.val.length ∧ Low v.val) (hw : w.val ≤ q) {N : ℕ → ℤ}
    (hd : ints d.val = (List.range count.val).map N) (hN : ∀ i, |N i| < 2 ^ 45) : commit.put_terms (u, d, v) (count, n, w) out ⦃ r => nats r.val =
      (List.range count.val).map fun i => ((rounding n.val (nats u.val)[i]! (N i) : Fq) + w.val * (nats v.val)[i]!).val ⦄ := by
  have ld : d.val.length = count.val := by simpa using congrArg List.length hd
  have lu := hu.1
  have := u.property
  unfold commit.put_terms commit.put_terms_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec U32) => nats r.val = (List.range k).map fun i =>
    ((rounding n.val (nats u.val)[i]! (N i) : Fq) + w.val * (nats v.val)[i]!).val) _ _ _ _ (by simp) (by simp [ho, nats]) ?_ ?_
  · rintro i it it' r hi nx hr
    have lr : r.val.length = i.val := by simpa using congrArg List.length hr
    have ed : (d.val[i.val]!).val = N i.val := by
      have := congrArg (·[i.val]?) hd
      simpa [ints, hi, ld] using this
    simp only [commit.put_terms_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, sget u i (by omega), sget d i (by omega), sget v i (by omega)]
    refine spec_bind (rounded_spec _ _ n hn.1 hn.2 (hu.2 _ (by rw [getElem!_pos u.val _ (by omega)]; exact List.getElem_mem _)) (ed ▸ hN _))
      fun g ⟨g1, g2⟩ => spec_bind (mul_le w _ hw (hv.2 _)) fun m ⟨m1, m2⟩ => spec_bind (Refine.Mldsa.add_spec g m g1 m1) fun o ⟨o1, o2⟩ => ?_
    step as ⟨r', hr'⟩
    refine ⟨_, rfl, ?_⟩
    have : (o.val : Fq) = g.val + m.val := o2
    rw [hr', nats_append, hr, List.range_succ, List.map_append, List.map_singleton, nats_at, nats_at, ← ed, ← g2, ← m2, ← this, ZMod.val_natCast,
      Nat.mod_eq_of_lt o1]
    rfl
  · rintro it it' r nx hr
    simp only [commit.put_terms_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hr⟩

theorem terms_spec [Ext] {aes} (R : Sound aes) (hp : Robust p) (a : At) (part j : Usize) (h : part.val < 2) (hj : j.val < 32) (u : Slice U64)
    (v : Slice U32) (seed : Digest) (hu : Sized ((siteIn a).sent part.val j.val) (2 ^ (17 - part.val)) u.val) (hv : v.val.length = places part.val ∧ Low v.val) :
    At.terms a p (part, j) (u, v) seed ⦃ r => nats r.val.val = (siteIn a).terms p (bytes seed.val) part.val j.val (nats u.val) (nats v.val) ⦄ := by
  have Q := Refine.Mldsa.Q_val
  unfold At.terms
  refine spec_bind (places_spec a part j h hj) fun c hc => ?_
  rw [draw_eq hp]
  refine spec_bind (draw_spec R p part c seed hp.served h) fun d hd => ?_
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine spec_bind (Pₘ := fun l : U32 => l.val < q ∧ (0 < c.val → res l = weight pointQ 0 ((siteIn a).panel part.val) j.val)) ?_ fun l ⟨l1, l2⟩ => ?_
  · split
    · rw [aget _ _ (by simpa using h), bind_tc_ok, site_panel a part h]
      exact spec_mono (lagrangeQ_spec _ j hj) fun l hl => ⟨hl.1, fun _ => hl.2⟩
    · exact (spec_ok _).2 ⟨by decide, fun g => by scalar_tac⟩
  refine spec_bind (Pₘ := fun w : U32 => w.val ≤ q ∧ (w.val : Fq) = (if part.val = 0 then -1 else 1) * res l) ?_ fun w ⟨w1, w2⟩ => ?_
  · split
    · have : l.val < 8380417 := l1
      step as ⟨w, hw⟩
      have hw : w.val = q - l.val := by rw [hw, Q]
      exact ⟨by omega, by rw [if_pos (by scalar_tac), hw, Nat.cast_sub l1.le, show ((q : ℕ) : Fq) = 0 from ZMod.natCast_self _, res]; ring⟩
    · exact (spec_ok _).2 ⟨l1.le, by rw [if_neg (by scalar_tac), one_mul, res]⟩
  simp only [moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, bind_tc_ok,
    Std.uncurry_apply_pair]
  refine spec_bind (ring_spec hp part h) fun n hn => ?_
  refine spec_bind (put_terms_spec u _ v c n w _ rfl (by omega) (hc ▸ hn ▸ hu) ⟨by rw [hc, hv.1, Site.sent]; split <;> omega, hv.2⟩ w1
    (by rw [deref_val]; exact hd) (noise_lt hp.served h _ · [])) fun r hr => (spec_ok _).2 (hr.trans ?_)
  rw [Site.terms, ← hc, hn]
  exact List.map_congr_left fun i hi => by rw [w2, l2 (by have := List.mem_range.1 hi; omega)]

theorem head_mut {T : Type} (v : Slice T) (n : Usize) (h : n.val ≤ v.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeToUsizeSlice T) v ⟨n⟩ ⦃ s back =>
      s.val = v.val.take n.val ∧ ∀ s' : Slice T, s'.val.length = n.val → (back s').val = s'.val ++ v.val.drop n.val ⦄ := by
  have : n.val ≤ v.length := h
  step as ⟨s, back, h1, h2, h3⟩
  exact ⟨by rw [h1]; simp [List.slice], fun s' e => by rw [h3]; simp [List.setSlice!, e, List.take_of_length_le, h]⟩

/-- The terms of both parts of member j have their lengths and lie under q. -/
def Both (x : Site) (j : ℕ) (y : List ℕ × List ℕ) : Prop := y.1.length = x.sent 0 j ∧ y.2.length = 1536 ∧ (∀ z ∈ y.1, z < q) ∧ ∀ z ∈ y.2, z < q

theorem cover_both_spec (a : At) (j l : Usize) (hj : j.val < 32 ∧ (siteIn a).members.testBit j.val) (hl : l.val < 32 ∧ (siteIn a).members.testBit l.val)
    (key : Slice U8) {k : K} (hk : bytes key.val = kBytes k) (pad u v : Slice U32) (lp : pad.val.length = 1536)
    (hx : Both (siteIn a) j.val (nats u.val, nats v.val)) {y} (e : (siteIn a).cover j.val (nats u.val, nats v.val) (l.val, k) = some y) :
    At.cover_both a (j, l) key pad (u, v) ⦃ pad' u' v' => pad'.val.length = 1536 ∧ (nats u'.val, nats v'.val) = y ∧ Both (siteIn a) j.val y ⦄ := by
  obtain ⟨lu, lv, bu, bv⟩ := hx
  simp only [nats_length] at lu lv
  have s0 := sent_le (siteIn a) j.val
  have big := usize_big
  have lk : key.val.length = 32 := by simpa [kBytes] using congrArg List.length hk
  simp only [Site.cover, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, nats_length] at e
  obtain ⟨⟨d, i⟩, hd, ⟨d', i'⟩, hd', rfl⟩ := e
  unfold At.cover_both
  simp only [zeroize.Zeroizing.new, lift, bind_tc_ok, Std.uncurry_apply_pair, cover_eq]
  refine spec_bind (Pₘ := fun e : Array U8 2#usize => bytes e.val = le 1 (min j.val l.val) ++ le 1 (max j.val l.val)) ?_ fun ends he => ?_
  · split
    · rw [spec_ok, min_eq_left (by scalar_tac), max_eq_right (by scalar_tac), ← Frazil.Proof.cast8, ← Frazil.Proof.cast8]; rfl
    · rw [spec_ok, min_eq_right (by scalar_tac), max_eq_left (by scalar_tac), ← Frazil.Proof.cast8, ← Frazil.Proof.cast8]; rfl
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, Array.to_slice_mut, bind_tc_ok,
    Std.uncurry_apply_pair]
  step with core.slice.Slice.copy_from_slice.step_spec as ⟨s1, h1⟩
  refine spec_bind (prf_spec _ "frazil-robust/commit" _ ⟨by decide +kernel, by decide +kernel⟩) fun st hst => ?_
  have ek : bytes ((Array.repeat 32#usize 0#u8).from_slice s1).val = kBytes k := by rw [← hk, h1]; simp [Array.from_slice, lk]
  have ej : joined (Array.make 3#usize [a.rid.to_slice, (core.num.U16.to_le_bytes (UScalar.cast .U16 a.index)).to_slice, ends.to_slice]).to_slice =
      (siteIn a).rid ++ le 2 (siteIn a).index ++ le 1 (min j.val l.val) ++ le 1 (max j.val l.val) := by
    simp [joined, parts, Array.make, he, Frazil.Proof.cast16, siteIn]
  rw [ek, ej] at hst
  refine spec_bind (places_spec a 0#usize j (by simp) hj.1) fun n hn => spec_bind (sends_spec a 0#usize l (by simp) hl.1) fun b hb => ?_
  replace hn : n.val = u.val.length := hn.trans lu.symm
  replace hb : b = (siteIn a).first.testBit l.val := hb
  rw [← hb] at hd ⊢
  refine spec_bind (Pₘ := fun f : Usize => f.val = if b then u.val.length else 0) (by
    cases b
    all_goals
      refine spec_mono (Usize.mul_spec (by simp <;> omega)) fun f hf => ?_
      simpa [hn] using hf) fun f hf => ?_
  have fl : f.val ≤ u.val.length := by split at hf <;> omega
  refine spec_bind (head_mut pad f (by omega)) fun ⟨s6, back⟩ ⟨p1, p2⟩ => spec_bind (head_mut u f fl) fun ⟨s7, back1⟩ ⟨u1, u2⟩ => ?_
  have l7 : s7.val.length = f.val := by rw [u1, List.length_take]; omega
  refine spec_bind (cover_spec (l := d) (j := i) st _ s6 s7 hst (by rw [p1, l7, List.length_take]; omega) (by rw [l7, hf]; exact hd)
    fun z hz => bu z (List.mem_of_mem_take (by rwa [u1, nats, List.map_take] at hz))) fun ⟨st1, s8, s9⟩ ⟨g1, g2, g3⟩ => ?_
  refine spec_bind (places_spec a 1#usize j (by simp) hj.1) fun m hm => spec_bind (sends_spec a 1#usize l (by simp) hl.1) fun b1 hb1 => ?_
  obtain rfl : b1 = true := hb1.trans hl.2
  replace hm : m.val = 1536 := hm.trans (if_pos hj.2)
  refine spec_bind (Usize.mul_spec (by simp; omega)) fun f1 hf1 => ?_
  replace hf1 : f1.val = 1536 := by simpa [hm] using hf1
  have lp1 : (back s8).val.length = 1536 := by rw [p2 _ (g2.trans l7), List.length_append, List.length_drop]; omega
  refine spec_bind (head_mut _ f1 (by omega)) fun ⟨s10, back2⟩ ⟨q1, q2⟩ => spec_bind (head_mut v f1 (by omega)) fun ⟨s11, back3⟩ ⟨v1, v2⟩ => ?_
  rw [List.take_of_length_le (by omega)] at q1 v1
  refine spec_bind (cover_spec (l := d') (j := i') st1 _ s10 s11 g1 (by rw [q1, v1]; omega) (by rw [v1, lv]; exact hd') (v1 ▸ bv)) fun ⟨_, s12, s13⟩ ⟨_, k2, k3⟩ => ?_
  have m1 := moved_facts (plus := decide (j < l)) (x := nats s7.val) (l := d) (by rw [(manyBelowQ_facts hd).1, nats_length, l7, hf])
  have m2 := moved_facts (plus := decide (j < l)) (x := nats v.val) (l := d') (by rw [(manyBelowQ_facts hd').1, nats_length, lv])
  have lt : decide (j < l) = decide (j.val < l.val) := by congr 1
  rw [v1] at k2 k3
  have e1 : nats (back1 s9).val = if b then moved q (decide (j.val < l.val)) (nats u.val) d else nats u.val := by
    have l9 : s9.val.length = f.val := by rw [← nats_length, g3, m1.1, nats_length, l7]
    rw [u2 _ l9, nats_append, g3, u1, hf, lt]
    cases b <;> simp [moved, nats]
  have e2 : nats (back3 s13).val = moved q (decide (j.val < l.val)) (nats v.val) d' := by
    rw [v2 _ (by rw [← nats_length, k3, m2.1, nats_length]; omega), List.drop_of_length_le (by omega), List.append_nil, k3, lt]
  refine (spec_ok _).2 ⟨by rw [q2 _ (by omega), List.length_append, List.length_drop]; omega, e1, e2, ?_, (lt ▸ m2.1).trans (by simpa), ?_, lt ▸ m2.2⟩
  · cases b
    · simpa using lu
    · simpa [moved, (manyBelowQ_facts hd).1] using lu
  · cases b
    · exact bu
    · exact (moved_facts (by simp [(manyBelowQ_facts hd).1])).2

end Refine.FrazilRobust.Proof.Values
