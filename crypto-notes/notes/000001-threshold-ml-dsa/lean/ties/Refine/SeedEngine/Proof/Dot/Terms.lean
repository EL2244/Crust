import Refine.SeedEngine.Proof.Dot.Forms
import Refine.SeedEngine.Proof.Dot.Bits
/-! # Terms of places with dots, and modulo p -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof Finset
open seed_engine.program hiding Ring Unit
open Terms

variable {s : store.Store} {t : Step} {f : Form}

theorem wipe_u32 (v : alloc.vec.Vec U32) :
    alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize (zeroize.Zeroize.Blanket U32.Insts.ZeroizeDefaultIsZeroes) v ⦃ _ => True ⦄ := by
  obtain ⟨l, h⟩ := Refine.Mldsa.each_returns _ Refine.Mldsa.u32_returns v.val
  simp [alloc.vec.Vec.Insts.ZeroizeZeroize.zeroize, h]
theorem dotLanes_length {R : Type} [CommRing R] (d : Dot) (x y : List R) :
    (dotLanes d x y).length = d.rows.val * d.cols.val * d.outer.val := by simp [dotLanes]

theorem points_short (W : Words64) {x : ℕ → List Fs} (hr : t.ring = .Short) (h : FormHeld x t (fun a => HasShort s a (x a.val)) f) :
    terms.points_of s t ⦃ r => ∃ v, r = .Residues v ∧ RedS v.val ∧ v.val.map resS = placeLanes x t f ⦄ := by
  obtain ⟨hf, hw, hd⟩ := h
  unfold terms.points_of
  simp only [hf, hr]
  refine spec_bind (evaluate_short t.count hw) ?_
  rintro _ ⟨v, rfl, p⟩
  cases e : t.dot with
  | none => exact (spec_ok _).2 ⟨v, rfl, p.1, by simp [p.2, placeLanes, dotOf, e]⟩
  | some d =>
    obtain ⟨ok, lanes, left, -, right⟩ := hd d e
    have sums : terms.dot.shorts s d t.inner ⦃ r => RedS r.val ∧ r.val.map resS = dotOf x t ⦄ := by
      have all := dotsShort_holds W s d _ ok left
      rw [dotOf, e]
      cases g : t.inner with
      | none => rw [g] at right; exact all.1 _ right.1
      | some i => rw [g] at right; exact all.2 i _ _ right.1 right.2.1 right.2.2
    have len : (dotOf x t).length = t.count.val := by rw [dotOf, e, Option.elim_some, dotLanes_length, lanes]
    simp only [core.option.Option.as_ref, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind sums fun u ⟨ru, eu⟩ => ?_
    have lu : u.val.length = t.count.val := by rw [← len, ← eu, List.length_map]
    refine spec_bind (zip_slice addS v.slice u.deref p.1 (by rwa [deref_val]) (by rw [deref_val, lu]; exact p.length.symm)) fun r ⟨_, g, q⟩ => ?_
    refine spec_bind (wipe_u32 u) fun _ _ => (spec_ok _).2 ⟨_, rfl, g, ?_⟩
    rw [deref_val, eu, self_range _ len] at q
    exact q.trans (by rw [show v.slice.val = v.val from rfl, p.2, zip_range]; rfl)

/-- The mask of a place, read from the store. -/
theorem mask_spec {β : Type} {k : Option Wire × store.Data → Result β} {post : β → Prop} (M : store.Data → Prop) (h0 : t.mask = none → M .None)
    (h1 : ∀ a ∈ t.mask, ∃ d, s.points.val[a.val]? = some d ∧ M d) (hk : ∀ d, M d → k (t.mask, d) ⦃ post ⦄) :
    ((match t.mask with
      | none => ok (none, store.Data.None)
      | some a => do
        let d ← store.Store.point s a
        ok (t.mask, d)) >>= k) ⦃ post ⦄ := by
  cases e : t.mask with
  | none => rw [bind_tc_ok, ← e]; exact hk _ (h0 e)
  | some a =>
    obtain ⟨d, g, m⟩ := h1 a e
    simp only [point_eq g, bind_tc_ok]
    exact e ▸ hk d m

theorem zip_term {R : Type} [CommRing R] {x : ℕ → List R} {L : R} {y : List R} (hy : y.length = t.count.val) :
    List.zipWith (fun a b => L * (a - b)) y ((List.range t.count.val).map fun i => t.mask.elim 0 fun a => (x a.val).getD i 0) =
      termLanes x t L y := by
  conv_lhs => rw [self_range y hy, zip_range]
  rfl

theorem termsShort_holds : TermsShort := by
  intro W s t f x hr H h
  refine ⟨points_short W hr h, fun handed w L hm hw => ?_⟩
  unfold terms.term
  refine mask_spec (fun d => MaskShort t.count.val d ((List.range t.count.val).map fun i => t.mask.elim 0 fun a => (x a.val).getD i 0))
    (fun e => by simp [MaskShort, e, List.map_const']) (fun a e => ?_) fun d hd => ?_
  · obtain ⟨⟨-, l, g, r, v⟩, c⟩ := hm.2 a e
    exact ⟨_, g, by rw [← c, ← v, List.length_map], r, by rw [v, Option.mem_def.1 e]; exact self_range _ c⟩
  · simp only [hr, ringEq_eq, bind_tc_ok, uncurry_apply_pair, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, h.1]
    have := points_short W hr h
    rw [← hr, ← h.1]
    refine spec_bind this ?_
    rintro _ ⟨v, rfl, r, e⟩
    have lv : v.val.length = t.count.val := by simpa [placeLanes] using congrArg List.length e
    simp only [terms.weighed, hr, ringEq_eq, bind_tc_ok, decide_true, if_true]
    refine spec_mono (weighShort_spec W hw v (lv ▸ hm.1) r (lv ▸ hd)) ?_
    rintro _ ⟨u, rfl, ru, eu⟩
    exact ⟨u, rfl, ru, by rw [eu, e, lv, zip_term (by simp [placeLanes])]⟩

/-- The term modulo p from points that were handed in. -/
theorem short_handed (W : Words64) {x : ℕ → List Fs} {w L} (hr : t.ring = .Short) (hf : t.form = none)
    (hm : MaskHeld x t fun a => HasShort s a (x a.val)) (hw : IsS w.short L) (v : alloc.vec.Vec U32) (lv : v.val.length = t.count.val)
    (r : RedS v.val) : terms.term s t (.Residues v) w ⦃ r => ShortPart r (termLanes x t L (v.val.map resS)) ⦄ := by
  unfold terms.term
  refine mask_spec (fun d => MaskShort t.count.val d ((List.range t.count.val).map fun i => t.mask.elim 0 fun a => (x a.val).getD i 0))
    (fun e => by simp [MaskShort, e, List.map_const']) (fun a e => ?_) fun d hd => ?_
  · obtain ⟨⟨-, l, g, r, v⟩, c⟩ := hm.2 a e
    exact ⟨_, g, by rw [← c, ← v, List.length_map], r, by rw [v, Option.mem_def.1 e]; exact self_range _ c⟩
  · simp only [hr, ringEq_eq, bind_tc_ok, uncurry_apply_pair, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, hf, terms.weighed,
      decide_true, if_true]
    refine spec_mono (weighShort_spec W hw v (lv ▸ hm.1) r (lv ▸ hd)) ?_
    rintro _ ⟨u, rfl, ru, eu⟩
    exact ⟨u, rfl, ru, by rw [eu, lv, zip_term (by simp [lv])]⟩

theorem termsWhole_holds : TermsWhole := by
  intro W s t x w L hr hdot H hm hw
  have last : ∀ (v : alloc.vec.Vec fp.P) d, v.val.length = t.count.val → RedPs v.val →
      MaskWhole t.count.val d ((List.range t.count.val).map fun i => t.mask.elim 0 fun a => (x a.val).getD i 0) →
      terms.weighed .P26 (.P v) d w ⦃ r => WholePart r (termLanes x t (inP L) (elsP v.val)) ⦄ := fun v d lv r hd => by
    simp only [terms.weighed, ringEq_eq, bind_tc_ok, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true]
    refine spec_mono (weighWhole_spec W hw v (lv ▸ hm.1) r (lv ▸ hd)) ?_
    rintro _ ⟨u, rfl, ru, lu, eu⟩
    have : (termLanes x t (inP L) (elsP v.val)).length = v.val.length := by simp [termLanes, lv]
    exact ⟨u, rfl, ru, by rwa [this], by rw [this, eu, lv, zip_term (by simpa [elsP])]⟩
  have mask := fun {post} k => mask_spec (s := s) (t := t) (β := terms.Part) (k := k) (post := post)
    (fun d => MaskWhole t.count.val d ((List.range t.count.val).map fun i => t.mask.elim 0 fun a => (x a.val).getD i 0))
    (fun e => by simp [MaskWhole, e, List.map_const']) fun a e => by
      obtain ⟨⟨-, l, g, r, v⟩, c⟩ := hm.2 a e
      exact ⟨_, g, by rw [← c, ← v, elsP, List.length_map], r, by rw [v, Option.mem_def.1 e]; exact self_range _ c⟩
  refine ⟨fun f handed h => ?_, fun y hf ly ry => ?_⟩ <;> unfold terms.term <;> refine mask _ fun d hd => ?_
  · simp only [hr, ringEq_eq, bind_tc_ok, uncurry_apply_pair, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, h.1, terms.points_of, hdot,
      bind_assoc_eq]
    refine spec_bind (evaluate_whole t.count h.2.1) ?_
    rintro _ ⟨v, rfl, p⟩
    rw [show placeLanes x t f = elsP v.val by simp [elsP, p.2, placeLanes, dotOf, hdot]]
    exact last v d p.length p.1 hd
  · simp only [hr, ringEq_eq, bind_tc_ok, uncurry_apply_pair, reduceCtorEq, decide_false, Bool.false_eq_true, if_false, hf]
    exact last y d ly ry hd

/-! ## Bits -/
variable {m c : ℕ} {L : K} {x : ℕ → List K}
theorem read_raw {a : Wire} (h : HasBits m s a (x a.val) ∧ (x a.val).length = c) {β : Type} {k : Slice U64 → Result β} {post : β → Prop}
    (hk : ∀ l : Slice U64, l.val.length = m * ((c + 63) / 64) → (∀ i < c, pt m m ((c + 63) / 64) l.val i = (x a.val).getD i 0) → k l ⦃ post ⦄) :
    (do let d ← store.Store.point s a; let l ← store.Data.words d; k l) ⦃ post ⦄ := by
  obtain ⟨⟨-, l, e, p⟩, hc⟩ := h
  rw [hc] at p
  exact held_spec e fun y hy => hk y (hy ▸ p.1) fun i hi => hy ▸ p.lane_getD (by omega)

theorem plain_raw (hm : Degree m) (hL : Lies m L) {h n S} (hr : Row m L h) (hn : n.val = m) (o : Option Wire)
    (ho : ∀ a ∈ o, HasBits m s a (x a.val) ∧ (x a.val).length = c) (out : alloc.vec.Vec U64) (ha : Acc m L c out.val S) :
    (match (generalizing := false) o with
      | none => ok out
      | some a => do
        let (v, back) ← lift (alloc.vec.Vec.deref_mut out)
        let d ← store.Store.point s a
        let l ← store.Data.words d
        let r ← terms.add_plain v l h n
        ok (back r) : Result (alloc.vec.Vec U64)) ⦃ r => Acc m L c r.val fun i => S i + o.elim 0 fun a => (x a.val).getD i 0 ⦄ := by
  cases o with
  | none => simpa using ha
  | some a =>
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine read_raw (ho a rfl) fun l h1 h2 => ?_
    have := hm.bounds
    have lo : out.slice.val.length = (c + 63) / 64 := ha.1
    refine spec_bind (add_plain_spec _ l h n (by omega) (by rw [h1, lo, hn])) fun r ⟨g1, g2⟩ => ?_
    refine spec_ok _ |>.2 (ha.add hm hL g1 fun i hi => ?_)
    simp only [Option.elim]
    rw [← h2 i hi]
    refine ⟨pt_lies hm _ _ _, ?_⟩
    have := g2 i (by omega)
    rwa [hn, pr_plain hm hL hr, lo] at this

theorem products_bits (hm : Degree m) (hL : Lies m L) {h n S} (hr : Row m L h) (hn : n.val = m) (v : alloc.vec.Vec (Wire × Wire))
    (hv : ∀ p ∈ v.val, (HasBits m s p.1 (x p.1.val) ∧ (x p.1.val).length = c) ∧ HasBits m s p.2 (x p.2.val) ∧ (x p.2.val).length = c)
    (out : alloc.vec.Vec U64) (ha : Acc m L c out.val S) : terms.bits_loop ⟨0#usize, v.len⟩ s v n h out ⦃ r => Acc m L c r.val fun i =>
      S i + (v.val.map fun p => (x p.1.val).getD i 0 * (x p.2.val).getD i 0).sum ⦄ := by
  unfold terms.bits_loop
  refine index_loop _ (fun k r => Acc m L c r.val fun i =>
      S i + ((v.val.take k).map fun p => (x p.1.val).getD i 0 * (x p.2.val).getD i 0).sum) _ _ _ out (by simp) (by simpa using ha) ?_ ?_
  · rintro k it it' o hk e ho
    have hk' : k.val < v.val.length := by simpa using hk
    simp only [terms.bits_loop.body, e, bind_tc_ok]
    step as ⟨a, b, hab⟩
    obtain ⟨w1, w2⟩ := hv (a, b) (hab ▸ List.getElem_mem hk')
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine read_raw w1 fun l h1 h2 => read_raw w2 fun l' h3 h4 => ?_
    have := hm.bounds
    have lo : o.slice.val.length = (c + 63) / 64 := ho.1
    refine spec_bind (add_product_spec _ l l' h n (by omega) (by rw [h1, lo, hn]) (by rw [h3, lo, hn])) fun r ⟨g1, g2⟩ => ?_
    refine spec_ok _ |>.2 ⟨_, rfl, ?_⟩
    simp only [List.take_succ_eq_append_getElem hk', List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_singleton, ← hab,
      ← add_assoc]
    refine ho.add hm hL g1 fun i hi => ?_
    rw [← h2 i hi, ← h4 i hi]
    refine ⟨(pt_lies hm _ _ _).mul hm (pt_lies hm _ _ _), ?_⟩
    have := g2 i (by omega)
    rwa [hn, pr_cross hm hL hr, lo] at this
  · rintro it it' o e ho
    simp only [terms.bits_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, by simpa using ho⟩

theorem lies_getD (hm : Degree m) {a : Wire} {y} (h : HasBits m s a y) (i : ℕ) : Lies m (y.getD i 0) := by
  obtain ⟨-, l, -, p⟩ := h
  by_cases c : i < y.length
  · rw [← p.lane_getD (by omega)]; exact pt_lies hm _ _ _
  · rw [List.getD_eq_default _ _ (by omega)]; exact .zero
theorem lies_dot (hm : Degree m) {d : Dot} {a b : Wire} {y z} (h : HasBits m s a y) (h' : HasBits m s b z) (i : ℕ) :
    Lies m ((dotLanes d y z).getD i 0) := by
  have side : ∀ {a : Wire} {y}, HasBits m s a y → ∀ v n i b o, Lies m (sideLane y v n i b o) := fun h v n i b o => by
    unfold sideLane
    cases entryOf v _ i b
    exacts [.zero, lies_getD hm h _]
  rw [dot_getD]
  split
  exacts [.sum fun _ _ => (side h ..).mul hm (side h' ..), .zero]

theorem termsBits_holds : TermsBits := by
  rintro W s t f x T panel j slot w handed hr hi H ⟨hf, wires, hd⟩ ⟨hc, mask⟩ hw
  have hm : Degree (degreeOf T) := by unfold degreeOf degree Degree; split_ifs <;> simp
  obtain ⟨lin, prods⟩ := form_parts wires
  have hL := lies_weight hm panel j slot
  have row : Row (degreeOf T) (weightE T panel j slot) w.row := fun k hk => by rw [hw.row]; simp [hk]
  have hn : w.m.val = degreeOf T := hw.place.2.2
  have big := umax W
  rw [cap_eq] at hc
  unfold terms.term
  refine mask_spec (fun _ => True) (fun _ => trivial) (fun a e => let ⟨⟨_, l, g, _⟩, _⟩ := mask a e; ⟨_, g, trivial⟩) fun _ _ => ?_
  simp only [hr, ringEq_eq, bind_tc_ok, uncurry_apply_pair, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true, hf]
  unfold terms.bits
  simp only [bind_assoc_eq]
  step as ⟨n, en⟩
  have en : n.val = (t.count.val + 63) / 64 := by rw [en]; rfl
  refine spec_bind (fromElem_spec _ _ rfl n) fun out ho => ?_
  refine spec_bind (Pₘ := fun r : alloc.vec.Vec U64 =>
    Acc (degreeOf T) (weightE T panel j slot) t.count.val r.val fun i => (dotOf x t).getD i 0) ?_ fun o1 h1 => ?_
  · cases e : t.dot with
    | none => exact (spec_ok _).2 ⟨by simp [ho, en], fun i _ => by
        simp only [dotOf, e, Option.elim, List.getD_nil]
        exact ⟨.zero, by rw [ho, bit_zeros, mul_zero, pr_zero hm]⟩⟩
    | some d =>
      obtain ⟨ok, lanes, left, dl, right⟩ := hd d e
      rw [hi] at right
      have low : lowTerms (degreeOf T) < 256 := by unfold lowTerms; split <;> norm_num
      have all := (dotsBits_holds W ⟨w.m, ⟨BitVec.ofNat 8 (lowTerms (degreeOf T))⟩⟩ _ s d _ _ ⟨hm, hn, Nat.mod_eq_of_lt low⟩ ok left right.1 dl
        right.2).2 (Array.make 1#usize [w.row]).to_slice [weightE T panel j slot] out.slice (by simpa using ⟨hL, row⟩) (by simp) (by simp)
        (by rw [dotLanes_length, lanes, List.length_singleton, one_mul, ← en]; exact ho)
      simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
      refine spec_bind all fun r ⟨a, b⟩ => (spec_ok _).2 ?_
      rw [dotLanes_length, lanes, List.length_singleton] at a b
      refine ⟨by simpa using a, fun i hi' => ?_⟩
      simp only [dotOf, e, hi, Option.elim]
      exact ⟨lies_dot hm left right.1 i, congrArg bitK (by simpa using b 0 (by omega) i (by omega))⟩
  refine spec_bind (products_bits hm hL row hn f.products prods o1 h1) fun o2 h2 => ?_
  refine spec_bind (plain_raw hm hL row hn f.linear lin o2 h2) fun o3 h3 => ?_
  refine spec_bind (plain_raw hm hL row hn t.mask mask o3 h3) fun o4 h4 => ?_
  have := h4.1
  step as ⟨i3, e3⟩
  refine spec_bind (put_bits_spec W _ _ _ (by simp) (by simp; omega) (by omega)) fun b hb => ?_
  refine spec_bind (wipe_words o4) fun _ _ => spec_ok _ |>.2 ⟨by simpa using congrArg List.length hb, ?_⟩
  simp only [termLanes, Vec.low, Vec.ks, List.map_map, bitsOf]
  refine congrArg _ (List.map_congr_left fun i hi => ?_)
  have hi := List.mem_range.1 hi
  rw [hb, with_capacity_val, bytes_nil, List.nil_append, testBit_le (by omega), deref_val]
  refine Eq.trans ?_ ((h4.2 i hi).2).symm
  simp only [Function.comp, placeLanes, List.getD_eq_getElem?_getD (l := List.map _ _), List.getElem?_map, List.getElem?_range hi, Option.map_some,
    Option.getD_some, formLane, CharTwo.sub_eq_add]
  congr 3; ring

end Refine.SeedEngine.Batch.Proof.Dots
