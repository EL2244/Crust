import Refine.SeedEngine.Proof.Terms.Bits
import Refine.SeedEngine.Proof.Terms.Weigh
import Refine.SeedEngine.Proof.Terms.Lanes
import Refine.SeedEngine.Proof.Dot
import Refine.SeedEngine.Proof.LargeTerms.Term
/-! # Forms, terms and lists -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
namespace Terms

/-- The start of a form: zeros, or its linear part. -/
theorem start_spec {T : Type} {P s x ring} (hs : Stands P s x) (c : Usize) (wrap : alloc.vec.Vec T → store.Data)
    (acc : store.Data → Result (Slice T)) (inst : core.marker.Copy T)
    (h1 : ∀ d v, IsVec (deg P) (deg P) ring c.val d v → v.There → ∃ l, d = wrap l ∧ l.val.length = c.val) (h2 : ∀ l, acc (wrap l) = ok l.deref)
    (a : Option Wire) (ha : ∀ w ∈ a, IsWire P w.val ring c.val ∧ (x.points w.val).There) (out : alloc.vec.Vec T) (lo : out.val.length = c.val)
    (ho : IsVec (deg P) (deg P) ring c.val (wrap out) (.zero ring c.val)) :
    (match a with
      | none => ok out
      | some a => do
        let (t, back) ← lift (alloc.vec.Vec.deref_mut out)
        let d ← store.Store.point s a
        let t1 ← acc d
        let t2 ← core.slice.Slice.copy_from_slice inst t t1
        ok (back t2)) ⦃ r => IsVec (deg P) (deg P) ring c.val (wrap r) (a.elim (.zero ring c.val) fun w => x.points w.val) ⦄ := by
  cases a with
  | none => exact (spec_ok _).2 ho
  | some w =>
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    refine spec_bind (wire_spec hs w (ha w rfl).1) fun d hd => ?_
    obtain ⟨l, rfl, ll⟩ := h1 _ _ hd (ha w rfl).2
    rw [h2, bind_tc_ok]
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec inst _ _ (by simpa [ll] using lo : out.val.length = l.deref.val.length)) fun t ht => ?_
    rw [spec_ok, ht, show (⟨l.deref⟩ : alloc.vec.Vec T) = l from alloc.vec.Vec.ext _ _ (by simp)]
    exact hd

/-- Only forms modulo 2^n and P have stars. -/
theorem no_star {P f ring c} (hf : FormOk P f ring c) (hr : PlainRing ring) : f.star = none := Option.eq_none_iff_forall_ne_some.2 fun a e => by
  obtain ⟨_, -, ⟨⟨n, c⟩, -⟩ | ⟨c | c, -⟩⟩ := hf.1 a e <;> rcases hr with rfl | rfl | rfl | rfl <;> cases c
theorem evaluate_plain {x ring c f} (h : f.star = none) : evaluate x ring c f =
    f.products.val.foldl (fun sum p => sum.add ((x p.1.val).mul (x p.2.val))) (f.linear.elim (.zero ring c) fun a => x a.val) := by
  rw [evaluate, h]; rfl
theorem evaluate_spec {P s x ring f} (hs : Stands P s x) (c : Usize) (hr : ring = .Residue ∨ ring = .K ∨ ring = .F)
    (hf : FormOk P f ring c.val) (t : ∀ a ∈ formWires f, (x.points a).There) :
    terms.evaluate s ring c f ⦃ r => IsVec (deg P) (deg P) ring c.val r (evaluate x.points ring c.val f) ∧
      (evaluate x.points ring c.val f).There ⦄ := by
  have hl : ∀ w ∈ f.linear, IsWire P w.val ring c.val ∧ (x.points w.val).There := fun w hw =>
    have : w.val ∈ formWires f := List.mem_append_right _ (List.mem_map_of_mem (Option.mem_toList.2 hw))
    ⟨hf.2.2 _ this, t _ this⟩
  have hp : ∀ p ∈ f.products.val, (IsWire P p.1.val ring c.val ∧ (x.points p.1.val).There) ∧
      IsWire P p.2.val ring c.val ∧ (x.points p.2.val).There := fun p hp =>
    have h1 : p.1.val ∈ formWires f := List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)
    have h2 : p.2.val ∈ formWires f := List.mem_append_left _ (List.mem_flatMap.2 ⟨p, hp, by simp⟩)
    ⟨⟨hf.2.2 _ h1, t _ h1⟩, hf.2.2 _ h2, t _ h2⟩
  rw [evaluate_plain (no_star hf (.inr hr))]
  unfold terms.evaluate
  rcases hr with rfl | rfl | rfl <;> simp only [ringEq_eq, bind_tc_ok, reduceCtorEq, decide_false, decide_true, Bool.false_eq_true, if_false, if_true]
  · refine spec_bind (fromElem_spec _ _ rfl c) fun o ho => ?_
    refine spec_bind (start_spec hs c .Residues store.Data.residues _ (fun d v h t => let ⟨l, e, _, n, _⟩ := residues_of h t; ⟨l, e, n⟩)
      (fun _ => rfl) _ hl o (by simp [ho]) ⟨rfl, by simp [ho], by simp [ho, Red], by simp [ho, res]⟩) fun o1 h1 => ?_
    refine spec_bind (products_loop hs c .Residues store.Data.residues (terms.evaluate_loop2_loop0 ⟨0#usize, c⟩)
      (fun d v h t => let ⟨l, e, _⟩ := residues_of h t; ⟨l, e⟩) (fun _ => rfl) ?_ _ hp o1 h1) fun o2 h2 => (spec_ok _).2 ⟨h2, fun e => by
        rw [e] at h2; exact h2⟩
    intro out a b u v w ho ha hb
    obtain ⟨_, ⟨⟩, rfl, lo, ro⟩ := ho.residue (ho.there.1 nofun); obtain ⟨_, ⟨⟩, rfl, la, ra⟩ := ha.residue (ha.there.1 nofun)
    obtain ⟨_, ⟨⟩, rfl, lb, rb⟩ := hb.residue (hb.there.1 nofun)
    exact spec_mono (mul_add addQ mulQ out a.deref b.deref c ro (by rwa [deref_val]) (by rwa [deref_val]) lo (by simpa) (by simpa))
      fun r ⟨l, g, e⟩ => ⟨rfl, l, g, by simpa using e⟩
  · refine spec_bind (fromElem_spec _ _ rfl c) fun o ho => ?_
    refine spec_bind (start_spec hs c .K store.Data.k _ (fun d v h t => let ⟨l, e, _, n⟩ := k_of h t; ⟨l, e, n⟩)
      (fun _ => rfl) _ hl o (by simp [ho]) ⟨rfl, by simp [ho], by simp [ho, elsK]⟩) fun o1 h1 => ?_
    refine spec_bind (products_loop hs c .K store.Data.k (terms.evaluate_loop3_loop0 ⟨0#usize, c⟩)
      (fun d v h t => let ⟨l, e, _⟩ := k_of h t; ⟨l, e⟩) (fun _ => rfl) ?_ _ hp o1 h1) fun o2 h2 => (spec_ok _).2 ⟨h2, fun e => by
        rw [e] at h2; exact h2⟩
    intro out a b u v w ho ha hb
    obtain ⟨_, ⟨⟩, rfl, lo⟩ := ho.k (ho.there.1 nofun); obtain ⟨_, ⟨⟩, rfl, la⟩ := ha.k (ha.there.1 nofun)
    obtain ⟨_, ⟨⟩, rfl, lb⟩ := hb.k (hb.there.1 nofun)
    exact spec_mono (mul_add addK mulK out a.deref b.deref c (by simp) (by simp) (by simp) lo (by simpa) (by simpa))
      fun r ⟨l, _, e⟩ => ⟨rfl, l, by simpa [elsK] using e⟩
  · refine spec_bind (fromElem_spec _ _ rfl c) fun o ho => ?_
    refine spec_bind (start_spec hs c .F store.Data.f _ (fun d v h t => let ⟨l, e, _, n, _⟩ := f_of h t; ⟨l, e, n⟩)
      (fun _ => rfl) _ hl o (by simp [ho]) ⟨rfl, by simp [ho], fun a h => by rw [ho] at h; rw [List.eq_of_mem_replicate h]; exact isF_zero.1,
        by simp [ho, elsF, isF_zero.2]⟩) fun o1 h1 => ?_
    refine spec_bind (products_loop hs c .F store.Data.f (terms.evaluate_loop4_loop0 ⟨0#usize, c⟩)
      (fun d v h t => let ⟨l, e, _⟩ := f_of h t; ⟨l, e⟩) (fun _ => rfl) ?_ _ hp o1 h1) fun o2 h2 => (spec_ok _).2 ⟨h2, fun e => by
        rw [e] at h2; exact h2⟩
    intro out a b u v w ho ha hb
    obtain ⟨_, ⟨⟩, rfl, lo, ro⟩ := ho.f (ho.there.1 nofun); obtain ⟨_, ⟨⟩, rfl, la, ra⟩ := ha.f (ha.there.1 nofun)
    obtain ⟨_, ⟨⟩, rfl, lb, rb⟩ := hb.f (hb.there.1 nofun)
    exact spec_mono (mul_add addF mulF out a.deref b.deref c ro (by rwa [deref_val]) (by rwa [deref_val]) lo (by simpa) (by simpa))
      fun r ⟨l, g, e⟩ => ⟨rfl, l, g, by simpa [elsF] using e⟩

theorem whole {ring : Ring} (h : PlainRing ring) (h' : ring ≠ .Bit) : ring = .Residue ∨ ring = .K ∨ ring = .F := h.resolve_left h'
theorem weighed_eq {ring : Ring} (h : PlainRing ring) (a b w) : terms.weighed ring a b w = terms.weigh a b w.k w.residue := by
  rcases h with rfl | rfl | rfl | rfl <;> simp [terms.weighed, ringEq_eq]

theorem points_of_spec (W : Words64) {P s x p f} (hP : Framed P) (hs : Stands P s x) (hp : p < P.steps.val.length) (hf : (step P p).form = some f)
    (hr : (step P p).ring ≠ .Bit) (h1 : PlainRing (step P p).ring ∨ ShortRing (step P p).ring)
    (t : ∀ a ∈ formWires f ++ dotWires (step P p), (x.points a).There) : terms.points_of s (step P p) ⦃ r =>
      IsVec (deg P) (deg P) (step P p).ring (step P p).count.val r (pointsAt x.points (step P p) f) ∧ (pointsAt x.points (step P p) f).There ⦄ := by
  rcases h1 with h1 | c | c
  · have hd := no_dot hP hp hr (by rcases h1 with e | e | e | e <;> simp [e])
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h2, -⟩ := hP.steps p hp
    unfold terms.points_of
    simp only [hf, hd, pointsAt_none hd]
    exact spec_bind (evaluate_spec hs _ (whole h1 hr) (h2 f hf).1 fun a ha => t a (List.mem_append_left _ ha)) fun r h => (spec_ok _).2 h
  · refine spec_mono (Dots.points_short W c (lanesShort.held hP hs hp c hf t (has_short hP hs))) ?_
    rintro _ ⟨v, rfl, r, e⟩
    rw [lanesShort.points hP hs hp c hf t, c]
    exact ⟨⟨rfl, by simpa [placeLanes] using congrArg List.length e, r, e⟩, nofun⟩
  · have hd := no_dot hP hp hr (by simp [c])
    unfold terms.points_of
    simp only [hf, hd, c]
    refine spec_bind (Dots.evaluate_whole (x := fun w => (x.points w).ts) _ (lanesWhole.held hP hs hp c hf t (has_whole hP hs)).2.1) ?_
    rintro _ ⟨v, rfl, q⟩
    rw [lanesWhole.points hP hs hp c hf t]
    exact (spec_ok _).2 ⟨⟨rfl, q.length, q.1, by simp [elsP, q.2, placeLanes, dotOf, hd]⟩, nofun⟩

/-- The terms of places on bits and modulo p. -/
theorem term_lanes (W : Words64) {P s x p handed y w j} (hP : Framed P) (hs : Stands P s x) (hp : p < P.steps.val.length)
    (hb : (step P p).form = none → (step P p).ring ≠ .Bit) (hr : (step P p).ring = .Bit ∨ ShortRing (step P p).ring)
    (hy : IsVec (deg P) 1 (step P p).ring (step P p).count.val handed y)
    (t : Sendable x.points (step P p) y) (hw : IsWeight P.terms (step P p).senders.val j (step P p).slot.val w) :
    terms.term s (step P p) handed w ⦃ r => IsPart (step P p).ring (step P p).count.val r (term P x.points (step P p) y j) ⦄ := by
  have t2 : ∀ f, (step P p).form = some f → ∀ a ∈ formWires f ++ dotWires (step P p), (x.points a).There := fun f e a ha =>
    (show ∀ a ∈ reads f ++ dotWires (step P p), (x.points a).There by simpa only [e, Option.elim_some] using t.2) a
      ((List.mem_append.1 ha).elim (fun h => List.mem_append_left _ (List.mem_append_left _ h)) (List.mem_append_right _))
  have ty : (step P p).form = none → y.There := fun e => by simpa [e] using t.2
  have len : ∀ {R : Type} [CommRing R] (X : ℕ → List R) f, (placeLanes X (step P p) f).length = (step P p).count.val := by simp [placeLanes]
  have short : ∀ {r z}, ShortPart r (termLanes (fun w => (x.points w).ss) (step P p) (weight pointS (-(step P p).slot.val) (step P p).senders.val j) z) →
      IsPart .Short (step P p).count.val r (.ten ((termLanes (fun w => (x.points w).ss) (step P p) 1 z).map
        (weight pointS (-(step P p).slot.val) (step P p).senders.val j * ·))) := by
    rintro _ z ⟨v, rfl, r, e⟩
    exact ⟨by simpa [termLanes] using congrArg List.length e, r, by rw [termLanes_scale, e]⟩
  have wide : ∀ {r z}, WholePart r (termLanes (fun w => (x.points w).ts) (step P p) (inP (weight pointS (-(step P p).slot.val) (step P p).senders.val j)) z) →
      IsPart .P26 (step P p).count.val r (.p26 ((termLanes (fun w => (x.points w).ts) (step P p) 1 z).map
        (inP (weight pointS (-(step P p).slot.val) (step P p).senders.val j) * ·))) := by
    rintro _ z ⟨v, rfl, r, l, e⟩
    simp only [termLanes, List.length_map, List.length_range] at l
    exact ⟨l, r, by rw [termLanes_scale, ← e]; simp [termLanes]⟩
  rcases hr with c | c | c
  · obtain ⟨f, e⟩ := Option.ne_none_iff_exists'.1 fun e => hb e c
    have hi : (step P p).inner = none := Option.eq_none_iff_forall_ne_some.2 fun i g => by
      obtain ⟨-, -, -, -, -, -, -, -, -, hi, -⟩ := hP.steps p hp
      cases c.symm.trans (hi i g).2.1
    refine spec_mono (Dots.termsBits_holds W s _ f _ _ _ _ _ w handed c hi (lanesBit.held hP hs hp c e (t2 f e) (has_bits hP hs))
      (lanesBit.maskHeld hP hs hp c t.1 (has_bits hP hs)) hw) fun r h => ?_
    simp only [term, masked, e, Option.elim_some, lanesBit.points hP hs hp c e (t2 f e), lanesBit.less hP hs hp c t.1 _ (len ..), c, if_true]
    rwa [← termLanes_scale] at h
  · have mask := lanesShort.maskHeld hP hs hp c t.1 (has_short hP hs)
    cases e : (step P p).form with
    | some f =>
      refine spec_mono ((Dots.termsShort_holds W s _ f _ c (lanesShort.held hP hs hp c e (t2 f e) (has_short hP hs))).2 handed w _ mask hw.short) fun r h => ?_
      simp only [term, masked, e, Option.elim_some, lanesShort.points hP hs hp c e (t2 f e), lanesShort.less hP hs hp c t.1 _ (len ..), c]
      rw [if_neg (by simp [c])]; exact short h
    | none =>
      obtain ⟨v, rfl, rfl, lv, rv⟩ := (c ▸ hy).ten (ty e)
      refine spec_mono (Dots.short_handed W c e mask hw.short v lv rv) fun r h => ?_
      simp only [term, masked, e, Option.elim_none, lanesShort.less hP hs hp c t.1 (v.val.map resS) (by simp [lv]), c]
      rw [if_neg (by simp [c])]; exact short h
  · have all := Dots.termsWhole_holds W s _ _ w _ c (no_dot hP hp (by simp [c]) (by simp [c])) (lanesWhole.maskHeld hP hs hp c t.1 (has_whole hP hs)) hw.short
    cases e : (step P p).form with
    | some f =>
      refine spec_mono (all.1 f handed (lanesWhole.held hP hs hp c e (t2 f e) (has_whole hP hs))) fun r h => ?_
      simp only [term, masked, e, Option.elim_some, lanesWhole.points hP hs hp c e (t2 f e), lanesWhole.less hP hs hp c t.1 _ (len ..), c]
      rw [if_neg (by simp [c])]; exact wide h
    | none =>
      obtain ⟨v, rfl, rfl, lv, rv⟩ := (c ▸ hy).p26 (ty e)
      refine spec_mono (all.2 v e lv rv) fun r h => ?_
      simp only [term, masked, e, Option.elim_none, lanesWhole.less hP hs hp c t.1 (elsP v.val) (by simp [elsP, lv]), c]
      rw [if_neg (by simp [c])]; exact wide h

theorem first_plain {m ring} (h : PlainRing ring) (v : Vec) : v.first m ring = v := by rcases h with rfl | rfl | rfl | rfl <;> rfl
open Bridge Words in
theorem term_spec (W : Words64) {P s x p handed y w j} (hP : Framed P) (hs : Stands P s x) (hp : p < P.steps.val.length)
    (hb : (step P p).form = none → (step P p).ring ≠ .Bit) (hz : ∀ n, (step P p).ring ≠ .Z n ∧ (step P p).ring ≠ .L n)
    (hg : (step P p).ring ≠ .Large ∧ (step P p).ring ≠ .Large6) (hy : IsVec (deg P) 1 (step P p).ring (step P p).count.val handed y)
    (t : Sendable x.points (step P p) y) (hw : IsWeight P.terms (step P p).senders.val j (step P p).slot.val w) :
    terms.term s (step P p) handed w ⦃ r => IsPart (step P p).ring (step P p).count.val r (term P x.points (step P p) y j) ⦄ := by
  by_cases lanes : (step P p).ring = .Bit ∨ ShortRing (step P p).ring
  · exact term_lanes W hP hs hp hb lanes hy t hw
  have hd := no_dot hP hp (fun c => lanes (.inl c)) fun c => lanes (.inr (.inl c))
  obtain ⟨h1, -, hc, -, -, -, -, -, -, -, -, -, hm, -, -, hf, -⟩ := hP.steps p hp
  unfold terms.term
  refine spec_bind (Pₘ := fun r => r.1 = (step P p).mask ∧ ∃ v, IsVec (deg P) (deg P) (step P p).ring (step P p).count.val r.2 v ∧
    (∀ u, Less u v ((step P p).mask.elim u fun a => u.sub (x.points a.val))) ∧
      words [r.2] 0 = (step P p).mask.elim [] fun a => words s.points.val a.val) ?_ ?_
  · split
    · rename_i e
      exact (spec_ok _).2 ⟨e.symm, .none, trivial, fun u => .inl ⟨rfl, by rw [e]; rfl⟩, by rw [e]; rfl⟩
    · rename_i a e
      have lt : a.val < s.points.val.length := hs.points.1 ▸ (hm a e).1.1
      refine spec_bind (point_spec s a lt) ?_
      rintro _ rfl
      exact (spec_ok _).2 ⟨rfl, _, (hm a e).1.2.1 ▸ (hm a e).1.2.2 ▸ hs.points.2 _ lt, fun u => .inr ⟨t.1 a e, by rw [e]; rfl⟩,
        by rw [e, Words.Rings.words_one, Words.Rings.words_eq lt]; rfl⟩
  rintro ⟨o, d⟩ ⟨rfl, v, hv, less, same⟩
  dsimp only at hv same
  rcases h1 with h1 | ⟨⟨n, c | c, -⟩ | c | c | c | c, -, form, -⟩ | ⟨c, -⟩
  rotate_left
  · exact ((hz n).1 c).elim
  · exact ((hz n).2 c).elim
  · obtain ⟨f, e⟩ := Option.ne_none_iff_exists'.1 (mt form.1 (by simp [c]))
    have t2 : ∀ a ∈ reads f, (x.points a).There := by simpa [e, dotWires, hd] using t.2
    have ok := c ▸ (hf f e).1
    have tw := fun a ha => wire_p hs (ok.2.2 a ha) (t2 a (List.mem_append_left _ ha))
    have ts := fun a (ha : a ∈ f.star) => star_p hs (ok.1 a ha) (t2 _ (List.mem_append_right _ (by simp [starWires, Option.mem_def.1 ha])))
      (t2 _ (List.mem_append_right _ (by simp [starWires, Option.mem_def.1 ha])))
    have all := (readsP _).masked e hd c rfl y (fun a ha => (tw a ha).2) (fun a ha => (wire_p hs (c ▸ (hm a ha).1) (t.1 a ha)).2) fun a ha => (ts a ha).2
    simp only [ringEq_eq, bind_tc_ok, uncurry_apply_pair]
    rw [if_pos (by simp [c])]
    refine spec_bind ((Words.Primes.termsP_holds W s _ handed d w.prime hc hw.prime.1).1 f e (fun a ha => (tw a ha).1) (fun a ha => (ts a ha).1) ?_)
      fun r ⟨r1, r2⟩ => (spec_ok _).2 ?_
    · by_cases tv : v.There
      · exact .inr (data_p (l := [d]) (w := 0) (by simp) (c ▸ hv) tv).1
      · exact .inl (none_of hv tv).1
    · rw [term, all, c, if_neg nofun]
      refine ⟨by simpa using congrArg List.length r2, r1, congrArg Vec.big ?_⟩
      rw [r2, List.map_map]
      refine List.map_congr_left fun i _ => ?_
      rw [hw.prime.2, mul_comm, Function.comp, Words.maskedAt, e, Words.wordAt, same]
      cases (step P p).mask <;> simp [Words.wordAt, weightsAt, nats]
  · have e : (step P p).form = none := form.2 (.inr (.inl c))
    have ty : y.There := by simpa [e] using t.2
    obtain ⟨a, rfl, rfl, la, ra⟩ := (c ▸ hy).six ty
    obtain ⟨b, rb, hb', eb⟩ : ∃ b : alloc.vec.Vec prime.Six, RedSix b.val ∧ (d = .None ∧ b.val = [] ∨ d = .Six b ∧ b.val.length = a.val.length) ∧
        masked x.points (step P p) (.six (elsSix a.val)) =
          .six ((List.range a.val.length).map fun i => (elsSix a.val).getD i 0 - (elsSix b.val).getD i 0) := by
      have := less (.six (elsSix a.val))
      rw [masked, e]
      rcases this with ⟨rfl, q⟩ | ⟨tv, q⟩ <;> rw [Option.elim_none, q]
      · exact ⟨.new _, nofun, .inl ⟨hv.none, rfl⟩, congrArg Vec.six (List.ext_getElem (by simp [elsSix]) fun i h1 _ => by
          simp [show i < a.val.length by simpa [elsSix] using h1, elsSix])⟩
      · obtain ⟨b, rfl, rfl, lb, rb⟩ := (c ▸ hv).six tv
        exact ⟨b, rb, .inr ⟨rfl, by omega⟩, congrArg Vec.six (List.ext_getElem (by simp [elsSix, la, lb]) fun i h1 h2 => by
          have : i < a.val.length := by simpa using h2
          simp [elsSix, this, show i < b.val.length by omega, sub_eq_add_neg])⟩
    simp only [ringEq_eq, bind_tc_ok, uncurry_apply_pair]
    rw [if_neg (by simp [c]), if_pos (by simp [c])]
    refine spec_bind ((Words.Primes.termsP_holds W s _ _ d w.prime hc hw.prime.1).2 e a b rfl (la ▸ hc) ra rb hb') fun r hr => (spec_ok _).2 ?_
    rw [term, eb, c, if_neg nofun]
    refine isPart_six (by simp [la]) (hr.trans ?_)
    simp only [List.flatMap_map, List.map_map, Function.comp_def, hw.prime.2, weightsAt, mul_comm]
  · exact (hg.1 c).elim
  · exact (hg.2 c).elim
  · exact (lanes (.inr c)).elim
  have n1 : (step P p).ring ≠ .P := by rcases h1 with e | e | e | e <;> simp [e]
  have n2 : (step P p).ring ≠ .Six := by rcases h1 with e | e | e | e <;> simp [e]
  simp only [ringEq_eq, bind_tc_ok, uncurry_apply_pair, n1, n2, decide_false, Bool.false_eq_true, if_false, weighed_eq h1]
  split
  · rename_i e
    have := weigh_spec W (whole h1 (hb e)) hc hy (by simpa [e] using t.2) hv (less y) w.k w.residue
      (b := weightsAt P.terms (step P p).senders.val j (step P p).slot.val) hw.k hw.residue
    simpa only [term, masked, e, hb e, if_false, Option.elim, first_plain h1] using this
  · rename_i f e
    have c : (step P p).ring ≠ .Bit := fun c => lanes (.inl c)
    have t2 : ∀ a ∈ reads f, (x.points a).There := by simpa [e, dotWires, hd] using t.2
    rw [if_neg (by simp [c])]
    refine spec_bind (points_of_spec W hP hs hp e c (.inl h1) fun a ha => t2 a (List.mem_append_left _ (by simpa [dotWires, hd] using ha))) fun r h => ?_
    have := weigh_spec W (whole h1 c) hc h.1 h.2 hv (less _) w.k w.residue
      (b := weightsAt P.terms (step P p).senders.val j (step P p).slot.val) hw.k hw.residue
    simpa only [term, masked, e, c, if_false, Option.elim, first_plain h1] using this

theorem scale_one {ring c} {v : Vec} (h : v.Has ring c) (hr : PlainRing ring) : v.scale 1 = v := by
  rcases hr with rfl | rfl | rfl | rfl <;> rw [h.1] <;>
    simp [Vec.scale, show (1 : Weights).k = 1 from rfl, show (1 : Weights).q = 1 from rfl, Residue.inF_one]

theorem list_spec (W : Words64) {m ring a b x y} (c : Usize) (hr : PlainRing ring) (hc : c.val < cap) (hb : IsVec m 1 ring c.val b y)
    (ty : y.There) (ha : IsVec m 1 ring c.val a x) (tx : x.There) : terms.list a b c ⦃ r => IsPart ring c.val r (x.sub y) ⦄ := by
  have := cap_eq
  have := umax W
  by_cases h : ring = .Bit
  · subst h
    obtain ⟨u, x, rfl, rfl, pu⟩ := bits_of ha tx
    obtain ⟨v, y, rfl, rfl, pv⟩ := bits_of hb ty
    have lu := pu.1
    have lv := pv.1
    unfold terms.list
    simp only [vecClone_eq core.clone.CloneU64 fun _ => rfl, alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.words]
    step as ⟨i, _⟩
    refine spec_bind (xor_into_spec u.slice v.deref (by rw [deref_val, lv]; exact lu.ge)) fun r ⟨l, e⟩ => ?_
    have pr := planes_xor pu pv l (by rwa [deref_val] at e)
    refine spec_bind (put_bits_spec W _ _ c (by simp) (by rw [deref_val, vec_mk_val, pr.1]; omega) (by omega)) fun o ho => ?_
    refine spec_bind (wipe_words _) fun _ _ => ?_
    rw [spec_ok, Vec.sub, Vec.neg, List.map_congr_left (g := id) fun a _ => negK a, List.map_id]
    exact isPart_words pr (by simpa using ho)
  · have := weigh_spec W (whole hr h) hc ha tx hb (.inr ⟨ty, rfl⟩) k.K.ONE 1#u32 (b := 1) elK_one Residue.isQ_one
    rw [scale_one (show (x.sub y).Has ring c.val from (ha.has tx).2.add (hb.has ty).2.neg) hr] at this
    rcases whole hr h with rfl | rfl | rfl
    · obtain ⟨_, rfl, -⟩ := ha.residue tx; exact this
    · obtain ⟨_, rfl, -⟩ := ha.k tx; exact this
    · obtain ⟨_, rfl, -⟩ := ha.f tx; exact this

theorem shift_spec {m ring c a b x y} (hr : PlainRing ring) (hb : IsVec m 1 ring c b y) (ty : y.There) (hm : 1 ≤ m)
    (ha : IsVec m m ring c a x) : terms.shift a b ring ⦃ r => IsVec m m ring c r (x.add y) ⦄ := by
  by_cases tx : x.There
  swap
  · obtain ⟨rfl, rfl⟩ := none_of ha tx
    rcases hr with rfl | rfl | rfl | rfl <;> simp [terms.shift, IsVec, Vec.add]
  unfold terms.shift
  rcases hr with rfl | rfl | rfl | rfl
  · obtain ⟨u, x, rfl, rfl, pu⟩ := bits_of ha tx
    obtain ⟨v, y, rfl, rfl, pv⟩ := bits_of hb ty
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.words]
    refine spec_bind (xor_into_spec u.slice v.deref (by
      rw [deref_val, pv.1]; exact (Nat.mul_le_mul_right _ hm).trans pu.1.ge)) fun r ⟨l, e⟩ => ?_
    exact (spec_ok _).2 ⟨rfl, planes_flip pu pv hm l (by rwa [deref_val] at e)⟩
  · obtain ⟨u, rfl, rfl, lu, ru⟩ := residues_of ha tx
    obtain ⟨v, rfl, rfl, lv, rv⟩ := residues_of hb ty
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.residues, ringEq_eq, reduceCtorEq, decide_false,
      Bool.false_eq_true, if_false]
    refine spec_bind (zip_slice addQ u.slice v.deref ru (by rwa [deref_val]) (by rw [deref_val, lv]; exact lu.symm)) fun r ⟨l, g, e⟩ => ?_
    exact (spec_ok _).2 ⟨rfl, l.trans lu, g, by rwa [deref_val] at e⟩
  · obtain ⟨u, rfl, rfl, lu⟩ := k_of ha tx
    obtain ⟨v, rfl, rfl, lv⟩ := k_of hb ty
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.k]
    refine spec_bind (zip_slice addK u.slice v.deref (by simp) (by simp) (by rw [deref_val, lv]; exact lu.symm)) fun r ⟨l, g, e⟩ => ?_
    exact (spec_ok _).2 ⟨rfl, l.trans lu, by rwa [deref_val] at e⟩
  · obtain ⟨u, rfl, rfl, lu, ru⟩ := f_of ha tx
    obtain ⟨v, rfl, rfl, lv, rv⟩ := f_of hb ty
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.f]
    refine spec_bind (zip_slice addF u.slice v.deref ru (by rwa [deref_val]) (by rw [deref_val, lv]; exact lu.symm)) fun r ⟨l, g, e⟩ => ?_
    exact (spec_ok _).2 ⟨rfl, l.trans lu, g, by rwa [deref_val] at e⟩

theorem add_numbers_spec (x y : Slice U64) (k : Usize) (hk : k.val < 64) (h : y.val.length ≤ x.val.length) :
    terms.add_numbers x y k ⦃ r => r.val.length = x.val.length ∧ (∀ j < y.val.length, (r.val[j]!).val = ((x.val[j]!).val + (y.val[j]!).val) % 2 ^ k.val) ∧
      ∀ j, y.val.length ≤ j → r.val[j]! = x.val[j]! ⦄ := by
  unfold terms.add_numbers terms.add_numbers_loop
  refine spec_mono (write_loop (·.val) _ (fun j v => v.val = ((x.val[j]!).val + (y.val[j]!).val) % 2 ^ k.val) _ x (by simpa) ?_ ?_)
    fun r e => by simpa using e
  · rintro i it it' s hi e l p
    have : i.val < y.val.length := by simpa using hi
    simp only [terms.add_numbers_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (Residue.slice_at_spec s i (by omega)) fun a ha => spec_bind (Residue.slice_at_spec y i this) fun b hb => ?_
    refine spec_bind (mask_spec k hk) fun z hz => ?_
    step as ⟨s', hs⟩
    refine ⟨_, _, rfl, by rw [hs, Slice.set_val_eq], ?_⟩
    rw [UScalar.val_and, hz, Nat.and_two_pow_sub_one_eq_mod, core.num.U64.wrapping_add, UScalar.wrapping_add_val_eq, Refine.Mldsa.size64, ha, hb, p]
    exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk.le)
  · rintro it it' s e
    simp [terms.add_numbers_loop.body, e]
theorem shiftWide_spec {m ring c a b x y} (hr : WideRing ring) (hb : IsVec m 1 ring c b y) (ty : y.There) (hm : Degree m)
    (ha : IsVec m m ring c a x) (ring') (h1 : ∀ n, ring = .Z n → ∀ h l, x = .two h l → ∃ k, ring' = .Z k ∧ k.val = h)
    (h2 : (∀ n, ring ≠ .Z n) → ring' = ring) : terms.shift a b ring' ⦃ r => IsVec m m ring c r (x.add y) ⦄ := by
  by_cases tx : x.There
  swap
  · obtain ⟨rfl, rfl⟩ := none_of ha tx
    cases ring' <;> simp [terms.shift, IsVec, Vec.add]
  have m0 := degree_pos hm
  unfold terms.shift
  rcases hr with ⟨n, rfl | rfl, n1, n2⟩ | rfl | rfl | rfl | rfl
  · obtain ⟨u, h, rfl, rfl, e, lu, uu⟩ := ha.z tx
    obtain ⟨v, _, rfl, rfl, ⟨-, -, -, e'⟩, lv, uv⟩ := hb.z ty
    obtain rfl := e' rfl
    obtain ⟨k, rfl, rfl⟩ := h1 n rfl _ _ rfl
    obtain rfl : v.val.length = c := by omega
    have le : v.val.length ≤ u.val.length := lu ▸ Nat.le_mul_of_pos_left _ m0
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.wide, ringEq_eq, reduceCtorEq, decide_false,
      Bool.false_eq_true, if_false]
    refine spec_bind (add_numbers_spec u.slice v.deref k (by omega) (by rw [deref_val]; exact le)) fun r ⟨l, g1, g2⟩ => ?_
    rw [deref_val] at g1 g2
    refine (spec_ok _).2 ⟨⟨n, rfl, e⟩, l.trans lu, fun z hz => ?_, List.ext_getElem (by simp) fun i i1 _ => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem (show z ∈ r.val from hz)
      show _ < 2 ^ k.val
      rw [← getElem!_pos r.val j hj]
      by_cases q : j < v.val.length
      · exact g1 j q ▸ Nat.mod_lt _ (Nat.two_pow_pos _)
      · exact g2 j (by omega) ▸ Residue.nats_get .. ▸ under_get uu j
    · have hi : i < v.val.length := by simpa using i1
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      simp only [pointsZ, List.getElem_map, List.getElem_range, List.getElem_zipWith, along, Finset.sum_range_succ', Finset.range_zero,
        Finset.sum_empty, pow_zero, mul_one, zero_add, zero_mul, readAt_cast n1, Nat.mod_eq_of_lt (under_get uv i), vec_mk_val, Residue.nats_get]
      rw [g1 i hi, cast_mod_pow (two_pow_L le_rfl), Nat.cast_add, ← add_assoc]
      refine congrArg₂ _ (congrArg₂ _ (Finset.sum_congr rfl fun d _ => ?_) rfl) ?_
      · rw [g2 _ (by rw [Nat.succ_mul]; omega)]; rfl
      · rw [← Residue.nats_get, Nat.mod_eq_of_lt (under_get uv i)]
  · obtain rfl := h2 nofun
    obtain ⟨u, rfl, rfl, e, lu, ru⟩ := ha.lam tx
    obtain ⟨v, rfl, rfl, -, lv, rv⟩ := hb.lam ty
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.l]
    refine spec_bind (zip_slice (G := fun z => Under n.val z.val) (φ := elL n.val) (op := (lam.Lam.plus · · n)) (f := (· + ·))
      (fun p q _ _ => Polys.lam_plus p q n (by omega)) u.slice v.deref ru (by rwa [deref_val]) (by rw [deref_val, lv]; exact lu.symm)) fun r ⟨l, g, q⟩ => ?_
    exact (spec_ok _).2 ⟨⟨n, rfl, rfl, e⟩, l.trans lu, g, by rw [map_readAt_self]; rwa [deref_val] at q⟩
  · obtain rfl := h2 nofun
    obtain ⟨u, rfl, rfl, lu, ru⟩ := ha.p tx
    obtain ⟨v, rfl, rfl, lv, rv⟩ := hb.p ty
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.wide, ringEq_eq, decide_true, if_true]
    refine spec_bind (zip_slice (G := fun z : U64 => z.val < wideP) (φ := resP) (fun p q hp hq => addP p q ⟨hp, rfl⟩ ⟨hq, rfl⟩) u.slice v.deref ru
      (by rwa [deref_val]) (by rw [deref_val, lv]; exact lu.symm)) fun r ⟨l, g, q⟩ => ?_
    exact (spec_ok _).2 ⟨rfl, l.trans lu, g, by rwa [deref_val] at q⟩
  · obtain rfl := h2 nofun
    obtain ⟨u, rfl, rfl, lu, ru⟩ := ha.six tx
    obtain ⟨v, rfl, rfl, lv, rv⟩ := hb.six ty
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.six]
    refine spec_bind (zip_slice (G := fun z : prime.Six => RedP z.val) (φ := elSix) (fun p q hp hq => plusSix p q ⟨hp, rfl⟩ ⟨hq, rfl⟩) u.slice v.deref ru
      (by rwa [deref_val]) (by rw [deref_val, lv]; exact lu.symm)) fun r ⟨l, g, q⟩ => ?_
    exact (spec_ok _).2 ⟨rfl, l.trans lu, g, by rwa [deref_val] at q⟩
  · obtain rfl := h2 nofun
    obtain ⟨u, rfl, rfl, lu, ru⟩ := ha.large tx
    obtain ⟨v, rfl, rfl, lv, rv⟩ := hb.large ty
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.wide, ringEq_eq, decide_true, if_true, reduceCtorEq,
      decide_false, Bool.false_eq_true, if_false]
    refine spec_bind (zip_slice (G := fun z : U64 => z.val < Large.P) (φ := Large.resP) (fun p q hp hq => Large.addP p q ⟨hp, rfl⟩ ⟨hq, rfl⟩)
      u.slice v.deref ru (by rwa [deref_val]) (by rw [deref_val, lv]; exact lu.symm)) fun r ⟨l, g, q⟩ => ?_
    exact (spec_ok _).2 ⟨rfl, l.trans lu, g, by rwa [deref_val] at q⟩
  · obtain rfl := h2 nofun
    obtain ⟨u, rfl, rfl, lu, ru⟩ := ha.large6 tx
    obtain ⟨v, rfl, rfl, lv, rv⟩ := hb.large6 ty
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair, store.Data.large]
    refine spec_bind (zip_slice (G := fun z : large.Six => Large.RedP z.val) (φ := Large.elSix) (fun p q hp hq => Large.plusSix p q ⟨hp, rfl⟩ ⟨hq, rfl⟩)
      u.slice v.deref ru (by rwa [deref_val]) (by rw [deref_val, lv]; exact lu.symm)) fun r ⟨l, g, q⟩ => ?_
    exact (spec_ok _).2 ⟨rfl, l.trans lu, g, by rwa [deref_val] at q⟩

theorem shiftShort_spec {m ring c a b x y} (hr : ShortRing ring) (hb : IsVec m 1 ring c b y) (ty : y.There) (ha : IsVec m m ring c a x) :
    terms.shift a b ring ⦃ r => IsVec m m ring c r (x.add y) ⦄ := by
  by_cases tx : x.There
  swap
  · obtain ⟨rfl, rfl⟩ := none_of ha tx
    cases ring <;> simp [terms.shift, IsVec, Vec.add]
  rcases hr with rfl | rfl
  · obtain ⟨u, rfl, rfl, lu, ru⟩ := ha.ten tx
    obtain ⟨v, rfl, rfl, lv, rv⟩ := hb.ten ty
    refine spec_mono (Dots.shiftsShort_holds.1 u v (lu.trans lv.symm) ru rv) ?_
    rintro _ ⟨z, rfl, r, e⟩
    exact ⟨rfl, by simpa [lu, lv] using congrArg List.length e, r, e⟩
  · obtain ⟨u, rfl, rfl, lu, ru⟩ := ha.p26 tx
    obtain ⟨v, rfl, rfl, lv, rv⟩ := hb.p26 ty
    refine spec_mono (Dots.shiftsShort_holds.2 u v (lu.trans lv.symm) ru rv) ?_
    rintro _ ⟨z, rfl, r, e⟩
    exact ⟨rfl, by simpa [elsP, lu, lv] using congrArg List.length e, r, e⟩

theorem dot_sum {T R : Type} [Inhabited T] [CommRing R] [Inhabited R] (φ : T → R) {a b : List T} (h : b.length ≤ a.length) :
    dot (a.map φ) (b.map φ) = ∑ i ∈ Finset.range b.length, φ a[i]! * φ b[i]! := by
  rw [Residue.dot_eq _ _ (n := b.length) (by simp [h])]
  exact Finset.sum_congr rfl fun i hi => by have := Finset.mem_range.1 hi; rw [get_map (by omega), get_map this]

theorem blinded_k_spec (a b : Slice k.K) (h : b.val.length ≤ a.val.length) :
    terms.blinded_k a b ⦃ r => elK r = dot (elsK a.val) (elsK b.val) ⦄ := by
  unfold terms.blinded_k terms.blinded_k_loop
  refine spec_bind defaultWide_spec fun z hz => ?_
  refine spec_bind (index_loop _ (fun n s => sumK s = ∑ i ∈ Finset.range n, elK a.val[i]! * elK b.val[i]!)
    (fun s => sumK s = dot (elsK a.val) (elsK b.val)) _ _ z (by simp) (by simpa using hz) ?_ ?_) fun s hs => hs ▸ reduceK_spec s
  · rintro i it it' s hi e p
    have hi' : i.val < b.val.length := by simpa using hi
    simp only [terms.blinded_k_loop.body, e, bind_tc_ok]
    refine spec_bind (Residue.slice_at_spec a i (by omega)) fun u hu => ?_
    refine spec_bind (Residue.slice_at_spec b i hi') fun v hv => ?_
    exact spec_bind (add_productK_spec s u v) fun s' hs => (spec_ok _).2 ⟨_, rfl, by rw [hs, p, Finset.sum_range_succ, hu, hv]⟩
  · rintro it it' s e p
    simp only [terms.blinded_k_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [p, elsK, elsK, dot_sum elK h]; simp⟩

theorem blinded_f_spec (a b : Slice fq.F) (h : b.val.length ≤ a.val.length) (ra : RedF a.val) (rb : RedF b.val) :
    terms.blinded_f a b ⦃ r => IsF r (dot (elsF a.val) (elsF b.val)) ⦄ := by
  unfold terms.blinded_f terms.blinded_f_loop
  refine index_loop _ (fun n s => IsF s (∑ i ∈ Finset.range n, elF a.val[i]! * elF b.val[i]!)) _ _ _ _ (by simp) (by simpa using isF_zero) ?_ ?_
  · rintro i it it' s hi e p
    have hi' : i.val < b.val.length := by simpa using hi
    simp only [terms.blinded_f_loop.body, e, bind_tc_ok]
    refine spec_bind (Residue.slice_at_spec a i (by omega)) fun u hu => ?_
    refine spec_bind (Residue.slice_at_spec b i hi') fun v hv => ?_
    refine spec_bind (timesF_spec u v (hu ▸ Residue.redF_get ra (by omega)) (hv ▸ Residue.redF_get rb hi')) fun z hz => ?_
    exact spec_bind (plusF_spec s z p.1 hz.1) fun s' hs => (spec_ok _).2 ⟨_, rfl, by rwa [Finset.sum_range_succ, ← p.2, ← hu, ← hv, ← hz.2]⟩
  · rintro it it' s e p
    simp only [terms.blinded_f_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [elsF, elsF, dot_sum elF h]; simpa using p⟩

end Terms

theorem weighed_holds : Weighed := fun W _ _ _ hP hs _ hp =>
  ⟨fun _ hf hr h1 t => spec_mono (Terms.points_of_spec W hP hs hp hf hr h1 t) fun _ h => h.1,
    fun _ _ _ _ hb hz hg hy t hw => Terms.term_spec W hP hs hp hb hz hg hy t hw⟩
theorem weighedWide_holds : WeighedWide := by
  refine fun W => ⟨fun P s x e n h hs he p hp hr t lt => ?_, fun n a b w h1 h2 hl hb => ?_⟩
  · obtain ⟨n1, n2⟩ := RingOk.bits (.inl (hr ▸ (h.sized hp).ring))
    refine spec_mono (Words.Rings.ringForms_holds W e _ s _ n he (by omega) (h.sized hp).count lt (Bridge.ringThere h hs hp hr t)) ?_
    rintro ⟨r, s'⟩ ⟨r1, r2, r3, r4⟩
    refine ⟨r1, r2, ?_, by simpa using Bridge.stands_starred h hs (fun a ha => ⟨p, hp, n, List.mem_singleton.1 ha, hr, t⟩) r3⟩
    rw [Bridge.masked_ls h hs hp hr t]
    exact List.map_congr_left fun i hi => by rw [← r4 i (List.mem_range.1 hi)]; exact (intoL_along h.degree n1 _).symm
  · refine spec_mono (Words.Rings.weighsL_holds W a b w n h1 (by omega) hl hb) ?_
    rintro _ ⟨v, rfl, hv⟩
    refine Terms.isPart_l (by simp) h1 h2 (hv.trans ?_)
    rw [show (a.val.mapIdx fun i y => elL n.val w * (elL n.val y - (b.val.map (elL n.val)).getD i 0)) = (List.range a.val.length).map fun i =>
      ((a.val.map (elL n.val)).getD i 0 - (b.val.map (elL n.val)).getD i 0) * elL n.val w from List.ext_getElem (by simp) fun i i1 _ => by
        simp [show i < a.val.length by simpa using i1, mul_comm], List.flatMap_map]
theorem weighedParts_holds : WeighedParts := by
  refine fun W => ⟨fun P s x hP hs p hp a ha w j th hw => ?_, fun ring c a b x y hr ha hb => ?_⟩
  · obtain ⟨-, -, hc, -, -, -, -, -, -, -, ⟨-, parts⟩, -⟩ := hP.steps p hp
    obtain ⟨-, -, -, hr, wire, -⟩ := parts a ha
    have all := Dots.furthers_holds W s (step P p) a w hc
    rcases or_assoc.2 hr with c | c
    · have := all.1 P.terms _ j _ _ _ hw (Terms.cell_at hP hs a wire.1).1 c (wire.2.1 ▸ wire.2.2 ▸ hs.point wire.1) th
      exact this
    · have has := Terms.has_short hP hs a wire.1 (wire.2.1.trans c) th
      have v := Terms.lanesShort.wire hs wire.1 (wire.2.1.trans c) th
      refine spec_mono (all.2 _ _ c has hw.short) ?_
      rintro _ ⟨u, rfl, r, e⟩
      rw [further, c, if_neg nofun, v.1]
      exact ⟨by simpa [v.2, wire.2.2] using congrArg List.length e, r, congrArg Vec.ten e.symm⟩
  · rcases or_assoc.2 hr with c | rfl
    · exact Dots.joinsParts_holds.1 ring _ a b x y c ha hb
    · cases a <;> cases b <;> simp only [IsPart] at ha hb
      obtain ⟨la, ra, rfl⟩ := ha
      obtain ⟨lb, rb, rfl⟩ := hb
      refine spec_mono (Dots.joinsParts_holds.2 _ _ _ _ (by simp [la, lb]) ⟨_, rfl, ra, rfl⟩ ⟨_, rfl, rb, rfl⟩) ?_
      rintro _ ⟨u, rfl, r, e⟩
      exact ⟨by simpa [la, lb] using congrArg List.length e, r, congrArg Vec.ten e.symm⟩
theorem lists_holds : Lists := fun W _ _ c _ _ _ _ hr hc hb ty => ⟨fun h => Terms.list_spec W c h hc hb ty, fun hm ha ring' h1 h2 => hr.elim
  (fun h => by rw [h2 fun n => (h.narrow n).1]; exact Terms.shift_spec h hb ty (degree_pos hm) ha) fun h => h.elim
    (fun h => Terms.shiftWide_spec h hb ty hm ha ring' h1 h2) fun h => by
      rw [h2 fun n => by rcases h with rfl | rfl <;> simp]; exact Terms.shiftShort_spec h hb ty ha⟩
theorem blinds_holds : Blinds := ⟨Terms.blinded_k_spec, Terms.blinded_f_spec⟩

end Refine.SeedEngine.Batch.Proof
