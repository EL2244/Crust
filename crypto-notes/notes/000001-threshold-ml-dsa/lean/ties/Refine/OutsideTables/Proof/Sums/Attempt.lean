import Refine.OutsideTables.Proof.Sums.Enrol
/-! # What a helper adds for one attempt, one bundle and one item -/
noncomputable section
namespace Refine.OutsideTables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust outside_tables Refine.SeedEngine Refine.SeedEngine.Proof Classical
open outside_tables.profile (Profile)
open outside_tables.forms (Both)
open Common (Bytes)
open Refine.Mldsa (Gives read)
open Refine.SeedEngine.Large
open Refine.Frazil (signed residues IsPick deg slotK)
open outside_tables.order (Order)
open seed_engine (Abort)

/-- The sums of an attempt without the digits, and the commitments. -/
def HoldsKept (p : Profile) (k : hand.Kept) (v : Acc × Bytes) : Prop := Holds 1280 k.y.val v.1.2.1 ∧
  (∃ a b, k.u.val = [a, b] ∧ Holds 256 a.val v.1.2.2.1 ∧ Holds 1024 b.val v.1.2.2.2.1) ∧ Has (0, 2 * keepers p) k.wraps v.1.2.2.2.2 ∧ bytes k.shown.val = v.2
/-- The next place and the new values, or a refusal. -/
def Advanced {S R : Type} [Add R] (rel : S → R → Prop) (v : R) (o : Option R) (next : ℕ) (r : core.result.Result Usize Abort) (x : S) : Prop :=
  (∃ y n, o = some y ∧ r = .Ok n ∧ n.val = next ∧ rel x (v + y)) ∨ (o = none ∧ r = .Err .Malformed)
theorem seven {r : Array Usize 7#usize} {l : List ℕ} (h : nats r.val = l) (i : Usize) (hi : i.val < 7) : r.index_usize i ⦃ x => x.val = l[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [← h, ex]; simp [nats, hi]

variable (W : Words64) {p : Profile} (h : Row p) {o : Order} (ht : o.turn.val < 2 ^ 32) (a : Usize) (b : Slice U8)
  (ha : a.val < p.m.val) (hb : b.val.length = (handLens p o a.val).sum)
include W h ht ha hb
theorem add_attempt_spec (y n : Usize) (k : hand.Kept) (d : Slice U32) {v : Acc} {s} (hy : y.val < count o 0) (hy' : y.val < 2 ^ 32)
    (hn : n.val = off (handLens p o a.val) (5 * y.val)) (hk : HoldsKept p k (v, s)) (hd : HoldsDigits d v.1) :
    hand.add_attempt (.Ok n) p (o.turn, y, a) b k d ⦃ r k' d' => Advanced (fun (x : hand.Kept × Slice U32) v => HoldsKept p x.1 (v, s) ∧ HoldsDigits x.2 v.1) v
      (stepA p o a.val (partOf (handLens p o a.val) (bytes b.val)) y.val) (off (handLens p o a.val) (5 * (y.val + 1))) r (k', d') ⦄ := by
  have z := sizes h; have big : b.val.length ≤ Usize.max := b.property
  have len := lens_length p o a.val
  generalize hL : handLens p o a.val = L at *
  have at' (i) (hi : i < 5) : L[5 * y.val + i]! = (attemptLens p o a.val y.val)[i]! := hL ▸ lens_attempt p a.val hy hi
  have nx (i j) (hi : i < 5) (e : j = i + 1) : off L (5 * y.val + j) = off L (5 * y.val + i) + (attemptLens p o a.val y.val)[i]! := by
    rw [e, ← Nat.add_assoc, off_succ (by unfold macsAt at len; omega), at' i hi]
  have n0 := nx 0 1 (by omega) rfl; have n1 := nx 1 2 (by omega) rfl; have n2 := nx 2 3 (by omega) rfl; have n3 := nx 3 4 (by omega) rfl
  have n4 := nx 4 5 (by omega) rfl
  have top := off_le L (5 * y.val + 5)
  have cut (i j) (hi : i < 5) (e : j = i + 1) (u w : Usize) (hu : u.val = off L (5 * y.val + i)) (hw : w.val = off L (5 * y.val + j)) :=
    spec_mono (slice_part b u w hb (by unfold macsAt at len; omega) hu (by rw [hw, e]; rfl)) fun _ h => And.intro h.1 (h.2.trans (at' i hi))
  obtain ⟨k1, ⟨u0, u1, eu, k2, k3⟩, k4, k5⟩ := hk
  simp only [Nat.add_zero] at n0
  simp only [hand.add_attempt, branch_ok, bind_tc_ok]
  refine spec_bind (sizes_spec W h o y a ht hy') fun e he => ?_
  have g (i : Usize) (j : ℕ) (hj : i.val = j) (hi : j < 5) : e.index_usize i ⦃ x => x.val = (attemptLens p o a.val y.val)[j]! ⦄ :=
    spec_mono (seven he i (by omega)) fun _ h => h.trans (by rw [hj]; exact left_at hi)
  refine spec_bind (g _ 0 rfl (by omega)) fun i0 e0 => spec_bind (Usize.add_spec (by omega)) fun p1 f1 => ?_
  refine spec_bind (g _ 0 rfl (by omega)) fun i0' e0' => spec_bind (Usize.add_spec (by omega)) fun p1' f1' => ?_
  refine spec_bind (g _ 1 rfl (by omega)) fun i1 e1 => spec_bind (Usize.add_spec (by omega)) fun p2 f2 => ?_
  refine spec_bind (g _ 2 rfl (by omega)) fun i2 e2 => spec_bind (Usize.add_spec (by omega)) fun p3 f3 => ?_
  refine spec_bind (g _ 2 rfl (by omega)) fun i2' e2' => spec_bind (Usize.add_spec (by omega)) fun p3' f3' => ?_
  refine spec_bind (g _ 3 rfl (by omega)) fun i3 e3 => spec_bind (Usize.add_spec (by omega)) fun p4 f4 => ?_
  refine spec_bind (cut 0 1 (by omega) rfl n p1 hn (by omega)) fun s0 ⟨c0, l0⟩ => ?_
  refine spec_bind (add_digits_spec W s0 p.digits d (by omega) (by omega) l0 hd) ?_
  rw [stepA, ← show bytes s0.val = partOf L (bytes b.val) (5 * y.val) from c0]
  rintro ⟨r, d'⟩ (⟨x0, m0, rfl, hd'⟩ | ⟨m0, rfl⟩) <;> simp only [uncurry_apply_pair, branch_ok, branch_err, bind_tc_ok, Take.passed_on, m0]
  swap; · exact (spec_ok _).2 (.inr ⟨rfl, rfl⟩)
  refine spec_bind (cut 1 2 (by omega) rfl p1 p2 (by omega) (by omega)) fun s1 ⟨c1, l1⟩ => spec_bind (lend _) ?_
  rintro ⟨t1, back1⟩ ⟨et1, eb1⟩
  refine spec_bind (add_long_spec W s1 t1 l1 (by rw [et1]; exact k1)) ?_
  rw [← c1]
  rintro ⟨r, t1'⟩ (⟨x1, m1, rfl, hy1⟩ | ⟨m1, rfl⟩) <;> simp only [uncurry_apply_pair, branch_ok, branch_err, bind_tc_ok, Take.passed_on, m1]
  swap; · exact (spec_ok _).2 (.inr ⟨rfl, rfl⟩)
  refine spec_bind (senders_spec W h _ y ht hy') fun B hB => spec_bind (cut 2 3 (by omega) rfl p2 p3 (by omega) (by omega)) fun s2 ⟨c2, l2⟩ => ?_
  refine spec_bind (Array.index_mut_usize_spec k.u 0#usize (by simp)) ?_
  rintro ⟨w0, back⟩ ⟨ew0, rfl⟩
  refine spec_bind (lend _) ?_
  rintro ⟨t2, back2⟩ ⟨et2, eb2⟩
  simp only [eu, List.getElem_cons_zero, show (0#usize : Usize).val = 0 from rfl] at ew0
  refine spec_bind (add_rows_spec W h B.deref a s2 1#usize t2 (v := v.2.2.1) (by rw [deref_val, hB]; exact (among_senders h _ _).2) (.inl rfl)
    (by rw [deref_val, hB, show (1#usize : Usize).val = 1 from rfl, one_mul]; exact l2) (by rw [et2, ew0]; exact k2)) ?_
  rw [deref_val, hB, show (1#usize : Usize).val = 1 from rfl, one_mul, ← c2]
  rintro ⟨r, t2'⟩ (⟨x2, m2, rfl, hy2⟩ | ⟨m2, rfl⟩) <;> simp only [uncurry_apply_pair, branch_ok, branch_err, bind_tc_ok, Take.passed_on, m2]
  swap; · exact (spec_ok _).2 (.inr ⟨rfl, rfl⟩)
  refine spec_bind (arc_spec W h 0#usize p.m (by simp) (by omega)) fun A hA => spec_bind (cut 3 4 (by omega) rfl p3 p4 (by omega) (by omega)) fun s3 ⟨c3, l3⟩ => ?_
  replace hA : nats A.val = everyone p := hA.trans (arc_all W h)
  refine spec_bind (Array.index_mut_usize_spec _ 1#usize (by simp)) ?_
  rintro ⟨w1, back⟩ ⟨ew1, rfl⟩
  refine spec_bind (lend _) ?_
  rintro ⟨t3, back3⟩ ⟨et3, eb3⟩
  replace ew1 : w1 = u1 := by simpa [eu] using ew1
  refine spec_bind (add_rows_spec W h A.deref a s3 4#usize t3 (v := v.2.2.2.1) (by rw [deref_val, hA]; exact among_all.2) (.inr rfl)
    (by rw [deref_val, hA, ifIn, if_pos (show a.val ∈ everyone p from List.mem_range.2 ha)]; exact l3) (by rw [et3, ew1]; exact k3)) ?_
  rw [deref_val, hA, show (4#usize : Usize).val = 4 from rfl, ← c3]
  rintro ⟨r, t3'⟩ (⟨x3, m3, rfl, hy3⟩ | ⟨m3, rfl⟩) <;> simp only [uncurry_apply_pair, branch_ok, branch_err, bind_tc_ok, Take.passed_on, m3]
  swap; · exact (spec_ok _).2 (.inr ⟨rfl, rfl⟩)
  refine spec_bind (g _ 4 rfl (by omega)) fun i4 e4 => spec_bind (Usize.add_spec (by omega)) fun p5 f5 => ?_
  refine spec_bind (cut 4 5 (by omega) rfl p4 p5 (by omega) (by omega)) fun s4 ⟨c4, l4⟩ => spec_bind (keepers_spec W h) fun c ec => ?_
  refine spec_bind (Usize.mul_spec (by have := usize_big; simp; omega)) fun c2 ec2 => ?_
  replace ec2 : c2.val = 2 * keepers p := by rw [ec2, ec]; rfl
  refine spec_bind (add_wraps_spec W s4 c2 k.wraps (a := a.val) (O := keepersOf p o.turn.val y.val) (v := v.2.2.2.2) (by omega) (by omega)
    (by rw [l4, ec2, ← mul_assoc]; rfl) (by rw [ec2]; exact k4)) ?_
  rw [ec2, ← c4]
  rintro ⟨r, w'⟩ (⟨x4, m4, rfl, hy4⟩ | ⟨m4, rfl⟩) <;> simp only [uncurry_apply_pair, branch_ok, branch_err, bind_tc_ok, Take.passed_on, m4]
  swap; · exact (spec_ok _).2 (.inr ⟨rfl, rfl⟩)
  refine spec_bind (g _ 4 rfl (by omega)) fun i5 e5 => spec_bind (Usize.add_spec (by omega)) fun p6 f6 => ?_
  refine (spec_ok _).2 (.inl ⟨(x0, x1, x2, x3, x4), p6, rfl, rfl, by rw [Nat.mul_succ]; omega, ⟨?_, ⟨back2 t2', back3 t3', by simp [eu], ?_, ?_⟩, hy4, k5⟩, hd'⟩)
  · dsimp only; rw [eb1]; exact hy1
  · rw [eb2]; exact hy2
  · rw [eb3]; exact hy3
theorem add_bundle_spec (i n : Usize) (kits : Slice (Array Both 2#usize)) {v : ℕ → Vals × Vals} (hi : i.val < bundles p o) (hi' : i.val < 2 ^ 32)
    (hn : n.val = off (handLens p o a.val) (5 * count o 0 + 2 * i.val)) (hk : Each (HasKit p) (slots p) kits.val v) :
    let f s := stepK p o a.val (partOf (handLens p o a.val) (bytes b.val)) (slots p * i.val + s)
    hand.add_bundle (.Ok n) p (o.turn, i, a) b kits ⦃ r x => (∃ n, r = .Ok n ∧ n.val = off (handLens p o a.val) (5 * count o 0 + 2 * (i.val + 1)) ∧
      (∀ s < slots p, (f s).isSome) ∧ Each (HasKit p) (slots p) x.val fun s => v s + (f s).getD 0) ∨ (r = .Err .Malformed ∧ f 0 = none) ⦄ := by
  intro f
  have z := sizes h; have big : b.val.length ≤ Usize.max := b.property
  have len := lens_length p o a.val
  have ef (s) (hs : s < slots p) : f s = both (opt a.val (sendersOf p o.turn.val i.val)
      ((readVals (wireLens p) (partOf (handLens p o a.val) (bytes b.val) (5 * count o 0 + 2 * i.val))).map (· * weightAt p (sendersOf p o.turn.val i.val) a.val s)))
      (opt a.val (everyone p) ((readVals (productLens p) (partOf (handLens p o a.val) (bytes b.val) (5 * count o 0 + 2 * i.val + 1))).map
        (· * weightAt p (everyone p) a.val s))) := by simp only [f, stepK, div_mod_of hs]
  clear_value f
  generalize hL : handLens p o a.val = L at *
  have at' (j) (hj : j < 2) : L[5 * count o 0 + 2 * i.val + j]! = (bundleLens p o a.val i.val)[j]! := hL ▸ lens_bundle p a.val hi hj
  have nx (j) (hj : j < 2) : off L (5 * count o 0 + 2 * i.val + j + 1) = off L (5 * count o 0 + 2 * i.val + j) + (bundleLens p o a.val i.val)[j]! := by
    rw [off_succ (by unfold macsAt at len; omega), at' j hj]
  have n0 := nx 0 (by omega); have n1 := nx 1 (by omega)
  have top := off_le L (5 * count o 0 + 2 * i.val + 1 + 1)
  have cut (j) (hj : j < 2) (u w : Usize) (hu : u.val = off L (5 * count o 0 + 2 * i.val + j)) (hw : w.val = off L (5 * count o 0 + 2 * i.val + j + 1)) :=
    spec_mono (slice_part b u w hb (by unfold macsAt at len; omega) hu hw) fun _ h => And.intro h.1 (h.2.trans (at' j hj))
  simp only [Nat.add_zero] at n0
  simp only [hand.add_bundle, branch_ok, bind_tc_ok]
  refine spec_bind (sizes_spec W h o i a ht hi') fun e he => ?_
  have g (u : Usize) (j : ℕ) (hj : u.val = 5 + j) (hi : j < 2) : e.index_usize u ⦃ x => x.val = (bundleLens p o a.val i.val)[j]! ⦄ :=
    spec_mono (seven he u (by omega)) fun _ h => h.trans (by rw [hj]; exact right_at rfl)
  refine spec_bind (g _ 0 rfl (by omega)) fun i0 e0 => spec_bind (Usize.add_spec (by omega)) fun p1 f1 => ?_
  refine spec_bind (g _ 0 rfl (by omega)) fun i0' e0' => spec_bind (Usize.add_spec (by omega)) fun p1' f1' => ?_
  refine spec_bind (g _ 1 rfl (by omega)) fun i1 e1 => spec_bind (Usize.add_spec (by omega)) fun p2 f2 => ?_
  refine spec_bind (senders_spec W h _ i ht hi') fun B hB => spec_bind (cut 0 (by omega) n p1 hn (by simp only [Nat.add_zero]; omega)) fun s0 ⟨c0, l0⟩ => ?_
  refine spec_bind (wires_spec W h) fun w hw => spec_bind (add_kits_spec W h B.deref a s0 0#usize w kits
    (by rw [deref_val, hB]; exact (among_senders h _ _).2) (by simp) _ rfl hw (by rw [deref_val, hB]; exact l0) hk) ?_
  rw [deref_val, hB, show bytes s0.val = partOf L (bytes b.val) (5 * count o 0 + 2 * i.val) from c0]
  simp only [show (0#usize : Usize).val = 0 from rfl, if_true]
  rintro ⟨r, k1⟩ (⟨x0, m0, rfl, h0⟩ | ⟨m0, rfl⟩) <;> simp only [uncurry_apply_pair, branch_ok, branch_err, bind_tc_ok, Take.passed_on]
  swap
  · refine (spec_ok _).2 (.inr ⟨rfl, ?_⟩)
    rw [ef 0 (by omega)]
    unfold opt at m0 ⊢
    split at m0
    · rw [if_pos ‹_›, Option.map_eq_none_iff.1 m0]; rfl
    · cases m0
  refine spec_bind (arc_spec W h 0#usize p.m (by simp) (by omega)) fun A hA => spec_bind (cut 1 (by omega) p1 p2 (by omega) (by omega)) fun s1 ⟨c1, l1⟩ => ?_
  replace hA : nats A.val = everyone p := hA.trans (arc_all W h)
  have mem : a.val ∈ everyone p := List.mem_range.2 ha
  refine spec_bind (products_spec W h) fun w' hw' => spec_bind (add_kits_spec W h A.deref a s1 1#usize w' k1
    (by rw [deref_val, hA]; exact among_all.2) (by simp) _ rfl hw' (by rw [deref_val, hA, ifIn, if_pos mem]; exact l1) h0) ?_
  rw [deref_val, hA, c1]
  simp only [show (1#usize : Usize).val = 1 from rfl, one_ne_zero, if_false, opt, if_pos mem]
  rintro ⟨r, k2⟩ (⟨x1, m1, rfl, h1⟩ | ⟨m1, rfl⟩) <;> simp only [uncurry_apply_pair, branch_ok, branch_err, bind_tc_ok, Take.passed_on]
  swap
  · refine (spec_ok _).2 (.inr ⟨rfl, ?_⟩)
    rw [ef 0 (by omega), Option.map_eq_none_iff.1 m1, opt, opt, if_pos mem]
    simp [both]
  obtain ⟨y1, u1, rfl⟩ := Option.map_eq_some_iff.1 m1
  have key (s) (hs : s < slots p) : f s = some ((x0 s).1, y1 * weightAt p (everyone p) a.val s) ∧ (x0 s).2 = 0 := by
    rw [ef s hs, u1]
    unfold opt at m0 ⊢
    rw [if_pos mem]
    split at m0
    · obtain ⟨y0, u0, rfl⟩ := Option.map_eq_some_iff.1 m0
      rw [if_pos ‹_›, u0]; exact ⟨rfl, rfl⟩
    · cases m0; rw [if_neg ‹_›]; exact ⟨rfl, rfl⟩
  refine (spec_ok _).2 (.inl ⟨p2, rfl, by rw [show 5 * count o 0 + 2 * (i.val + 1) = 5 * count o 0 + 2 * i.val + 1 + 1 by omega]; omega,
    fun s hs => by rw [(key s hs).1]; rfl, Each.congr h1 fun s hs => ?_⟩)
  rw [(key s hs).1]
  exact Prod.ext (by simp) (by simp [(key s hs).2])

omit ht hb in
/-- The commitments of a keeper go to its place. -/
theorem add_shown_spec (τ i n : Usize) (t : Slice U8) {L : List ℕ} {k : ℕ} {f : ℕ → Bytes} (hτ : τ.val < 2 ^ 32) (hi : i.val < 2 ^ 32) (hb : b.val.length = L.sum)
    (hk : k < L.length) (hL : L[k]! = ifIn a.val (keepersOf p τ.val i.val) 64) (hn : n.val = off L k) (hf : ∀ x, (f x).length = 64)
    (e : bytes t.val = (keepersOf p τ.val i.val).flatMap f) : hand.add_shown p (τ, i, a) b n t ⦃ n' t' => n'.val = off L (k + 1) ∧
      bytes t'.val = (keepersOf p τ.val i.val).flatMap (Function.update f a.val (partOf L (bytes b.val) k)) ⦄ := by
  have z := sizes h; have M := umax W; have big : b.val.length ≤ Usize.max := b.property
  have nx := off_succ hk; have top := off_le L (k + 1)
  obtain ⟨place, eplace⟩ := arc_place (p := p) (x := τ.val + i.val) (c := keepers p) ha (by omega)
  unfold hand.add_shown
  step as ⟨j0, e0⟩
  step as ⟨j1, e1⟩
  step as ⟨j2, e2⟩
  have := Nat.mod_lt j1.val (show 0 < p.m.val by omega)
  step as ⟨j3, e3⟩
  step as ⟨s, es⟩
  rw [e3, e0, e2, e1] at es
  rw [← es] at place eplace
  refine spec_bind (keepers_spec W h) fun c ec => ?_
  split <;> rename_i d
  · have d : s.val < keepers p := by scalar_tac
    have mem : a.val ∈ keepersOf p τ.val i.val := place.1 d
    rw [ifIn, if_pos mem] at hL
    have lt : t.val.length = 64 * keepers p := by
      simpa [List.length_flatMap, hf, keepersOf, mul_comm] using congrArg List.length e
    step as ⟨k0, g0⟩
    step as ⟨k1, g1⟩
    step as ⟨k2, g2⟩
    step as ⟨u, back, eu, lu, eb⟩
    step as ⟨n1, gn⟩
    refine spec_bind (slice_part b n n1 hb hk hn (by omega)) fun v ⟨ev, lv⟩ => ?_
    step as ⟨v', ev'⟩
    · rw [lu, Slice.length, lv]; omega
    step as ⟨n2, gn2⟩
    refine ⟨by omega, ?_⟩
    obtain ⟨O₁, O₂, eO, l1⟩ : ∃ O₁ O₂, keepersOf p τ.val i.val = O₁ ++ a.val :: O₂ ∧ O₁.length = s.val := by
      have ls : s.val < (keepersOf p τ.val i.val).length := by simpa [keepersOf] using d
      refine ⟨_, (keepersOf p τ.val i.val).drop (s.val + 1), ?_, List.length_take_of_le ls.le⟩
      rw [← show (keepersOf p τ.val i.val)[s.val] = a.val by simpa [keepersOf, arc] using eplace, ← List.drop_eq_getElem_cons, List.take_append_drop]
    have nd := eO ▸ (among_keepers h τ.val i.val).1
    have out {O : List ℕ} (c : a.val ∉ O) (y) : O.flatMap (Function.update f a.val y) = O.flatMap f :=
      List.flatMap_congr fun x hx => Function.update_of_ne (fun e => c (by rwa [e] at hx)) ..
    have la : (O₁.flatMap f).length = 64 * s.val := by simp [List.length_flatMap, hf, l1, mul_comm]
    rw [eO] at e ⊢
    rw [List.flatMap_append, List.flatMap_cons] at e ⊢
    rw [out fun c => (List.nodup_append.1 nd).2.2 _ c _ (by simp) rfl, out (List.nodup_cons.1 (List.nodup_append.1 nd).2.1).1, Function.update_self,
      eb, ev', Slice.setSlice!_val, List.setSlice!, bytes_append, bytes_append, bytes_take, bytes_take, bytes_drop, e, ev, g0, lv, hL, lt,
      show min 64 (64 * keepers p - 64 * s.val) = 64 by omega, List.take_left' la, List.take_of_length_le (by rw [← ev, bytes_length]; omega),
      ← List.drop_drop, List.drop_left' la, List.drop_left' (hf _), List.append_assoc]
  · have mem : a.val ∉ keepersOf p τ.val i.val := fun m => d (by have := place.2 m; scalar_tac)
    rw [ifIn, if_neg mem] at hL
    exact (spec_ok _).2 ⟨by omega, e.trans (List.flatMap_congr fun x hx => (Function.update_of_ne (fun e => mem (by rwa [e] at hx)) ..).symm)⟩

end Refine.OutsideTables.Proof
