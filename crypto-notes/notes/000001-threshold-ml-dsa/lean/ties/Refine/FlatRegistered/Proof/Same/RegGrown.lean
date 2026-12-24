-- Copied by test/flat-copies.py. Do not edit.
import Refine.FlatRegistered.Proof.Same.Run
import Refine.FlatRegistered.Proof.Same.RegHigh
import Refine.FlatRegistered.Proof.Same.Link
/-! # The long sums and the trees of the registered form -/
noncomputable section
namespace Refine.FlatRegistered.Code
open Aeneas Aeneas.Std Result Finset Rust Aggregate.Iop Refine.Aggregate Refine.Flat aggregate_flat_verify_registered
open Aggregate.Registered (Pub Mid)
open Aggregate.Flat (cat eqR)
open Aggregate.Iop.Inner Refine.Flat.Tape
variable {P : Pub} {n : ℕ} {p q : ℕ → L}

theorem copy_pt (v : Slice e.E) (h : Pt IsL v.val n p) :
    alloc.slice.Slice.to_vec e.E.Insts.CoreCloneClone v ⦃ r => Pt IsL r.val n p ⦄ :=
  WP.spec_mono (copy_slice _ clone_eq v) fun _ e => e ▸ h
theorem join_pt {m : ℕ} (u v : Slice e.E) (hu : Pt IsL u.val n p) (hv : Pt IsL v.val m q) (h : n + m ≤ 64) :
    joined e.E.Insts.CoreMarkerCopy u v ⦃ r => Pt IsL r.val (n + m) (cat n p q) ⦄ := by
  have h1 := hu.1
  have h2 := hv.1
  exact WP.spec_mono (joined_spec _ (fun _ => rfl) u v (by scalar_tac)) fun _ e => e ▸ hu.append hv
theorem batched_spec (ya : Array e.E 23#usize) (x : e.E) (h : Pt IsL ya.val 23 p) :
    registered.powers.batched ya x ⦃ r => toL r = ∑ a ∈ range 23, toL x ^ a * p a ⦄ := by
  have h23 : registered.powers.POWERS.val = 23 := by simp [registered.powers.POWERS, registered.RING_BITS]
  unfold registered.powers.batched registered.powers.batched_loop
  refine range_loop _ 23 (fun i s => toL s = ∑ a ∈ range i, toL x ^ a * p (23 - i + a)) _ _ _ h23 (by simp) (by simp [toL_ZERO]) ?_ ?_
  · intro j it it' s hj e hs
    simp only [registered.powers.batched_loop.body, e, bind_tc_ok]
    step as ⟨y, hy⟩
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step with h.array_at i1 (by omega) as ⟨z, hz⟩
    step as ⟨w, hw⟩
    refine ⟨w, rfl, ?_⟩
    rw [hw, hy, hs, show toL z = _ from hz, sum_range_succ', sum_mul, pow_zero, one_mul, show i1.val = 23 - (j.val + 1) + 0 by omega]
    refine congrArg (· + _) (sum_congr rfl fun a _ => ?_)
    rw [show 23 - (j.val + 1) + (a + 1) = 23 - j.val + a by omega]; ring
  · intro it s e hs
    simp only [registered.powers.batched_loop.body, e, bind_tc_ok, WP.spec_ok]
    exact ⟨s, rfl, hs⟩

theorem link_claims_spec {t} (ht : TreeIs t P) (row word bit : Slice e.E) (v : Array e.E 3#usize) {l : Flat203.Reg.Grown L}
    (hr : Pt IsL row.val P.r l.bits.row) (hw : Pt IsL word.val (P.e - 4 + 10) l.bits.word) (hb : Pt IsL bit.val 6 l.bits.bit)
    (hv : Pt IsL v.val 3 l.vals) : registered.link.claims t row word bit v ⦃ o => PlanesIs o.1 P.n (l.planes P.r (P.e - 4)) ∧
      EntryIs o.2.1 (P.n + 6) (l.entries (P.e - 4)) ∧ EntryIs o.2.2 (P.n + 6) (l.records (P.e - 4)) ⦄ := by
  have hz := sizes_of ht.2.2.2.2
  have c4 : registered.link.LOG_NODE_ENTRIES.val = 4 := by simp [registered.link.LOG_NODE_ENTRIES]
  have c8 : registered.link.LOG_NODE_WORDS.val = 8 := by simp [registered.link.LOG_NODE_WORDS]
  have c3 : registered.LOG_ENTRY_WORDS.val = 3 := by simp [registered.LOG_ENTRY_WORDS]
  unfold registered.link.claims
  step with log_nodes_spec ht as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step with hw.between registered.link.LOG_NODE_WORDS i1 (by omega) (by omega) as ⟨s, hs⟩
  rw [h1, c8, hi, Nat.add_sub_cancel_left] at hs
  step with join_pt s row hs hr (by omega) as ⟨served, hsv⟩
  step with hw.upTo registered.link.LOG_NODE_ENTRIES (by omega) as ⟨s1, hs1⟩
  rw [c4] at hs1
  step with join_pt s1 _ hs1 hsv.deref (by omega) as ⟨slot, hslot⟩
  rw [show 4 + (P.e - 4 + P.r) = P.n + 6 by omega] at hslot
  step as ⟨i2, h2⟩
  step with hw.between registered.link.LOG_NODE_ENTRIES i2 (by omega) (by omega) as ⟨s3, hs3⟩
  rw [h2, c4, c3, Nat.add_sub_cancel_left] at hs3
  step with copy_pt s3 hs3 as ⟨all, hall⟩
  step as ⟨one, hone⟩
  step with alloc.vec.from_elem_spec e.E.Insts.CoreCloneClone one registered.LOG_ENTRY_WORDS rfl as ⟨last, hlast, _⟩
  step with block_spec ht as ⟨sh, e1, e2, e3⟩
  step with hw.upTo registered.link.LOG_NODE_WORDS (by omega) as ⟨s6, hs6⟩
  step with copy_pt bit hb as ⟨b0, hb0⟩
  step with hv.array_at 0#usize (by simp) as ⟨v0, hv0⟩
  step with bit_claim_spec sh served.deref s6 b0 v0 (by omega) (by omega) (by omega)
    (by rw [e2, show P.n + 2 = P.e - 4 + P.r by omega]; exact hsv.deref)
    (by rw [show sh.n.val + 4 - sh.r.val + 6 = registered.link.LOG_NODE_WORDS.val by omega]; exact hs6) hb0 as ⟨bc, hbc⟩
  rw [copy_vec _ clone_eq, bind_tc_ok]
  step with copy_pt bit hb as ⟨b1, hb1⟩
  step with hv.array_at 1#usize (by simp) as ⟨v1, hv1⟩
  step with copy_pt bit hb as ⟨b2, hb2⟩
  step with hv.array_at 2#usize (by simp) as ⟨v2, hv2⟩
  rw [e1, e2, show P.n + 4 - (P.n + 2) = 2 by omega, show P.n + 2 - 4 = P.r + (P.e - 4) - 4 by omega,
    show toL v0 = _ from hv0] at hbc
  refine ⟨⟨_, _, hbc, rfl⟩, ⟨hslot, hall, hb1, hv1⟩, hslot, ?_, hb2, hv2⟩
  show Pt IsL last.val 3 fun _ => 1
  rw [hlast, c3]
  exact ⟨rfl, fun k hk => by interval_cases k <;> exact hone⟩

variable [X : Ext] {c : Ctx} {a k : ℕ} {tr : Reader} {s : St c} {m : Prop} {R : Type} (rn : run.Runner R) (u : R)
omit X in
theorem words_small : wE ≤ 4 ∧ nw ≤ 4 := by decide

theorem powers_read_spec (h : Rep c a k tr s m) {t} (ht : TreeIs t P) : registered.powers.read tr t ⦃ o =>
    Agrees (Rep c a 0) m (fun x w => PowersIs x P.e w) o.1 o.2 (Flat203.Reg.powers (tape c) P.e s) ⦄ := by
  have hz := sizes_of ht.2.2.2.2
  have hw := words_small
  have hc : cap = 208 := rfl
  have c5 : registered.powers.LOG_BASES.val = 5 := by simp [registered.powers.LOG_BASES]
  have c6 : registered.powers.HEIGHT ⦃ r => r.val = 6 ⦄ := by
    have : registered.powers.LOG_BLOCK_WORDS.val = 2 := by simp [registered.powers.LOG_BLOCK_WORDS]
    unfold registered.powers.HEIGHT
    step*
  unfold registered.powers.read Flat203.Reg.powers
  refine Agrees.seq (read_es_spec h 23#usize (by decide) (by decide)) ?_ ?_
  swap
  · rintro ⟨r, tr1⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr1⟩ ya y s1 m1 (rfl : r = _) hya h1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Returns.seq (draw_e_spec (k := 0) (h1.mono le_rfl (by omega))) ?_
  rintro ⟨lt, tr2⟩ z s2 m2 (hlt : toL lt = z) h2
  simp only [uncurry_apply_pair]
  step with batched_spec ya lt hya as ⟨tw, htw⟩
  step with log_places_spec ht as ⟨i, hi⟩
  step as ⟨pl, hpl⟩
  step as ⟨i1, hi1⟩
  rw [show P.e + 6 = i1.val by omega]
  refine Agrees.seq (plains_spec (k' := 0) i1 h2 (show IsL tw _ from hlt ▸ htw) (by omega) fun _ => le_rfl) ?_ ?_
  swap
  · rintro ⟨r, tr3, x⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr3, tw1⟩ pt ⟨t1, t2⟩ s3 m3 (rfl : r = _) ⟨hpt, ht1⟩ h3
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine WP.spec_bind (hpt.vec_upTo pl (by omega)) fun sl hsl => ?_
  step with copy_pt sl hsl as ⟨place, hplace⟩
  refine WP.spec_bind (hpt.vec_from pl (by omega)) fun sb hsb => ?_
  step with copy_pt sb hsb as ⟨base, hbase⟩
  rw [show pl.val = P.e + 1 by omega] at hplace hbase
  rw [show i1.val - (P.e + 1) = 5 by omega] at hbase
  refine Agrees.seq (read_e_spec h3) ?_ ?_
  swap
  · rintro ⟨r, tr4⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr4⟩ vb vb' s4 m4 (rfl : r = _) hvb h4
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, copy_vec e.E.Insts.CoreCloneClone clone_eq]
  step with c6 as ⟨i2, hi2⟩
  rw [← hi2]
  refine Agrees.seq (dense_spec (k' := 0) (nr := P.e + 1) (np := 5) i2 h4 ⟨hplace, hbase, hvb⟩ (by omega) (by omega)
    (Nat.zero_le _) (by omega) fun _ => Nat.zero_le _) ?_ ?_
  swap
  · rintro ⟨r, tr5⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr5⟩ lv st s5 m5 (rfl : r = _) hlv h5
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [hi2] at hlv
  refine Agrees.seq (bot_spec (k' := 0) (w := 7) h5 hlv (by omega) (by omega) (by omega) (Nat.zero_le _) (by omega)) ?_ ?_
  swap
  · rintro ⟨r, tr6⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr6⟩ ⟨bits, leaves⟩ b s6 m6 (rfl : r = _) ⟨b1, b2, b3, b4, b5⟩ h6
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (leaf_rounds_spec (k' := 0) (cc := 11) h6 b5 (by omega) (Nat.zero_le _) (by omega)) ?_ ?_
  swap
  · rintro ⟨r, tr7⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr7⟩ x y7 s7 m7 (rfl : r = _) hx h7
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, WP.spec_ok]
  exact Agrees.pure ⟨hya, hlt, hplace, hbase, ⟨ht1, hvb⟩, ⟨b1, b2, b3, b4⟩, hx⟩ h7

/-- The steps of the trees that the code takes as one call. -/
def joinSides (c : Ctx) (nr np : ℕ) (st : L × (ℕ → L)) : Soft (St c) (L × (ℕ → L)) :=
  (tape c).readE >>= fun va => many (tape c).drawE 2 >>= fun sg =>
    pure ((eqv 2 sg 0 + eqv 2 sg 2) * va + eqv 2 sg 1 * st.1 + eqv 2 sg 3, cat (nr + np) st.2 sg)
@[inherit_doc joinSides]
def threeSides (c : Ctx) (hx : ℕ) (q : ℕ → L) (y : L) : Soft (St c) (ℕ → L) :=
  (tape c).readEs 3 >>= fun v => Soft.need (y = eqv 2 (drop (hx + 8) q) 0 * v 0 + eqv 2 (drop (hx + 8) q) 1 * (1 + q 7) * v 1 +
    eqv 2 (drop (hx + 8) q) 2 * eqv 4 (drop 4 q) 0 * v 2) >>= fun _ => pure v
@[inherit_doc joinSides]
def drawRoots (c : Ctx) (r g : ℕ) : Soft (St c) ((ℕ → L) × (ℕ → L)) :=
  (tape c).grind g >>= fun _ => many (tape c).drawWhole 14 >>= fun η => many (tape c).drawE r >>= fun τ => pure (η, τ)
@[inherit_doc joinSides]
def down (c : Ctx) (nr np height w : ℕ) (st : L × (ℕ → L)) : Soft (St c) (Trees.BotOut L) :=
  (tape c).dense nr (Trees.layers height) np st >>= (tape c).bot nr w

theorem join_sides_spec (h : Rep c a k tr s m) {lv : link.tree.Level} {nr np : ℕ} {st : L × (ℕ → L)} (hl : LevelIs lv nr np st)
    (hp : np ≤ 32) : registered.link.join_sides tr lv ⦃ o => Agrees (Rep c a 0) m (fun x y => LevelIs x nr (np + 2) y) o.1 o.2
      (joinSides c nr np st s) ⦄ := by
  have hw := words_small
  have hc : cap = 208 := rfl
  have c2 : registered.link.LOG_SIDES.val = 2 := by simp [registered.link.LOG_SIDES]
  unfold registered.link.join_sides joinSides
  refine Agrees.seq (read_e_spec h) ?_ ?_
  swap
  · rintro ⟨r, tr1⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr1⟩ va va' s1 m1 (rfl : r = _) (hva : toL va = va') h1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have hd := draw_es_spec (k := 0) registered.link.LOG_SIDES (h1.mono le_rfl (by rw [c2]; omega))
  rw [c2] at hd
  refine Returns.seq (val := Prod.fst) (rd := Prod.snd) (Rep := Rep c a 0) (R := fun x y => Pt IsL x.val 2 y) hd ?_
  rintro ⟨side, tr2⟩ sg s2 m2 (hsg : Pt IsL side.val 2 sg) h2
  simp only [uncurry_apply_pair, lift, bind_tc_ok]
  step as ⟨one, hone⟩
  have h4 : Pt IsL (Array.make 4#usize [va, lv.value, va, one]).to_slice.val 4 fun i => toL [va, lv.value, va, one][i]! := by
    rw [to_slice_val]; exact ⟨rfl, fun _ _ => rfl⟩
  step with mle_spec _ _ h4 hsg.deref le_rfl (by omega) as ⟨y, hy⟩
  step with join_pt _ _ hl.2.1.deref hsg.deref (by omega) as ⟨v, hv⟩
  refine Agrees.pure ⟨hl.1.congr fun i hi => (if_pos (by omega)).symm, hv.congr fun i _ => ?_, ?_⟩ h2
  · simp only [cat, drop, Nat.add_lt_add_iff_left, Nat.add_sub_add_left]
  · show toL y = _
    rw [hy, ← show toL lv.value = st.1 from hl.2.2, ← hva]
    simp [sum_range_succ, hone]
    ring

theorem reg_split_spec (h : Rep c a k tr s m) (bits : link.tree.Bits) {hx : ℕ} {y : L} (hw : Pt IsL bits.word.val (hx + 10) q)
    (hy : IsL bits.value y) : registered.link.split tr bits ⦃ o => Agrees (Rep c a cap) m (fun x v => Pt IsL x.val 3 v) o.1 o.2
      (threeSides c hx q y s) ⦄ := by
  unfold registered.link.split threeSides
  refine Agrees.seq (read_es_spec h 3#usize (by decide) (by decide)) ?_ ?_
  swap
  · rintro ⟨r, tr1⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr1⟩ x v s1 m1 (rfl : r = _) (hx' : Pt IsL x.val 3 v) h1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  step with side_weights_spec _ hw.deref as ⟨w, hw'⟩
  step with dot_spec w.to_slice x.to_slice (by rw [to_slice_val]; exact hw') (by rw [to_slice_val]; exact hx') as ⟨d, hd⟩
  refine WP.spec_bind (need_equal_spec _ _ _) ?_
  rintro _ rfl
  have e : ∑ i ∈ range (min 3 3), sideAt hx q i * v i = eqv 2 (drop (hx + 8) q) 0 * v 0 +
      eqv 2 (drop (hx + 8) q) 1 * (1 + q 7) * v 1 + eqv 2 (drop (hx + 8) q) 2 * eqv 4 (drop 4 q) 0 * v 2 := by
    simp [sum_range_succ, sideAt]
  rw [e] at hd
  obtain rfl : toL bits.value = y := hy
  split
  · rename_i c1
    simp only [branch_ok, bind_tc_ok, WP.spec_ok]
    exact Agrees.after (congrFun (Soft.need_pos (c1.symm.trans hd)) s1) (Agrees.pure hx' (by rwa [or_false]))
  · rename_i c1
    simp only [branch_err, bind_tc_ok, residual_err, WP.spec_ok]
    exact Agrees.err.2 (Soft.bind_none (Soft.need_neg (fun c => c1 (hd.trans c.symm)) s1) _)

theorem reg_roots_spec (h : Rep c a k tr s m) (r : Usize) (hr : r.val ≤ 16) (g : U32) (hg : 1 ≤ g.val ∧ g.val ≤ 56) :
    link.draw_roots rn tr r g true u ⦃ o => Agrees (Rep c a 0) m
      (fun x z => GenIs x.1 14 z.1 ∧ Pt IsL x.1.eta.val 14 z.1 ∧ Pt IsL x.2.val r.val z.2) o.1 o.2
      (drawRoots c r.val g.val s) ⦄ := by
  have hw := words_small
  have h1 : wE * r.val ≤ 4 * 16 := Nat.mul_le_mul hw.1 hr
  unfold link.draw_roots drawRoots
  refine Agrees.seq (res := Prod.fst) (rd := Prod.snd) (R := fun _ _ _ => True) (grind_spec h g hg.2) ?_ ?_
  swap
  · rintro ⟨r, tr1⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r', tr1⟩ _ _ s1 m1 (rfl : r' = _) - h1'
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, if_true]
  step with row_words_spec as ⟨i, hi⟩
  have hi' : i.val = 14 := hi
  have hd := draw_generators_spec (k := 0 + wE * r.val) i hi.le (h1'.mono le_rfl (by
    rw [afterGrind, if_neg (by omega), hi']; omega))
  rw [hi'] at hd
  refine Returns.seq (val := Prod.fst) (rd := Prod.snd) (Rep := Rep c a (0 + wE * r.val))
    (R := fun x y => ∀ t < 14, toL x.val[t]! = y t) hd ?_
  rintro ⟨eta, tr2⟩ η s2 m2 (hη : ∀ t < 14, toL eta.val[t]! = η t) h2
  simp only [uncurry_apply_pair]
  refine Returns.seq (val := Prod.fst) (rd := Prod.snd) (Rep := Rep c a 0) (R := fun x y => Pt IsL x.val r.val y)
    (draw_es_spec r h2) ?_
  rintro ⟨row, tr3⟩ τ s3 m3 hτ h3
  simp only [uncurry_apply_pair]
  step with generators_of_spec rn eta true u (η := η) hη as ⟨gen, g1, g2⟩
  exact Agrees.pure ⟨g1, g2 ▸ ⟨by simp, hη⟩, hτ⟩ h3
theorem reg_trees_spec {lv : link.tree.Level} {st : L × (ℕ → L)} {nr np w : ℕ} (height : Usize) (h : Rep c a k tr s m)
    (hl : LevelIs lv nr np st) (hh : np + height.val = w + 4) (h3 : 3 ≤ nr) (h2 : 2 ≤ w) (hs : nr + w ≤ 60) :
    link.trees tr height lv ⦃ o => Agrees (Rep c a 0) m (fun v z => BottomIs v nr w z) o.1 o.2
      (down c nr np height.val w st s) ⦄ := by
  have hw := words_small
  have hc : cap = 208 := rfl
  unfold link.trees down
  refine Agrees.seq (dense_spec (k' := 0) height h hl h3 (by omega) (Nat.zero_le _) (by omega) fun _ => Nat.zero_le _) ?_ ?_
  · rintro ⟨r, tr1⟩ x z s1 m1 (rfl : r = _) hx h1
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact bot_spec h1 (hh ▸ hx) h3 h2 (by omega) (Nat.zero_le _) (by omega)
  · rintro ⟨r, tr1⟩ err (rfl : r = _)
    simp [branch_err, residual_err]

variable {f : Flat203.Reg.Folds Fq Fp}
theorem reg_link_spec (h : Rep c a k tr s m) {t} (ht : TreeIs t P) (b : U32) (hb : 1 ≤ b.val ∧ b.val ≤ 56) (ring : Slice fq.F)
    (digest : Slice fp.Fp) (hr : Pt IsF ring.val (P.n + 6) f.xz) (hd : Pt IsG digest.val (P.n + 6) f.yz) :
    registered.link.rounds rn tr t b ring digest u ⦃ r tr' =>
      Agrees (Rep c a 0) m (fun x y => RegLinkIs x P f y) r tr' (Flat203.Reg.trees (tape c) P b.val s) ⦄ := by
  have hz := sizes_of ht.2.2.2.2
  have hw := words_small
  have hc : cap = 208 := rfl
  have er := ht.2.1
  have c8 : registered.link.LOG_NODE_WORDS.val = 8 := by simp [registered.link.LOG_NODE_WORDS]
  have shape : Flat203.Reg.trees (tape c) P b.val = (tape c).words ((dq + dp) * 2 ^ t.r.val) >>= fun low =>
      (tape c).words ((5 * (P.top - 64) * 2 ^ P.r + 63) / 64) >>= fun high =>
      drawRoots c t.r.val b.val >>= fun d =>
      (tape c).dense P.r (Trees.layers (P.e - 4)) 0
        (ext P.r (fun y => ∏ i ∈ range 14, d.1 i ^ Flat203.Reg.sumsOf P low high y i) d.2, d.2) >>= fun st =>
      joinSides c P.r (P.e - 4) st >>= fun j => down c P.r (P.e - 4 + 2) 12 (P.e - 4 + 10) j >>= fun o =>
      threeSides c (P.e - 4) o.word o.value >>= fun v =>
      (tape c).table (P.e - 4 + 10 + 4) true o >>= fun x => Flat203.Reg.powers (tape c) P.e >>= fun w =>
      pure ⟨⟨Flat203.Reg.sumsOf P low high, d.1, o, x.1, x.2.1, x.2.2⟩, v, w⟩ := by
    simp only [Flat203.Reg.trees, drawRoots, joinSides, down, threeSides, bind_assoc, pure_bind, er, show P.e - 4 + 4 = P.e by omega]
    rfl
  show registered.link.rounds rn tr t b ring digest u ⦃ o => Agrees (Rep c a 0) m (fun x y => RegLinkIs x P f y) o.1 o.2 (Flat203.Reg.trees (tape c) P b.val s) ⦄
  rw [shape]
  unfold registered.link.rounds
  refine Agrees.seq (read_rows_spec h t.r (by omega)) ?_ ?_
  swap
  · rintro ⟨r, tr1⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr1⟩ low lw s1 m1 (rfl : r = _) hlow h1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (read_high_bits_spec h1 ht) ?_ ?_
  swap
  · rintro ⟨r, tr2⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr2⟩ high hi s2 m2 (rfl : r = _) hhigh h2
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (reg_roots_spec rn u h2 t.r (by omega) b hb) ?_ ?_
  swap
  · rintro ⟨r, tr3⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr3⟩ ⟨gen, row⟩ ⟨η, τ⟩ s3 m3 (rfl : r = _) ⟨g1, g2, g3⟩ h3
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [er] at hlow g3
  have hV : ∀ y < 2 ^ P.r, ∀ i < 14, exponent low.deref.val high.deref.val y i = Flat203.Reg.sumsOf P lw hi y i := fun y hy i hi' => by
    have e1 := hlow.2 y hy i hi'
    rw [exponent, Flat203.Reg.sumsOf, deref_val, deref_val, e1, hhigh.1]
    refine congrArg₂ _ rfl ?_
    by_cases c9 : 9 ≤ i
    · have lt := (Flat203.Reg.field_lt (numbers hi) ((P.top - 64) * (5 * y + (i - 9))) (P.top - 64)).trans_le
        (Nat.pow_le_pow_right (by norm_num) (show P.top - 64 ≤ 24 by omega))
      rw [if_pos ⟨hy, c9⟩, if_pos c9, show i - dq = i - 9 from rfl, hhigh.2 y hy (i - 9) (by omega)]
      exact congrArg _ (Nat.mod_eq_of_lt lt)
    · rw [if_neg fun x => c9 x.2, if_neg c9]
  step with roots_spec rn g1 (by decide) (by decide) low.deref high.deref u as ⟨rt, hrt⟩
  rw [show low.deref.length = 2 ^ P.r by simpa using hlow.1] at hrt
  step with mle_spec _ _ hrt.deref g3.deref le_rfl (by omega) as ⟨val, hval⟩
  step with log_nodes_spec ht as ⟨hx, hhx⟩
  rw [← hhx]
  refine Agrees.seq (dense_spec (k' := 0) (nr := P.r) (np := 0) hx h3 ⟨g3, Pt.nil, hval.trans (sum_congr rfl fun y hy =>
    congrArg _ (prod_congr rfl fun i hi' => by rw [hV y (mem_range.1 hy) i (mem_range.1 hi')]))⟩ (by omega) (by omega) (Nat.zero_le _)
    (by omega) fun _ => le_rfl) ?_ ?_
  swap
  · rintro ⟨r, tr4⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr4⟩ nodes st s4 m4 (rfl : r = _) hn h4
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  rw [Nat.zero_add] at hn
  refine Agrees.seq (join_sides_spec h4 hn (by omega)) ?_ ?_
  swap
  · rintro ⟨r, tr5⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr5⟩ lv j s5 m5 (rfl : r = _) hj h5
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step as ⟨i12, h12⟩
  rw [show (12 : ℕ) = i12.val by omega]
  refine Agrees.seq (reg_trees_spec (w := hx.val + 10) i12 h5 hj (by omega) (by omega) (by omega) (by omega)) ?_ ?_
  swap
  · rintro ⟨r, tr6⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr6⟩ ⟨bits, leaves⟩ o s6 m6 (rfl : r = _) ⟨b1, b2, b3, b4, b5⟩ h6
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (reg_split_spec h6 bits b2 b4) ?_ ?_
  swap
  · rintro ⟨r, tr7⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr7⟩ vals v s7 m7 (rfl : r = _) hv h7
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (table_spec (k' := 0) true h7 b5 (by omega) (Nat.zero_le _) (by omega)) ?_ ?_
  swap
  · rintro ⟨r, tr8⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr8⟩ ⟨point, value, map⟩ x s8 m8 (rfl : r = _) ⟨t1, t2, t3⟩ h8
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Agrees.seq (powers_read_spec h8 ht) ?_ ?_
  swap
  · rintro ⟨r, tr9⟩ err (rfl : r = _)
    simp [branch_err, residual_err]
  rintro ⟨r, tr9⟩ pw w s9 m9 (rfl : r = _) hpw h9
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  step with log_places_spec ht as ⟨i2, hi2⟩
  step with hr.from i2 (by omega) as ⟨ring1, hring⟩
  step with log_places_spec ht as ⟨i3, hi3⟩
  step with hd.from i3 (by omega) as ⟨digest1, hdigest⟩
  rw [hi2, show P.n + 6 - P.e = P.r by omega] at hring
  rw [hi3, show P.n + 6 - P.e = P.r by omega] at hdigest
  step with high_sum_spec high.deref digest1 (H := fun y i => Aggregate.Registered.field (numbers hi) ((P.top - 64) * (5 * y + i))
    (P.top - 64)) (Flat.Pt.deref hhigh) hdigest (by omega) as ⟨hs, hhs⟩
  step as ⟨i4, hi4, _⟩
  have e64 : i4.val = 2 ^ 64 := by rw [hi4, size128]; decide
  step with fp_reduce_spec i4 (by rw [e64]; decide) as ⟨i5, hi5⟩
  step with fp_scale_spec hhs i5 (by rw [hi5]; exact Nat.mod_lt _ (by decide)) as ⟨up, hup⟩
  step with link_claims_spec (l := ⟨⟨Flat203.Reg.sumsOf P lw hi, η, o, x.1, x.2.1, x.2.2⟩, v, w⟩) ht _ _ _ vals (Flat.Pt.deref b1)
    (hhx ▸ Flat.Pt.deref b2) (Flat.Pt.deref b3) hv as ⟨c1, c2, c3, hc1, hc2, hc3⟩
  have hlow' := hlow
  rw [← deref_val low] at hlow'
  step with ring_rows_spec _ ring1 hlow' hring (by omega) as ⟨f1, hf1⟩
  step with digest_rows_spec _ digest1 hlow' hdigest (by omega) as ⟨f2, hf2⟩
  step with fp_add_spec hf2 hup as ⟨f3, hf3⟩
  refine Agrees.pure ⟨⟨?_, ?_⟩, hc1, hc2, hc3, ⟨g1, by rw [show P.e + 12 = hx.val + 10 + 4 + 2 by omega]; exact t1, t2, t3⟩, g2, hpw⟩ h9
  · show IsF f1 (∑ y ∈ range (2 ^ P.r), eqR P.r (fun k => f.xz (P.e + k)) y * A.of (Flat203.Reg.sumsOf P lw hi y))
    rw [sum_congr rfl fun y _ => congrArg (eqR P.r (fun k => f.xz (P.e + k)) y * ·) (of_congr (A := A) (w := fun i =>
      if y < 2 ^ P.r ∧ i < dq + dp then (lw.getD ((dq + dp) * y + i) 0).val else 0) fun i hi' => by
        rw [Flat203.Reg.sumsOf, if_neg (show ¬ 9 ≤ i from (show i < 9 from hi').not_ge), Nat.add_zero]; rfl)]
    exact hf1
  · show IsG f3 (∑ y ∈ range (2 ^ P.r), eqR P.r (fun k => f.yz (P.e + k)) y * B.of fun k => Flat203.Reg.sumsOf P lw hi y (9 + k))
    rw [sum_mul, ← sum_add_distrib] at hf3
    refine (congrArg (IsG f3) (sum_congr rfl fun y _ => ?_)).mp hf3
    rw [mul_assoc, ← mul_add, ← of_scale (A := B) (u := fun i => 2 ^ 64 * Aggregate.Registered.field (numbers hi)
      ((P.top - 64) * (5 * y + i)) (P.top - 64)) fun i _ => by rw [hi5, fp_cast_mod, e64, Nat.cast_mul, mul_comm]]
    refine congrArg _ (of_add fun i _ => ?_).symm
    rw [Flat203.Reg.sumsOf, if_pos (Nat.le_add_right 9 i), Nat.add_sub_cancel_left, Nat.cast_add]
    rfl

end Refine.FlatRegistered.Code
