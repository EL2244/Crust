import Refine.Serac.Statement.Nonces
import Refine.Serac.Proof.Turns
import Refine.Serac.Proof.Profile.Facts
import Refine.SeedEngine.Proof.Keys
/-! # The nonces at a pass -/
noncomputable section
namespace Refine.Serac.Proof.Nonces
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust serac Refine.SeedEngine Classical
open seed_engine (Abort run.Run store.Data keys.Keys)
open seed_engine.program (Plan Wire Public Place)
open Refine.SeedEngine.Batch (Ring node shown step lanesOf)
open Refine.NunatakCores (deg Serves)
open Turn Refine.Serac.Nonces
open _root_.MoulinCores (up)
variable {r : run.Run} {l : nonces.Slot}

theorem scaled (w : Array U64 8#usize) (k : Usize) : nonces.weighed_loop ⟨0#usize, 8#usize⟩ k w
    ⦃ v => ∀ m ≤ 8, elG m 17 v = (k.val : GR m 17) * elG m 17 w ⦄ := by
  unfold nonces.weighed_loop
  refine spec_mono (fill_loop _ (fun j (x : U64) => x.val = (w.val[j]!).val * k.val % 2 ^ 64) _ _ w (by simp) (by simp) ?_ ?_) fun v hv m hm => ?_
  · intro i it it' x _ hi en _ old
    have hi : i.val < 8 := by simpa using hi
    simp only [nonces.weighed_loop.body, en, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    refine ⟨c, ?_, by rw [hd]⟩
    have eb : b.val = k.val := by rw [hb]; exact UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by
      rcases System.Platform.numBits_eq with e | e <;> simp [UScalarTy.numBits, e])
    rw [hc, core.num.U64.wrapping_mul_val_eq, eb, ha, ← old i (.inr le_rfl), getElem!_pos x.val _ (by simpa using hi)]
    simp [UScalar.size, UScalarTy.numBits, U64.size_eq]
  · intro it it' x en
    simp [nonces.weighed_loop.body, en]
  · simp only [elG, along, Finset.mul_sum, ← mul_assoc]
    refine Finset.sum_congr rfl fun c hc => ?_
    have hc : c < 8 := (Finset.mem_range.1 hc).trans_le hm
    have e := hv.1 c (by simp) (by simpa using hc)
    rw [getElem!_pos v.val _ (by simpa using hc), getElem!_pos w.val _ (by simpa using hc)] at e
    rw [getElem!_pos (nats v.val) _ (by simpa [nats] using hc), getElem!_pos (nats w.val) _ (by simpa [nats] using hc)]
    simp only [nats, List.getElem_map, e]
    generalize (w.val[c]'(by simpa using hc)).val = a
    rw [cast_mod (by norm_num) (c := (k.val * a : ℕ)) (k := -(a * k.val / 2 ^ 64 : ℕ)) (by
      have := congrArg (Nat.cast : ℕ → ℤ) (Nat.mod_add_div (a * k.val) (2 ^ 64))
      push_cast at this ⊢; linarith)]
    push_cast; rfl
theorem weighed_spec {p a} (s me k : Usize) (S : U32) (ht : Valid r.plan.terms) (hs : Serves r.plan.terms p.cores) (hp : Row p) (h1 : s.val < slots p)
    (h2 : S.val < 2 ^ N p) (h3 : me.val < N p) (e : (point l.x >>= ring (degreeOf r.plan.terms) 17) r = some (.ok a, r)) :
    nonces.weighed r l s S me k ⦃ v => (nats v.val.val).map (· % 2 ^ 17) = a.map fun y =>
      prG _ 17 ((k.val : GR _ 17) * weight (pointG _ 17) (slotG r.plan.terms 17 s.val) S.val me.val * y) ⦄ := by
  obtain ⟨x, p1, p2⟩ := (reads_point _).bind e
  obtain ⟨v, a1, a2, -, -, rfl⟩ := ring_some p2
  obtain ⟨hm, big⟩ := SeedEngine.Proof.degree_of ht
  have en : r.plan.terms.n.val = N p := congrArg _ hs.1
  have es : r.plan.terms.slots.val = slots p := congrArg _ hs.2.2
  have := hp.sizes
  unfold nonces.weighed
  simp only [run.Run.impl.plan, Plan.impl.terms, bind_tc_ok]
  step with SeedEngine.Proof.small_spec _ ht as ⟨e1, he1⟩
  step with SeedEngine.Proof.slot_spec _ s ht (by omega) as ⟨i, hi0⟩
  obtain ⟨hi1, hi2⟩ := hi0
  step with lagrangeG' (h := N p) he1 (by omega) h2 hi1 h3 (by omega) as ⟨w, hw0⟩
  have hw := hw0.2
  step with scaled as ⟨w', hw'⟩
  step with SeedEngine.Proof.small_spec _ ht as ⟨e2, he2⟩
  rw [wide_eq p1 a1, bind_tc_ok]
  step with firstG' (count := x.2) he2 v.deref w' (by rw [deref_val, a2]) as ⟨u, u1, u2⟩
  step as ⟨y, hy⟩
  have at' : inG (degreeOf r.plan.terms) 17 i.val = slotG r.plan.terms 17 s.val := by
    unfold slotG; unfold slotE at hi2
    split <;> rename_i c
    · rw [if_pos c] at hi2
      rw [SeedEngine.Proof.inE_inj hm hi1 (Nat.two_pow_pos _) (hi2.trans (by simp [inE, digits]))]; simp [inG, digits]
    · rw [if_neg c] at hi2
      rw [SeedEngine.Proof.inE_inj hm hi1 (by omega) hi2]
  rw [hy]
  refine List.ext_getElem (by simp [nats, u1, pointsG]) fun j j1 _ => ?_
  have j1 : j < x.2 := by simpa [nats, u1] using j1
  have := u2 17 (by norm_num) (by norm_num) j j1
  rw [getElem!_pos _ _ (by simpa [nats, u1] using j1), hw' _ hm.bounds.2.1, hw 17 (by norm_num), deref_val] at this
  simp only [at'] at this
  simpa [pointsG] using this

theorem up_eq {x : ℕ} (h : x < 2 ^ 17) : up (x : ℕ) = 330 * q * x + x / 2 ^ 16 := by
  rw [up, ZMod.val_cast_of_lt h]
  show ((330 * 2 ^ 17 * q + 1) * x + 2 ^ 16) / 2 ^ 17 = _
  rw [show (330 * 2 ^ 17 * q + 1) * x + 2 ^ 16 = (x + 2 ^ 16) + 330 * q * x * 2 ^ 17 by ring, Nat.add_mul_div_right _ _ (by norm_num)]
  omega
theorem product_spec (W : Words64) {a b x y} {n : ℕ} (k : Usize) (p1 : point (mask l 1) r = some (.ok a, r)) (p2 : primes a r = some (.ok x, r))
    (p3 : told l.shown r = some (.ok b, r)) (p4 : Turn.numbers b r = some (.ok y, r)) (h1 : x.length = 256 * n) (h2 : y.length = 256 * n)
    (h3 : ∀ z ∈ y, z < 2 ^ 17) (hk : k.val < n) : nonces.product r l k ⦃ u => u.val.length = 256 ∧ RedP u.val ∧
      u.val.map resP = ((List.zipWith (fun (y : Fp) (z : ℕ) => y + (up z : ℕ)) x y).drop (256 * k.val)).take 256 ⦄ := by
  obtain ⟨v, a1, a2, -, big, red, rfl⟩ := primes_some p2
  obtain ⟨w, b1, -, -, -, rfl⟩ := numbers_some p4
  have M := NunatakCores.Proof.Sim.max_eq W
  have lv : v.val.length = 256 * n := by simpa using h1
  have lw : w.val.length = 256 * n := by simpa [nats] using h2
  unfold nonces.product
  rw [array_get (by simp), bind_tc_ok, show l.mask.val[(1#usize : Usize).val]! = mask l 1 from rfl, wide_eq p1 a1, bind_tc_ok,
    public_wide_eq p3 b1, bind_tc_ok]
  step as ⟨out, ho⟩
  unfold nonces.product_loop
  refine index_loop _ (fun j (u : alloc.vec.Vec U64) => u.val.length = 256 ∧ ∀ i < j, IsP u.val[i]!
    (resP v.val[256 * k.val + i]! + (up (w.val[256 * k.val + i]!).val : ℕ))) _ _ _ out (by simp) ⟨by rw [ho, List.length_replicate], by simp⟩ ?_ ?_
  · rintro i it it' u hi en ⟨u1, u2⟩
    have hi : i.val < 256 := by simpa using hi
    simp only [nonces.product_loop.body, en, bind_tc_ok]
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨e, he⟩
    · simp; omega
    step as ⟨c', hc'⟩
    step as ⟨d', hd'⟩
    step as ⟨g, hg⟩
    · simp; omega
    have mem : g.val < 2 ^ 17 := h3 _ (List.mem_map_of_mem (by simp [hg]))
    step with upP' mem as ⟨t, t1, t2⟩
    step with addP' (x := resP e) (y := resP t) ⟨red _ (by simp [he]), rfl⟩ ⟨t2, rfl⟩ as ⟨z, hz⟩
    step as ⟨_, back, _, hb⟩
    refine ⟨_, rfl, by simp [hb, u1], fun j hj => ?_⟩
    by_cases c : j = i.val
    · subst c
      rw [getElem!_pos v.val _ (by omega), getElem!_pos w.val _ (by omega)]
      simp only [deref_val, hd, hc, hd', hc'] at he hg
      rw [← he, ← hg, up_eq mem, ← t1]
      simpa [hb, u1, hi, resP] using hz
    · simpa [hb, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using u2 j (by omega)
  · rintro it it' u en ⟨u1, u2⟩
    simp only [nonces.product_loop.body, en, bind_tc_ok]
    refine .ret ⟨_, rfl, u1, fun z hz => ?_, List.ext_getElem (by simp [u1, lv, lw, nats]; omega) fun i i1 _ => ?_⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
      simpa [hi] using (u2 i (by simpa [u1] using hi)).1
    · have i1 : i < 256 := by simpa [u1] using i1
      have := (u2 i (by simpa using i1)).2
      rw [getElem!_pos u.val _ (by omega), getElem!_pos v.val _ (by omega), getElem!_pos w.val _ (by omega)] at this
      simpa [nats] using this
theorem share_spec (W : Words64) (shares : Slice (zeroize.Zeroizing (alloc.vec.Vec U64))) (s k : Usize) {n : ℕ} (hs : s.val < shares.val.length)
    (hl : shares.val[s.val].val.val.length = 1280 * n) (hn : n ≤ 128) (hk : k.val < n) : nonces.share_of shares s k ⦃ u =>
      nats u.val = (((nats shares.val[s.val].val.val).map (· % 2 ^ 17)).drop (1280 * k.val)).take 1280 ⦄ := by
  have M := NunatakCores.Proof.Sim.max_eq W
  have := nonce_val
  unfold nonces.share_of
  step as ⟨b, hb⟩
  rw [if_neg (by rw [hb]; simp; intro e; simp [e] at hs)]
  step as ⟨out, ho⟩
  unfold nonces.share_of_loop
  refine index_loop _ (fun j (u : alloc.vec.Vec U32) => u.val.length = 1280 ∧ ∀ i < j, (u.val[i]!).val =
    (shares.val[s.val].val.val[1280 * k.val + i]!).val % 2 ^ 17) _ _ _ out (by simp) ⟨by rw [ho, List.length_replicate, nonce_val], by simp⟩ ?_ ?_
  · rintro i it it' u hi en ⟨u1, u2⟩
    simp only [nonces.share_of_loop.body, en, bind_tc_ok]
    step as ⟨z, hz⟩
    step as ⟨v, hv⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    subst hv hz
    step as ⟨e, he⟩
    step with maskG' (n := 17#usize) (by simp) as ⟨g, hg⟩
    step as ⟨t, ht⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨y, hy⟩
    have et : t.val = e.val % 2 ^ 17 := by rw [ht, UScalar.val_and, hg]; exact Nat.and_two_pow_sub_one_eq_mod _ _
    have ey : y.val = t.val := by rw [hy]; rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
    refine ⟨_, rfl, by simp [hb, u1], fun j hj => ?_⟩
    by_cases c : j = i.val
    · subst c
      rw [getElem!_pos shares.val[s.val].val.val _ (by omega)]
      simp only [hd, hc, nonce_val] at he
      simp [hb, u1, show i.val < 1280 by omega, ey, et, he]
    · simpa [hb, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c)] using u2 j (by omega)
  · rintro it it' u en ⟨u1, u2⟩
    simp only [nonces.share_of_loop.body, en, bind_tc_ok]
    refine .ret ⟨_, rfl, List.ext_getElem (by simp [u1, hl, nats]; omega) fun i i1 _ => ?_⟩
    have i1 : i < 1280 := by simpa [u1, nats] using i1
    have := u2 i (by omega)
    rw [getElem!_pos u.val _ (by omega), getElem!_pos shares.val[s.val].val.val _ (by omega)] at this
    simpa [nats] using this

/-- What made reads in one slot. -/
def Slotted (r : run.Run) (sh : key.Share) (L : nonces.Layout) (x : nonces.Slot × ℕ) (y : List ℕ × List Fp) : Prop :=
  let (p, S, t, n) := (sh.group.profile, L.sets.1.val, r.plan.terms, inSlot sh.group.profile L.count.val x.2)
  (if S.testBit sh.me.val then ∃ a, (point x.1.x >>= ring (degreeOf t) 17) r = some (.ok a, r) ∧ a.length = 1280 * n ∧
    y.1 = a.map fun y => prG _ 17 ((p.scale.val : GR _ 17) * weight (pointG _ 17) (slotG t 17 x.2) S sh.me.val * y) else y.1 = []) ∧
  ∃ a b u e, point (mask x.1 1) r = some (.ok a, r) ∧ primes a r = some (.ok u, r) ∧ told x.1.shown r = some (.ok b, r) ∧
    Turn.numbers b r = some (.ok e, r) ∧ u.length = 256 * n ∧ e.length = 256 * n ∧ (∀ z ∈ e, z < 2 ^ 17) ∧
    y.2 = List.zipWith (fun (y : Fp) (z : ℕ) => y + (up z : ℕ)) u e
theorem made_parts {sh L z} (e : made sh L r = some z) : Valid r.plan.terms ∧ Serves r.plan.terms sh.group.profile.cores ∧
    ∃ all, List.Forall₂ (Slotted r sh L) L.slots.val.zipIdx all ∧ z.1 = .ok ((List.range L.count.val).map fun y =>
      let (s, i) := seat sh.group.profile y
      (⟨L.sets.1.val, L.sets.2.val, (all[s]!.1.drop (1280 * i)).take 1280, (all[s]!.2.drop (256 * i)).take 256⟩ : Nonce)) := by
  unfold made at e
  obtain ⟨⟨v, s⟩, e⟩ := need_bind (plan_bind e)
  have rd (x : nonces.Slot × ℕ) : Reads (if L.sets.1.val.testBit sh.me.val then ring (degreeOf r.plan.terms) 17 =<< point x.1.x else pure []) := by
    split
    · exact (reads_point _).then (reads_ring _ _)
    · exact reads_pure _
  have each := fun (x : nonces.Slot × ℕ) (_ : x ∈ L.slots.val.zipIdx) => (rd x).then fun a => (reads_point (mask x.1 1)).then fun b =>
    (reads_primes b).then fun u => (reads_told x.1.shown).then fun c => (reads_numbers c).then fun e =>
    (reads_need ((L.sets.1.val.testBit sh.me.val → a.length = 1280 * inSlot sh.group.profile L.count.val x.2) ∧
      u.length = 256 * inSlot sh.group.profile L.count.val x.2 ∧ e.length = 256 * inSlot sh.group.profile L.count.val x.2 ∧
      ∀ y ∈ e, y < 2 ^ 17)).then fun _ => reads_pure (a.map fun y => prG _ 17 ((sh.group.profile.scale.val : GR _ 17) *
        weight (pointG _ 17) (slotG r.plan.terms 17 x.2) L.sets.1.val sh.me.val * y), List.zipWith (fun (y : Fp) (z : ℕ) => y + (up z : ℕ)) u e)
  obtain ⟨all, f, e⟩ := (Reads.mapM each).bind e
  refine ⟨v, s, all, (mapM_reads each f).imp fun x y g => ?_, congrArg (·.1) (pure_some e)⟩
  obtain ⟨a, p0, g⟩ := (rd x).bind g
  obtain ⟨b, p1, g⟩ := (reads_point _).bind g
  obtain ⟨u, p2, g⟩ := (reads_primes _).bind g
  obtain ⟨c, p3, g⟩ := (reads_told _).bind g
  obtain ⟨e, p4, g⟩ := (reads_numbers _).bind g
  obtain ⟨⟨l1, l2, l3, l4⟩, g⟩ := need_bind g
  cases pure_some g
  refine ⟨?_, b, c, u, e, p1, p2, p3, p4, l2, l3, l4, rfl⟩
  split <;> rename_i t
  · rw [if_pos t] at p0; exact ⟨a, p0, l1 t, rfl⟩
  · rw [if_neg t] at p0; cases pure_some p0; rfl
theorem made_spec (W : Words64) {sh} {b : nonces.Batch} {z} (hs : FitShare sh) (hb : Shaped sh.group.profile b.layout)
    (e : made sh b.layout b.run = some z) : ∃ y, z.1 = .ok y ∧
      nonces.Batch.made b sh ⦃ v => List.Forall₂ IsNonce v.val y ∧ ∀ x ∈ v.val, FitNonce sh.group.profile sh.me.val x ⦄ := by
  obtain ⟨ht, serves, all, each, ez⟩ := made_parts e
  refine ⟨_, ez, ?_⟩
  have hp := hs.group.row
  have := hp.sizes
  have me := hs.me
  have M := NunatakCores.Proof.Sim.max_eq W
  have es : b.run.plan.terms.slots.val = slots sh.group.profile := congrArg _ serves.2.2
  have ls : b.layout.slots.val.length = min (slots sh.group.profile) b.layout.count.val := by rw [hb.slots.1]; simp [filled]
  have la : all.length = b.layout.slots.val.length := by simpa using each.length_eq.symm
  have at' (s) (h : s < b.layout.slots.val.length) : Slotted b.run sh b.layout (b.layout.slots.val[s], s) all[s]! := by
    have := each.get (i := s) (by simpa using h) (by omega)
    rw [getElem!_pos all s (by omega)]
    simpa using this
  have few (s) : inSlot sh.group.profile b.layout.count.val s ≤ 128 := (List.length_filter_le ..).trans (by simpa using hb.sets.2.2)
  unfold nonces.Batch.made
  simp only [run.Run.impl.plan, Plan.impl.terms, bind_tc_ok, pair_eq]
  step as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have c := Batch.Proof.bit_one hi hj
  refine spec_bind (Pₘ := fun n : Usize => n.val = if b.layout.sets.1.val.testBit sh.me.val then b.layout.slots.val.length else 0) ?_ fun n hn => ?_
  · cases t : b.layout.sets.1.val.testBit sh.me.val <;> rw [t] at c
    · rw [if_neg (by scalar_tac)]; exact .ret rfl
    · rw [if_pos (by scalar_tac)]; exact .ret (by simp)
  refine spec_bind (Pₘ := fun v : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U64)) => v.val.length = n.val ∧
    ∀ s (h : s < v.val.length), (nats v.val[s].val.val).map (· % 2 ^ 17) = all[s]!.1) ?_ ?_
  · unfold nonces.Batch.made_loop0
    refine index_loop _ (fun k (v : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U64))) => v.val.length = k ∧
      ∀ s (h : s < v.val.length), (nats v.val[s].val.val).map (· % 2 ^ 17) = all[s]!.1) _ _ _ _ (by simp) (by simp) ?_ ?_
    · rintro s it it' v hi en ⟨v1, v2⟩
      have t : b.layout.sets.1.val.testBit sh.me.val := by_contra fun t => by simp [t] at hn; scalar_tac
      have hi : s.val < b.layout.slots.val.length := by simpa [hn, t] using hi
      obtain ⟨a, p0, -, ea⟩ := (if_pos t).mp (at' s hi).1
      simp only [nonces.Batch.made_loop0.body, en, bind_tc_ok, pair_eq, cell_eq (List.getElem?_eq_getElem hi)]
      step with weighed_spec s sh.me sh.group.profile.scale b.layout.sets.1 ht serves hp (by omega) hb.sets.1.2 me p0 as ⟨w, hw⟩
      step as ⟨v', hv⟩
      refine ⟨_, rfl, by simp [hv, v1], fun k hk => ?_⟩
      by_cases lt : k < v.val.length
      · simpa [hv, List.getElem_append_left lt] using v2 k lt
      · obtain rfl : k = s.val := by simp [hv] at hk; omega
        simp only [hv, ea, ← hw]
        rw [List.getElem_append_right (by omega)]; simp
    · rintro it it' v en h
      simp only [nonces.Batch.made_loop0.body, en, bind_tc_ok, pair_eq]
      exact .ret ⟨_, rfl, h⟩
  rintro shares ⟨s1, s2⟩
  unfold nonces.Batch.made_loop1
  refine index_loop _ (fun k (v : alloc.vec.Vec items.Nonce) => List.Forall₂ IsNonce v.val ((List.range k).map fun y =>
      let (s, i) := seat sh.group.profile y
      (⟨b.layout.sets.1.val, b.layout.sets.2.val, (all[s]!.1.drop (1280 * i)).take 1280, (all[s]!.2.drop (256 * i)).take 256⟩ : Nonce)) ∧
    ∀ x ∈ v.val, FitNonce sh.group.profile sh.me.val x) _ _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · rintro y it it' v hy en ⟨v1, v2⟩
    obtain ⟨k1, k2⟩ := seat_lt (κ := slots sh.group.profile) (by omega) hy
    have lv : v.val.length = y.val := by simpa using v1.length_eq
    have := hb.sets.2.2
    simp only [nonces.Batch.made_loop1.body, en, bind_tc_ok, pair_eq]
    step as ⟨s, hs'⟩
    step as ⟨k, hk⟩
    rw [es] at hs' hk
    have hs : s.val < b.layout.slots.val.length := by omega
    obtain ⟨first, a, c, u, e, p1, p2, p3, p4, l1, l2, l3, ey⟩ := at' s hs
    rw [← hs', ← hk] at k1
    step as ⟨sl, hsl⟩
    subst hsl
    step with product_spec W k p1 p2 p3 p4 l1 l2 l3 k1 as ⟨w, w1, w2, w3⟩
    refine spec_bind (Pₘ := fun x : alloc.vec.Vec U32 => nats x.val = (all[s.val]!.1.drop (1280 * k.val)).take 1280 ∧
      x.val.length = (if b.layout.sets.1.val.testBit sh.me.val then 1280 else 0) ∧ ∀ a ∈ x.val, a.val < 2 ^ 17) ?_ ?_
    · split at first <;> rename_i t
      · obtain ⟨a, -, l0, ea⟩ := first
        have h1 : s.val < shares.val.length := by rw [s1, hn, if_pos t]; exact hs
        have h2 := s2 s h1
        have h3 : shares.val[s.val].val.val.length = 1280 * inSlot sh.group.profile b.layout.count.val s.val := by
          simpa [nats, l0] using congrArg List.length (h2.trans ea)
        refine spec_mono (share_spec W shares.deref s k (by simpa using h1) (by simpa using h3) (few _) k1) fun x hx => ?_
        simp only [deref_val] at hx
        refine ⟨h2 ▸ hx, ?_, fun a ha => ?_⟩
        · have := congrArg List.length hx
          have k1 : k.val < inSlot sh.group.profile b.layout.count.val s.val := k1
          simp [nats, h3] at this
          rw [if_pos t]; omega
        · obtain ⟨d, -, hd⟩ := List.mem_map.1 (List.mem_of_mem_drop (List.mem_of_mem_take (hx ▸ show a.val ∈ nats x.val from List.mem_map_of_mem ha)))
          rw [← hd]; exact Nat.mod_lt _ (by norm_num)
      · have : shares.val = [] := List.length_eq_zero_iff.1 (by rw [s1, hn, if_neg t])
        unfold nonces.share_of
        step as ⟨d, hd⟩
        rw [if_pos (by simp [hd, this])]
        rw [first]
        exact .ret (by simp [t, nats])
    rintro x ⟨x1, x2, x3⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, ?_, fun a ha => ?_⟩
    · rw [hv, List.range_succ, List.map_append]
      refine List.rel_append v1 (.cons ⟨rfl, rfl, ?_, w2, ?_⟩ .nil)
      · simpa [seat, hs', hk] using x1
      · rw [← ey] at w3
        simpa [seat, hs', hk] using w3
    · rcases List.mem_append.1 (hv ▸ ha) with h | h
      · exact v2 a h
      · obtain rfl := List.mem_singleton.1 h
        exact ⟨⟨hb.sets.1, hb.sets.2.1⟩, ⟨x2, x3⟩, w1, w2⟩
  · rintro it it' v en h
    simp only [nonces.Batch.made_loop1.body, en, bind_tc_ok, pair_eq]
    exact .ret ⟨_, rfl, h⟩

end Refine.Serac.Proof.Nonces
