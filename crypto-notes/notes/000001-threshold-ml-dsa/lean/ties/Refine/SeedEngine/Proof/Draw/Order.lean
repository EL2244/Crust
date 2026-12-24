import Refine.SeedEngine.Proof.Draw.Base
/-! # The held sets and their weights -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Draw
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Refine.Mldsa (read)

theorem setAt_eq {k : keys.Keys} {i : ℕ} (hi : i < k.sets.val.length) : setAt k i = (k.sets.val[i]).val := by
  rw [setAt, getElem!_pos (nats k.sets.val) i (by simpa using hi)]; simp [nats]
theorem setAt_lt {k : keys.Keys} (hk : Keyed k) {i : ℕ} (hi : i < k.sets.val.length) : setAt k i < 2 ^ k.terms.n.val :=
  hk.sets.2 _ (by rw [setAt, getElem!_pos (nats k.sets.val) i (by simpa using hi)]; exact List.getElem_mem _)
theorem sets_count {k : keys.Keys} (hk : Keyed k) : k.sets.val.length ≤ 2 ^ 31 := hk.sets.1.trans (by norm_num)
theorem n_lt {t : keys.Terms} (h : Valid t) : t.n.val < 2 ^ degreeOf t := by
  have := (degree_of h).2; have := h.2.2.2.2.1; omega
theorem isE_coords {m : ℕ} (hm : Degree m) {r : U8} {y : K} (h : IsE m r y) : r.val = coords m y := by
  rw [← h.2, coords_inE hm h.1]
/-- The byte is the weight in E. -/
theorem weightE_spec {k : keys.Keys} (hk : Keyed k) {slot i : ℕ} (hs : slot < k.terms.slots.val) (hi : i < k.sets.val.length) :
    weightE k slot i < 2 ^ degreeOf k.terms ∧ inE (degreeOf k.terms) (weightE k slot i) =
      phi (pointE (degreeOf k.terms)) (slotE k.terms slot) (setAt k i) k.me.val := by
  obtain ⟨e, -, he⟩ := spec_imp_exists (small_spec k.terms hk.valid)
  have h1 : (⟨BitVec.ofNat _ slot⟩ : Usize).val = slot := usize_mk_val slot (by have := k.terms.slots.hBounds; scalar_tac)
  obtain ⟨a, -, ha⟩ := spec_imp_exists (slot_spec k.terms _ hk.valid (h1 ▸ hs))
  have hme := hk.me
  have hn := hk.valid.2.2.1
  obtain ⟨r, -, hr⟩ := spec_imp_exists (phiE_spec k.terms.n.val e k.sets.val[i] k.me a he ha (n_lt hk.valid)
    (setAt_eq hi ▸ setAt_lt hk hi) hme (by omega))
  rw [h1, ← setAt_eq hi] at hr
  rw [weightE, ← isE_coords he.1 hr]
  exact hr
/-- φ is the product of the φ of the members. -/
theorem phi_members {R : Type} [CommRing R] (x : ℕ → R) (a : R) (U j : ℕ) : phi x a U j = ∏ v ∈ members U, phi x a (2 ^ v) j :=
  Finset.prod_congr rfl fun v hv => by rw [phi, members_two_pow (mem_members.1 hv).1, Finset.prod_singleton]
/-- n and n - 1 clear the lowest bit u of n. -/
theorem clear_low {n u : ℕ} (h1 : n.testBit u) (h0 : ∀ v < u, n.testBit v = false) (v : ℕ) :
    (n &&& (n - 1)).testBit v = (n.testBit v && decide (v ≠ u)) := by
  have e : n % 2 ^ (u + 1) = 2 ^ u := Nat.eq_of_testBit_eq fun w => by
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow]
    rcases Nat.lt_trichotomy w u with c | rfl | c
    · simp [h0 w c, c.ne']
    · simp [h1]
    · simp [c.ne, show ¬ w < u + 1 by omega]
  have p : 0 < 2 ^ u := Nat.two_pow_pos u
  have p2 : 2 ^ (u + 1) = 2 * 2 ^ u := by ring
  have e1 : n = 2 ^ (u + 1) * (n / 2 ^ (u + 1)) + 2 ^ u := by rw [← e, Nat.div_add_mod]
  have e2 : n - 1 = 2 ^ (u + 1) * (n / 2 ^ (u + 1)) + (2 ^ u - 1) := by omega
  rw [Nat.testBit_and, e2, Nat.testBit_two_pow_mul_add _ (by omega), Nat.testBit_two_pow_sub_one]
  by_cases c : v < u + 1
  · rw [if_pos c]
    rcases Nat.lt_succ_iff_lt_or_eq.1 c with c | rfl
    · simp [h0 v c]
    · simp
  · rw [if_neg c, Nat.testBit_div_two_pow, show v - (u + 1) + (u + 1) = v by omega]
    simp [show v ≠ u by omega]
/-- The lowest bit of a word that is not zero. -/
theorem low32_spec (x : U32) (h : x.val ≠ 0) : core.num.U32.trailing_zeros x ⦃ u => u.val < 32 ∧ x.val.testBit u.val ∧
    ∀ v < u.val, x.val.testBit v = false ⦄ := by
  have hx : x.val < 2 ^ 32 := by scalar_tac
  have hlt : (List.range 32).findIdx x.val.testBit < (List.range 32).length := by
    refine List.findIdx_lt_length_of_exists ?_
    obtain ⟨v, hv⟩ := Nat.exists_testBit_of_ne_zero h
    refine ⟨v, List.mem_range.2 (by_contra fun c => ?_), hv⟩
    rw [Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))] at hv
    exact absurd hv (by simp)
  have h32 : (List.range 32).findIdx x.val.testBit < 32 := by simpa using hlt
  rw [core.num.U32.trailing_zeros, spec_ok, u32_mk_val _ (by omega)]
  refine ⟨h32, by simpa using List.findIdx_getElem (w := hlt), fun v hv => ?_⟩
  simpa using List.not_of_lt_findIdx hv
theorem members_clear {n u : ℕ} (h1 : n.testBit u) (h0 : ∀ v < u, n.testBit v = false) : members (n &&& (n - 1)) = (members n).erase u := by
  ext v; simp only [mem_members, clear_low h1 h0, Finset.mem_erase, Bool.and_eq_true, decide_eq_true_eq]; tauto
/-- The groups of a list by a key, in any order of the keys, hold the items of the list. -/
theorem perm_groups {α : Type} (H : List α) (key : α → ℕ) (l : List ℕ) (hl : l.Nodup) (hk : ∀ x ∈ H, key x ∈ l) :
    (l.flatMap fun a => H.filter (key · = a)).Perm H := by
  refine List.perm_iff_count.2 fun x => ?_
  rw [List.count_flatMap, ← List.sum_toFinset _ hl]
  by_cases c : x ∈ H
  · rw [Finset.sum_eq_single (key x)]
    · exact List.count_filter (by simp)
    · exact fun b _ hb => List.count_eq_zero_of_not_mem (by simp [List.mem_filter, Ne.symm hb])
    · exact fun h => absurd (List.mem_toFinset.2 (hk x c)) h
  · rw [List.count_eq_zero_of_not_mem c]
    exact Finset.sum_eq_zero fun b _ => List.count_eq_zero_of_not_mem (by simp [List.mem_filter, c])
theorem gray : ((List.range 256).map fun r => r ^^^ (r >>> 1)).Nodup ∧ ∀ a < 256, a ∈ (List.range 256).map fun r => r ^^^ (r >>> 1) := by
  decide +kernel
theorem knows_spec (k : keys.Keys) (G : Region) (h : k.me.val < 32) : draw.knows k G ⦃ b => (b = true ↔ Owns G.family k.me.val) ⦄ := by
  unfold draw.knows
  split <;> rename_i e <;> rw [e]
  · simp [Owns]
  · simp only [Owns, spec_ok, decide_eq_true_eq]
    exact ⟨fun c => c ▸ rfl, fun c => UScalar.eq_of_val_eq c.symm⟩
  · step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have := bit_one ha hb
    simp only [Owns, decide_eq_true_eq, UScalar.eq_equiv, this]
    cases Nat.testBit _ k.me.val <;> simp
theorem family_among {S U e y} (all : Slice draw.Held) (G : Region) (h : Lists S U e y all.val) (hG : ∀ p V, G.family = .Known p V → p.val < 32) :
    draw.family all G ⦃ v => Lists (S.filter fun i => InFamily G.family (U i)) U e y v.val ∧ ∀ x ∈ v.val, x ∈ all.val ⦄ := by
  unfold draw.family draw.family_loop
  refine index_loop _ (fun i (v : alloc.vec.Vec draw.Held) => v.val = (all.val.take i).filter fun x => InFamily G.family x.set.val)
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' v hi n I
    have hi : i.val < all.val.length := by simpa using hi
    have hl : v.val.length ≤ i.val := by rw [I]; exact (List.length_filter_le ..).trans (by simp)
    have := all.property
    simp only [draw.family_loop.body, n, bind_tc_ok]
    step as ⟨x, hx⟩
    step with holds_spec as ⟨b, hb⟩
    split
    · step as ⟨x', hx'⟩
      step as ⟨v', hv⟩
      refine ⟨_, rfl, ?_⟩
      rw [hv, I, List.take_add_one, List.getElem?_eq_getElem hi, List.filter_append, ← hx, hx', ← hx]
      simp [hb.1 ‹_›]
    · refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [I, List.take_add_one, List.getElem?_eq_getElem hi, List.filter_append, ← hx]
      simp [mt hb.2 ‹_›]
  · intro it it' v n I
    simp only [draw.family_loop.body, n, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [show (Slice.len all).val = all.val.length by simp, List.take_length] at I
    rw [I]
    refine ⟨⟨h.once.sublist (List.filter_sublist.map _), ?_, fun x hx => h.each x (List.mem_of_mem_filter hx)⟩,
      fun x hx => List.mem_of_mem_filter hx⟩
    ext i
    simp only [← h.all, List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨x, ⟨h1, h2⟩, rfl⟩; exact ⟨⟨x, h1, rfl⟩, (h.each x h1).1 ▸ h2⟩
    · rintro ⟨⟨x, h1, rfl⟩, h2⟩; exact ⟨x, ⟨h1, (h.each x h1).1 ▸ h2⟩, rfl⟩
theorem family_spec {S U e y} (all : Slice draw.Held) (G : Region) (h : Lists S U e y all.val) (hG : ∀ p V, G.family = .Known p V → p.val < 32) :
    draw.family all G ⦃ v => Lists (S.filter fun i => InFamily G.family (U i)) U e y v.val ⦄ :=
  spec_mono (family_among all G h hG) fun _ h => h.1
/-- A reading I of words in a ring with the points x, which the calls modulo p keep. -/
structure Shorts {R : Type} [CommRing R] (I : U32 → R → Prop) (x : ℕ → R) : Prop where
  one : I 1#u32 1
  mul : ∀ a b y z, I a y → I b z → fp.mul a b ⦃ r => I r (y * z) ⦄
  phi : ∀ (U : U32) (j s : Usize), j.val < 32 → s.val ≤ 32 → fp.phi_at U j s ⦃ r => I r (phi x (-s.val) U.val j.val) ⦄
variable {R : Type} [CommRing R] {I : U32 → R → Prop} {pt : ℕ → R}
/-- Row u of the table holds the products with the ratio. -/
theorem order_row {m : ℕ} {e : small.Small} (he : IsSmall e m) (n : Usize) (hn : n.val = 2 ^ m) (t : alloc.vec.Vec (Array U8 256#usize))
    (u : Usize) (hu : u.val < t.val.length) (ratio : U8) {x : K} (hx : IsE m ratio x) :
    draw.order_loop0_loop0 ⟨0#usize, n⟩ e.m e.low t u ratio ⦃ r => r.val.length = t.val.length ∧
      (∀ v, v ≠ u.val → r.val[v]! = t.val[v]!) ∧ ∀ a < 2 ^ m, IsE m (r.val[u.val]!).val[a]! (inE m a * x) ⦄ := by
  have h8 : 2 ^ m ≤ 256 := Nat.pow_le_pow_right (n := 2) (by norm_num) he.1.bounds.2.1
  unfold draw.order_loop0_loop0
  refine index_loop _ (fun i (r : alloc.vec.Vec (Array U8 256#usize)) => r.val.length = t.val.length ∧
      (∀ v, v ≠ u.val → r.val[v]! = t.val[v]!) ∧ ∀ a < i, IsE m (r.val[u.val]!).val[a]! (inE m a * x)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro a it it' r ha nx ⟨l, p, s⟩
    simp only [draw.order_loop0_loop0.body, nx, bind_tc_ok]
    step as ⟨b, hb⟩
    have hb : b.val = a.val := by rw [hb]; scalar_tac
    step with mulE_spec (m := m) (x := inE m a.val) (y := x) e b ratio he ⟨by omega, by rw [hb]⟩ hx as ⟨c, hc⟩
    step as ⟨row, back, h1, h2⟩
    step as ⟨row', h3⟩
    have h1 : row = r.val[u.val]! := by rw [h1]; simp_lists
    refine ⟨_, rfl, by simp [h2, l], fun v hv => ?_, fun a' ha' => ?_⟩
    · rw [← p v hv, h2]; simp_lists
    · have : (back row').val[u.val]! = row' := by
        rw [h2, alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]; rfl
      rw [this, h3]
      by_cases c : a' = a.val
      · subst c; rw [Array.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by have := row.property; scalar_tac)]; exact hc
      · rw [Residue.set_other _ _ _ (Ne.symm c), h1]; exact s a' (by omega)
  · rintro it it' r nx ⟨l, p, s⟩
    simp only [draw.order_loop0_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, p, fun a ha => s a (by omega)⟩
/-- The tables of the single holders. -/
structure Singles (I : U32 → R → Prop) (pt : ℕ → R) (k : keys.Keys) (slot upto : ℕ) (t : alloc.vec.Vec (Array U8 256#usize)) (r s : alloc.vec.Vec U32) : Prop where
  length : t.val.length = k.terms.n.val ∧ r.val.length = k.terms.n.val ∧ s.val.length = k.terms.n.val
  small : ∀ u < upto, ∀ a < 2 ^ degreeOf k.terms, IsE (degreeOf k.terms) (t.val[u]!).val[a]!
    (inE (degreeOf k.terms) a * phi (pointE (degreeOf k.terms)) (slotE k.terms slot) (2 ^ u) k.me.val)
  residue : ∀ u < upto, IsQ r.val[u]! (phi pointQ (-slot) (2 ^ u) k.me.val)
  short : ∀ u < upto, I s.val[u]! (phi pt (-slot) (2 ^ u) k.me.val)
theorem order_singles (W : Words64) (C : Shorts I pt) {k : keys.Keys} (hk : Keyed k) (slot : Usize) (hs : slot.val < k.terms.slots.val) {e : small.Small}
    (he : IsSmall e (degreeOf k.terms)) {t r s} (h : Singles I pt k slot.val 0 t r s) :
    draw.order_loop0 ⟨0#usize, k.terms.n⟩ k.terms.n k.terms.f k.terms.holders k.terms.long k.terms.slots k.me slot e t r s
      ⦃ t' r' s' => Singles I pt k slot.val k.terms.n.val t' r' s' ⦄ := by
  have hn := hk.valid.2.2.1
  have hme := hk.me
  have hs' : slot.val ≤ 32 := by obtain ⟨_, _, _, _, _, _, _⟩ := hk.valid; omega
  have hm := he.1.bounds
  have em := he.2.1
  unfold draw.order_loop0
  refine index_loop _ (fun i (x : alloc.vec.Vec (Array U8 256#usize) × alloc.vec.Vec U32 × alloc.vec.Vec U32) =>
    Singles I pt k slot.val i x.1 x.2.1 x.2.2) _ _ _ (t, r, s) (by simp) h ?_ ?_
  · rintro u it it' ⟨t, r, s⟩ hu nx ⟨⟨l1, l2, l3⟩, p1, p2, p3⟩
    dsimp only at l1 l2 l3 p1 p2 p3
    have two : ∀ i : U32, i.val = 1 <<< u.val % U32.size → i.val = 2 ^ u.val := fun i hi => by
      rw [hi, Nat.one_shiftLeft, Nat.mod_eq_of_lt]
      rw [U32.size_eq]
      exact Nat.pow_lt_pow_right (by norm_num) (show u.val < 32 by omega)
    have lt : 2 ^ u.val < 2 ^ k.terms.n.val := Nat.pow_lt_pow_right (by norm_num) hu
    simp only [draw.order_loop0.body, nx, bind_tc_ok]
    step as ⟨i3, h3⟩
    step with C.phi i3 k.me slot (by omega) hs' as ⟨i4, h4⟩
    step as ⟨z, back, hz, hb⟩
    step as ⟨i5, h5⟩
    step with slot_spec k.terms slot hk.valid hs as ⟨a, ha⟩
    step with phiE_spec k.terms.n.val e i5 k.me a he ha (n_lt hk.valid) (two _ h5 ▸ lt) hme (by omega) as ⟨ratio, hr⟩
    have hb64 : e.m.val < UScalarTy.Usize.numBits := by rw [UScalarTy.numBits, show System.Platform.numBits = 64 from W]; omega
    step as ⟨i7, h7⟩
    have h7 : i7.val = 2 ^ degreeOf k.terms := by
      rw [h7, Nat.one_shiftLeft, em, Nat.mod_eq_of_lt]
      have : 2 ^ degreeOf k.terms ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) hm.2.1
      have := Usize.bounds_eq; scalar_tac
    step with order_row he i7 h7 t u (by omega) ratio hr as ⟨t', g1, g2, g3⟩
    step as ⟨i8, h8⟩
    step with phiQ_spec i8 k.me slot (by omega) hs' as ⟨y, hy⟩
    step as ⟨z1, back1, hz1, hb1⟩
    refine ⟨(_, _, _), rfl, ⟨g1.trans l1, by simp [hb1, l2], by simp [hb, l3]⟩, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_⟩
    · by_cases c : v = u.val
      · subst c; rw [← two _ h5]; exact g3
      · rw [g2 v c]; exact p1 v (by omega)
    · by_cases c : v = u.val
      · subst c
        have : (back1 y).val[u.val]! = y := by rw [hb1]; simp_lists
        rw [← two _ h8]; show IsQ (back1 y).val[u.val]! _; rw [this]; exact hy
      · have : (back1 y).val[v]! = r.val[v]! := by rw [hb1]; simp_lists
        show IsQ (back1 y).val[v]! _; rw [this]; exact p2 v (by omega)
    · by_cases c : v = u.val
      · subst c
        have : (back i4).val[u.val]! = i4 := by rw [hb]; simp_lists
        rw [← two _ h3]; show I (back i4).val[u.val]! _; rw [this]; exact h4
      · have : (back i4).val[v]! = s.val[v]! := by rw [hb]; simp_lists
        show I (back i4).val[v]! _; rw [this]; exact p3 v (by omega)
  · rintro it it' ⟨t, r, s⟩ nx I
    simp only [draw.order_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I⟩
/-- The weights of one set. -/
theorem order_one (C : Shorts I pt) {k : keys.Keys} (hk : Keyed k) {slot : ℕ} {t r s} (h : Singles I pt k slot k.terms.n.val t r s) (U : U32)
    (hU : U.val < 2 ^ k.terms.n.val) : draw.order_loop1_loop0 t r s 1#u8 1#u32 1#u32 U ⦃ a b c =>
      IsE (degreeOf k.terms) a (phi (pointE (degreeOf k.terms)) (slotE k.terms slot) U.val k.me.val) ∧
      IsQ b (phi pointQ (-slot) U.val k.me.val) ∧ I c (phi pt (-slot) U.val k.me.val) ⦄ := by
  have hm := (degree_of hk.valid).1
  have h8 : 2 ^ degreeOf k.terms ≤ 256 := Nat.pow_le_pow_right (n := 2) (by norm_num) hm.bounds.2.1
  obtain ⟨⟨l1, l2, l3⟩, p1, p2, p3⟩ := h
  rw [phi_members (pointE _), phi_members pointQ, phi_members pt]
  unfold draw.order_loop1_loop0
  refine loop.spec_decr_nat (fun x : U8 × U32 × U32 × U32 => x.2.2.2.val) (fun x => members x.2.2.2.val ⊆ members U.val ∧
    IsE (degreeOf k.terms) x.1 (∏ v ∈ members U.val \ members x.2.2.2.val,
      phi (pointE (degreeOf k.terms)) (slotE k.terms slot) (2 ^ v) k.me.val) ∧
    IsQ x.2.1 (∏ v ∈ members U.val \ members x.2.2.2.val, phi pointQ (-slot) (2 ^ v) k.me.val) ∧
    I x.2.2.1 (∏ v ∈ members U.val \ members x.2.2.2.val, phi pt (-slot) (2 ^ v) k.me.val)) _ _ _ ?_
    ⟨le_rfl, by simpa using isE_one hm, by simpa using Residue.isQ_one, by simpa using C.one⟩
  rintro ⟨a, b, c, left⟩ ⟨h1, h2, h3, h4⟩
  dsimp only at h1 h2 h3 h4
  simp only [draw.order_loop1_loop0.body]
  split
  · rename_i hl
    have hl : left.val ≠ 0 := by simpa [UScalar.eq_equiv] using hl
    step with low32_spec left hl as ⟨z, z1, z2, z3⟩
    step as ⟨u, hu⟩
    have hu : u.val = z.val := by rw [hu]; scalar_tac
    have mem : u.val ∈ members left.val := mem_members.2 ⟨by omega, hu ▸ z2⟩
    have un : u.val < k.terms.n.val := Finset.mem_range.1 (members_subset hU (h1 mem))
    step as ⟨row, hrow⟩
    have hrow : row = t.val[u.val]! := by rw [hrow]; simp_lists
    step as ⟨ia, hia⟩
    have hia : ia.val = a.val := by rw [hia]; scalar_tac
    have := h2.1
    step with Residue.at_spec row ia (show ia.val < 256 by omega) as ⟨a', ha'⟩
    step as ⟨y, hy⟩
    have hy : y = r.val[u.val]! := by rw [hy]; simp_lists
    step with mulQ_spec b y h3 (hy ▸ p2 _ un) as ⟨b', hb'⟩
    step as ⟨w, hw⟩
    have hw : w = s.val[u.val]! := by rw [hw]; simp_lists
    step with C.mul c w _ _ h4 (hw ▸ p3 _ un) as ⟨c', hc'⟩
    step as ⟨d, hd⟩
    step as ⟨left', hl'⟩
    have e1 : left'.val = left.val &&& (left.val - 1) := by rw [hl', UScalar.val_and, hd]
    have e2 : members left'.val = (members left.val).erase u.val := by rw [e1, hu]; exact members_clear z2 z3
    have e3 : members U.val \ members left'.val = insert u.val (members U.val \ members left.val) := by
      rw [e2, Finset.sdiff_erase (h1 mem)]
    have e4 : u.val ∉ members U.val \ members left.val := fun c => (Finset.mem_sdiff.1 c).2 mem
    refine ⟨by rw [e2]; exact (Finset.erase_subset ..).trans h1, ?_, ?_, ?_, ?_⟩
    · have := p1 _ un _ h2.1
      rw [h2.2, ← hrow, ← hia, ← ha'] at this
      rw [e3, Finset.prod_insert e4, mul_comm]; exact this
    · rw [e3, Finset.prod_insert e4, mul_comm]; exact hb'
    · rw [e3, Finset.prod_insert e4, mul_comm]; exact hc'
    · have := Nat.and_le_right (n := left.val) (m := left.val - 1)
      show left'.val < left.val
      omega
  · rename_i hl
    have hl : left.val = 0 := by simpa [UScalar.eq_equiv] using hl
    have : members left.val = ∅ := by rw [hl]; ext; simp [mem_members]
    rw [this, Finset.sdiff_empty] at h2 h3 h4
    exact (spec_ok _).2 ⟨h2, h3, h4⟩
/-- H lists the first n held sets with their weights, and group a holds those with the weight a. -/
def Groups (I : U32 → R → Prop) (pt : ℕ → R) (k : keys.Keys) (slot n : ℕ) (H : List draw.Held) (g : alloc.vec.Vec (alloc.vec.Vec draw.Held)) : Prop :=
  H.map (·.at.val) = List.range n ∧ (∀ h ∈ H, (h.set.val = setAt k h.at.val ∧ h.small.val = weightE k slot h.at.val ∧
    IsQ h.residue (weightQ k slot h.at.val)) ∧ I h.short (phi pt (-slot) (setAt k h.at.val) k.me.val)) ∧ g.val.length = 256 ∧ ∀ a < 256, (g.val[a]!).val = H.filter (·.small.val = a)
theorem order_groups (C : Shorts I pt) {k : keys.Keys} (hk : Keyed k) {slot : ℕ} {t r s} (h : Singles I pt k slot k.terms.n.val t r s) {g} (hg : Groups I pt k slot 0 [] g) :
    draw.order_loop1 ⟨0#usize, alloc.vec.Vec.len k.sets⟩ k.sets t r g s ⦃ g' => ∃ H, Groups I pt k slot k.sets.val.length H g' ⦄ := by
  unfold draw.order_loop1
  refine index_loop _ (fun i g => ∃ H, Groups I pt k slot i H g) _ _ _ g (by simp) ⟨[], hg⟩ ?_ ?_
  · rintro i it it' g hi nx ⟨H, h1, h2, h3, h4⟩
    have hi : i.val < k.sets.val.length := by simpa using hi
    have hH : H.length = i.val := by simpa using congrArg List.length h1
    have := k.sets.property
    simp only [draw.order_loop1.body, nx, bind_tc_ok]
    step as ⟨U, hU⟩
    have hU : U.val = setAt k i.val := by rw [hU, setAt_eq hi]
    step with order_one C hk h U (hU ▸ setAt_lt hk hi) as ⟨a, b, c, ha, hb, hc⟩
    step as ⟨ia, hia⟩
    have hia : ia.val = a.val := by rw [hia]; scalar_tac
    have a8 : a.val < 256 := by scalar_tac
    step as ⟨v, back, hv, hback⟩
    have hv : v.val = H.filter (·.small.val = a.val) := by rw [← h4 _ a8, hv, ← hia]; congr 1; simp_lists
    have : v.val.length ≤ H.length := hv ▸ List.length_filter_le ..
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, H ++ [⟨i, U, a, b, c⟩], by rw [List.map_append, h1, List.range_succ]; rfl, ?_, by simp [hback, h3], fun x hx => ?_⟩
    · intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact h2 x hx
      · obtain rfl := List.mem_singleton.1 hx
        exact ⟨⟨hU, by rw [weightE, ← hU]; exact isE_coords (degree_of hk.valid).1 ha, by rw [weightQ, ← hU]; exact hb⟩, hU ▸ hc⟩
    · rw [List.filter_append]
      by_cases c : x = a.val
      · have : (back v').val[x]! = v' := by rw [hback, c, ← hia]; simp_lists
        rw [this, hv', hv, c]; simp
      · have : (back v').val[x]! = g.val[x]! := by rw [hback]; simp_lists
        rw [this, h4 x hx]; simp [Ne.symm c]
  · rintro it it' g nx I
    simp only [draw.order_loop1.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using I⟩
theorem order_join (W : Words64) {H : List draw.Held} (hH : H.length ≤ 2 ^ 31) (g : alloc.vec.Vec (alloc.vec.Vec draw.Held))
    (hl : g.val.length = 256) (hg : ∀ a < 256, (g.val[a]!).val = H.filter (·.small.val = a)) (out) (ho : out.val = []) :
    draw.order_loop2 ⟨0#usize, 256#usize⟩ g out ⦃ v => v.val.Perm H ⦄ := by
  have := umax W
  unfold draw.order_loop2
  refine index_loop _ (fun i (v : alloc.vec.Vec draw.Held) => v.val.length ≤ i * 2 ^ 31 ∧
    v.val = (List.range i).flatMap fun r => H.filter (·.small.val = r ^^^ (r >>> 1))) _ _ _ out (by simp) (by simp [ho]) ?_ ?_
  · rintro r it it' v hr nx ⟨h1, h2⟩
    have hr : r.val < 256 := hr
    simp only [draw.order_loop2.body, nx, bind_tc_ok]
    have hb64 : 1 < UScalarTy.Usize.numBits := by rw [UScalarTy.numBits, show System.Platform.numBits = 64 from W]; omega
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    have hj : j.val = r.val ^^^ (r.val >>> 1) := by rw [hj, UScalar.val_xor, hi]
    have j8 : j.val < 256 := hj ▸ Nat.xor_lt_two_pow (n := 8) hr (by rw [Nat.shiftRight_eq_div_pow]; omega)
    step as ⟨w, hw⟩
    have hw : w = g.val[j.val]! := by rw [hw]; simp_lists
    have hw : w.val = H.filter (·.small.val = j.val) := by rw [hw, hg _ j8]
    have : w.val.length ≤ H.length := hw ▸ List.length_filter_le ..
    refine spec_bind (extend_spec' _ (fun _ => rfl) v w.deref (by simp only [deref_val]; omega)) fun v' hv' => (spec_ok _).2 ?_
    refine ⟨_, rfl, by rw [hv', List.length_append, deref_val]; omega, ?_⟩
    rw [hv', h2, deref_val, hw, hj, List.range_succ, List.flatMap_append]; simp
  · rintro it it' v nx ⟨-, I⟩
    simp only [draw.order_loop2.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have := perm_groups H (·.small.val) _ gray.1 fun x _ => gray.2 _ (by scalar_tac)
    rw [List.flatMap_map] at this
    rw [I]; exact this
/-- order lists all held sets with their weights, those modulo p among them. -/
theorem order_shorts (W : Words64) (C : Shorts I pt) {k : keys.Keys} (hk : Keyed k) (slot : Usize) (hs : slot.val < k.terms.slots.val) :
    draw.order k slot ⦃ v => Lists (Finset.range k.sets.val.length) (setAt k) (weightE k slot.val) (weightQ k slot.val) v.val ∧
      ∀ h ∈ v.val, I h.short (phi pt (-slot.val) (setAt k h.at.val) k.me.val) ⦄ := by
  unfold draw.order
  step as ⟨e, he⟩
  · exact hk.valid
  refine spec_bind (fromElem_spec _ _ (by exact (array_clone _)) _) fun t ht => ?_
  refine spec_bind (fromElem_spec _ _ (by exact rfl) _) fun r hr => ?_
  refine spec_bind (fromElem_spec _ _ (by exact (vecClone_eq _ (fun _ => rfl) _)) _) fun g hg => ?_
  refine spec_bind (fromElem_spec _ _ (by exact rfl) _) fun s hs' => ?_
  step with order_singles W C hk slot hs he (t := t) (r := r) (s := s) ⟨by simp [ht, hr, hs'], by simp, by simp, by simp⟩ as ⟨t', r', s', h⟩
  have g256 : g.val.length = 256 := by rw [hg, List.length_replicate]; rfl
  refine spec_bind (order_groups C hk h (g := g) ⟨rfl, by simp, g256, fun a ha => ?_⟩) fun g' ⟨H, h1, h2, h3, h4⟩ => ?_
  · have mem := List.getElem_mem (l := g.val) (n := a) (by omega)
    have := List.eq_of_mem_replicate (Eq.subst (motive := fun l => g.val[a] ∈ l) hg mem)
    rw [getElem!_pos g.val a (by omega), this]; rfl
  have hH : H.length = k.sets.val.length := by simpa using congrArg List.length h1
  refine spec_mono (order_join W (hH ▸ sets_count hk) g' h3 h4 _ rfl) fun v hv => ?_
  have p := hv.map (·.at.val)
  rw [h1] at p
  exact ⟨⟨p.nodup_iff.2 List.nodup_range, by rw [List.toFinset_eq_of_perm _ _ p, List.toFinset_range], fun x hx => (h2 x (hv.subset hx)).1⟩,
    fun x hx => (h2 x (hv.subset hx)).2⟩
theorem order_spec (W : Words64) {k : keys.Keys} (hk : Keyed k) (slot : Usize) (hs : slot.val < k.terms.slots.val) :
    draw.order k slot ⦃ v => Lists (Finset.range k.sets.val.length) (setAt k) (weightE k slot.val) (weightQ k slot.val) v.val ⦄ :=
  spec_mono (order_shorts W (I := fun _ (_ : ℤ) => True) (pt := 0)
    ⟨trivial, fun a b _ _ _ _ => fpMul_spec a b, fpPhi_spec⟩ hk slot hs) fun _ h => h.1

end Refine.SeedEngine.Batch.Proof.Draw
