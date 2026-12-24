import Refine.SeedEngine.Proof.Rings.Lanes
/-! # The weights of slots and covers in the Galois ring -/
noncomputable section
namespace Refine.SeedEngine.Batch.Words.Rings
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
variable {e : small.Small} {m : ℕ}

theorem G.congr {a : Eight} {x y} (h : G m a x) (e : ∀ n, x n = y n) : G m a y := fun n hn => (h n hn).trans (e n)
theorem ring_zeros_spec (he : IsSmall e m) (x : U8) (l : Slice U8) (hx : x.val < 2 ^ m) (hl : ∀ a ∈ l.val, a.val < 2 ^ m) :
    bundle.ring_zeros e x l ⦃ r => G m r fun n => ((nats l.val).map fun a => inG m n x.val - inG m n a).prod ⦄ := by
  unfold bundle.ring_zeros bundle.ring_zeros_loop
  refine index_loop _ (fun k (o : Eight) => G m o fun n => (((nats l.val).take k).map fun a => inG m n x.val - inG m n a).prod)
    _ _ _ _ (by simp) (by simpa using g_one he) ?_ ?_
  · intro i it it' o hi nx ho
    have hi : i.val < l.val.length := by simpa using hi
    simp only [bundle.ring_zeros_loop.body, nx, bind_tc_ok]
    refine spec_bind (g_lift he x hx) fun a ha => ?_
    step as ⟨u, hu⟩
    refine spec_bind (g_lift he u (hu ▸ hl _ (List.getElem_mem hi))) fun b hb => spec_bind (g_sub he ha hb) fun c hc => ?_
    refine spec_bind (g_mul he ho hc) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'.congr fun n => ?_⟩
    rw [List.take_succ_eq_append_getElem (by simpa using hi), List.map_append, List.prod_append]
    simp [nats, hu]
  · intro it it' o nx ho
    simp only [bundle.ring_zeros_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at ho⟩

theorem other_slots_spec (t : keys.Terms) (s : Usize) (h : Valid t) :
    bundle.other_slots t s ⦃ r => nats r.val = ((List.range t.slots.val).filter (· ≠ s.val)).map (slotNum t) ⦄ := by
  have b := valid_bounds h
  have U := @usize_big
  unfold bundle.other_slots bundle.other_slots_loop
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => nats o.val = ((List.range k).filter (· ≠ s.val)).map (slotNum t))
    _ _ _ _ (by simp) (by simp [nats]) ?_ ?_
  · intro u it it' o hu nx ho
    have lo : o.val.length ≤ u.val := by
      rw [← nats_length, ho, List.length_map]; exact (List.length_filter_le ..).trans (by simp)
    simp only [bundle.other_slots_loop.body, nx, bind_tc_ok, List.range_succ, List.filter_append, List.map_append]
    show (if _ then _ else _) ⦃ _ ⦄
    split
    · have ne : u.val ≠ s.val := by scalar_tac
      refine spec_bind (slot_val t u h hu) fun a ha => ?_
      step as ⟨o', e'⟩
      exact ⟨_, rfl, by rw [e', nats_append, ho]; simp [nats, ha, ne]⟩
    · have ne : u.val = s.val := by scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, by simp [ho, ne]⟩
  · intro it it' o nx ho
    simp only [bundle.other_slots_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
theorem prod_others {M : Type} [CommMonoid M] (f : ℕ → M) (k s : ℕ) :
    (((List.range k).filter (· ≠ s)).map f).prod = ∏ u ∈ (range k).erase s, f u := by
  induction k with
  | zero => simp
  | succ k ih => rw [prod_erase_succ, List.range_succ, List.filter_append, List.map_append, List.prod_append, ih]; by_cases c : k = s <;> simp [c]
theorem inverse_prod {R : Type} [CommRing R] (f : ℕ → R) (S : Finset ℕ) : Ring.inverse (∏ u ∈ S, f u) = ∏ u ∈ S, Ring.inverse (f u) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [prod_insert ha, prod_insert ha, Ring.mul_inverse_rev, ih, mul_comm]
/-- The product of x less the other slots. -/
theorem zeros_others (t : keys.Terms) (h : Valid t) (he : IsSmall e (degreeOf t)) (x : U8) (hx : x.val < 2 ^ degreeOf t) {s : ℕ}
    (o : alloc.vec.Vec U8) (ho : nats o.val = ((List.range t.slots.val).filter (· ≠ s)).map (slotNum t)) :
    bundle.ring_zeros e x o.deref ⦃ r => G (degreeOf t) r fun n => ∏ u ∈ (range t.slots.val).erase s, (inG _ n x.val - slotG t n u) ⦄ := by
  refine spec_mono (ring_zeros_spec he x _ hx fun a ha => ?_) fun r hr => hr.congr fun n => ?_
  · have : a.val ∈ nats o.val := List.mem_map_of_mem (by simpa using ha)
    obtain ⟨u, hu, e⟩ := List.mem_map.1 (ho ▸ this)
    exact e ▸ slotNum_lt h (List.mem_range.1 (List.mem_filter.1 hu).1)
  · rw [deref_val, ho, List.map_map, ← prod_others]
    simp only [slotG_eq]; rfl
theorem point_spec' {β : Type} (j : Usize) (hj : j.val < 31) {f : U8 → Result β} {post} (hf : ∀ x : U8, x.val = j.val + 1 → f x ⦃ post ⦄) :
    (do let i ← lift (UScalar.cast .U8 j); let x ← i + 1#u8; f x) ⦃ post ⦄ := by
  simp only [lift, bind_tc_ok]
  have cj := cast_point (j := j) (by omega)
  step as ⟨x, ex⟩
  exact hf x (by omega)

theorem ring_factors_spec (k : keys.Keys) (h : Valid k.terms) (hme : k.me.val < k.terms.n.val) :
    bundle.ring_factors k ⦃ r => r.val.length = k.terms.slots.val ∧ ∀ s < k.terms.slots.val, ∀ d < degreeOf k.terms,
      G (degreeOf k.terms) (r.val[s]!).val[d]! fun n =>
        indicator k.terms.slots.val (slotG k.terms n) s (pointG _ n k.me.val) * genG _ n ^ d ⦄ := by
  have b := valid_bounds h
  have U := @usize_big
  have fit := points_fit h
  unfold bundle.ring_factors
  refine spec_bind (small_spec _ h) fun e he => ?_
  unfold bundle.ring_factors_loop
  refine index_loop _ (fun j (r : alloc.vec.Vec (Array Eight 8#usize)) => r.val.length = j ∧ ∀ s < j, ∀ d < degreeOf k.terms,
      G (degreeOf k.terms) (r.val[s]!).val[d]! fun n =>
        indicator k.terms.slots.val (slotG k.terms n) s (pointG _ n k.me.val) * genG _ n ^ d) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro s it it' o hs nx ⟨lo, ho⟩
    simp only [bundle.ring_factors_loop.body, nx, bind_tc_ok]
    refine spec_bind (other_slots_spec k.terms s h) fun v hv => spec_bind (slot_val k.terms s h hs) fun a ha => ?_
    refine spec_bind (zeros_others _ h he a (ha ▸ slotNum_lt h hs) v hv) fun z hz => spec_bind (g_inverse he hz) fun u hu => ?_
    refine point_spec' k.me (by omega) fun x hx => spec_bind (zeros_others _ h he x (by omega) v hv) fun w hw => ?_
    refine spec_bind (g_mul he hw hu) fun c hc => spec_bind (g_columns he hc) fun cols hcols => ?_
    step as ⟨o', e'⟩
    refine ⟨_, rfl, by simp [e', lo], fun s' hs' d hd => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs' with c | rfl
    · have : o'.val[s']! = o.val[s']! := by rw [e']; simp_lists
      exact this ▸ ho s' c d hd
    · have : o'.val[s.val]! = cols := by rw [e']; simp_lists
      rw [this]
      refine (hcols d hd).congr fun n => ?_
      rw [inverse_prod, ← prod_mul_distrib, indicator, ha, hx, ← slotG_eq, pointG]
  · intro it it' o nx ho
    simp only [bundle.ring_factors_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩

theorem ring_word_spec (he : IsSmall e m) {a : Eight} {x} (ha : G m a x) (off : Slice Eight) {y : ℕ → (n : ℕ) → GR m n}
    (hl : off.val.length < 32) (ho : ∀ l < off.val.length, G m off.val[l]! (y l)) (crew : U32) :
    bundle.ring_word e a off crew ⦃ r => G m r fun n => x n * ∏ l ∈ range off.val.length \ members crew.val, y l n ⦄ := by
  unfold bundle.ring_word bundle.ring_word_loop
  refine index_loop _ (fun k (o : Eight) => G m o fun n => x n * ∏ l ∈ range k \ members crew.val, y l n)
    _ _ _ _ (by simp) (by simpa using ha) ?_ ?_
  · intro l it it' o hi nx h
    have hi : l.val < off.val.length := by simpa using hi
    simp only [bundle.ring_word_loop.body, nx, bind_tc_ok, prod_outside_succ _ _ _ (show l.val < 32 by omega)]
    step as ⟨i, ei⟩
    step as ⟨b, eb⟩
    have hb := zero_bit ei (eb.trans (UScalar.val_and ..))
    split
    · have c : ¬ crew.val.testBit l.val := hb.1 (by scalar_tac)
      refine spec_bind (Residue.slice_at_spec off l hi) ?_
      rintro _ rfl
      refine spec_bind (g_mul he h (ho _ hi)) fun o' ho' => (spec_ok _).2 ⟨_, rfl, ho'.congr fun n => ?_⟩
      rw [if_neg c, mul_assoc]
    · have c : crew.val.testBit l.val := by by_contra c; have := hb.2 c; scalar_tac
      exact (spec_ok _).2 ⟨_, rfl, h.congr fun n => by rw [if_pos c, mul_one]⟩
  · intro it it' o nx h
    simp only [bundle.ring_word_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

end Refine.SeedEngine.Batch.Words.Rings
