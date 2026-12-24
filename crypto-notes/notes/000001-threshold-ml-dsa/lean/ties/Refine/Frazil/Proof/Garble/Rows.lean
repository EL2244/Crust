import Refine.Frazil.Proof.Garble.Kit
import Refine.SeedEngine.Proof.Small
import Refine.SeedEngine.Proof.K
/-! # The rows of an attempt -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
open seed_engine (k.K)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
variable [X : Ext] {p : Profile}

/-- The nine places from a on hold w z^c δ and w σ. -/
def Factors (m : ℕ) (w σ δ : K) (l : List k.K) (a : ℕ) : Prop := elK l[a + 8]! = w * σ ∧ ∀ c < m, elK l[a + c]! = w * zeta m ^ c * δ

theorem factors_spec (h : Served p) (w : k.K) (seeds out : Slice k.K) (hs : 2 ≤ seeds.val.length) (ho : 9 ≤ out.val.length) :
    garble.factors p w seeds out ⦃ r => r.val.length = out.val.length ∧ Factors (deg p) (elK w) (elK seeds.val[0]!) (elK seeds.val[1]!) r.val 0 ⦄ := by
  have d := h.deg_le
  unfold garble.factors
  step as ⟨e, he⟩
  step as ⟨e', he'⟩
  step with powers_spec e' he' as ⟨z, hz⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨s, hs1⟩
  have em : e.m.val = deg p := he.2.1
  unfold garble.factors_loop
  refine index_loop _ (fun c (x : Slice k.K) => x.val.length = out.val.length ∧ elK x.val[8]! = elK w * elK seeds.val[0]! ∧
    ∀ j < c, elK x.val[j]! = elK w * zeta (deg p) ^ j * elK seeds.val[1]!) _ _ _ _ (by simp) ⟨by simp [hs1], ?_, by simp⟩ ?_ ?_
  · rw [hs1, Slice.set_val_eq, set_get _ (by simp; omega), if_pos (by simp), hb, ha, getElem!_pos seeds.val _ (by omega)]
  · rintro c it it' x hc nx ⟨a1, a2, a3⟩
    simp only [garble.factors_loop.body, nx, bind_tc_ok]
    step as ⟨k0, h0⟩
    step as ⟨k1, h1⟩
    step as ⟨k2, h2⟩
    step as ⟨k3, h3⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, by simp [hy, a1], ?_, fun j hj => ?_⟩ <;> rw [hy, Slice.set_val_eq, set_get _ (by omega)]
    · rw [if_neg (by omega), a2]
    · split
      · subst j
        have := power_at hz (c := c.val) (by omega)
        rw [if_pos (by omega), getElem!_pos z.val _ (by simp; omega)] at this
        rw [h3, h1, h0, this, h2, getElem!_pos seeds.val _ (by omega)]
      · exact a3 j (by omega)
  · rintro it it' x nx ⟨a1, a2, a3⟩
    simp only [garble.factors_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1, a2, fun c hc => by simpa using a3 c (by omega)⟩
theorem all_factors_spec (h : Served p) (w : k.K) (seeds out : Slice k.K) {n : ℕ} (hn : n ≤ 11) (hs : 2 * n ≤ seeds.val.length)
    (ho : out.val.length = 9 * n) : garble.all_factors p w seeds out ⦃ r => r.val.length = 9 * n ∧
      ∀ g < n, Factors (deg p) (elK w) (elK seeds.val[2 * g]!) (elK seeds.val[2 * g + 1]!) r.val (9 * g) ⦄ := by
  have d := h.deg_le
  have := usize_big
  unfold garble.all_factors
  step as ⟨e, he⟩
  have he : e.val = n := by simp [ho] at he; omega
  unfold garble.all_factors_loop
  refine index_loop _ (fun c (x : Slice k.K) => x.val.length = 9 * n ∧
    ∀ g < c, Factors (deg p) (elK w) (elK seeds.val[2 * g]!) (elK seeds.val[2 * g + 1]!) x.val (9 * g)) _ _ _ _ (by simp) ⟨ho, by simp⟩ ?_ ?_
  · rintro c it it' x hc nx ⟨a1, a2⟩
    simp only [garble.all_factors_loop.body, nx, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨s, hs1, _⟩
    step as ⟨i1, hi1⟩
    step as ⟨s1, back, hs2, _, hb⟩
    step with factors_spec h w s s1 (by simp [hs1]; omega) (by simp [hs2]; omega) as ⟨s2, b1, b2⟩
    have l2 : s2.val.length = 9 * n - 9 * c.val := by simp [b1, hs2, a1, hi1]
    have e2 : (back s2).val = x.val.take (9 * c.val) ++ s2.val := by
      rw [hb, splice (by omega), List.drop_of_length_le (by omega), List.append_nil, hi1]
    have low : ∀ j < 9 * c.val, (back s2).val[j]! = x.val[j]! := fun j hj => by
      simp [e2, List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show j < (x.val.take (9 * c.val)).length by simp; omega), hj]
    have high : ∀ j, (back s2).val[9 * c.val + j]! = s2.val[j]! := fun j => by
      have : (x.val.take (9 * c.val)).length = 9 * c.val := by simp; omega
      simp [e2, List.getElem!_eq_getElem?_getD, List.getElem?_append_right (show (x.val.take (9 * c.val)).length ≤ 9 * c.val + j by omega), this]
    refine ⟨_, rfl, by simp [e2, l2]; omega, fun g hg => ?_⟩
    by_cases c0 : g = c.val
    · subst g
      have s0 : ∀ j, s.val[j]! = seeds.val[2 * c.val + j]! := fun j => by simp [hs1, hi, List.getElem!_eq_getElem?_getD]
      rw [s0, s0] at b2
      exact ⟨by rw [high]; simpa using b2.1, fun j hj => by rw [high]; simpa using b2.2 j hj⟩
    · exact ⟨by rw [low _ (by omega)]; exact (a2 g (by omega)).1, fun j hj => by rw [low _ (by omega)]; exact (a2 g (by omega)).2 j hj⟩
  · rintro it it' x nx ⟨a1, a2⟩
    simp only [garble.all_factors_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a1, he ▸ a2⟩

theorem add_masked_spec (term : Array U64 4#usize) (x : k.K) (mask : U64) {c : Prop} [Decidable c] (h : Scalar.Mask mask c) :
    garble.add_masked term x mask ⦃ r => elK r = elK term + if c then elK x else 0 ⦄ := by
  unfold garble.add_masked garble.add_masked_loop
  refine index_loop _ (fun n (s : Array U64 4#usize × k.K) => s.2 = x ∧
    elK s.1 = elK term + if c then ∑ j ∈ Finset.range n, (gen ^ 64) ^ j * digits gen (x.val[j]!).val else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨t, y⟩ hi nx ⟨rfl, a⟩
    have hi : i.val < 4 := hi
    simp only [garble.add_masked_loop.body, nx, bind_tc_ok]
    step as ⟨a0, h0⟩
    step as ⟨a1, h1⟩
    step as ⟨a2, h2⟩
    step as ⟨a3, h3⟩
    step as ⟨a4, h4⟩
    refine ⟨_, rfl, rfl, ?_⟩
    have e3 : a3 = t.val[i.val]! ^^^ a1 := by
      rw [getElem!_pos t.val _ (by simpa using hi), ← h2]; exact UScalar.eq_of_val_eq h3
    have e1 : a1.val = if c then (y.val[i.val]!).val else 0 := by rw [h1, h.and_right, getElem!_pos y.val _ (by simpa using hi), h0]
    dsimp only at a ⊢
    rw [h4, e3, elK, Gaps.set_xor _ _ _ hi, ← elK, a, e1]
    split <;> simp [Finset.sum_range_succ, add_assoc]
  · rintro it it' ⟨t, y⟩ nx ⟨rfl, a⟩
    simp only [garble.add_masked_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [a, elK.eq_1 y, Gaps.array_sum]⟩
theorem row_term_spec (by' : Slice k.K) (m : Usize) (b : U8) (out : alloc.vec.Vec U8) {w σ δ : K} (hf : Factors m.val w σ δ by'.val 0)
    (hl : 9 ≤ by'.val.length) (hm : m.val ≤ 8) (hb : b.val < 2 ^ m.val) (ho : out.val.length + 32 ≤ Usize.max) :
    garble.row_term by' m b out ⦃ r => bytes r.val = bytes out.val ++ kBytes (w * (σ + inE m.val b.val * δ)) ⦄ := by
  unfold garble.row_term
  step as ⟨k0, h0⟩
  have l : garble.row_term_loop ⟨0#usize, m⟩ by' b k0 ⦃ t => elK t = w * (σ + inE m.val b.val * δ) ⦄ := by
    unfold garble.row_term_loop
    refine index_loop _ (fun k (t : Array U64 4#usize) =>
      elK t = w * σ + ∑ c ∈ Finset.range k, ((b.val.testBit c).toNat : K) * (w * zeta m.val ^ c * δ)) _ _ _ _ (by simp) ?_ ?_ ?_
    · have := hf.1
      rw [getElem!_pos by'.val _ (by omega)] at this
      simpa [h0] using this
    · rintro c it it' t hc nx a
      simp only [garble.row_term_loop.body, nx, bind_tc_ok]
      step as ⟨x, hx⟩
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      have e1 : i2.val = (b.val.testBit c.val).toNat := by
        rw [hi2, U8.cast_U64_val_eq, hi1, UScalar.val_and, hi, Nat.toNat_testBit, Nat.shiftRight_eq_div_pow]; exact Nat.and_one_is_mod _
      have mk : Scalar.Mask i3 (b.val.testBit c.val = true) := Scalar.Mask.of_val (by
        rw [hi3, e1]; cases b.val.testBit c.val <;> simp [UScalarTy.numBits, U64.size, U64.numBits])
      step with add_masked_spec t x i3 mk as ⟨t', ht⟩
      refine ⟨_, rfl, ?_⟩
      have := hf.2 c.val hc
      rw [Nat.zero_add, getElem!_pos by'.val _ (by omega), ← hx] at this
      rw [ht, a, Finset.sum_range_succ, this]
      cases b.val.testBit c.val <;> simp [add_assoc]
    · rintro it it' t nx a
      simp only [garble.row_term_loop.body, nx, bind_tc_ok]
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      rw [a, inE, digits_eq _ hb, mul_add, Finset.sum_mul, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun _ _ => by ring)
  step with l as ⟨t, ht⟩
  exact spec_mono (encodeK_spec t out ho) fun _ e => ht ▸ e
theorem put_rows_spec (W : Words64) (by' : Slice k.K) (m : Usize) (bits : Slice U8) (out : alloc.vec.Vec U8) {w : K} {σ δ : ℕ → K} {n : ℕ}
    (hn : n ≤ 11) (hl : by'.val.length = 9 * n) (hf : ∀ g < n, Factors m.val w (σ g) (δ g) by'.val (9 * g)) (hm : m.val ≤ 8)
    (hb : ∀ b ∈ bits.val, b.val < 2 ^ m.val) (hc : bits.val.length ≤ 128) (ho : out.val = []) :
    garble.put_rows by' m bits out ⦃ r => bytes r.val =
      (nats bits.val).flatMap fun b => (List.range n).flatMap fun g => kBytes (w * (σ g + inE m.val b * δ g)) ⦄ := by
  have := big W
  unfold garble.put_rows garble.put_rows_loop0
  rw [flat_by_index]
  refine index_loop _ (fun k (o : alloc.vec.Vec U8) => o.val.length ≤ 352 * k ∧ bytes o.val = (List.range k).flatMap fun j =>
    (List.range n).flatMap fun g => kBytes (w * (σ g + inE m.val (nats bits.val)[j]! * δ g))) _ _ _ _ (by simp) (by simp [ho]) ?_ ?_
  · rintro j it it' o hj nx ⟨a1, a2⟩
    have hj : j.val < bits.val.length := by simpa using hj
    simp only [garble.put_rows_loop0.body, nx, bind_tc_ok]
    step as ⟨e, he⟩
    have he : e.val = n := by simp [hl] at he; omega
    have l : garble.put_rows_loop0_loop0 ⟨0#usize, e⟩ by' m bits o j ⦃ r => r.val.length ≤ o.val.length + 32 * n ∧ bytes r.val = bytes o.val ++
        (List.range n).flatMap fun g => kBytes (w * (σ g + inE m.val (nats bits.val)[j.val]! * δ g)) ⦄ := by
      unfold garble.put_rows_loop0_loop0
      refine index_loop _ (fun k (r : alloc.vec.Vec U8) => r.val.length ≤ o.val.length + 32 * k ∧ bytes r.val = bytes o.val ++
        (List.range k).flatMap fun g => kBytes (w * (σ g + inE m.val (nats bits.val)[j.val]! * δ g))) _ _ _ _ (by simp) (by simp) ?_ ?_
      · rintro g it it' r hg nx ⟨b1, b2⟩
        simp only [garble.put_rows_loop0_loop0.body, nx, bind_tc_ok]
        step as ⟨i, hi⟩
        step as ⟨s, hs, _⟩
        step as ⟨b, hb1⟩
        have s0 : ∀ c, s.val[0 + c]! = by'.val[9 * g.val + c]! := fun c => by simp [hs, hi, List.getElem!_eq_getElem?_getD]
        have f : Factors m.val w (σ g.val) (δ g.val) s.val 0 := by
          have := hf g.val (by omega)
          exact ⟨by rw [s0]; exact this.1, fun c hc => by rw [s0]; exact this.2 c hc⟩
        step with row_term_spec s m b r f (by simp [hs]; omega) hm (hb1 ▸ hb _ (List.getElem_mem _)) (by omega) as ⟨r', hr⟩
        refine ⟨_, rfl, by rw [bytes_len hr]; simp; omega, ?_⟩
        rw [hr, b2, range_snoc, List.append_assoc, nats_get _ hj, hb1]
      · rintro it it' r nx b
        simp only [garble.put_rows_loop0_loop0.body, nx, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, he ▸ b⟩
    step with l as ⟨r, b1, b2⟩
    exact ⟨_, rfl, by omega, by rw [b2, a2, range_snoc]⟩
  · rintro it it' o nx ⟨-, a⟩
    simp only [garble.put_rows_loop0.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using a⟩
theorem row_terms_spec (W : Words64) (h : InTwo p) (w : k.K) (bits : Slice U8) (seeds : Slice k.K) (hs : 2 * (late p + 1) ≤ seeds.val.length)
    (hb : Sized (cells p) (2 ^ deg p) bits.val) : garble.row_terms p w bits seeds ⦃ r => bytes r.val.val = (nats bits.val).flatMap fun b =>
      (List.range (late p + 1)).flatMap fun g => kBytes (elK w * (elK seeds.val[2 * g]! + inE (deg p) b * elK seeds.val[2 * g + 1]!)) ⦄ := by
  have := h.sizes
  have := usize_big
  have d := h.1.deg_le
  unfold garble.row_terms
  have := lateWord_val p
  rw [late_run, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  refine spec_bind (zeros_spec _ _ _ rfl) fun v hv => ?_
  simp only [zeroize.Zeroizing.new, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref,
    alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
  step with all_factors_spec h.1 w seeds v.slice (n := late p + 1) (by omega) hs (by simp [hv]; omega) as ⟨s, a1, a2⟩
  step with row_bytes_spec W h as ⟨r, _⟩
  step with small_on h.1.toTabled as ⟨e, he⟩
  have em : e.m.val = deg p := he.2.1
  simp only [deref_mk]
  step with put_rows_spec W s e.m bits _ (n := late p + 1) (by omega) a1 (em ▸ a2) (by omega) (em ▸ hb.2)
    (by have := cells_mem p; have := hb.1; omega) (with_capacity_val r) as ⟨o, ho⟩
  rw [ho, em]

theorem xor_around_spec (rows pad : Slice U8) (period : Usize) (h : pad.val.length = rows.val.length) (hp : period.val = rows.val.length) :
    garble.xor_around rows pad period ⦃ r => bytes r.val = xorBytes (bytes rows.val) (bytes pad.val) ∧ r.val.length = rows.val.length ⦄ := by
  unfold garble.xor_around garble.xor_around_loop
  refine spec_mono (Gaps.slice_loop _ (fun j v => v.val = (rows.val[j]!).val ^^^ (pad.val[j]!).val) rows ?_ ?_)
    fun z hz => ⟨xor_of h.ge hz.1 hz.2, hz.1⟩
  · intro i it it' y hi e hy hyi
    simp only [garble.xor_around_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    have ha : a.val = i.val := by rw [ha, hp, Nat.mod_eq_of_lt hi]
    step as ⟨b, hb⟩
    step as ⟨c, hc⟩
    step as ⟨d, hd⟩
    step as ⟨s, hs⟩
    refine ⟨d, ?_, by rw [hs]⟩
    rw [hd, UScalar.val_xor, ← hyi, getElem!_pos y.val _ (by omega), getElem!_pos pad.val _ (by omega), hc, hb]
    simp [ha]
  · intro it it' y e
    simp [garble.xor_around_loop.body, e]
theorem ends_spec (a b : Usize) : garble.ends a b ⦃ x y => [byte x] = le 1 (min a.val b.val) ∧ [byte y] = le 1 (max a.val b.val) ⦄ := by
  unfold garble.ends
  split <;> rename_i c <;> simp only [lift, bind_tc_ok, spec_ok, uncurry'_pair, cast8]
  · rw [min_eq_left (by scalar_tac), max_eq_right (by scalar_tac)]; exact ⟨rfl, rfl⟩
  · rw [min_eq_right (by scalar_tac), max_eq_left (by scalar_tac)]; exact ⟨rfl, rfl⟩
theorem asKeys_get {n : Usize} (l : List (Array U8 n)) {i : ℕ} (h : i < l.length) : (asKeys l)[i]! = bytes l[i].val := by simp [h]
theorem pad_rows_spec (n : garble.Name) (layer : Slice (Array U8 32#usize)) (panel : U32) (me period : Usize) (pad rows : Slice U8)
    (hm : me.val < 32) (hp : panel.val < 2 ^ layer.val.length) (h1 : pad.val.length = rows.val.length) (h2 : period.val = rows.val.length) :
    garble.pad_rows (n, layer) (panel, me) period pad rows ⦃ _ r => r.val.length = rows.val.length ∧
      bytes r.val = ((rising panel.val).erase me.val).foldl (init := bytes rows.val) fun r l =>
        under (prf (asKeys layer.val)[l]! "frazil/rows" (nameOf n ++ le 1 (min me.val l) ++ le 1 (max me.val l))) r ⦄ := by
  unfold garble.pad_rows
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨o, ho⟩
  rw [rising_without hm hi hi1 hi2] at ho
  rw [← ho]
  unfold garble.pad_rows_loop
  refine index_loop _ (fun k (s : Slice U8 × Slice U8) => s.1.val.length = rows.val.length ∧ s.2.val.length = rows.val.length ∧
    bytes s.2.val = ((nats o.val).take k).foldl (init := bytes rows.val) fun r l =>
      under (prf (asKeys layer.val)[l]! "frazil/rows" (nameOf n ++ le 1 (min me.val l) ++ le 1 (max me.val l))) r)
    _ _ _ _ (by simp) ⟨h1, rfl, by simp⟩ ?_ ?_
  · rintro k it it' ⟨x, r⟩ hk nx ⟨a1, a2, a3⟩
    have hk : k.val < o.val.length := by simpa using hk
    dsimp only at a1 a2 a3
    simp only [garble.pad_rows_loop.body, nx, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step as ⟨l, hl⟩
    have ll : l.val < layer.val.length :=
      rising_lt hp (List.mem_of_mem_erase (b := me.val) (by rw [← ho, hl]; exact List.mem_map_of_mem (List.getElem_mem hk)))
    step with ends_spec as ⟨lo, hi', e1, e2⟩
    step as ⟨j, hj⟩
    step as ⟨l', hl'⟩
    obtain rfl : l' = l := by rw [hl, hl']
    step as ⟨a, ha⟩
    simp only [lift, bind_tc_ok]
    step with prf_spec a "frazil/rows" _ (by constructor <;> decide) as ⟨t, ht⟩
    step as ⟨t', x', b1, b2, _⟩
    step with xor_around_spec r x' period (by omega) (by omega) as ⟨r', c1, c2⟩
    refine ⟨_, rfl, by dsimp only; omega, by dsimp only; omega, ?_⟩
    dsimp only
    rw [List.take_add_one, List.foldl_append, ← a3, List.getElem?_eq_getElem (by simpa using hk)]
    simp only [Option.toList_some, List.foldl_cons, List.foldl_nil, under]
    have e0 : (nats o.val)[k.val]'(by simpa using hk) = l'.val := by simp [nats, hl]
    rw [c1, b2, e0, asKeys_get _ ll, ← ha, ← e1, ← e2, bytes_length, a1, a2]
    congr 3
    simp [joined, Rust.parts, nameOf, attemptName, hj, ← cast8]
  · rintro it it' ⟨x, r⟩ nx ⟨-, a2, a3⟩
    simp only [garble.pad_rows_loop.body, nx, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a2, by rwa [List.take_of_length_le (by simp)] at a3⟩
theorem cover_rows_spec (W : Words64) (n : garble.Name) (all : Slice Usize) (rank : Usize) (arcs : Slice (Array U8 32#usize)) (without : U64)
    (rows : Slice U8) (ha : all.val.length ≤ 32) (hc : arcs.val.length ≤ 128) (hr : arcs.val = [] ∨ rank.val < all.val.length)
    (hl : 32 * all.val.length * arcs.val.length ≤ rows.val.length) :
    garble.cover_rows n (all, rank) arcs without rows ⦃ r => bytes r.val = ((asKeys arcs.val).zipIdx.flatMap fun k =>
      coverRow (nameOf n) (nats all.val)[rank.val]! k.2 k.1 (chunk (32 * all.val.length) (bytes rows.val) k.2)) ++
        (bytes rows.val).drop (32 * all.val.length * arcs.val.length) ⦄ := by
  have := big W
  unfold garble.cover_rows
  step as ⟨len, hlen⟩
  have hlen : len.val = 32 * all.val.length := by simpa using hlen
  rw [← hlen] at hl ⊢
  unfold garble.cover_rows_loop
  refine index_loop _ (fun k (r : Slice U8) => bytes r.val = ((List.range k).flatMap fun j =>
    coverRow (nameOf n) (nats all.val)[rank.val]! j (asKeys arcs.val)[j]! (chunk len.val (bytes rows.val) j)) ++ (bytes rows.val).drop (len.val * k))
    _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro j it it' r hj nx a
    have hj : j.val < arcs.val.length := by simpa using hj
    have m1 : len.val * (j.val + 1) ≤ len.val * arcs.val.length := Nat.mul_le_mul_left _ hj
    have m2 : len.val * (j.val + 1) = len.val * j.val + len.val := Nat.mul_succ ..
    have m3 : len.val * arcs.val.length ≤ 1024 * 128 := Nat.mul_le_mul (by omega) hc
    set done' := (List.range j.val).flatMap fun j =>
      coverRow (nameOf n) (nats all.val)[rank.val]! j (asKeys arcs.val)[j]! (chunk len.val (bytes rows.val) j) with hd
    have ld : done'.length = len.val * j.val := by
      rw [hd, flatMap_len (n := len.val), List.length_range]
      intro i hi
      have : len.val * (i + 1) ≤ len.val * (j.val + 1) := Nat.mul_le_mul_left _ (by simp at hi; omega)
      rw [coverRow, under_len, chunk_len (by simp; omega)]
    have lr : r.val.length = rows.val.length := by rw [bytes_len a]; simp [ld]; omega
    simp only [garble.cover_rows_loop.body, nx, bind_tc_ok]
    step as ⟨k, hk⟩
    step as ⟨i, hi⟩
    step as ⟨s, back, s1, s2, s3⟩
    have ls : s.val.length = r.val.length - i.val := s2
    have ls2 : len.val ≤ s.length := by rw [s2]; simp only [Slice.length]; omega
    step as ⟨t, back', t1, t2, t3⟩
    step with cover_row_spec n all rank j k without t (hr.resolve_left fun c => by simp [c] at hj) as ⟨u, u1, u2⟩
    refine ⟨_, rfl, ?_⟩
    have lt : t.val.length = len.val := t2
    have es : bytes s.val = (bytes rows.val).drop (len.val * j.val) := by rw [s1, bytes_drop, a, hi, ← ld, List.drop_left]
    have et : bytes t.val = chunk len.val (bytes rows.val) j.val := by rw [t1, List.slice_zero_j, bytes_take, es, chunk]
    have lb : (back' u).val.length = s.val.length := by rw [t3, splice (by omega)]; simp; omega
    rw [s3, splice (by omega), List.drop_of_length_le (by omega), List.append_nil, bytes_append, bytes_take, a, hi, ← ld, List.take_left, t3,
      splice (by omega), List.take_zero, List.nil_append, bytes_append, bytes_drop, es, u1, et, range_snoc, ← hd, asKeys_get _ hj, ← hk,
      List.drop_drop, List.append_assoc, u2, lt, m2, Nat.zero_add]
  · rintro it it' r nx a
    simp only [garble.cover_rows_loop.body, nx, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [a, flat_by_index (asKeys arcs.val).zipIdx]
    simp only [Slice.len_val, List.length_zipIdx, List.length_map]
    congr 1
    refine List.flatMap_congr fun j hj => ?_
    have hj : j < arcs.val.length := by simpa using hj
    simp [hj]

end Refine.Frazil.Proof
