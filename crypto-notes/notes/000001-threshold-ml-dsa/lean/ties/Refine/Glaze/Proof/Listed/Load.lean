import Refine.Glaze.Proof.Listed.List
import Refine.Glaze.Proof.Listed.Check
import Refine.Glaze.Proof.Listed.Rows
import Refine.Glaze.Proof.KeyCheck.Dealt
/-! # The digest of an entry, and load -/
noncomputable section
namespace Refine.Glaze.Listed
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Common (Bytes)
open Mldsa (par read_spec)

theorem signed_append (w : ℕ) (a b : List ℤ) : signed w (a ++ b) = signed w a ++ signed w b := List.flatMap_append
theorem eight_signed (x : I64) : bytes (core.num.U64.to_le_bytes (IScalar.hcast .U64 x)).val = signed 8 [x.val] := by
  rw [u64_to_le, IScalar.hcast_val_eq, signed, List.flatMap_singleton]; rfl
theorem take_ints {ty} (l : List (IScalar ty)) (i : ℕ) (h : i < l.length) : (ints l).take (i + 1) = (ints l).take i ++ [(l[i]!).val] := by
  rw [List.take_succ_eq_append_getElem (by simpa using h), getElem!_pos l i h]; simp [ints]
theorem values_spec (hw : Words64) (x : Slice Ints) (h : x.val.length ≤ 15) :
    list.values x ⦃ v => text v = signed 8 (x.val.flatMap (ints ·.val)) ∧ v.val.length ≤ 2048 * 15 ⦄ := by
  have big := hw.max
  have hN := N_val
  unfold list.values
  step as ⟨a, ea⟩
  have : a.val * x.val.length ≤ 2048 * 15 := Nat.mul_le_mul (by omega) h
  step as ⟨b, eb⟩
  unfold list.values_loop0
  refine index_loop _ (fun k (v : Vec U8) => text v = signed 8 ((x.val.take k).flatMap (ints ·.val)) ∧ v.val.length = 2048 * k)
    _ _ _ _ (by simp) ⟨rfl, rfl⟩ ?_ ?_
  · rintro j it it' v hj e ⟨h1, h2⟩
    have hj : j.val < x.val.length := by simpa using hj
    simp only [list.values_loop0.body, e, bind_tc_ok]
    have inner : list.values_loop0_loop0 ⟨0#usize, ring.N⟩ x v j ⦃ u => text u = text v ++ signed 8 (ints (x.val[j.val]!).val) ∧
        u.val.length = v.val.length + 2048 ⦄ := by
      unfold list.values_loop0_loop0
      refine index_loop _ (fun k (u : Vec U8) => text u = text v ++ signed 8 ((ints (x.val[j.val]!).val).take k) ∧
        u.val.length = v.val.length + 8 * k) _ _ _ _ (by simp) (by simp [signed]) ?_ ?_
      · rintro i it it' u hi e ⟨g1, g2⟩
        have hi : i.val < 256 := hN ▸ hi
        simp only [list.values_loop0_loop0.body, e, bind_tc_ok, lift]
        step with slice_read x j hj as ⟨p, ep⟩
        step with read_spec p i hi as ⟨y, ey⟩
        refine spec_bind (extend_spec u _ (by simp; omega)) fun u' eu => (spec_ok _).2 ⟨_, rfl, ?_, by rw [eu]; simp; omega⟩
        rw [text, eu, bytes_append, to_slice_val, eight_signed, ← text, g1, take_ints _ _ (by simpa using hi), signed_append,
          List.append_assoc, ey, ep]
      · rintro it it' u e ⟨g1, g2⟩
        simp only [list.values_loop0_loop0.body, e, bind_tc_ok]
        rw [hN] at g1 g2
        exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at g1, g2⟩
    step with inner as ⟨u, g1, g2⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [g1, h1, List.take_succ_eq_append_getElem hj, List.flatMap_append, signed_append, List.flatMap_singleton, getElem!_pos x.val _ hj]
  · rintro it it' v e ⟨h1, h2⟩
    simp only [list.values_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by simp at h2; omega⟩
theorem four_signed {ty} (x : IScalar ty) : bytes (core.num.U32.to_le_bytes (IScalar.hcast .U32 x)).val = signed 4 [x.val] := by
  rw [u32_to_le, IScalar.hcast_val_eq, signed, List.flatMap_singleton]; rfl
theorem version_val : list.VERSION.val = 1 := by simp [list.VERSION]
theorem digest_spec (hw : Words64) (g) (e : list.Entry) (h1 : e.share.val.length ≤ 15) (h2 : e.rest.val.length ≤ 15)
    (h3 : e.set.val.length ≤ 25) (h4 : ∀ j ∈ e.set.val, j.val < e.pairs.val.length) :
    list.digest g e ⦃ r => bytes r.val = stamp (bytes g.val) e ⦄ := by
  have big := hw.max
  have hN := N_val
  unfold list.digest
  step with values_spec hw e.share.deref (by simpa using h1) as ⟨sh, es, ls⟩
  step with values_spec hw e.rest.deref (by simpa using h2) as ⟨re, er, lr⟩
  step as ⟨a, ea⟩
  step as ⟨b, eb⟩
  step as ⟨n, en⟩
  have en : n.val = 128 := by rw [en, hN]
  have first : list.digest_loop0 ⟨0#usize, n⟩ e.kappa (alloc.vec.Vec.with_capacity U8 b) ⦃ u =>
      text u = signed 4 (ints e.kappa.val) ∧ u.val.length = 512 ⦄ := by
    unfold list.digest_loop0
    refine index_loop _ (fun k (u : Vec U8) => text u = signed 4 ((ints e.kappa.val).take k) ∧ u.val.length = 4 * k) _ _ _ _ (by simp)
      ⟨rfl, rfl⟩ ?_ ?_
    · rintro i it it' u hi e' ⟨g1, g2⟩
      have hi : i.val < 128 := en ▸ hi
      simp only [list.digest_loop0.body, e', bind_tc_ok, lift]
      step with read_spec e.kappa i hi as ⟨y, ey⟩
      refine spec_bind (extend_spec u _ (by simp; omega)) fun u' eu => (spec_ok _).2 ⟨_, rfl, ?_, by rw [eu]; simp; omega⟩
      rw [text, eu, bytes_append, to_slice_val, four_signed, ← text, g1, take_ints _ _ (by simpa using hi), signed_append, ey]
    · rintro it it' u e' ⟨g1, g2⟩
      simp only [list.digest_loop0.body, e', bind_tc_ok]
      rw [en] at g1 g2
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at g1, g2⟩
  step with first as ⟨ka, ek, lk⟩
  step as ⟨c, ec⟩
  have second : list.digest_loop1 ⟨0#usize, e.set.len⟩ e.set e.pairs (alloc.vec.Vec.with_capacity U8 c) ⦃ u =>
      text u = (nats e.set.val).flatMap ((strs e.pairs.val)[·]!) ∧ u.val.length ≤ 32 * 25 ⦄ := by
    unfold list.digest_loop1
    refine index_loop _ (fun k (u : Vec U8) => text u = ((nats e.set.val).take k).flatMap ((strs e.pairs.val)[·]!) ∧
      u.val.length ≤ 32 * k) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
    · rintro i it it' u hi e' ⟨g1, g2⟩
      have hi : i.val < e.set.val.length := by simpa using hi
      simp only [list.digest_loop1.body, e', bind_tc_ok, lift]
      step as ⟨x, ex⟩
      have nx : (nats e.set.val).take (i.val + 1) = (nats e.set.val).take i.val ++ [x.val] := by
        rw [List.take_succ_eq_append_getElem (by simpa using hi), ex]; simp [nats]
      rw [nx, List.flatMap_append, ← g1]
      have := h4 x (ex ▸ List.getElem_mem _)
      step as ⟨p, ep⟩
      refine spec_bind (extend_spec u _ (by simp; omega)) fun u' eu => (spec_ok _).2 ⟨_, rfl, ?_, by rw [eu]; simp; omega⟩
      rw [text, eu, bytes_append, to_slice_val, ← text, List.flatMap_singleton, strs_index _ _ this, ep]
    · rintro it it' u e' ⟨g1, g2⟩
      simp only [list.digest_loop1.body, e', bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [List.take_of_length_le (by simp)] at g1, by simp at g2; omega⟩
  step with second as ⟨pa, ep, lp⟩
  step with Start.mask_spec e.set.deref as ⟨m, em⟩
  simp only [lift, bind_tc_ok]
  refine spec_bind (labelled_fed (named "glaze/entry" (by simp)) _ (by simp; omega)) fun x hx => ?_
  refine spec_bind (fed_digest hx) fun out eo => ?_
  have wipe (v : Vec U8) := Start.clear_ok (zeroize.Zeroize.Blanket U8.Insts.ZeroizeDefaultIsZeroes) (fun _ => (spec_ok _).2 trivial) v
  refine spec_bind (wipe _) fun _ _ => spec_bind (wipe _) fun _ _ => spec_bind (wipe _) fun _ _ => spec_bind (wipe _) fun _ _ => ?_
  rw [deref_val] at es er em
  rw [spec_ok, eo, stamp, ← es, ← er, ← ek, ← ep, ← em, ← one_byte, le_one, le_one, ← four_signed, ← u32_to_le]
  simp [parts, text]

theorem rising_spec (v : Vec Usize) (n : Usize) (b : Bool) : list.load_entry_loop0 ⟨0#usize, v.len⟩ v n b ⦃ r =>
    r = true ↔ b = true ∧ (∀ j ∈ v.val, j.val < n.val) ∧ (nats v.val).Pairwise (· < ·) ⦄ := by
  unfold list.load_entry_loop0
  refine index_loop _ (fun u (x : Bool) => x = true ↔ b = true ∧ ∀ i < u, (nats v.val)[i]! < n.val ∧
    (i ≠ 0 → (nats v.val)[i - 1]! < (nats v.val)[i]!)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e h
    have hi : i.val < v.val.length := by simpa using hi
    simp only [list.load_entry_loop0.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have ex : (nats v.val)[i.val]! = x.val := by rw [nats_get _ _ hi, getElem!_pos v.val _ hi, ex]
    have up := step_up v.slice i hi
    refine spec_bind (Pₘ := fun k : Span × Bool => k.1 = it' ∧ (k.2 = true ↔ x.val < n.val ∧
      (i.val ≠ 0 → (nats v.val)[i.val - 1]! < (nats v.val)[i.val]!))) ?_ ?_
    · split <;> rename_i c
      · exact spec_bind up fun k ek => (spec_ok _).2 ⟨rfl, ek.trans (and_iff_right c).symm⟩
      · exact (spec_ok _).2 ⟨rfl, nofun, fun x => absurd x.1 c⟩
    · rintro ⟨_, k⟩ ⟨rfl, ek⟩
      refine (spec_ok _).2 ⟨_, rfl, ?_⟩
      simp only [Bool.and_eq_true, h, Nat.forall_lt_succ_right, and_assoc]
      rw [ek, ex]
  · intro it it' o e h
    simp only [list.load_entry_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h.trans (and_congr_right fun _ => ?_)⟩
    have : (∀ j ∈ v.val, j.val < n.val) ↔ ∀ j ∈ nats v.val, j < n.val := by simp [nats]
    rw [this, rises, each, vec_len_val, nats_length]
    exact ⟨fun h => ⟨fun i hi => (h i hi).1, fun i hi => (h i hi).2⟩, fun h i hi => ⟨h.1 i hi, h.2 i hi⟩⟩
theorem same_spec (a b : Std.Array U8 64#usize) :
    list.load_entry_loop1 ⟨0#usize, 64#usize⟩ a b 0#u8 ⦃ r => (r != 0#u8) = true ↔ bytes b.val ≠ bytes a.val ⦄ := by
  unfold list.load_entry_loop1
  refine index_loop _ (fun u (x : U8) => x.val = 0 ↔ ∀ i < u, b.val[i]! = a.val[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e h
    simp only [list.load_entry_loop1.body, e, bind_tc_ok, lift]
    step with read_spec b i hi as ⟨x, ex⟩
    step with read_spec a i hi as ⟨y, ey⟩
    refine ⟨_, rfl, ?_⟩
    rw [UScalar.val_or, Nat.or_eq_zero_iff, h, UScalar.val_xor, Nat.xor_eq_zero_iff, Nat.forall_lt_succ_right, ← ex, ← ey, UScalar.eq_equiv]
  · intro it it' o e h
    simp only [list.load_entry_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, ne_eq, bytes_inj]
    refine not_congr (h.trans ⟨fun g => List.ext_getElem (by simp) fun i h1 h2 => ?_, fun g i _ => by rw [g]⟩)
    have := g i (by simpa using h1)
    rwa [getElem!_pos _ i h1, getElem!_pos _ i h2] at this
theorem widen_spec (a : Std.Array I32 128#usize) (n : Usize) (hn : n.val = 128) (s) :
    list.load_entry_loop2 ⟨0#usize, n⟩ a s ⦃ r => ints r.val = ints a.val ⦄ := by
  unfold list.load_entry_loop2
  refine spec_mono (fill_loop _ (fun t (v : I64) => v.val = (a.val[t]!).val) _ _ _ (by simp) (by simp [hn]) ?_ ?_) ?_
  · intro t it it' y _ ht e _ _
    simp only [list.load_entry_loop2.body, e, bind_tc_ok, lift]
    step with read_spec a t (lt_of_lt_of_eq ht hn) as ⟨x, ex⟩
    step as ⟨y', ey⟩
    exact ⟨IScalar.cast .I64 x, by rw [← ex]; scalar_tac, by rw [ey]⟩
  · intro it it' y e; simp [list.load_entry_loop2.body, e]
  · refine fun r h => List.ext_getElem (by simp) fun t h1 h2 => ?_
    have ht : t < 128 := by simpa using h2
    have := h.1 t (Nat.zero_le _) (hn ▸ ht)
    rw [getElem!_pos _ t (by simpa using ht), getElem!_pos _ t (by simpa using ht)] at this
    simpa [ints] using this
theorem match_spec (h : Std.Array I64 128#usize) (κ : Ints) (n : Usize) (hn : n.val = 128) :
    list.load_entry_loop3 ⟨0#usize, n⟩ h κ 0#i64 ⦃ r => (r != 0#i64) = true ↔ (ip κ).toList.take 128 ≠ ints h.val ⦄ := by
  unfold list.load_entry_loop3
  refine index_loop _ (fun u (x : I64) => x = 0#i64 ↔ ∀ i < u, κ.val[i]! = h.val[i]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' o hi e g
    have hi : i.val < 128 := hn ▸ hi
    simp only [list.load_entry_loop3.body, e, bind_tc_ok, lift]
    step with read_spec κ i (by show _ < 256; omega) as ⟨x, ex⟩
    step with read_spec h i hi as ⟨y, ey⟩
    refine ⟨_, rfl, ?_⟩
    rw [Nat.forall_lt_succ_right, ← g, ← ex, ← ey]
    simp only [IScalar.eq_equiv_bv_eq, IScalar.bv_or, IScalar.bv_xor]
    exact BitVec.or_eq_zero_iff.trans (and_congr_right fun _ => BitVec.xor_eq_zero_iff)
  · intro it it' o e g
    simp only [list.load_entry_loop3.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [bne_iff_ne, ne_eq, g, hn]
    have get (i) (hi : i < 128) (h1 h2) : ((ip κ).toList.take 128)[i]'h1 = (ints h.val)[i]'h2 ↔ κ.val[i]! = h.val[i]! := by
      rw [List.getElem_take, Vector.getElem_toList, ← getElem!_pos (ip κ) i (by omega), ip_get! _ _ (by omega), IScalar.eq_equiv,
        getElem!_pos h.val i (by simpa using hi)]
      simp [ints]
    exact not_congr ⟨fun g => List.ext_getElem (by simp) fun i h1 h2 => (get i (by simpa using h2) h1 h2).2 (g i (by simpa using h2)),
      fun g i hi => (get i hi (by simpa using hi) (by simpa using hi)).1 (by simp only [g])⟩

/-- The tests on the list, the set, the lengths and the scale. -/
theorem names_spec (l : list.List) (r : params.Row) (hr : IsListed r) (e : list.Entry) (hv : e.version.val = 1) {β : Type}
    (k : Bool → Result β) :
    ∃ b, (b = true ↔ Names l r e) ∧ (do
      let i ← params.Format.l r.format
      let i1 ← params.Format.k r.format
      let polys ← i + i1
      let b ← list.List.serves l r e.set.deref
      let fits : Bool ← if b then do
          let b1 ← core.slice.Slice.contains core.cmp.PartialEqUsize e.set.deref e.id
          if b1 then ok (decide (e.pairs.len = r.n)) else ok false
        else ok false
      let b1 : Bool ← if e.share.len = polys then
          if e.rest.len = polys then do
            let i4 ← list.scale r
            ok (decide (e.scale = i4))
          else ok false
        else ok false
      let fits1 ← list.load_entry_loop0 ⟨0#usize, e.set.len⟩ e.set r.n (fits && b1)
      k fits1) = k b := by
  have lk : (par (setOf r.format)).l ≤ 7 ∧ (par (setOf r.format)).k ≤ 8 := by cases r.format <;> decide
  obtain ⟨i, e1, h1⟩ := spec_imp_exists (format_l_spec r.format)
  obtain ⟨i1, e2, h2⟩ := spec_imp_exists (format_k_spec r.format)
  have := usize_big
  obtain ⟨p, e3, h3⟩ := spec_imp_exists (Usize.add_spec (x := i) (y := i1) (by omega))
  obtain ⟨b, e4, h4⟩ := spec_imp_exists (Start.serves_spec l r e.set.deref)
  obtain ⟨s, e5, h5, -⟩ := spec_imp_exists (Wide.finds.2 r hr)
  have e6 : core.slice.Slice.contains core.cmp.PartialEqUsize e.set.deref e.id = ok (decide (e.id ∈ e.set.val)) := by
    rw [← deref_val]
    convert contains_eq core.cmp.PartialEqUsize (fun x y => by simp [core.cmp.impls.PartialEqUsize.eq]) e.set.deref e.id
  obtain ⟨z, e7, h7⟩ := spec_imp_exists (rising_spec e.set r.n
    ((b && decide (e.id ∈ e.set.val) && decide (e.pairs.len = r.n)) && (decide (e.share.len = p) && decide (e.rest.len = p) && decide (e.scale = s))))
  refine ⟨z, ?_, ?_⟩
  · rw [deref_val, Start.mem_nats, show nats l.sets.val = [] ↔ l.sets.val = [] from List.map_eq_nil_iff] at h4
    simp only [h7, Bool.and_eq_true, decide_eq_true_eq, h4, UScalar.eq_equiv _ r.n, UScalar.eq_equiv _ p, vec_len_val, IScalar.eq_equiv,
      h5, h3, h1, h2, Names, and_assoc, hv, and_true]
  · simp only [e1, e2, e3, e4, e5, e6, bind_tc_ok]
    rw [← bind_tc_ok z k, ← e7]
    cases b <;> by_cases c1 : e.id ∈ e.set.val <;> by_cases c2 : e.share.len = p <;> by_cases c3 : e.rest.len = p <;> simp [c1, c2, c3]

theorem share_spec (x : Slice Ints) : list.long x ⦃ b => b = true ↔ ¬ ∀ p ∈ x.val, Small 40 (ip p) ⦄ := by
  have hN := N_val
  unfold list.long
  let big (j i : ℕ) := 2 ^ 40 ≤ |((x.val[j]!).val[i]!).val|
  have outer : list.long_loop0 ⟨0#usize, x.len⟩ x 0#i64 ⦃ o => o.val ≠ 0 ↔ ∃ j < x.length, ∃ i < 256, big j i ⦄ := by
    unfold list.long_loop0
    refine index_loop _ (fun u (o : I64) => (o.val = 0 ∨ o.val = 1) ∧ (o.val ≠ 0 ↔ ∃ j < u, ∃ i < 256, big j i)) _ _ _ _ (by simp)
      (by simp) ?_ ?_
    · intro j it it' o hj e ho
      have hj : j.val < x.val.length := by simpa using hj
      simp only [list.long_loop0.body, e, bind_tc_ok]
      have inner : list.long_loop0_loop0 ⟨0#usize, ring.N⟩ x o j ⦃ r => (r.val = 0 ∨ r.val = 1) ∧
          (r.val ≠ 0 ↔ (∃ j' < j.val, ∃ i < 256, big j' i) ∨ ∃ i < 256, big j.val i) ⦄ := by
        unfold list.long_loop0_loop0
        refine index_loop _ (fun u (r : I64) => (r.val = 0 ∨ r.val = 1) ∧
          (r.val ≠ 0 ↔ (∃ j' < j.val, ∃ i < 256, big j' i) ∨ ∃ i < u, big j.val i)) _ _ _ _ (by simp) (by simpa using ho) ?_ ?_
        · intro i it it' r hi e hr
          have hi : i.val < 256 := hN ▸ hi
          simp only [list.long_loop0_loop0.body, e, bind_tc_ok, lift]
          step with slice_read x j hj as ⟨a, ea⟩
          step with read_spec a i hi as ⟨v, ev⟩
          step as ⟨p, ep⟩
          have ep : p.val = 2 ^ 40 := by rw [ep]; simp [I64.size, I64.numBits]; decide
          step as ⟨p1, ep1⟩
          step as ⟨s, es⟩
          have es : s.val = 2 ^ 41 := by rw [es]; simp [U64.size, U64.numBits]
          step as ⟨s1, es1⟩
          refine ⟨_, rfl, ?_⟩
          have test : IScalar.hcast .U64 (core.num.I64.wrapping_add v p1) ≥ s1 ↔ big j.val i.val := by
            have h1 : ((IScalar.hcast .U64 (core.num.I64.wrapping_add v p1)).val : ℤ) = (v.val + p1.val) % 2 ^ 64 := by
              rw [IScalar.hcast_val_eq, Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)), core.num.I64.wrapping_add_val_eq]
              simp only [IScalar.size, IScalarTy.numBits, UScalarTy.numBits]
              exact_mod_cast Int.bmod_emod (x := v.val + p1.val) (m := 2 ^ 64)
            have h2 : -2 ^ 63 ≤ v.val ∧ v.val < 2 ^ 63 := v.hBounds
            simp only [big, ← ea, ← ev, ge_iff_le, UScalar.le_equiv, le_abs]
            omega
          have := or_flag r (decide (IScalar.hcast .U64 (core.num.I64.wrapping_add v p1) ≥ s1)) hr
          exact ⟨this.1, this.2.trans (by rw [decide_eq_true_iff, test, or_assoc, Nat.exists_lt_succ_right (p := big j.val)])⟩
        · intro it it' r e hr
          simp only [list.long_loop0_loop0.body, e, bind_tc_ok]
          exact (spec_ok _).2 ⟨_, rfl, hN ▸ hr⟩
      step with inner as ⟨r, r1, r2⟩
      exact ⟨_, rfl, r1, r2.trans (Nat.exists_lt_succ_right (p := fun j => ∃ i < 256, big j i)).symm⟩
    · intro it it' o e ho
      simp only [list.long_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using ho.2⟩
  step with outer as ⟨o, ho⟩
  refine Iff.trans (b := o.val ≠ 0) (by simp [IScalar.eq_equiv]) (ho.trans ⟨?_, fun c => ?_⟩)
  · rintro ⟨j, hj, i, hi, b⟩ h
    have := small_iff.1 (h _ (List.getElem_mem (show j < x.val.length from hj))) i hi
    rw [ip_get _ _ hi] at this
    simp only [big, getElem!_pos x.val j hj] at b
    omega
  · by_contra n
    refine c fun p hp => small_iff.2 fun i hi => lt_of_not_ge fun b => n ?_
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
    rw [ip_get _ _ hi] at b
    exact ⟨j, hj, i, hi, by simpa only [big, getElem!_pos x.val j hj] using b⟩

theorem differences_spec (x y : Slice Ints) (hl : x.val.length = y.val.length) :
    list.differences x y ⦃ r => r = 0#i64 ↔ x.val = y.val ⦄ := by
  have hN := N_val
  unfold list.differences list.differences_loop0
  refine index_loop _ (fun k (r : I64) => r = 0#i64 ↔ ∀ j < k, ∀ i < 256, (x.val[j]!).val[i]! = (y.val[j]!).val[i]!) _ _ _ _ (by simp)
    (by simp) ?_ ?_
  · intro j it it' r hj e a
    have hj : j.val < x.val.length := by simpa using hj
    simp only [list.differences_loop0.body, e, bind_tc_ok]
    have inner : list.differences_loop0_loop0 ⟨0#usize, ring.N⟩ x y r j ⦃ z => z = 0#i64 ↔ r = 0#i64 ∧
        ∀ i < 256, (x.val[j.val]!).val[i]! = (y.val[j.val]!).val[i]! ⦄ := by
      unfold list.differences_loop0_loop0
      refine index_loop _ (fun k (z : I64) => z = 0#i64 ↔ r = 0#i64 ∧ ∀ i < k, (x.val[j.val]!).val[i]! = (y.val[j.val]!).val[i]!)
        _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro i it it' z hi e b
        have hi : i.val < 256 := hN ▸ hi
        simp only [list.differences_loop0_loop0.body, e, bind_tc_ok, lift]
        step with slice_read x j hj as ⟨p, ep⟩
        step with read_spec p i hi as ⟨u, eu⟩
        step with slice_read y j (by omega) as ⟨p', ep'⟩
        step with read_spec p' i hi as ⟨v, ev⟩
        refine ⟨_, rfl, ?_⟩
        rw [KeyCheck.or_zero, b, Nat.forall_lt_succ_right, and_assoc, ← ep, ← ep', ← eu, ← ev]
        simp only [IScalar.eq_equiv_bv_eq, IScalar.bv_xor]
        exact and_congr_right fun _ => and_congr_right fun _ => BitVec.xor_eq_zero_iff
      · intro it it' z e b
        simp only [list.differences_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, by rwa [hN] at b⟩
    step with inner as ⟨z, b⟩
    exact ⟨_, rfl, by rw [b, a]; exact Nat.forall_lt_succ_right.symm⟩
  · intro it it' r e a
    simp only [list.differences_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, a.trans ⟨fun g => List.ext_getElem hl fun j h1 h2 => ?_, fun g j _ i _ => by rw [g]⟩⟩
    refine Std.Array.ext _ _ (List.ext_getElem (by rw [x.val[j].property, y.val[j].property]) fun i h3 h4 => ?_)
    have := g j (by simpa using h1) i (by simpa using h3)
    rwa [getElem!_pos x.val j h1, getElem!_pos y.val j h2, getElem!_pos _ i h3, getElem!_pos _ i h4] at this

theorem loads : Loads := by
  intro _ g l e hw
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (Wide.row_spec e.row)
  have clone {T : Type} (i : core.clone.Clone T) (h : ∀ x, i.clone x = ok x) (v : Vec T) : alloc.vec.CloneVec.clone i v = ok v := by
    obtain ⟨s, e, rfl⟩ := spec_imp_exists (Slice.clone_spec (clone := i.clone) (s := v.slice) fun x _ => h x)
    simp [alloc.vec.CloneVec.clone, e]
  refine ⟨fun no => ?_, fun r d hr hn names ed => ?_⟩
  · unfold list.load list.load_entry
    by_cases hv : e.version.val = 1
    swap
    · rw [if_pos (by simpa [UScalar.eq_equiv, version_val] using hv)]; simp
    rw [if_neg (by simpa [UScalar.eq_equiv, version_val] using hv)]
    cases o with
    | none => simp [eo, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | some r =>
      obtain ⟨hr, hn⟩ := (ho r).1 rfl
      simp only [eo, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
      obtain ⟨b, hb, eb⟩ := names_spec l r hr e hv _
      rw [eb, if_neg fun x => no ⟨r, hr, hn, hb.1 x⟩]; simp
  obtain rfl := (ho r).2 ⟨hr, hn⟩
  have D := spec_imp_exists (Wide.rowsHold.1 r hr)
  simp only [ed, ok.injEq, exists_eq_left'] at D
  have h := (atRows r d (.inr hr) D.1).1
  have lk : (par (setOf r.format)).l ≤ 7 ∧ (par (setOf r.format)).k ≤ 8 := by cases r.format <;> decide
  have sg := D.2.signers
  obtain ⟨⟨-, n1, -⟩, -, n2, n3, n4, n5, n6, -, hv⟩ := id names
  have n1 : e.set.val.length = _ := n1
  have n2 : e.pairs.val.length = _ := n2
  have n3 : e.share.val.length = _ := n3
  have n4' : e.rest.val.length = _ := n4
  obtain ⟨m, em, hm⟩ := spec_imp_exists (digest_spec hw g e (by omega) (by omega) (by omega) fun j hj => n2 ▸ n6 j hj)
  obtain ⟨x, ex, hx⟩ := spec_imp_exists (same_spec e.digest m)
  obtain ⟨lg, elg, hlg⟩ := spec_imp_exists (share_spec e.share.deref)
  rw [deref_val] at hlg
  obtain ⟨df, edf, hdf⟩ := spec_imp_exists (differences_spec e.share.deref e.rest.deref (by rw [deref_val, deref_val, n3, n4']))
  rw [deref_val, deref_val] at hdf
  have same : (decide (r.n = r.t) && (df != 0#i64)) = true ↔ ¬ (r.n = r.t → e.share = e.rest) := by
    rw [Bool.and_eq_true, decide_eq_true_iff, bne_iff_ne, ne_eq, hdf, Classical.not_imp]
    exact and_congr_right fun _ => not_congr ⟨alloc.vec.Vec.ext _ _, congrArg _⟩
  obtain ⟨n, en, hn'⟩ := spec_imp_exists (show (ring.N / 2#usize : Result Usize) ⦃ n => n.val = 128 ⦄ by step as ⟨n, e⟩; rw [e, N_val])
  obtain ⟨hf, ehf, hhf⟩ := spec_imp_exists (widen_spec e.kappa n hn' (Array.repeat 128#usize 0#i64))
  obtain ⟨κ, eκ, hκ⟩ := spec_imp_exists (KeyCheck.self_adjoint_spec hf fun v hv => by
    rw [hhf] at hv
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hv
    have : -2 ^ 31 ≤ y.val ∧ y.val < 2 ^ 31 := y.hBounds
    rw [abs_lt]; omega)
  obtain ⟨y, ey, hy⟩ := spec_imp_exists ((computes d ⟨e.rest, e.scale⟩ h).2.2 r)
  rw [if_pos ⟨n4, D.1.format.1.symm, by
    show 1 ≤ e.scale.val
    rw [n5]; exact_mod_cast Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.2 fun i hi => by have := mem_Icc.1 hi; simp; omega)⟩] at hy
  have nv : ¬ (e.version != list.VERSION) = true := by simpa [UScalar.eq_equiv, version_val] using hv
  unfold list.load list.load_entry
  rw [if_neg nv]
  simp only [eo, core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  obtain ⟨b, hb, eb⟩ := names_spec l r hr e hv _
  rw [eb, if_pos (hb.2 names), ← hm, ← hy, ← hhf]
  simp only [em, ex, elg, edf, ed, en, ehf, ey, eκ, ct.open, core.mem.take, alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_tc_ok,
    list.List.Insts.CoreCloneClone.clone, clone core.clone.CloneU8 fun _ => rfl, clone core.clone.CloneU32 fun _ => rfl,
    clone core.clone.CloneUsize fun _ => rfl, uncurry_apply_pair]
  by_cases c : bytes m.val = bytes e.digest.val
  swap
  · rw [if_neg fun z => c z.1, if_pos (hx.2 c), if_neg c]; simp
  rw [if_neg (show ¬ (x != 0#u8) = true from fun z => hx.1 z c), if_pos c]
  by_cases s : ∀ p ∈ e.share.val, Small 40 (ip p)
  swap
  · rw [if_neg fun z => s z.2.1.1, if_pos (hlg.2 s)]; simp
  rw [if_neg fun z => hlg.1 z s]
  by_cases s' : r.n = r.t → e.share = e.rest
  swap
  · rw [if_neg fun z => s' z.2.1.2, if_pos (same.2 s')]; simp
  rw [if_neg fun z => same.1 z s']
  match y with
  | .Err _ =>
    rw [if_neg fun z => by simpa [told] using z.2.2]
    simp only [bind_tc_ok, uncurry_apply_pair]
  | .Ok (k, gm) =>
    obtain ⟨w, ew, hw'⟩ := spec_imp_exists (match_spec hf k n hn')
    simp only [ew, bind_tc_ok, uncurry_apply_pair]
    by_cases c' : (ip k).toList.take 128 = ints hf.val
    · rw [if_pos ⟨c, ⟨s, s'⟩, (ip k, Nonce.wideOf gm), by simp only [told], c'⟩, if_neg fun z => hw'.1 z c']
      exact ⟨κ, hκ, by simp [pure]⟩
    · rw [if_neg fun z => by
        obtain ⟨_, e, h⟩ := z.2.2
        exact c' (by rwa [← Except.ok.inj e] at h), if_pos (hw'.2 c')]; simp

theorem claim : Claim := ⟨⟨computes, tests⟩, passes, atRows, lists, seeds, loads⟩

end Refine.Glaze.Listed
