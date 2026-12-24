import Refine.Frazil.Proof.Garble.Open.Keep
/-! # The sums of the terms of the signers -/
noncomputable section
namespace Refine.Frazil.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.Mldsa (read Gives)
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.small (Modulus)
open seed_engine (Abort)
attribute [-step] Proof.late_spec Proof.signs_spec Proof.all_spec Proof.folds_spec Proof.small_spec Proof.slot_spec
attribute [-step] Proof.held_spec Proof.primes_spec Proof.modulus_spec Proof.lanes_spec Proof.stored_lanes_spec Proof.bundles_spec
attribute [-step] Proof.first_cell_spec Proof.arc_spec Proof.piece_spec Proof.panel_spec Proof.garblers_spec Proof.row_panel_spec
attribute [-step] Proof.in_slot_spec Proof.order_fits_spec
attribute [local step] Proof.all_served Proof.folds_served Proof.small_served Proof.slot_served Proof.held_served Proof.primes_served Proof.modulus_served
attribute [local step] Proof.lanes_served Proof.bundles_served Proof.first_cell_served Proof.arc_served Proof.piece_served Proof.in_slot_served Proof.order_fits_served
set_option linter.unusedSectionVars false
variable [X : Ext] {p : Profile} {w : garble.Walk}
variable {r : Modulus} {m : ℕ}

theorem mapM_isSome {α β : Type} {f : α → Option β} : ∀ {l : List α}, (l.mapM f).isSome ↔ ∀ a ∈ l, (f a).isSome
  | [] => by simp
  | a :: l => by
    have := mapM_isSome (f := f) (l := l)
    rw [List.mapM_cons, List.forall_mem_cons, ← this]
    cases f a <;> cases l.mapM f <;> simp
theorem mapM_concat {α β : Type} {f : α → Option β} {l : List α} {a : α} {m} (e : (l ++ [a]).mapM f = some m) :
    ∃ u y, l.mapM f = some u ∧ f a = some y ∧ m = u ++ [y] := by
  rw [List.mapM_append] at e
  cases h : l.mapM f <;> cases g : f a <;> simp_all
/-- The n bytes that two ranges cut from place a on. -/
theorem cut_bytes {b s t : List U8} {a n : ℕ} (hs : s = b.drop a) (ht : t = List.slice 0 n s) : bytes t = ((bytes b).drop a).take n := by
  rw [ht, hs, ← bytes_drop, ← bytes_take]; simp [List.slice]

theorem add_packed_spec (h : IsSmallModulus r m) (b : Slice U8) (label : Slice U64) (hb : b.val.length = 33) (hl : ∀ a ∈ nats label.val, a < m) :
    garble.add_packed r b label ⦃ good y => y.val.length = label.val.length ∧ (∀ a ∈ nats y.val, a < m) ∧
      (good = true ↔ (unpacked m label.val.length (bytes b.val)).isSome) ∧ ∀ u ∈ unpacked m label.val.length (bytes b.val),
        nats y.val = vecMod m label.val.length fun i => nth m (nats label.val) i + nth m u i ⦄ := by
  have h0 : 0 < m := by have := h.1; omega
  unfold garble.add_packed
  step with unpackM_spec h b label.len hb.ge as ⟨o, ho⟩
  rw [List.take_of_length_le (by simp [hb]), show (label.len).val = label.val.length by simp] at ho
  cases o with
  | none => simp [← ho]; simpa using hl
  | some part =>
    obtain ⟨f1, f2⟩ := unpacked_facts h0 ho.symm
    step with addV_spec h label part.deref (by simpa using f1.ge) hl (by simpa using f2) as ⟨y, hy⟩
    refine ⟨by simpa using congrArg List.length hy, hy ▸ residues_lt h0 _, by simp [← ho], fun u hu => ?_⟩
    obtain rfl : nats part.val = u := by simpa [← ho] using hu
    simpa using hy

/-- The prime of label number i, and vectors of the right lengths and ranges. -/
abbrev primeOf (p : Profile) (i : ℕ) : ℕ := primeAt p (i % 5)
abbrev asNats (v : List (alloc.vec.Vec U64)) : List (List ℕ) := v.map (nats ·.val)
def Shaped (p : Profile) (v : List (alloc.vec.Vec U64)) : Prop := v.length = 5 * (late p + 1) ∧
  ∀ i < 5 * (late p + 1), (v[i]!).val.length = countFor (primeOf p i) ∧ ∀ a ∈ nats (v[i]!).val, a < primeOf p i
theorem asNats_of {v : List (alloc.vec.Vec U64)} {n : ℕ} {f : ℕ → List ℕ} (h : v.length = n) (e : ∀ i < n, nats (v[i]!).val = f i) :
    asNats v = (List.range n).map f := by
  refine List.ext_getElem (by simp [h]) fun j h1 h2 => ?_
  have h3 : j < v.length := by simpa using h1
  have := e j (h ▸ h3)
  rw [getElem!_pos v j h3] at this
  simp [this]

theorem add_terms_spec (W : Words64) (h : InTwo p) (hw : IsWalk w p) (b : Slice U8) (v : U64) (labels : Slice (alloc.vec.Vec U64))
    (hv : v.val < M₀ p) (hl : Shaped p labels.val) : garble.add_terms p w b v labels ⦃ good v' y => v'.val < M₀ p ∧ Shaped p y.val ∧
      (good = true ↔ (readTerms p (bytes b.val)).isSome) ∧ ∀ u ∈ readTerms p (bytes b.val), v'.val = (v.val + u.1) % M₀ p ∧
        ∀ i < 5 * (late p + 1), nats (y.val[i]!).val =
          vecMod (primeOf p i) (countFor (primeOf p i)) fun k => nth _ (nats (labels.val[i]!).val) k + nth _ u.2[i]! k ⦄ := by
  have := usize_big
  have hs := h.sizes
  have hb := h.bytes.2.2.2.2.2
  obtain ⟨m1, m2, -⟩ := whole_facts p
  unfold garble.add_terms
  step with terms_bytes_spec h as ⟨n, hn⟩
  split <;> rename_i c
  · have : b.val.length ≠ termsBytes p := by simpa [UScalar.eq_equiv, hn] using c
    simp [readTerms, this, hv, hl]
  have lb : b.val.length = termsBytes p := by simpa [UScalar.eq_equiv, hn] using c
  step as ⟨x0, e0⟩
  step as ⟨x1, e1⟩
  step as ⟨x2, e2⟩
  step as ⟨x3, e3⟩
  refine spec_bind (show lift (core.num.U32.from_le_bytes (Array.make 4#usize [x0, x1, x2, x3])) ⦃ y =>
    y.val = number (bytes [x0, x1, x2, x3]) ⦄ from (spec_ok _).2 (u32_from_le _)) fun y ey => ?_
  step as ⟨t, et⟩
  have et : t.val = number ((bytes b.val).take 4) := by
    rw [et, U32.cast_U64_val_eq, ey, ← bytes_take]
    congr 2
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    have : i < 4 := h1
    interval_cases i <;> simp [e0, e1, e2, e3]
  have : t.val < 256 ^ 4 := et ▸ (number_lt _).trans_le (Nat.pow_le_pow_right (by norm_num) (by simp))
  step with addM_spec hw.whole v t (by omega) as ⟨v', hv'⟩
  have ev : v'.val = (v.val + t.val) % M₀ p := by rw [hv', ← Nat.cast_add, ZMod.val_natCast]
  let u (i : ℕ) := unpacked (primeOf p i) (countFor (primeOf p i)) (chunk 33 ((bytes b.val).drop 4) i)
  unfold garble.add_terms_loop
  refine spec_bind (index_loop _ (fun k (s : Slice (alloc.vec.Vec U64) × Bool) => Shaped p s.1.val ∧
    (∀ j, k ≤ j → s.1.val[j]! = labels.val[j]!) ∧ (s.2 = true ↔ t.val < M₀ p ∧ ∀ j < k, (u j).isSome) ∧ ∀ j < k, ∀ z ∈ u j,
      nats (s.1.val[j]!).val = vecMod (primeOf p j) (countFor (primeOf p j)) fun k => nth _ (nats (labels.val[j]!).val) k + nth _ z k)
    (fun s => Shaped p s.1.val ∧ (s.2 = true ↔ t.val < M₀ p ∧ ∀ j < 5 * (late p + 1), (u j).isSome) ∧ ∀ j < 5 * (late p + 1), ∀ z ∈ u j,
      nats (s.1.val[j]!).val = vecMod (primeOf p j) (countFor (primeOf p j)) fun k => nth _ (nats (labels.val[j]!).val) k + nth _ z k)
    _ _ _ (by simp) ⟨hl, fun _ _ => rfl, by simp [hw.whole.2.2.1], fun j hj => by simp at hj⟩ ?_ ?_) ?_
  · rintro i it it' ⟨x, g⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hi : i.val < 5 * (late p + 1) := by simpa [hl.1] using hi
    have lx := h1.1
    simp only [garble.add_terms_loop.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step as ⟨i1, e1⟩
    refine spec_bind (prime_entry hw i1 (by omega)) ?_
    rintro ⟨q, c, o⟩ ⟨hq, -⟩
    rw [e1] at hq
    simp only [uncurry_apply_pair]
    have := packed_val
    have : small.PACKED.val * i.val = 33 * i.val := by rw [packed_val]
    have : 33 * i.val ≤ 1782 := by omega
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨s, hs, ls⟩
    have : small.PACKED.val ≤ s.val.length := by rw [hs, List.length_drop]; omega
    step as ⟨s1, hs1, ls1⟩
    step as ⟨a, back, ha, hback⟩
    have cut : bytes s1.val = chunk 33 ((bytes b.val).drop 4) i.val := by
      rw [cut_bytes hs hs1, chunk, List.drop_drop, e3, e2, packed_val]
    have ea : a = labels.val[i.val]! := by rw [← h2 _ le_rfl, ha, getElem!_pos x.val _ (by omega)]
    obtain ⟨k1, k2⟩ := hl.2 _ hi
    rw [← ea] at k1 k2
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
    step with add_packed_spec hq s1 a.slice (by simpa using ls1) k2 as ⟨b1, z, z1, z2, z3, z4⟩
    simp only [slice_val, k1, cut] at z1 z3 z4
    have get : ∀ j, (back ⟨z⟩).val[j]! = if j = i.val then ⟨z⟩ else x.val[j]! := fun j => by
      rw [hback, Slice.set_val_eq, set_get _ (by omega)]
    refine ⟨_, rfl, ⟨by simp [hback, lx], fun j hj => ?_⟩, fun j hj => ?_, ?_, fun j hj => ?_⟩
    · dsimp only; rw [get]; split
      · subst j; exact ⟨z1, z2⟩
      · exact h1.2 j hj
    · dsimp only; rw [get, if_neg (by omega), h2 j (by omega)]
    · simp only [Bool.and_eq_true, h3, z3, Nat.forall_lt_succ_right, and_assoc, u]
    · dsimp only; rw [get]; split
      · subst j; exact fun y hy => ea ▸ z4 y hy
      · exact h4 j (by omega)
  · rintro it it' ⟨x, g⟩ e ⟨h1, -, h3, h4⟩
    simp only [garble.add_terms_loop.body, e, bind_tc_ok]
    have : (Slice.len labels).val = 5 * (late p + 1) := by simp [hl.1]
    exact (spec_ok _).2 ⟨_, rfl, h1, this ▸ h3, this ▸ h4⟩
  rintro ⟨x, g⟩ ⟨h1, h2, h3⟩
  refine (spec_ok _).2 ⟨ev ▸ Nat.mod_lt _ (by omega), h1, ?_, fun z hz => ?_⟩
  · rw [h2, readTerms, bytes_length, ← et]
    by_cases c : t.val < M₀ p <;> simp [c, lb, mapM_isSome, u]
  · rw [readTerms, bytes_length, ← et] at hz
    split at hz
    · obtain ⟨l, hl', rfl⟩ := Option.map_eq_some_iff.1 hz
      exact ⟨ev, fun i hi => h3 i hi _ ((mapM_range hl').2 i hi)⟩
    · cases hz

theorem sumTerms_facts (h : InTwo p) {terms v l} (e : sumTerms p terms = some (v, l)) :
    l.length = 5 * (late p + 1) ∧ ∀ x ∈ l, ∀ a ∈ x, a < 64 := by
  obtain ⟨u, -, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨-, rfl⟩ := Prod.mk.inj e
  refine ⟨by simp, fun x hx a ha => ?_⟩
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
  have f := primeAt_facts p (Nat.mod_lt i (by norm_num) : i % 5 < 5)
  have := residues_lt (by omega) _ a ha
  omega
theorem sums_spec (W : Words64) (h : InTwo p) (hw : IsWalk w p) (terms : Slice (alloc.vec.Vec U8)) : garble.sums p w terms ⦃ r =>
    r.map (fun y => (y.1.val, y.2.val.map (nats ·.val))) = sumTerms p (asBytes terms.val) ⦄ := by
  have := usize_big
  have hs := h.sizes
  obtain ⟨m1, m2, -⟩ := whole_facts p
  unfold garble.sums garble.sums_loop0 garble.sums_loop1
  have := lateWord_val p
  rw [late_run, bind_tc_ok]
  step as ⟨i, hi⟩
  step as ⟨n, hn⟩
  refine spec_bind (index_loop _ (fun k (v : alloc.vec.Vec (alloc.vec.Vec U64)) => v.val.length = k ∧
      ∀ j < k, nats (v.val[j]!).val = List.replicate (countFor (primeOf p j)) 0)
    (fun s => s.1 = w ∧ s.2.val.length = n.val ∧ ∀ j < n.val, nats (s.2.val[j]!).val = List.replicate (countFor (primeOf p j)) 0)
    _ _ _ (by simp) ⟨rfl, fun j hj => by simp at hj⟩ ?_ ?_) ?_
  · rintro j it it' v hj e ⟨h1, h2⟩
    simp only [garble.sums_loop0.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.index_slice_index]
    step as ⟨i1, e1⟩
    refine spec_bind (prime_entry hw i1 (by omega)) ?_
    rintro ⟨q, c, o⟩ ⟨-, hc, -⟩
    rw [e1] at hc
    simp only [uncurry_apply_pair]
    step with zeros_spec core.clone.CloneU64 0#u64 c rfl as ⟨z, hz⟩
    step as ⟨v', hv⟩
    refine ⟨_, rfl, by simp [hv, h1], fun k hk => ?_⟩
    by_cases d : k < v.val.length
    · rw [← h2 k (by omega), hv]
      simp [List.getElem?_append_left d]
    · obtain rfl : k = j.val := by omega
      rw [hv, ← h1]
      simp [hz, nats_zeros, h1, ← hc]
  · rintro it it' v e ⟨h1, h2⟩
    simp only [garble.sums_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, h1, h2⟩
  rintro ⟨w', z⟩ ⟨rfl, z1, z2⟩
  have en : n.val = 5 * (late p + 1) := by omega
  rw [en] at z1 z2
  have pos : ∀ j, 0 < primeOf p j := fun j => (primeAt_facts p (show j % 5 < 5 by omega)).1.pos
  let T := asBytes terms.val
  simp only [uncurry_apply_pair]
  refine spec_bind (index_loop _ (fun k (s : U64 × alloc.vec.Vec (alloc.vec.Vec U64) × Bool) => s.1.val < M₀ p ∧ Shaped p s.2.1.val ∧
      (s.2.2 = true ↔ ((T.take k).mapM (readTerms p)).isSome) ∧ ∀ l ∈ (T.take k).mapM (readTerms p), s.1.val = (l.map (·.1)).sum % M₀ p ∧
        ∀ i < 5 * (late p + 1), nats (s.2.1.val[i]!).val =
          vecMod (primeOf p i) (countFor (primeOf p i)) fun k => (l.map fun y => nth _ y.2[i]! k).sum)
    (fun s => (if s.2.2 then some (s.1.val, asNats s.2.1.val) else none) = sumTerms p T) _ _ _ (by simp)
    ⟨by simp; omega, ⟨z1, fun j hj => ⟨by simpa using congrArg List.length (z2 j hj), fun a ha => ?_⟩⟩, by simp, fun l hl => ?_⟩ ?_ ?_) ?_
  · rw [z2 j hj] at ha
    rw [(List.mem_replicate.1 ha).2]; exact pos j
  · obtain rfl : l = [] := by simpa using hl
    refine ⟨by simp, fun i hi => ?_⟩
    rw [z2 i hi]
    simp [vecMod]
  · rintro j it it' ⟨v, x, g⟩ hj e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    have hj : j.val < terms.val.length := by simpa using hj
    simp only [garble.sums_loop1.body, e, bind_tc_ok, uncurry_apply_pair, alloc.vec.Vec.deref_mut, lift]
    step as ⟨b, hb⟩
    step with add_terms_spec W h hw b.deref v x.slice h1 h2 as ⟨g', v', y, k1, k2, k3, k4⟩
    have cut : T.take (j.val + 1) = T.take j.val ++ [bytes b.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [T] using hj)]; simp [T, hb]
    simp only [deref_val, slice_val] at k3 k4
    refine ⟨_, rfl, k1, k2, ?_, fun l hl => ?_⟩
    · simp only [Bool.and_eq_true, h3, k3, cut, mapM_isSome, List.forall_mem_append, List.forall_mem_singleton]
    · obtain ⟨l', u, a1, a2, rfl⟩ := mapM_concat (cut ▸ hl)
      obtain ⟨b1, b2⟩ := h4 l' a1
      obtain ⟨c1, c2⟩ := k4 u a2
      refine ⟨by rw [c1, b1]; simp, fun i hi => ?_⟩
      show nats (y.val[i]!).val = _
      rw [c2 i hi, b2 i hi]
      exact residues_congr fun k hk => by rw [nth_residues (pos i) _ hk]; simp
  · rintro it it' ⟨v, x, g⟩ e ⟨h1, h2, h3, h4⟩
    simp only [garble.sums_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [List.take_of_length_le (by simp [T])] at h3 h4
    dsimp only at h3 h4 ⊢
    rw [sumTerms]
    cases c : T.mapM (readTerms p) with
    | none => simp [c] at h3; simp [h3]
    | some l =>
      obtain ⟨a, b⟩ := h4 l c
      simp only [c, Option.isSome_some, iff_true] at h3
      rw [h3, if_pos rfl, a, asNats_of h2.1 b]; rfl
  rintro ⟨v, x, g⟩ hx
  cases g <;> simpa using hx

end Refine.Frazil.Proof
