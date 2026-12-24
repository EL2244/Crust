import Refine.SeedEngine.Proof.Dots.Many
/-! # The linear parts of a line of bits, and sides on planes -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof.Dots
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold

theorem lane_any {m p count : ℕ} {l : List U64} {x : List K} (h : Planes m p count l x) (hp : p ≤ m) {i : ℕ}
    (hi : i < 64 * ((count + 63) / 64)) : lane m ((count + 63) / 64) l i = x.getD i 0 := by
  obtain ⟨h1, h2, rfl⟩ := h
  rw [getD_range_map, lane, ← sum_subset (range_subset_range.2 hp) fun c _ hc => ?_]
  · split
    · rfl
    · exact sum_eq_zero fun c hc => by rw [h2 c (mem_range.1 hc) i (by omega) hi]; simp
  · have : p * ((count + 63) / 64) ≤ c * ((count + 63) / 64) := Nat.mul_le_mul_right _ (by simpa using hc)
    rw [bit_eq, getElem!_neg l _ (by omega)]
    simp [show (default : U64).val = 0 from rfl]

theorem sidePt_eq {count : ℕ} {l : List U64} {x : List K} {s : check.dots.Side} (h : Planes s.m.val s.m.val count l x) (hm : 0 < s.m.val)
    (ho : 0 < s.outer.val) (hd : s.outer.val ∣ count) (i n : ℕ) :
    sidePt l s i n = sideLane x s.view s.outer.val i (n / s.outer.val) (n % s.outer.val) := by
  have w : l.length / s.m.val = (count + 63) / 64 := by rw [h.words, Nat.mul_div_cancel_left _ hm]
  have lo := Nat.mod_lt n ho
  have e1 := Nat.div_mul_le_self (64 * ((count + 63) / 64)) s.outer.val
  have e2 := Nat.div_mul_cancel hd
  have le : count / s.outer.val ≤ 64 * ((count + 63) / 64) / s.outer.val := Nat.div_le_div_right (by omega)
  simp only [sidePt, sideBit, sideLane, w, h.length, entryOf]
  generalize s.view.start.val + i * s.view.row.val + (n / s.outer.val : ℕ) * s.view.step.val = e
  generalize 64 * ((count + 63) / 64) / s.outer.val = a at *
  generalize count / s.outer.val = b at *
  by_cases c : 0 ≤ e ∧ e < a
  · have : (e.toNat + 1) * s.outer.val ≤ a * s.outer.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.succ_mul] at this
    rw [if_pos c]
    refine (h.lane_getD (i := e.toNat * s.outer.val + n % s.outer.val) (by omega)).trans ?_
    split
    · rfl
    · have : b * s.outer.val ≤ e.toNat * s.outer.val := Nat.mul_le_mul_right _ (by omega)
      exact getD_past (by rw [h.length]; omega)
  · rw [if_neg c, if_neg (by omega)]; simp [bitK]

/-- The words hold m planes of w words, with the points f. -/
def Lanes (m w : ℕ) (l : List U64) (f : ℕ → K) : Prop := l.length = m * w ∧ ∀ i < 64 * w, lane m w l i = f i
theorem add_words_spec {m p count : ℕ} {f x} (sum v : Slice U64) (h : Lanes m ((count + 63) / 64) sum.val f) (hv : Planes m p count v.val x)
    (hp : p ≤ m) : check.dots.add_words sum v ⦃ r => Lanes m ((count + 63) / 64) r.val fun i => f i + x.getD i 0 ⦄ := by
  have le : v.val.length ≤ sum.val.length := by rw [hv.words, h.1]; exact Nat.mul_le_mul_right _ hp
  unfold check.dots.add_words check.dots.add_words_loop
  refine index_loop _ (fun t (r : Slice U64) => r.val.length = sum.val.length ∧
    ∀ j, (r.val[j]!).val = if j < t then (sum.val[j]!).val ^^^ (v.val[j]!).val else (sum.val[j]!).val) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨ly, hy⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [check.dots.add_words_loop.body, e, bind_tc_ok]
    refine spec_bind (Residue.slice_at_spec v i hi) fun a ea => spec_bind (Residue.slice_at_spec y i (by omega)) fun b eb => ?_
    simp only [lift, bind_tc_ok]
    refine spec_bind (Slice.update_spec y i _ (by show _ < y.val.length; omega)) fun u eu => (spec_ok _).2 ⟨_, rfl, by simpa [eu] using ly, fun j => ?_⟩
    rw [eu, Slice.set_val_eq]
    by_cases c : i.val = j
    · rw [← c, Roots.set_same (by omega), if_pos (by omega), UScalar.val_xor, ea, eb, hy, if_neg (by omega)]
    · rw [Roots.set_other _ c, hy]; exact if_congr (by omega) rfl rfl
  · rintro it it' y e ⟨ly, hy⟩
    simp only [check.dots.add_words_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, ly.trans h.1, fun i hi => ?_⟩
    beta_reduce
    rw [← h.2 i hi, ← lane_any hv hp hi, lane, lane, lane, ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [← add_mul, ← Bits.toNat_xor, bit_eq, bit_eq, bit_eq, hy, ← Nat.testBit_xor]
    split <;> rename_i k
    · rfl
    · rw [getElem!_neg v.val _ (by simpa using k), show (default : U64).val = 0 from rfl, Nat.xor_zero]

theorem point_words {m : ℕ} {s : store.Store} {a : Wire} {x : List K} {β : Type} {f : Slice U64 → Result β} {post : β → Prop}
    (h : HasBits m s a x) (k : ∀ v : Slice U64, Planes m m x.length v.val x → f v ⦃ post ⦄) :
    (do let d ← store.Store.point s a; let v ← store.Data.words d; f v) ⦃ post ⦄ := by
  obtain ⟨-, l, e, p⟩ := h
  obtain ⟨lt, e⟩ := List.getElem?_eq_some_iff.1 e
  exact spec_bind (point_spec s a lt) fun d hd => spec_bind (words_spec d) fun v hv => k v (by rw [hv, hd, e]; exact p)

theorem plain_bits_spec (W : Words64) {s : store.Store} {L : Line} {x u} (m : Usize) (hm : Degree m.val) (hc : L.count.val < cap)
    (h : Linear (HasBits m.val s) (ShowsBits m.val s) L x u) : check.dots.plain_bits s L m ⦃ r =>
      Planes m.val m.val L.count.val r.val ((List.range L.count.val).map (linearAt L x u)) ⦄ := by
  have := umax W
  have m2 := hm.bounds.1
  have m8 := hm.bounds.2.1
  rw [cap_eq] at hc
  unfold check.dots.plain_bits
  refine spec_bind (core.num.Usize.div_ceil_spec _ _ (by simp)) fun w ew => ?_
  have ew : w.val = (L.count.val + 63) / 64 := ew
  have : m.val * w.val ≤ 8 * w.val := Nat.mul_le_mul_right _ m8
  step as ⟨n, en⟩
  refine spec_bind (fromElem_spec _ _ rfl n) fun z ez => ?_
  have wire : ∀ (o : Option Wire) (y : alloc.vec.Vec U64) f, (∀ a ∈ o, HasBits m.val s a (x a.val) ∧ (x a.val).length = L.count.val) →
      Lanes m.val ((L.count.val + 63) / 64) y.val f → (match o with
        | none => ok y
        | some a => do
          let (t, back) ← lift (alloc.vec.Vec.deref_mut y)
          let d ← store.Store.point s a
          let v ← store.Data.words d
          let r ← check.dots.add_words t v
          ok (back r)) ⦃ r => Lanes m.val ((L.count.val + 63) / 64) r.val fun i => f i + o.elim 0 fun a => (x a.val).getD i 0 ⦄ := by
    rintro (_ | a) y f ho hy
    · exact (spec_ok _).2 (by simpa using hy)
    · simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
      obtain ⟨h1, h2⟩ := ho a rfl
      exact point_words h1 fun v hv => spec_bind (add_words_spec y.slice v hy (h2 ▸ hv) le_rfl) fun r hr => (spec_ok _).2 hr
  have zero : Lanes m.val ((L.count.val + 63) / 64) z.val fun _ => 0 := by
    rw [ez, en, ew]
    exact ⟨by simp, fun i hi => ((Planes.zero m.val m.val _).lane_getD hi).trans (by simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl)⟩
  refine spec_bind (wire _ z _ (fun a ha => h.wires a (by simp [show _ = some a from ha])) zero) fun y1 h1 => ?_
  refine spec_bind (wire _ y1 _ (fun a ha => h.wires a (by simp [show _ = some a from ha])) h1) fun y2 h2 => ?_
  have last : ∀ r : List U64, (Lanes m.val ((L.count.val + 63) / 64) r fun i => (0 + L.form.linear.elim 0 (fun a => (x a.val).getD i 0) +
      L.wire.elim 0 fun a => (x a.val).getD i 0) + L.public.elim 0 fun _ => u.getD i 0) →
      Planes m.val m.val L.count.val r ((List.range L.count.val).map (linearAt L x u)) := fun r hr => by
    refine Planes.of_lanes hm hr.1 (by simp) fun i hi => ?_
    rw [hr.2 i hi, getD_range_map]
    beta_reduce
    split <;> rename_i c
    · simp only [linearAt, CharTwo.sub_eq_add, zero_add]
    · have past : ∀ o : Option Wire, (∀ a ∈ o, (x a.val).length = L.count.val) → (o.elim 0 fun a => (x a.val).getD i 0) = 0 := by
        rintro (_ | a) ho
        exacts [rfl, getD_past (by rw [ho a rfl]; omega)]
      rw [past _ fun a ha => (h.wires a (by simp [show _ = some a from ha])).2, past _ fun a ha => (h.wires a (by simp [show _ = some a from ha])).2]
      cases e : L.public with
      | none => simp
      | some p => simpa using getD_past (l := u) (by rw [(h.shown p e).2]; omega)
  cases e : L.public with
  | none => exact (spec_ok _).2 (last _ (by simpa [e] using h2))
  | some p =>
    obtain ⟨⟨l, el, pl⟩, lu⟩ := h.shown p e
    obtain ⟨lt, el⟩ := List.getElem?_eq_some_iff.1 el
    simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok]
    refine spec_bind (public_spec s p lt) fun d hd => spec_bind (words_spec d) fun v hv => ?_
    refine spec_bind (add_words_spec (p := 1) (x := u) y2.slice v h2 (by rw [hv, hd, el, ← lu]; exact pl) (by omega)) fun r hr =>
      (spec_ok _).2 (last _ (by rw [e]; exact hr))

end Refine.SeedEngine.Batch.Check.Proof.Dots
