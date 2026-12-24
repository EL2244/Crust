import Refine.SeedEngine.Proof.Numbers.Tables
import Refine.SeedEngine.Proof.Numbers.Leaves
import Refine.SeedEngine.Proof.Numbers.Strings
/-! # The state of a region whose sums have eight bytes -/
noncomputable section
namespace Refine.SeedEngine.Batch.Proof.Num
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine Classical Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof.Draw
open seed_engine.program hiding Ring Unit Numbers
open Common (Bytes)
open Refine.Mldsa (read)

/-- The unit reads strings of eight bytes. -/
def Strung (u : program.Unit) : Prop := u = .Prime ∨ u = .Down
/-- The units that this state serves. -/
def WideUnit (u : program.Unit) : Prop := (∃ s, u = .Number s ∧ (s.val = 2 ∨ s.val = 4 ∨ s.val = 8)) ∨ u = .Up ∨ u = .Prime ∨ u = .Down
/-- The lengths of all lists, for n slots and room lanes. -/
structure WideShape (u : program.Unit) (own : Bool) (n m room : ℕ) (x : draw.numbers.Wide) : Prop where
  unit : x.unit = u
  lanes : x.room.val = room
  owns : x.own = own
  first : x.x.first.val = 0
  size : x.x.size.val = unitSize u
  all : x.x.all.val.length = room
  split : x.split.val.length = (if n = 0 then 0 else room / 16) ∧ ∀ b < x.split.val.length, ∀ g < 8, IsCell (x.split.val[b]!).val[g]!
  sums : x.sums.val.length = n * (m * (room / 16))
  totals : x.totals.val.length = if Strung u then 2 * room else 0
  ups : x.ups.val.length = if u = .Up then 2 * room else 0
  run : x.run.val.length = m * room
/-- The sums modulo P after t sets, with c products since the last reduction. Set j has the weight w j and the pieces Y j. -/
structure Primed (u : program.Unit) (own : Bool) (room count t c : ℕ) (w : ℕ → Fp) (Y : ℕ → ℕ → ℕ) (totals : List U128) (ups : List U64) : Prop where
  strings : Strung u → ∀ i < count, (((totals[i]!).val : Fp) = ∑ j ∈ Finset.range t, w j * Y j i ∧ (totals[i]!).val ≤ 2 ^ 49 + c * 2 ^ 113) ∧
    (own = true → ((totals[room + i]!).val : Fp) = ∑ j ∈ Finset.range t, (Y j i : Fp) ∧ (totals[room + i]!).val ≤ t * 2 ^ 64)
  ups : u = .Up → Halves room count t ups fun i => ∑ j ∈ Finset.range t, w j * Y j i
/-- The sums in the Galois ring after t sets. Set j has the pieces Z j, and its weight in slot s has the coordinates y s j. -/
def Ringed (n m room count t : ℕ) (y : ℕ → ℕ → ℕ → ℕ) (Z : ℕ → ℕ → ℕ) (sums : List draw.kernels.Total) : Prop :=
  ∀ s < n, ∀ c < m, ∀ i < count,
    totalAt sums[s * (m * (room / 16)) + (m * (i / 16) + c)]! (i % 16) ≡ ∑ j ∈ Finset.range t, Z j i * y s j c [MOD 2 ^ 48]
/-- The cells of the first g seeds hold the pieces of the sets from number first on. -/
def Celled (count first g : ℕ) (Z : ℕ → ℕ → ℕ) (split : List (Array draw.kernels.Cell 8#usize)) : Prop :=
  split ≠ [] → ∀ h < g, ∀ i < count, (nats ((split[i / 16]!).val[h]!).all.val)[i % 16]! = Z (first + h) i

theorem unit_eq' (a b : program.Unit) : program.Unit.Insts.CoreCmpPartialEqUnit.eq a b = ok (decide (a = b)) := by
  cases a <;> cases b <;> simp [program.Unit.Insts.CoreCmpPartialEqUnit.eq, read_discriminant, program.Unit.read_discriminant, lift]
theorem strings_eq (u : program.Unit) : draw.numbers.strings u = ok (decide (Strung u)) := by
  cases u <;> simp [draw.numbers.strings, Strung]
theorem WideUnit.size {u} (h : WideUnit u) : unitSize u = 2 ∨ unitSize u = 4 ∨ unitSize u = 8 := by
  rcases h with ⟨s, rfl, h⟩ | rfl | rfl | rfl <;> simp_all [unitSize]
theorem WideUnit.bytes {u} (h : WideUnit u) : program.Unit.bytes u 1#usize ⦃ r => r.val = unitSize u ⦄ := by
  rcases h with ⟨s, rfl, -⟩ | rfl | rfl | rfl <;> simp only [program.Unit.bytes, unitSize] <;> step as ⟨r, hr⟩ <;> simpa using hr
theorem side_val : draw.kernels.SIDE.val = 16 := by unfold draw.kernels.SIDE; rfl
theorem group_eight : draw.kernels.GROUP.val = 8 := by unfold draw.kernels.GROUP; rfl
theorem rep_get {T : Type} [Inhabited T] {n i : ℕ} (h : i < n) (v : T) : (List.replicate n v)[i]! = v := by simp [h]

variable {u : program.Unit} {own : Bool} {n m room count t c : ℕ} {w : ℕ → Fp} {Y Z : ℕ → ℕ → ℕ} {x : draw.numbers.Wide}

theorem Primed.more {totals ups} (h : Primed u own room count t c w Y totals ups) {c'} (le : c ≤ c') : Primed u own room count t c' w Y totals ups :=
  ⟨fun s i hi => let ⟨⟨a, b⟩, d⟩ := h.strings s i hi; ⟨⟨a, b.trans (by have := Nat.mul_le_mul_right (2 ^ 113) le; omega)⟩, d⟩, h.ups⟩

theorem wide_new (W : Words64) (hu : WideUnit u) (slots M r : Usize) (own : Bool) (hs : slots.val < 2 ^ 32) (hM : M.val ≤ 8) (hr : r.val < 2 ^ 20) :
    draw.numbers.Wide.new u slots M r own ⦃ WideShape u own slots.val M.val r.val ⦄ := by
  have um := umax W
  have side := side_val
  unfold draw.numbers.Wide.new
  step as ⟨cells, hc⟩
  rw [side] at hc
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl r as ⟨v, hv⟩
  step with WideUnit.bytes hu as ⟨size, hsize⟩
  step with wideSums_holds.1 as ⟨cell, hcell⟩
  step as ⟨i1, h1⟩
  have h1 : i1.val = if slots.val = 0 then 0 else 1 := by
    rw [h1]; split <;> rename_i z
    · have : ¬ slots > 0#usize := by scalar_tac
      simp [this]
    · have : slots > 0#usize := by scalar_tac
      simp [this]
  have : i1.val * cells.val ≤ Usize.max := by rw [h1]; split <;> omega
  step as ⟨i2, h2⟩
  have cl : (core.clone.CloneArray 8#usize draw.kernels.Cell.Insts.CoreCloneClone).clone (Array.repeat 8#usize cell) = ok (Array.repeat 8#usize cell) := by
    obtain ⟨y, e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec draw.kernels.Cell.Insts.CoreCloneClone (Array.repeat 8#usize cell)
      fun _ _ => rfl)
    exact e
  step with fromElem_spec _ _ cl i2 as ⟨v1, hv1⟩
  step with wideSums_holds.2.1 as ⟨tot, htot⟩
  have b1 : slots.val * M.val ≤ 2 ^ 32 * 8 := Nat.mul_le_mul hs.le hM
  step as ⟨i3, h3⟩
  have b2 : i3.val * cells.val ≤ 2 ^ 32 * 8 * 2 ^ 20 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨i4, h4⟩
  step with fromElem_spec draw.kernels.Total.Insts.CoreCloneClone tot rfl i4 as ⟨v2, hv2⟩
  rw [strings_eq, bind_tc_ok]
  step as ⟨i5, h5⟩
  have h5 : i5.val = if Strung u then 1 else 0 := by rw [h5]; split <;> simp [*]
  have : i5.val ≤ 1 := by rw [h5]; split <;> omega
  step as ⟨i6, h6⟩
  have : i6.val * r.val ≤ 2 * r.val := Nat.mul_le_mul_right _ (by omega)
  step as ⟨i7, h7⟩
  step with fromElem_spec core.clone.CloneU128 0#u128 rfl i7 as ⟨v3, hv3⟩
  rw [unit_eq', bind_tc_ok]
  step as ⟨i8, h8⟩
  have h8 : i8.val = if u = .Up then 1 else 0 := by rw [h8]; split <;> simp [*]
  have : i8.val ≤ 1 := by rw [h8]; split <;> omega
  step as ⟨i9, h9⟩
  have : i9.val * r.val ≤ 2 * r.val := Nat.mul_le_mul_right _ (by omega)
  step as ⟨i10, h10⟩
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl i10 as ⟨v4, hv4⟩
  have : M.val * r.val ≤ 8 * r.val := Nat.mul_le_mul_right _ hM
  step as ⟨i11, h11⟩
  step with fromElem_spec core.clone.CloneU64 0#u64 rfl i11 as ⟨v5, hv5⟩
  refine ⟨rfl, rfl, rfl, rfl, hsize, by simp [hv], ⟨?_, fun b hb g hg => ?_⟩, ?_, ?_, ?_, by simp [hv5, h11]⟩
  · simp only [hv1, List.length_replicate, h2, h1, hc]; split <;> simp
  · simp only [hv1, List.length_replicate] at hb ⊢
    rw [rep_get hb, Array.repeat_val, rep_get (by simpa using hg)]; exact hcell
  · simp only [hv2, List.length_replicate, h4, h3, hc, Nat.mul_assoc]
  · simp only [hv3, List.length_replicate, h7, h6, h5]; split <;> simp
  · simp only [hv4, List.length_replicate, h10, h9, h8]; split <;> simp

theorem block_lt {m room c i : ℕ} (h16 : 16 ∣ room) (hc : c < m) (hi : i < room) : m * (i / 16) + c < m * (room / 16) := by
  have : m * (i / 16) + m ≤ m * (room / 16) := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  omega
theorem wide_clear (h : WideShape u own n m room x) (h16 : 16 ∣ room) (hc : count ≤ room) (y) : draw.numbers.Wide.clear x ⦃ x' => WideShape u own n m room x' ∧
    Primed u own room count 0 0 w Y x'.totals.val x'.ups.val ∧ Ringed n m room count 0 y Z x'.sums.val ⦄ := by
  unfold draw.numbers.Wide.clear
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  step with wideSums_holds.2.1 as ⟨tot, htot⟩
  step with core.slice.Slice.fill.spec draw.kernels.Total.Insts.CoreCloneClone x.sums.slice tot ((spec_ok _).2 rfl) as ⟨s1, l1, e1⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU128 x.totals.slice 0#u128 ((spec_ok _).2 rfl) as ⟨s2, l2, e2⟩
  step with core.slice.Slice.fill.spec core.clone.CloneU64 x.ups.slice 0#u64 ((spec_ok _).2 rfl) as ⟨s3, l3, e3⟩
  have e1 : s1.val = List.replicate x.sums.val.length tot := e1
  have e2 : s2.val = List.replicate x.totals.val.length 0#u128 := e2
  have e3 : s3.val = List.replicate x.ups.val.length 0#u64 := e3
  have z2 : ∀ i : ℕ, (s2.val[i]!).val = 0 := fun i => by rw [e2]; exact Residue.replicate_zero rfl _ _
  have z3 : ∀ i : ℕ, (s3.val[i]!).val = 0 := fun i => by rw [e3]; exact Residue.replicate_zero rfl _ _
  refine ⟨{ h with sums := by simpa [e1] using h.sums, totals := by simpa [e2] using h.totals, ups := by simpa [e3] using h.ups },
    ⟨fun _ i _ => by simp only [vec_mk_val, z2]; simp, fun e => ⟨by simpa [e3, e] using h.ups, fun i _ => by simp only [vec_mk_val, z3]; simp⟩⟩, fun s hs c hc' i hi => ?_⟩
  have := block_lt h16 hc' (hi.trans_le hc)
  have := plane_le (n := m * (room / 16)) hs
  simp only [vec_mk_val]
  rw [e1, rep_get (by rw [h.sums]; omega), htot]; rfl

theorem wide_part (h : WideShape u own n m room x) (h16 : 16 ∣ room) (g cnt : Usize) (hg : g.val < 8) (hc : cnt.val ≤ room) {first : ℕ}
    (hx : n ≠ 0 → ∀ i < cnt.val, (x.x.all.val[i]!).val = Z (first + g.val) i) (hs : Celled cnt.val first g.val Z x.split.val) :
    draw.numbers.Wide.part x g cnt ⦃ x' => WideShape u own n m room x' ∧ Celled cnt.val first (g.val + 1) Z x'.split.val ∧
      x'.sums = x.sums ∧ x'.totals = x.totals ∧ x'.ups = x.ups ⦄ := by
  unfold draw.numbers.Wide.part
  step as ⟨b, hb⟩
  split
  · exact (spec_ok _).2 ⟨h, fun ne => absurd (List.isEmpty_iff.1 (hb.symm.trans ‹_›)) ne, rfl, rfl, rfl⟩
  have ne : x.split.val ≠ [] := fun e => ‹¬ b = true› (by rw [hb, e]; rfl)
  have n0 : n ≠ 0 := fun e => ne (List.length_eq_zero_iff.1 (by rw [h.split.1, if_pos e]))
  have l := h.split.1
  rw [if_neg n0] at l
  have la := h.all
  simp only [alloc.vec.Vec.deref_mut, lift, bind_tc_ok, uncurry_apply_pair]
  refine spec_bind ((wideSums_holds.2.2.2 x.split.slice cnt).1 g x.x.all.deref hg (show _ ≤ x.split.val.length by omega)
    (by rw [deref_val]; omega)) fun r ⟨l1, p⟩ => (spec_ok _).2 ?_
  have l1 : r.val.length = x.split.val.length := l1
  have p : ∀ b < x.split.val.length, ∀ k < 8, if b < (cnt.val + 15) / 16 ∧ k = g.val then IsCell r.val[b]!.val[k]! ∧
      r.val[b]!.val[k]!.all.val = (x.x.all.deref.val.drop (16 * b)).take 16 else r.val[b]!.val[k]! = x.split.val[b]!.val[k]! := p
  refine ⟨{ h with split := ⟨l1.trans h.split.1, fun b hb k hk => ?_⟩ }, fun _ k hk i hi => ?_, rfl, rfl, rfl⟩
  · have := p b (l1 ▸ hb) k hk
    simp only [vec_mk_val]
    split at this
    · exact this.1
    · rw [this]; exact h.split.2 b (l1 ▸ hb) k hk
  · have := p (i / 16) (by omega) k (by omega)
    simp only [vec_mk_val]
    split at this
    · rename_i z
      rw [this.2, z.2, Residue.nats_get, ← hx n0 i hi, deref_val, List.getElem!_take_of_lt _ _ _ (by omega), List.getElem!_drop,
        Nat.div_add_mod]
    · rw [this]; exact hs ne k (by omega) i hi

theorem span_val (W : Words64) : draw.numbers.SPAN ⦃ r => r.val = 2 ^ 14 ⦄ := by
  have w : System.Platform.numBits = 64 := W
  unfold draw.numbers.SPAN
  step as ⟨r, hr⟩
  rw [hr]; simp only [Usize.size, Usize.numBits, UScalarTy.numBits, w]; decide
theorem wide_lower (W : Words64) (h : WideShape u own n m room x) (first cnt : Usize) (hf : first.val < 2 ^ 32) (h8 : 8 ∣ first.val) (hc : cnt.val ≤ room)
    (hp : Primed u own room cnt.val t (first.val % 2 ^ 14 + 8) w Y x.totals.val x.ups.val) :
    draw.numbers.Wide.lower x first cnt ⦃ x' => WideShape u own n m room x' ∧
      Primed u own room cnt.val t ((first.val + 8) % 2 ^ 14) w Y x'.totals.val x'.ups.val ∧ x'.sums = x.sums ∧ x'.split = x.split ⦄ := by
  have um := umax W
  have group := group_eight
  unfold draw.numbers.Wide.lower
  obtain rfl := h.unit
  rw [strings_eq, bind_tc_ok]
  by_cases s : Strung x.unit
  swap
  · rw [if_neg (by simpa using s)]
    exact (spec_ok _).2 ⟨h, ⟨fun s' => absurd s' s, hp.ups⟩, rfl, rfl⟩
  rw [if_pos (by simpa using s)]
  step as ⟨i, hi⟩
  step with span_val W as ⟨span, hspan⟩
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, bind_tc_ok]
  rw [hi, hspan, group]
  split
  swap
  · rename_i z
    have z : ¬ (first.val + 8) % 2 ^ 14 = 0 := by simpa using z
    exact (spec_ok _).2 ⟨h, hp.more (by omega), rfl, rfl⟩
  have l := h.totals
  rw [if_pos s] at l
  step with alloc.vec.Vec.index_mut_RangeTo_spec x.totals ⟨cnt⟩ (show cnt.val ≤ x.totals.val.length by omega) as ⟨y, back, y1, y2, y3⟩
  have y2 : y.val.length = cnt.val := y2
  refine spec_bind (lower_wide y) fun r ⟨r1, r2⟩ => (spec_ok _).2 ?_
  have e : (back r).val = x.totals.val.setSlice! 0 r.val := y3 r
  refine ⟨{ h with totals := by rw [← h.totals]; show (back r).val.length = _; rw [e, List.length_setSlice!] }, ⟨fun _ j hj => ?_, hp.ups⟩, rfl, rfl⟩
  obtain ⟨⟨a, -⟩, d⟩ := hp.strings s j hj
  show (((back r).val[j]!.val : Fp) = _ ∧ (back r).val[j]!.val ≤ _) ∧ (_ → ((back r).val[room + j]!.val : Fp) = _ ∧ (back r).val[room + j]!.val ≤ _)
  rw [e, List.getElem!_setSlice!_middle _ _ _ _ (by omega), List.getElem!_setSlice!_suffix _ _ _ _ (by omega), Nat.sub_zero, r2 j (by omega),
    y1, List.getElem!_slice _ _ _ _ (by omega), Nat.zero_add, ZMod.natCast_mod]
  have : (x.totals.val[j]!).val % wideP < 2 ^ 49 := (Nat.mod_lt _ wideP_pos).trans (by decide)
  exact ⟨⟨a, by omega⟩, d⟩

end Refine.SeedEngine.Batch.Proof.Num
