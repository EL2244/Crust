import Refine.Frazil.Proof.Sources.Rows
/-! # One set more, and the planes -/
noncomputable section
namespace Refine.Frazil.Sources
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil Refine.SeedEngine Refine.SeedEngine.Proof Classical
open frazil.sources (Want Expanded)
open Refine.SeedEngine.Large (P room IsP pointP RedSix elsSix elSix Fp inSix sixFrom)
open Refine.Mldsa (read)

/-- The byte of the weight, and the rows in use. -/
def wt (k : seed_engine.keys.Keys) (s U : ℕ) : ℕ := coords (degreeOf k.terms) (phiE k s U)
def halvesOf (k : seed_engine.keys.Keys) : ℕ := (degreeOf k.terms + 3) / 4
theorem IsE.coords {m : ℕ} (hm : Degree m) {r : U8} {y : K} (h : IsE m r y) : r.val = coords m y := by rw [← h.2, coords_inE hm h.1]
theorem halves_cases {k : seed_engine.keys.Keys} (hk : Seeded k) : (halvesOf k = 1 ∨ halvesOf k = 2) ∧
    2 ^ degreeOf k.terms ≤ if halvesOf k = 1 then 16 else 256 := by
  unfold halvesOf
  rcases (degree_of hk.valid).1 with e | e | e <;> rw [e] <;> decide

theorem weigh_spec {k w} (hk : Seeded k) (x : sources.Rows) (hx : Fixed k w x) (U : U32) (hU : U.val < 2 ^ k.terms.n.val) :
    sources.Rows.weigh x U ⦃ y => ∃ v, y = { x with weights := v } ∧ v.val.length = k.terms.slots.val ∧
      ∀ s < k.terms.slots.val, IsE (degreeOf k.terms) v.val[s]! (phiE k s U.val) ⦄ := by
  unfold sources.Rows.weigh sources.Rows.weigh_loop
  have hl := hx.small.1
  refine spec_bind (index_loop _ (fun j (v : alloc.vec.Vec U8) => v.val.length = k.terms.slots.val ∧
    ∀ s < j, IsE (degreeOf k.terms) v.val[s]! (phiE k s U.val)) (fun v => v.val.length = k.terms.slots.val ∧
      ∀ s < k.terms.slots.val, IsE (degreeOf k.terms) v.val[s]! (phiE k s U.val)) _ _ _ (by simp) ⟨hx.weights, by simp⟩ ?_ ?_)
    fun v h => (spec_ok _).2 ⟨v, rfl, h⟩
  · rintro s it it' v hs e ⟨l, q⟩
    have hs : s.val < x.small.val.length := by simpa using hs
    simp only [sources.Rows.weigh_loop.body, e, bind_tc_ok]
    step as ⟨o, ho⟩
    refine spec_bind (ho ▸ hx.small.2 s.val hs U hU) fun b hb => ?_
    step as ⟨z, back, hz, hback⟩
    refine ⟨_, rfl, by simp [hback, l], fun t ht => ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ (by omega)]
    split
    · subst t; exact hb
    · exact q t (by omega)
  · rintro it it' v e ⟨l, q⟩
    simp only [sources.Rows.weigh_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, l, fun s hs => q s (by simp; omega)⟩

/-- The set U gives word j to row r, under the weight of V. -/
def Feeds (k : seed_engine.keys.Keys) (w : List Want) (U V r j : ℕ) : Prop :=
  U &&& (w[j / 4]!).owner.val = 0 ∧ InRow (wt k (w[j / 4]!).slot.val V) r
theorem add_spec (W : Words64) {k} (hk : Seeded k) (w : Slice Want) (hw : w.val.length < 2 ^ 40) (hs : ∀ a ∈ w.val, a.slot.val < k.terms.slots.val)
    (x : sources.Rows) (hx : Fixed k w.val x) (U V : U32) (hU : V.val < 2 ^ k.terms.n.val) (all : Slice (Array U8 8#usize))
    (hall : 4 * w.val.length ≤ all.val.length) (without : U64) :
    sources.Rows.add x k w (U, V) all without ⦃ y => Fixed k w.val y ∧ ∀ r < 16 * halvesOf k, ∀ j < 4 * w.val.length,
      cell y r j = cell x r j + if Feeds k w.val U.val V.val r j then D (chunk all.val j) else 0 ⦄ := by
  have := usize_max W
  obtain ⟨hh, hd⟩ := halves_cases hk
  unfold sources.Rows.add sources.Rows.add_loop
  dsimp only
  refine spec_bind (weigh_spec hk x hx V hU) ?_
  rintro _ ⟨v, rfl, lv, hv⟩
  obtain ⟨f0, f1, f2⟩ := hx.first
  dsimp only
  refine spec_bind (UScalar.sub_spec (by simp; omega)) fun n hn => ?_
  have hn : n.val = x.groups.val.length - 1 := by simpa using hn.1
  refine index_loop _ (fun g (y : sources.Rows) => Fixed k w.val y ∧ y.weights = v ∧ y.groups = x.groups ∧
    ∀ r < 16 * halvesOf k, ∀ j < 4 * w.val.length, cell y r j = cell x r j +
      if j < 4 * (x.groups.val[g]!).val ∧ Feeds k w.val U.val V.val r j then D (chunk all.val j) else 0) _ _ _ _ (by simp)
    ⟨⟨hx.first, hx.groups, hx.small, lv, hx.halves, hx.row, hx.sums⟩, rfl, rfl, fun r _ j _ => by
      rw [if_neg (fun h => by have := h.1; simp [f0] at this), add_zero]; rfl⟩ ?_ ?_
  · rintro g it it' y hg e ⟨hy, yw, yg, q⟩
    obtain ⟨g1, g2, g3⟩ := hx.groups g.val (by omega)
    simp only [sources.Rows.add_loop.body, e, bind_tc_ok, yg, yw, lift]
    step as ⟨a, ha⟩
    step as ⟨g', hg'⟩
    step as ⟨b, hb⟩
    rw [← getElem!_pos] at ha hb
    rw [hg'] at hb
    rw [← ha, ← hb] at g1 g3
    rw [← hb] at g2
    step as ⟨u, hu⟩
    have hslot := hs u (hu ▸ List.getElem_mem _)
    rw [← getElem!_pos] at hu
    have same : ∀ r j, 4 * a.val ≤ j → j < 4 * b.val → (Feeds k w.val U.val V.val r j ↔ U.val &&& u.owner.val = 0 ∧ InRow (wt k u.slot.val V.val) r) :=
      fun r j h1 h2 => by obtain ⟨e1, e2⟩ := g3 (j / 4) (by omega) (by omega); rw [Feeds, e1, e2, ← hu]
    refine spec_bind (gives_spec k u U without) fun c hc => ?_
    split
    · step as ⟨u', hu'⟩
      obtain rfl : u' = u := by rw [hu', hu, getElem!_pos]
      step as ⟨z, hz⟩
      have hz' := hv _ hslot
      rw [getElem!_pos v.val _ (by omega), ← hz] at hz'
      step as ⟨i3, h3⟩
      step as ⟨i4, h4⟩
      step as ⟨i5, h5⟩
      step as ⟨part, hp, lp⟩
      have lp : part.val.length = 4 * b.val - 4 * a.val := by simp only [Slice.length] at lp; omega
      have e1 : y.halves.val = halvesOf k := hy.halves
      refine spec_bind (put_spec W y hy hw (e1 ▸ hh) (UScalar.cast .Usize z) i3 (by rw [cast_up, e1]; exact hz'.1.trans_le hd) part
        (by rw [hy.row]; omega)) fun y' ⟨hy', yw', yg', q'⟩ => ?_
      refine (spec_ok _).2 ⟨_, rfl, hy', yw'.trans yw, yg'.trans yg, fun r hr j hj => ?_⟩
      rw [q' r (e1 ▸ hr) j (hy.row ▸ hj), q r hr j hj, add_assoc, ← ha, ← hb, cast_up, IsE.coords (degree_of hk.valid).1 hz']
      congr 1
      by_cases c1 : j < 4 * a.val
      · rw [if_neg (fun h : _ ∧ i3.val ≤ j ∧ _ => by omega), add_zero]
        exact ite_iff ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨c1, h.2⟩⟩
      · rw [if_neg (fun h : j < 4 * a.val ∧ _ => c1 h.1), zero_add]
        refine if_ctx_congr ⟨fun h => ⟨by omega, (same r j (by omega) (by omega)).2 ⟨hc.1 ‹_›, h.1⟩⟩,
          fun h => ⟨((same r j (by omega) h.1).1 h.2).2, by omega, by omega⟩⟩ (fun h => ?_) fun _ => rfl
        rw [chunk, chunk, hp, List.getElem!_slice _ _ _ _ (by omega), show i4.val + (j - i3.val) = j by omega]
    · refine (spec_ok _).2 ⟨_, rfl, hy, yw, yg, fun r hr j hj => ?_⟩
      rw [q r hr j hj, ← ha, ← hb]
      congr 1
      refine ite_iff ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨?_, h.2⟩⟩
      by_contra c1
      exact ‹¬ c = true› (hc.2 ((same r j (by omega) h.1).1 h.2).1)
  · rintro it it' y e ⟨hy, -, -, q⟩
    simp only [sources.Rows.add_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, hy, fun r hr j hj => ?_⟩
    rw [q r hr j hj, hn, f2]
    congr 1
    exact ite_iff (and_iff_right hj)

theorem spread_spec (planes : Array seed_engine.k.K 9#usize) (x : seed_engine.k.K) (bits : Usize) :
    sources.spread planes x bits ⦃ r => ∀ c < 9, elK r.val[c]! = elK planes.val[c]! + if bits.val.testBit c then elK x else 0 ⦄ := by
  have hb : 32 ≤ System.Platform.numBits := by rcases System.Platform.numBits_eq with e | e <;> omega
  unfold sources.spread sources.spread_loop
  refine index_loop _ (fun j (r : Array seed_engine.k.K 9#usize) => ∀ c < 9,
    elK r.val[c]! = elK planes.val[c]! + if c < j ∧ bits.val.testBit c then elK x else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' r hi e q
    have hi : i.val < 9 := hi
    simp only [sources.spread_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    have hbit : (a &&& 1#usize = 1#usize) ↔ bits.val.testBit i.val := by
      rw [← shr_and_one, ← ha]
      exact ⟨fun h => by simpa using congrArg UScalar.val h, fun h => UScalar.eq_of_val_eq (by simpa using h)⟩
    split
    · step as ⟨y, hy⟩
      step as ⟨z, hz⟩
      step as ⟨t, ht⟩
      refine ⟨_, rfl, fun c hc => ?_⟩
      rw [ht, Array.set_val_eq, get_set _ _ _ _ (by simp; omega)]
      split
      · subst c
        rw [hz, hy, ← getElem!_pos, q _ hi, if_neg (by omega), add_zero, if_pos ⟨by omega, hbit.1 ‹_›⟩]
      · rw [q c hc]; congr 1; exact ite_iff (and_congr_left' (by omega))
    · refine (spec_ok _).2 ⟨_, rfl, fun c hc => ?_⟩
      rw [q c hc]; congr 1
      refine ite_iff ⟨fun h => ⟨by omega, h.2⟩, fun h => ⟨?_, h.2⟩⟩
      by_contra c1
      exact ‹¬ _› (hbit.2 (by rw [show i.val = c by omega]; exact h.2))
  · intro it it' r e q
    simp only [sources.spread_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, fun c hc => ?_⟩
    rw [q c hc]; congr 1; exact ite_iff (and_iff_right hc)

/-- Four words as one element, and the planes that row r feeds. -/
def whole (f : ℕ → K) : K := f 0 + gen ^ 64 * (f 1 + gen ^ 64 * (f 2 + gen ^ 64 * f 3))
def bitsOf (r : ℕ) : ℕ := if r < 16 then r ||| 256 else (r - 16) * 16
theorem elK_four (a b c d : U64) (h) : elK (Array.make 4#usize [a, b, c, d] h) = whole fun t => D ([a, b, c, d][t]!).val := by
  have lt : ∀ x : U64, x.val < 2 ^ 64 := fun x => x.hBounds
  have e : (Array.make 4#usize [a, b, c, d] h).val = [a, b, c, d] := rfl
  rw [elK, e, wide_cons, wide_cons, wide_cons, wide_cons, digits_add _ (lt _), digits_add _ (lt _), digits_add _ (lt _)]
  simp [whole]
theorem planes_spec (W : Words64) {k w} (hk : Seeded k) (hw : w.length < 2 ^ 40) (x : sources.Rows) (hx : Fixed k w x) (i : Usize) (hi : i.val < w.length) :
    sources.Rows.planes x i ⦃ r => ∀ c < 9, elK r.val[c]! =
      ∑ a ∈ Finset.range (16 * halvesOf k), if (bitsOf a).testBit c then whole fun t => cell x a (4 * i.val + t) else 0 ⦄ := by
  have := usize_max W
  have hb : System.Platform.numBits = 64 := W
  obtain ⟨hh, -⟩ := halves_cases hk
  have e1 : x.halves.val = halvesOf k := hx.halves
  have hrow := hx.row
  unfold sources.Rows.planes sources.Rows.planes_loop
  refine spec_bind (UScalar.mul_spec (by scalar_tac)) fun n hn => ?_
  have hn : n.val = 16 * x.halves.val := hn
  refine index_loop _ (fun j (r : Array seed_engine.k.K 9#usize) => ∀ c < 9, elK r.val[c]! =
    ∑ a ∈ Finset.range j, if (bitsOf a).testBit c then whole fun t => cell x a (4 * i.val + t) else 0) _ 0#usize n _ (Nat.zero_le _) ?_ ?_ ?_
  · intro c hc
    rw [Gr.repeat_at 9#usize _ hc, elK_zero]; rfl
  · intro a it it' r ha e q
    have b1 := cell_lt (row := x.row.val) (n := 16 * x.halves.val) (r := a.val) (j := 4 * i.val + 4) (by omega) (by omega)
    have b0 : 16 * x.halves.val * x.row.val ≤ 32 * x.row.val := Nat.mul_le_mul_right _ (by omega)
    have hs := hx.sums
    simp only [sources.Rows.planes_loop.body, e, bind_tc_ok]
    step as ⟨v, hv⟩
    subst hv
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    step as ⟨i4, h4⟩
    step as ⟨s, hs1, hs2⟩
    have hs2 : s.val.length = x.sums.val.val.length - i4.val := hs2
    have l4 : 4 ≤ s.val.length := by omega
    step as ⟨part, hp, lp⟩
    have lp : part.val.length = 4 := by simpa using lp
    have hbits : (if a < 16#usize then ok (a ||| 256#usize) else do let i5 ← a - 16#usize; i5 <<< 4#i32 : Result Usize)
        ⦃ b => b.val = bitsOf a.val ⦄ := by
      split
      · rename_i c
        have c : a.val < 16 := c
        rw [spec_ok, bitsOf, if_pos c, UScalar.val_or]; rfl
      · rename_i c
        have c : ¬ a.val < 16 := c
        step as ⟨d, hd⟩
        step as ⟨b, hb'⟩
        rw [hb', bitsOf, if_neg c, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by rw [Usize.size, Usize.numBits]; simp only [UScalarTy.numBits, hb]; omega), hd]
    refine spec_bind hbits fun bits hbits => ?_
    step as ⟨w0, e0⟩
    step as ⟨w1, e1'⟩
    step as ⟨w2, e2⟩
    step as ⟨w3, e3⟩
    refine spec_bind (spread_spec r _ bits) fun r' hr' => ?_
    refine (spec_ok _).2 ⟨_, rfl, fun c hc => ?_⟩
    rw [hr' c hc, q c hc, Finset.sum_range_succ, hbits, elK_four]
    have at' : ∀ t < 4, part.val[t]! = x.sums.val.val[x.row.val * a.val + (4 * i.val + t)]! := fun t ht => by
      rw [hp, List.getElem!_slice _ _ _ _ (by omega), hs1, Nat.zero_add, List.getElem!_eq_getElem?_getD, List.getElem?_drop,
        ← List.getElem!_eq_getElem?_getD, show i4.val + t = x.row.val * a.val + (4 * i.val + t) by omega]
    rw [← getElem!_pos] at e0 e1' e2 e3
    simp only [whole, cell, ← at' 0 (by omega), ← at' 1 (by omega), ← at' 2 (by omega), ← at' 3 (by omega), e0, e1', e2, e3]
    rfl
  · intro it it' r e q
    simp only [sources.Rows.planes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun c hc => by rw [q c hc, hn, e1]⟩

end Refine.Frazil.Sources
