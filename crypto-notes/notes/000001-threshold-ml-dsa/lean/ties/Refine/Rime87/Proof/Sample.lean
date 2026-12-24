import Refine.Rime87.Proof.Arith
import Refine.Rime87.Proof.Gauss
/-! # Draws from the output of F: Gaussian vectors, stock pieces and pair masks -/
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Tie
variable [Form]
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust rime Rime.Mldsa87.Encoding Rust.Scalar
open Common hiding fixed
variable [X : rime.Ext] {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ}

/-- The blocks of F under a key, a purpose and a label, at the counters 0 on. -/
def stringsOf (φ : Fns) (k : Key) (purpose : ℕ) (lab : Dig) : Strings := fun m => φ.F k purpose m lab

/-! ## Masks on polynomials -/
theorem keep_poly_spec (mask : I32) (h : mask.val = -1 ∨ mask.val = 0) (p : Poly) :
    sample.keep_poly mask p ⦃ r => ∀ k < 256, co1 r k = if mask.val = -1 then co1 p k else 0 ⦄ := by
  unfold sample.keep_poly sample.keep_poly_loop
  refine spec_mono (fill_loop _ (fun k (u : I32) => u.val = if mask.val = -1 then co1 p k else 0) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' x - hi e - hx
    unfold sample.keep_poly_loop.body
    simp only [nextOf] at e
    simp only [e, bind_tc_ok]
    step as ⟨v, hv⟩
    step as ⟨w, hw⟩
    step as ⟨a, ha⟩
    refine ⟨w, ?_, by rw [ha]⟩
    rw [hw, hv, ← getElem!_pos x.val i.val (by simpa using hi), hx i.val (.inr le_rfl)]
    exact (sign_and (c := mask.val = -1) (by split_ifs <;> omega) _).2
  · intro it it' x e; unfold sample.keep_poly_loop.body; simp only [nextOf] at e; simp [e]
  · rintro r ⟨h1, -⟩ k hk; exact h1 k (Nat.zero_le _) hk
theorem keep_spec (mask : I32) (h : mask.val = -1 ∨ mask.val = 0) (x : Slice Poly) :
    sample.keep mask x ⦃ r => r.val.length = x.val.length ∧ ∀ l < x.val.length, ∀ k < 256,
      co1 r.val[l]! k = if mask.val = -1 then co1 x.val[l]! k else 0 ⦄ := by
  unfold sample.keep sample.keep_loop
  refine spec_mono (fill_list (fun y : Slice Poly => y.val) _ (fun l (u : Poly) => ∀ k < 256, co1 u k = if mask.val = -1 then co1 x.val[l]! k else 0)
    _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · rintro i it it' y - hi e hl - hy
    unfold sample.keep_loop.body
    simp only [nextOf] at e
    simp only [e, bind_tc_ok]
    step as ⟨a, back, ha, hb⟩
    step with keep_poly_spec mask h a as ⟨u, hu⟩
    refine ⟨back u, u, ?_, by rw [hb]; simp, rfl⟩
    have ly : i.val < y.val.length := by simpa [hl] using hi
    rw [ha, ← getElem!_pos y.val i.val ly, hy i.val (.inr le_rfl)] at hu; exact hu
  · intro it it' y e; unfold sample.keep_loop.body; simp only [nextOf] at e; simp [e]
  · rintro r ⟨h0, h1, -⟩; exact ⟨h0, fun l hl => h1 l (Nat.zero_le _) hl⟩
theorem blocks_of (hX : Computes φ O) (k : Array U8 32#usize) (purpose : U8) (start : U32) (n : Usize) (label : Array U8 64#usize)
    (h : start.val + n.val ≤ 2 ^ 32) (hn : n.val ≤ 2 ^ 16) : hash.f k purpose start n label ⦃ r => r.val.length = n.val ∧
      ∀ m < n.val, fixed 136 (r.val[m]!).val = φ.F (key k) purpose.val (start.val + m) (dig label) ⦄ := by
  refine spec_mono (hX.f k purpose start n label h hn) fun r hr => ?_
  have hl : r.val.length = n.val := by simpa using congrArg List.length hr
  refine ⟨hl, fun m hm => ?_⟩
  have := congrArg (fun l => l[m]?) hr
  simp only [List.getElem?_map, List.getElem?_range hm, Option.map_some, List.getElem?_eq_getElem (hl ▸ hm)] at this
  rw [getElem!_pos r.val m (hl ▸ hm), Option.some.inj this]

theorem gaussian_le (hX : Computes φ O) {l : params.Level} (hl : Is87 l) {s : gauss.Shape} {v₁ v₂ : ℕ × ℕ}
    (hs : Refine.Gauss.IsShape s v₁ v₂ 7 8) (k : Array U8 32#usize) (purpose : U8) (label : Array U8 64#usize) (B : ℕ)
    (hB : ∀ v ∈ [v₁, v₂], Rime.Lemmas.Sampler.bound v.1 v.2 < 2 ^ 21 → Rime.Lemmas.Sampler.bound v.1 v.2 ≤ B) :
    sample.gaussian l s k purpose label ⦃ r => let y := gaussianSample v₁ v₂ (stringsOf φ (key k) purpose.val (dig label))
      r.2 = y.isSome ∧ IsPair B r.1 (y.getD 0) ⦄ := by
  unfold sample.gaussian
  step with Refine.Gauss.blocks_spec hs as ⟨n, hn⟩
  refine spec_bind (blocks_of hX k purpose 0#u32 n label (by simp [hn]) (by simp [hn])) fun b ⟨hb, hf⟩ => ?_
  have hs' : Gauss.strings b.val = stringsOf φ (key k) purpose.val (dig label) :=
    funext fun m => (hf m (by have := m.isLt; omega)).trans (by simp [stringsOf])
  rw [hn] at hb
  step with zero_spec l as ⟨z, z1, z2⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have dv : (alloc.vec.Vec.deref b).val = b.val := by simp [alloc.vec.Vec.deref]
  refine spec_bind (Refine.Gauss.sample_spec hs _ _ _ (by rw [dv]; exact hb) (by show z.one.val.length = 7; simp [z1, hl.l'])
    (by show z.two.val.length = 8; simp [z2, hl.k])) ?_
  rintro ⟨good, o1, o2⟩ hd
  have ag := Gauss.agrees v₁ v₂ _ _ _ _ hd
  rw [dv, hs'] at ag
  dsimp only at hd ag ⊢
  simp only [Std.uncurry_apply_pair]
  have hm : ∃ m : I32, core.num.I32.wrapping_neg (core.convert.num.FromI32Bool.from good) = ok m ∧ m.val = if good then -1 else 0 := by
    cases good
    exacts [⟨_, rfl, rfl⟩, ⟨_, rfl, rfl⟩]
  obtain ⟨m, e, hm⟩ := hm
  simp only [e, bind_tc_ok, core.hint.black_box]
  have h2 : m.val = -1 ∨ m.val = 0 := by rw [hm]; cases good <;> simp
  refine spec_bind (keep_spec m h2 o1) fun a ⟨a1, a2⟩ => spec_bind (keep_spec m h2 o2) fun c ⟨c1, c2⟩ => (spec_ok _).2 ?_
  rw [ag]
  obtain ⟨l1, l2⟩ := hd.lengths
  have inn (C : ℤ) (x y : List Poly) (n : ℕ) (hx : x.length = n) (hy : y.length = n) (hC : C ≤ B)
      (b : ∀ j < n, ∀ c < 256, |Refine.Gauss.coeff y j c| ≤ C)
      (h : ∀ l < y.length, ∀ k < 256, co1 x[l]! k = if m.val = -1 then co1 y[l]! k else 0) : In (-B) (B + 1) x := by
    intro p hp k hk
    obtain ⟨j, hj, rfl⟩ := mem_get hp
    rw [h j (by omega) k hk]
    have := abs_le.1 (b j (by omega) k hk)
    have e : Refine.Gauss.coeff y j k = co1 y[j]! k := rfl
    have := abs_nonneg (Refine.Gauss.coeff y j k)
    split_ifs <;> constructor <;> omega
  refine ⟨by cases good <;> rfl, ⟨a1.trans l1, c1.trans l2⟩, ?_, inn _ _ _ 7 (a1.trans l1) l1 (hB _ (.head _) hd.one_le.1) hd.one_le.2 a2,
    inn _ _ _ 8 (c1.trans l2) l2 (hB _ (.tail _ (.head _)) hd.two_le.1) hd.two_le.2 c2⟩
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · show co1 a.val[i.val / 256]! (i.val % 256) = _
    rw [a2 _ (by have := i.isLt; omega) _ (by omega), hm]; cases good <;> rfl
  · show co1 c.val[i.val / 256]! (i.val % 256) = _
    rw [c2 _ (by have := i.isLt; omega) _ (by omega), hm]; cases good <;> rfl
theorem gaussian_tight (hX : Computes φ O) {l : params.Level} (hl : Is87 l) {s : gauss.Shape} {v₁ v₂ : ℕ × ℕ}
    (hs : Refine.Gauss.IsShape s v₁ v₂ 7 8) (k : Array U8 32#usize) (purpose : U8) (label : Array U8 64#usize) (B : ℕ)
    (h1 : Rime.Lemmas.Sampler.bound v₁.1 v₁.2 ≤ B) (h2 : Rime.Lemmas.Sampler.bound v₂.1 v₂.2 ≤ B) :
    sample.gaussian l s k purpose label ⦃ r => let y := gaussianSample v₁ v₂ (stringsOf φ (key k) purpose.val (dig label))
      r.2 = y.isSome ∧ IsPair B r.1 (y.getD 0) ⦄ :=
  gaussian_le hX hl hs k purpose label B fun _ h _ => by
    rcases List.mem_pair.1 h with rfl | rfl
    exacts [h1, h2]
@[step] theorem gaussian_spec (hX : Computes φ O) {l : params.Level} (hl : Is87 l) {s : gauss.Shape} {v₁ v₂ : ℕ × ℕ}
    (hs : Refine.Gauss.IsShape s v₁ v₂ 7 8) (k : Array U8 32#usize) (purpose : U8) (label : Array U8 64#usize) :
    sample.gaussian l s k purpose label ⦃ r => let y := gaussianSample v₁ v₂ (stringsOf φ (key k) purpose.val (dig label))
      r.2 = y.isSome ∧ IsPair (2 ^ 21) r.1 (y.getD 0) ⦄ :=
  gaussian_le hX hl hs k purpose label _ fun _ _ h => by exact_mod_cast h.le

/-! ## Stock pieces -/
/-- Half-byte i of the four blocks from place a on, and the values under 15 among the first n. -/
def halfAt (blocks : List Refine.Gauss.Block) (a i : ℕ) : ℕ := ((blocks[a + i / 272]!).val[i % 272 / 2]!).val / 16 ^ (i % 2) % 16
def keptTo (blocks : List Refine.Gauss.Block) (a n : ℕ) : List ℕ := ((List.range n).map (halfAt blocks a)).filter (· < 15)
theorem keptTo_succ (blocks a n) : keptTo blocks a (n + 1) =
    keptTo blocks a n ++ if halfAt blocks a n < 15 then [halfAt blocks a n] else [] := by
  simp only [keptTo, List.range_succ, List.map_append, List.filter_append, List.map_cons, List.map_nil, List.filter_cons]
  split_ifs <;> simp_all
theorem keptTo_le (blocks a n) : (keptTo blocks a n).length ≤ n := (List.length_filter_le _ _).trans (by simp)
theorem keptTo_lt (blocks a n j) : (keptTo blocks a n).getD j 0 < 15 := by
  rw [List.getD_eq_getElem?_getD]
  cases h : (keptTo blocks a n)[j]? with
  | none => simp
  | some x => simpa using (List.mem_filter.1 (List.mem_of_getElem? h)).2
theorem keptTo_congr {b b' a a' n} (h : ∀ i < n, halfAt b a i = halfAt b' a' i) : keptTo b a n = keptTo b' a' n :=
  congrArg _ (List.map_congr_left fun i hi => h i (List.mem_range.1 hi))
theorem keptTo_zero (b a) : keptTo b a 0 = [] := rfl
attribute [local irreducible] keptTo
theorem sbelow_spec (a b : I32) (h : |a.val - b.val| < 2 ^ 31) : sample.below a b ⦃ r => r.val = if a.val < b.val then -1 else 0 ⦄ := by
  unfold sample.below
  simp only [lift, bind_tc_ok]
  step as ⟨r, hr, _⟩
  rw [abs_lt] at h
  rw [hr, shr_sign _ (by rfl), core.num.I32.wrapping_sub_val_eq, Int.bmod_eq_of_le (by omega) (by omega)]
  split_ifs <;> omega
theorem places_spec : sample.places ⦃ r => ∀ j < 256, (r.val[j]!).val = j ⦄ := by
  unfold sample.places sample.places_loop
  refine spec_mono (fill_loop _ (fun j (u : U8) => u.val = j) _ _ _ (by simp) (by simp) ?_ ?_) fun r hr j hj => hr.1 j (Nat.zero_le _) hj
  · rintro i it it' x - hi e - -
    unfold sample.places_loop.body
    simp only [nextOf] at e
    simp only [e, bind_tc_ok, lift]
    step as ⟨a, ha⟩
    exact ⟨_, by rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simpa using hi), by rw [ha]⟩
  · intro it it' x e; unfold sample.places_loop.body; simp only [nextOf] at e; simp [e]
theorem sample_place_spec (kept places : Array U8 256#usize) (hp : ∀ j < 256, (places.val[j]!).val = j) (here v : U8) :
    sample.place kept places here v ⦃ r => ∀ j < 256, (r.val[j]!).val = (kept.val[j]!).val ||| if j = here.val then v.val else 0 ⦄ := by
  unfold sample.place sample.place_loop
  refine spec_mono (fill_loop _ (fun j (u : U8) => u.val = (kept.val[j]!).val ||| if j = here.val then v.val else 0) _ _ _
    (by simp) (by simp) ?_ ?_) fun r hr j hj => hr.1 j (Nat.zero_le _) hj
  · rintro i it it' x - hi e - hx
    unfold sample.place_loop.body
    simp only [nextOf] at e
    have hi' : i.val < 256 := by simpa using hi
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (array_index places i hi) fun p ep => spec_bind (array_index x i hi) fun y ey => ?_
    step as ⟨a, ha⟩
    refine ⟨_, ?_, by rw [ha]⟩
    have m : Mask (core.num.U8.wrapping_sub 0#u8 (core.convert.num.FromU8Bool.from (decide (p = here)))) (i.val = here.val) := by
      refine mask_of_neg rfl ?_
      have : p = here ↔ i.val = here.val := by rw [← hp i.val hi', ← ep]; exact ⟨fun e => by rw [e], UScalar.eq_of_val_eq⟩
      by_cases c : p = here
      · rw [if_pos (this.1 c), decide_eq_true c]; rfl
      · rw [if_neg (this.not.1 c), decide_eq_false c]; rfl
    rw [UScalar.val_or, m.and_right, ey, hx i.val (.inr le_rfl)]
  · intro it it' x e; unfold sample.place_loop.body; simp only [nextOf] at e; simp [e]
theorem halves_spec (eta : I32) (he : eta.val = 2) (blocks : Slice Refine.Gauss.Block) (hb : blocks.val.length = 4)
    (places : Array U8 256#usize) (hp : ∀ j < 256, (places.val[j]!).val = j) :
    sample.bounded_poly_loop0 ⟨0#usize, 1088#usize⟩ eta blocks (Array.repeat 256#usize 0#u8) places 0#i32 ⦃ r =>
      r.2.val = (keptTo blocks.val 0 1088).length ∧ ∀ j < 256, (r.1.val[j]!).val = (keptTo blocks.val 0 1088).getD j 0 ⦄ := by
  unfold sample.bounded_poly_loop0
  refine index_loop _ (fun i (s : Array U8 256#usize × I32) => s.2.val = (keptTo blocks.val 0 i).length ∧
    ∀ j < 256, (s.1.val[j]!).val = (keptTo blocks.val 0 i).getD j 0) _ _ _ _ (by simp)
    ⟨by show (0 : ℤ) = (keptTo _ _ 0).length; rw [keptTo_zero]; rfl,
      fun j hj => by show _ = (keptTo _ _ 0).getD j 0; rw [Refine.Gauss.repeat_at _ _ _ (by simpa using hj), keptTo_zero]; rfl⟩ ?_ ?_
  · rintro i it it' ⟨kept, count⟩ hi e ⟨h1, h2⟩
    dsimp only at h1 h2
    have hi' : i.val < 1088 := by simpa using hi
    have le := keptTo_le blocks.val 0 i.val
    unfold sample.bounded_poly_loop0.body
    simp only [nextOf] at e
    have ne : eta = 2#i32 := IScalar.eq_of_val_eq he
    simp only [e, bind_tc_ok, lift, if_pos ne, core.hint.black_box]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    refine spec_bind (slice_index blocks i1 (by omega)) fun a ea => spec_bind (array_index a i3 (by simp; omega)) fun x ex => ?_
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7, _⟩
    have hv : (i7 &&& 15#u8).val = halfAt blocks.val 0 i.val := by
      rw [and_low (k := 4) rfl, e7, Nat.shiftRight_eq_div_pow, e6, e5, ex, ea, e1, e3, e2, halfAt, Nat.zero_add, pow_mul]; rfl
    generalize i7 &&& 15#u8 = v at hv ⊢
    have v16 : v.val < 16 := by rw [hv]; exact Nat.mod_lt _ (by norm_num)
    have hc : (UScalar.hcast .I32 v).val = v.val := by rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
    refine spec_bind (sbelow_spec _ _ (by rw [hc, abs_lt]; simp; omega)) fun keep hk => ?_
    refine spec_bind (sbelow_spec _ _ (by rw [h1, abs_lt]; simp; omega)) fun room hr => ?_
    rw [hc] at hk; rw [h1] at hr
    have hk : keep.val = if v.val < 15 then -1 else 0 := by rw [hk]; simp
    have hr : room.val = if (keptTo blocks.val 0 i.val).length < 256 then -1 else 0 := by rw [hr]; simp
    have both : (keep &&& room).val = if v.val < 15 ∧ (keptTo blocks.val 0 i.val).length < 256 then -1 else 0 := by
      rw [(sign_and hk room).1, hr]; split_ifs <;> omega
    refine spec_bind (sample_place_spec kept places hp _ _) fun kept' h3 => (spec_ok _).2 ⟨_, rfl, ?_, fun j hj => ?_⟩
    · show (core.num.I32.wrapping_sub count keep).val = _
      rw [core.num.I32.wrapping_sub_val_eq, h1, hk, keptTo_succ, ← hv, Int.bmod_eq_of_le (by split_ifs <;> omega) (by split_ifs <;> omega)]
      split_ifs <;> simp
    · show (kept'.val[j]!).val = _
      rw [h3 j hj, (mask_of_sign both .U8).and_right, h2 j hj, keptTo_succ, ← hv, IScalar.hcast_val_eq, h1]
      generalize keptTo blocks.val 0 i.val = L
      by_cases c : j < L.length
      · rw [List.getD_append _ _ _ _ c]
        split_ifs with c1 c2
        · simp at c1; omega
        all_goals simp
      · rw [List.getD_eq_default _ _ (by omega), Nat.zero_or, List.getD_append_right _ _ _ _ (by omega)]
        by_cases c2 : j = L.length
        · subst c2
          rw [Nat.sub_self, if_pos (by show _ = ((L.length : ℤ) % 2 ^ 8).toNat; omega)]
          by_cases c9 : v.val < 15
          · rw [if_pos ⟨c9, hj⟩, if_pos c9]; rfl
          · rw [if_neg fun h => c9 h.1, if_neg c9]; rfl
        · rw [List.getD_eq_default _ _ (by split_ifs <;> simp <;> omega)]
          split_ifs with c1 c3
          · simp at c1; omega
          all_goals rfl
  · rintro it it' ⟨kept, count⟩ e h
    unfold sample.bounded_poly_loop0.body; simp only [nextOf] at e; simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
theorem coefficient_spec (v : I32) (h : 0 ≤ v.val ∧ v.val < 15) : sample.coefficient 2#i32 v ⦃ r => r.val = 2 - v.val % 5 ⦄ := by
  have mask (s : I32) (c : Prop) [Decidable c] (hs : s.val = if c then -1 else 0) : (5#i32 &&& ~~~ s).val = if c then 0 else 5 := by
    by_cases hc : c
    · obtain rfl : s = (-1)#i32 := IScalar.eq_of_val_eq (by simp [hs, hc])
      rw [if_pos hc]; rfl
    · obtain rfl : s = 0#i32 := IScalar.eq_of_val_eq (by simp [hs, hc])
      rw [if_neg hc]; rfl
  unfold sample.coefficient
  simp only [if_true, lift, bind_tc_ok]
  refine spec_bind (sbelow_spec v 5#i32 (by rw [abs_lt]; simp; omega)) fun a ha => ?_
  have e1 := mask a _ ha
  generalize 5#i32 &&& ~~~ a = x at e1 ⊢
  have b1 : 0 ≤ x.val ∧ x.val ≤ 5 := by rw [e1]; split_ifs <;> omega
  step as ⟨y, hy⟩
  refine spec_bind (sbelow_spec v 10#i32 (by rw [abs_lt]; simp; omega)) fun b hb => ?_
  have e2 := mask b _ hb
  generalize 5#i32 &&& ~~~ b = z at e2 ⊢
  have b2 : 0 ≤ z.val ∧ z.val ≤ 5 := by rw [e2]; split_ifs <;> omega
  step as ⟨w, hw⟩
  step as ⟨r, hr⟩
  simp at e1 e2 hr
  split_ifs at e1 e2 <;> omega
theorem values_spec (eta : I32) (he : eta.val = 2) (out : Poly) (kept : Array U8 256#usize) (hk : ∀ j < 256, (kept.val[j]!).val < 15) :
    sample.bounded_poly_loop1 ⟨0#usize, 256#usize⟩ eta out kept ⦃ r => ∀ j < 256, co1 r j = 2 - ((kept.val[j]!).val % 5 : ℕ) ⦄ := by
  unfold sample.bounded_poly_loop1
  refine spec_mono (fill_loop _ (fun j (u : I32) => u.val = 2 - ((kept.val[j]!).val % 5 : ℕ)) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr j hj => hr.1 j (Nat.zero_le _) hj
  · rintro i it it' x - hi e - -
    unfold sample.bounded_poly_loop1.body
    simp only [nextOf] at e
    obtain rfl : eta = 2#i32 := IScalar.eq_of_val_eq he
    simp only [e, bind_tc_ok, lift]
    refine spec_bind (array_index kept i hi) fun y ey => ?_
    have hc : (UScalar.hcast .I32 y).val = y.val := by
      rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by have : y.val < 256 := by scalar_tac
                                                                       simp; omega)
    refine spec_bind (coefficient_spec _ (by have := hk i.val (by simpa using hi); rw [hc, ey]; omega)) fun u hu => ?_
    step as ⟨a, ha⟩
    exact ⟨u, by rw [hu, hc, ey]; push_cast; rfl, by rw [ha]⟩
  · intro it it' x e; unfold sample.bounded_poly_loop1.body; simp only [nextOf] at e; simp [e]
theorem bounded_poly_spec (eta : I32) (he : eta.val = 2) (blocks : Slice Refine.Gauss.Block) (hb : blocks.val.length = 4) (out : Poly) :
    sample.bounded_poly eta blocks out ⦃ r => r.1 = decide (256 ≤ (keptTo blocks.val 0 1088).length) ∧
      ∀ j < 256, co1 r.2 j = 2 - ((keptTo blocks.val 0 1088).getD j 0 % 5 : ℕ) ⦄ := by
  unfold sample.bounded_poly
  refine spec_bind places_spec fun p hp => spec_bind (halves_spec eta he blocks hb p hp) ?_
  rintro ⟨kept, count⟩ ⟨h1, h2⟩
  dsimp only at h1 h2
  simp only [Std.uncurry_apply_pair]
  refine spec_bind (values_spec eta he out kept fun j hj => by rw [h2 j hj]; exact keptTo_lt ..) fun o ho => spec_bind (Refine.Gauss.wipe_array _ (fun x => by
    simp [zeroize.Zeroize.Blanket.zeroize]) kept) fun _ _ => (spec_ok _).2 ⟨?_, fun j hj => by rw [ho j hj, h2 j hj]⟩
  simp only [decide_eq_decide]
  show (256#i32).val ≤ count.val ↔ _
  rw [h1]; show (256 : ℤ) ≤ _ ↔ _; omega
theorem bounded_part_spec (eta : I32) (he : eta.val = 2) (blocks : Slice Refine.Gauss.Block) (out : Slice Poly)
    (hb : blocks.val.length = 4 * out.val.length) (hn : out.val.length ≤ 8) :
    sample.bounded_part eta blocks out ⦃ r => r.1 = decide (∀ l < out.val.length, 256 ≤ (keptTo blocks.val (4 * l) 1088).length) ∧
      r.2.val.length = out.val.length ∧ ∀ l < out.val.length, ∀ j < 256, co1 r.2.val[l]! j = 2 - ((keptTo blocks.val (4 * l) 1088).getD j 0 % 5 : ℕ) ⦄ := by
  unfold sample.bounded_part sample.bounded_part_loop
  refine index_loop _ (fun i (s : Slice Poly × Bool) => s.2 = decide (∀ l < i, 256 ≤ (keptTo blocks.val (4 * l) 1088).length) ∧
    s.1.val.length = out.val.length ∧ ∀ l < i, ∀ j < 256, co1 s.1.val[l]! j = 2 - ((keptTo blocks.val (4 * l) 1088).getD j 0 % 5 : ℕ))
    _ _ _ _ (by simp) ⟨by simp, rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨o, good⟩ hi e ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    have hi' : i.val < out.val.length := by simpa using hi
    unfold sample.bounded_part_loop.body
    simp only [nextOf] at e
    simp only [e, bind_tc_ok]
    step as ⟨a, ea⟩
    step as ⟨a', ea'⟩
    step as ⟨b, eb⟩
    step as ⟨s, es, ls⟩
    step as ⟨x, back, ex, eback⟩
    have same : keptTo s.val 0 1088 = keptTo blocks.val (4 * i.val) 1088 := by
      refine keptTo_congr fun m hm => ?_
      have : m / 272 < 4 := by omega
      simp only [halfAt, es, ea, eb, ea', List.slice, Nat.zero_add, List.getElem!_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
        show m / 272 < 4 * i.val + 4 - 4 * i.val by omega, if_true]
    refine spec_bind (bounded_poly_spec eta he s (by simp only [es, List.slice, List.length_take, List.length_drop]; omega) x) ?_
    rintro ⟨g, p⟩ ⟨g1, g2⟩
    rw [same] at g1 g2
    simp only [Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_, by simp [eback, h2], fun l hl j hj => ?_⟩
    · dsimp only at g1 ⊢
      rw [h1, g1, ← Bool.decide_and, decide_eq_decide, Nat.forall_lt_succ_right]
    · simp only [eback, Slice.set_val_eq, get_set _ _ _ _ (h2 ▸ hi')]
      split_ifs with c
      · subst c; exact g2 j hj
      · exact h3 l (by omega) j hj
  · rintro it it' ⟨o, good⟩ e h
    unfold sample.bounded_part_loop.body; simp only [nextOf] at e; simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩
theorem halves_list (l : List (Fin 256)) : l.flatMap (fun x => [x.val % 16, x.val / 16]) =
    (List.range (2 * l.length)).map fun i => (l.getD (i / 2) 0).val / 16 ^ (i % 2) % 16 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, ih, List.length_cons, show 2 * (l.length + 1) = 2 * l.length + 1 + 1 from rfl, List.range_succ_eq_map,
      List.range_succ_eq_map]
    simp only [List.map_cons, List.map_map, List.cons_append, List.nil_append, List.cons.injEq]
    refine ⟨by simp, by have := x.isLt; simp; omega, List.map_congr_left fun i _ => ?_⟩
    simp only [Function.comp, Nat.succ_eq_add_one, show (i + 1 + 1) / 2 = i / 2 + 1 by omega, show (i + 1 + 1) % 2 = i % 2 by omega,
      List.getD_cons_succ]
theorem joined_length {w : ℕ} (f : ℕ → Fin w → Fin 256) (n : ℕ) : ((List.range n).flatMap fun b => List.ofFn (f b)).length = w * n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ, List.flatMap_append, List.length_append, ih]; simp [Nat.mul_succ]
theorem joined_get {w : ℕ} (f : ℕ → Fin w → Fin 256) (n b : ℕ) (e : Fin w) (h : b < n) :
    ((List.range n).flatMap fun b => List.ofFn (f b)).getD (w * b + e) 0 = f b e := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append]
    by_cases c : b < n
    · rw [List.getD_append _ _ _ _ (by rw [joined_length]; have := e.isLt; nlinarith), ih c]
    · obtain rfl : b = n := by omega
      rw [List.getD_append_right _ _ _ _ (by rw [joined_length]; omega), joined_length, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
      congr 1; exact Fin.ext (by simp)
theorem kept_eq (Y : Strings) (blocks : List Refine.Gauss.Block) (m : ℕ) (hm : m < 15)
    (h : ∀ b : Fin 448, b.val < 60 → fixed 136 (blocks[b.val]!).val = Y b) : Y.kept m = keptTo blocks (4 * m) 1088 := by
  rw [Strings.kept, halves_list, joined_length (fun b => Y (.ofNat _ (4 * m + b))) 4, show 2 * (136 * 4) = 1088 from rfl]
  unfold keptTo
  refine congrArg (List.filter _) (List.map_congr_left fun i hi => ?_)
  have hi : i < 1088 := List.mem_range.1 hi
  have e : (Fin.ofNat 448 (4 * m + i / 272)).val = 4 * m + i / 272 := by rw [Fin.val_ofNat]; omega
  have g := joined_get (fun b => Y (.ofNat _ (4 * m + b))) 4 (i / 272) ⟨i % 272 / 2, by omega⟩ (by omega)
  rw [show i / 2 = 136 * (i / 272) + i % 272 / 2 by omega, g, ← h _ (by omega), halfAt, e, fixed, fix]
  have l : i % 272 / 2 < (blocks[4 * m + i / 272]!).val.length := by rw [(blocks[4 * m + i / 272]!).property]; show _ < 136; omega
  rw [bytes_getD l, getElem!_pos _ (i % 272 / 2) l]
@[step] theorem bounded_spec (hX : Computes φ O) {l : params.Level} (hl : Is87 l) (k : Array U8 32#usize) (label : Array U8 64#usize) :
    sample.bounded l k label ⦃ r => let y := stockPiece (stringsOf φ (key k) 7 (dig label))
      r.2 = y.isSome ∧ Sized r.1 ∧ ∀ x ∈ y, IsPair 2 r.1 x ⦄ := by
  have e5 := hl.l'; have e6 := hl.k
  unfold sample.bounded
  step as ⟨i, ei⟩
  step as ⟨n, en⟩
  have hn : n.val = 60 := by omega
  refine spec_bind (blocks_of hX k frame.PIECE 0#u32 n label (by simp [hn]) (by simp [hn])) fun b ⟨hb, hf⟩ => ?_
  have kept (m : ℕ) (hm : m < 15) : (stringsOf φ (key k) 7 (dig label)).kept m = keptTo b.val (4 * m) 1088 :=
    kept_eq _ _ m hm fun j hj => (hf j (by omega)).trans (by simp [stringsOf, frame.PIECE])
  step with zero_spec l as ⟨z, z1, z2⟩
  step as ⟨c, ec⟩
  step as ⟨s, es, ls⟩
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  have l1 : z.one.slice.val.length = 7 := by show z.one.val.length = 7; simp [z1, e5]
  have l2 : z.two.slice.val.length = 8 := by show z.two.val.length = 8; simp [z2, e6]
  refine spec_bind (bounded_part_spec _ hl.eta s _ (by rw [l1]; exact ls.trans (by omega)) (by omega)) ?_
  rintro ⟨g1, o1⟩ ⟨a1, a2, a3⟩
  simp only [Std.uncurry_apply_pair]
  step as ⟨c', ec'⟩
  step as ⟨s', es', ls'⟩
  refine spec_bind (bounded_part_spec _ hl.eta s' _ (by rw [l2, es', List.length_drop]; omega) (by omega)) ?_
  rintro ⟨g2, o2⟩ ⟨b1, b2, b3⟩
  dsimp only at a1 a2 a3 b1 b2 b3
  have k1 (m : ℕ) (hm : m < 7) : keptTo s.val (4 * m) 1088 = (stringsOf φ (key k) 7 (dig label)).kept m := by
    rw [kept m (by omega)]
    refine keptTo_congr fun j hj => ?_
    simp only [halfAt, es, List.slice, List.drop_zero, List.getElem!_eq_getElem?_getD, List.getElem?_take,
      show 4 * m + j / 272 < c.val - 0 by omega, if_true]
  have k2 (m : ℕ) (hm : m < 8) : keptTo s'.val (4 * m) 1088 = (stringsOf φ (key k) 7 (dig label)).kept (7 + m) := by
    rw [kept _ (by omega)]
    refine keptTo_congr fun j _ => ?_
    simp only [halfAt, es', List.getElem!_eq_getElem?_getD, List.getElem?_drop, show c'.val + (4 * m + j / 272) = 4 * (7 + m) + j / 272 by omega]
  rw [l1] at a1 a2 a3; rw [l2] at b1 b2 b3
  have inn (x : List Poly) (n : ℕ) (hx : x.length = n) (bl : List Refine.Gauss.Block)
      (h : ∀ l < n, ∀ j < 256, co1 x[l]! j = 2 - ((keptTo bl (4 * l) 1088).getD j 0 % 5 : ℕ)) : In (-(2 : ℕ)) ((2 : ℕ) + 1) x := by
    intro p hp j hj
    obtain ⟨l, hl, rfl⟩ := mem_get hp
    have := keptTo_lt bl (4 * l) 1088 j
    rw [h l (by omega) j hj]; constructor <;> push_cast <;> omega
  simp only [Std.uncurry_apply_pair, spec_ok, stockPiece]
  refine ⟨?_, ⟨a2, b2⟩, fun x hx => ⟨⟨a2, b2⟩, ?_, inn _ 7 a2 _ a3, inn _ 8 b2 _ b3⟩⟩
  · rw [a1, b1, ← Bool.decide_and]
    have : ((∀ l < 7, 256 ≤ (keptTo s.val (4 * l) 1088).length) ∧ ∀ l < 8, 256 ≤ (keptTo s'.val (4 * l) 1088).length) ↔
        ∀ m < 15, 256 ≤ ((stringsOf φ (key k) 7 (dig label)).kept m).length := by
      refine ⟨fun h m hm => ?_, fun h => ⟨fun m hm => k1 m hm ▸ h m (by omega), fun m hm => k2 m hm ▸ h _ (by omega)⟩⟩
      by_cases c : m < 7
      · exact k1 m c ▸ h.1 m c
      · have := h.2 (m - 7) (by omega); rwa [k2 _ (by omega), show 7 + (m - 7) = m by omega] at this
    split_ifs with c
    · exact decide_eq_true (this.2 c)
    · exact decide_eq_false fun h => c (this.1 h)
  · split_ifs at hx
    swap; · cases hx
    cases hx
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · show co1 o1.val[i.val / 256]! (i.val % 256) = _
      rw [a3 _ (by have := i.isLt; omega) _ (by omega), k1 _ (by have := i.isLt; omega)]
    · show co1 o2.val[i.val / 256]! (i.val % 256) = _
      rw [b3 _ (by have := i.isLt; omega) _ (by omega), k2 _ (by have := i.isLt; omega)]

/-! ## Pair masks -/
/-- The number in five bytes of a block. -/
def five (b : Refine.Gauss.Block) (a : ℕ) : ℕ := (b.val[a]!).val + (b.val[a + 1]!).val * 2 ^ 8 + (b.val[a + 2]!).val * 2 ^ 16 +
  (b.val[a + 3]!).val * 2 ^ 24 + (b.val[a + 4]!).val * 2 ^ 32
theorem byte_lt (x : U8) : x.val < 256 := by scalar_tac
theorem five_lt (b : Refine.Gauss.Block) (a : ℕ) : five b a < 2 ^ 40 := by
  have := byte_lt b.val[a]!; have := byte_lt b.val[a + 1]!; have := byte_lt b.val[a + 2]!; have := byte_lt b.val[a + 3]!
  have := byte_lt b.val[a + 4]!
  unfold five; omega
theorem wide_byte (x : U8) : (UScalar.hcast .I64 x).val = x.val := by
  have := byte_lt x
  rw [UScalar.hcast_val_eq]; exact Int.bmod_eq_of_le (by simp) (by simp; omega)
theorem shl_one (k : I32) (n : ℕ) (h : k.val = n) (hn : n < 62) : (1#i64 <<< k : Result I64) ⦃ r => r.val = 2 ^ n ⦄ := by
  step as ⟨r, hr, _⟩
  have : 2 ^ n < 2 ^ 62 := Nat.pow_lt_pow_right (by norm_num) hn
  have e : ((2 : ℤ) ^ n) = ((2 ^ n : ℕ) : ℤ) := by norm_cast
  rw [hr, h, Int.toNat_natCast, Int.shiftLeft_eq, one_mul, e]
  generalize 2 ^ n = w at this
  exact Int.bmod_eq_of_le (by simp only [I64.size, I64.numBits, IScalarTy.numBits]; omega) (by simp only [I64.size, I64.numBits, IScalarTy.numBits]; omega)
theorem half_spec (b : Refine.Gauss.Block) (a : Usize) (h : a.val + 5 ≤ 136) : sample.half b a ⦃ r => r.val = five b a.val ⦄ := by
  unfold sample.half
  simp only [lift, bind_tc_ok]
  have := byte_lt b.val[a.val]!; have := byte_lt b.val[a.val + 1]!; have := byte_lt b.val[a.val + 2]!
  have := byte_lt b.val[a.val + 3]!; have := byte_lt b.val[a.val + 4]!
  refine spec_bind (array_index b a (by simp; omega)) fun x0 e0 => ?_
  have w0 := wide_byte x0
  step as ⟨a1, f1⟩
  refine spec_bind (array_index b a1 (by simp; omega)) fun x1 e1 => spec_bind (shl_one _ 8 rfl (by omega)) fun s1 t1 => ?_
  have w1 := wide_byte x1
  rw [f1] at e1; subst e0 e1
  step as ⟨p1, g1⟩
  rw [w1, t1] at g1
  step as ⟨q1, k1⟩
  step as ⟨a2, f2⟩
  refine spec_bind (array_index b a2 (by simp; omega)) fun x2 e2 => spec_bind (shl_one _ 16 rfl (by omega)) fun s2 t2 => ?_
  have w2 := wide_byte x2
  rw [f2] at e2; subst e2
  step as ⟨p2, g2⟩
  rw [w2, t2] at g2
  step as ⟨q2, k2⟩
  step as ⟨a3, f3⟩
  refine spec_bind (array_index b a3 (by simp; omega)) fun x3 e3 => spec_bind (shl_one _ 24 rfl (by omega)) fun s3 t3 => ?_
  have w3 := wide_byte x3
  rw [f3] at e3; subst e3
  step as ⟨p3, g3⟩
  rw [w3, t3] at g3
  step as ⟨q3, k3⟩
  step as ⟨a4, f4⟩
  refine spec_bind (array_index b a4 (by simp; omega)) fun x4 e4 => spec_bind (shl_one _ 32 rfl (by omega)) fun s4 t4 => ?_
  have w4 := wide_byte x4
  rw [f4] at e4; subst e4
  step as ⟨p4, g4⟩
  rw [w4, t4] at g4
  step as ⟨q4, k4⟩
  unfold five; push_cast; omega
theorem ten_eq (b : Refine.Gauss.Block) (a : ℕ) (h : a + 10 ≤ 136) :
    Rime.le (B.slice a 10 (fixed 136 b.val)) = five b a + five b (a + 5) * 2 ^ 40 := by
  have get (i : Fin 10) : (B.slice a 10 (fixed 136 b.val) i).val = (b.val[a + i.val]!).val := by
    have l : a + i.val < b.val.length := by rw [b.property]; show _ < 136; have := i.isLt; omega
    rw [B.slice, dif_pos (by have := i.isLt; omega), fixed, fix, bytes_getD l, getElem!_pos b.val (a + i.val) l]
  simp only [Rime.le, get, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty, Fin.val_succ, Fin.val_zero, five, Nat.add_assoc,
    Nat.reduceAdd, add_zero, Nat.zero_add]
  omega
theorem value_spec (blocks : Slice Refine.Gauss.Block) (p : Usize) (h : p.val / 13 < blocks.val.length) : sample.value blocks p ⦃ r =>
    r.val = (Rime.le (B.slice (10 * (p.val % 13)) 10 (fixed 136 (blocks.val[p.val / 13]!).val)) : ℤ) % q ⦄ := by
  have hq : ((q : ℕ) : ℤ) = 8380417 := by norm_num [q]
  unfold sample.value sample.HIGH
  simp only [lift, bind_tc_ok, bind_assoc]
  step as ⟨i, ei⟩
  refine spec_bind (slice_index blocks i (by omega)) fun b eb => ?_
  step as ⟨r, er⟩
  step as ⟨a, ea⟩
  refine spec_bind (half_spec b a (by omega)) fun lo hlo => ?_
  step as ⟨a5, e5⟩
  refine spec_bind (half_spec b a5 (by omega)) fun hi hhi => ?_
  have b1 := five_lt b a.val; have b2 := five_lt b a5.val
  refine spec_bind (freeze64_spec hi (by rw [abs_lt]; omega)) fun u hu => spec_bind (shl_one _ 40 rfl (by omega)) fun s hs => ?_
  have hc : (IScalar.cast .I64 u).val = u.val := by scalar_tac
  step as ⟨hh, ehh⟩
  have ehh : hh.val = 2 ^ 40 % 8380417 := by rw [ehh, hs]; rfl
  rw [hq] at hu
  have hb : 0 ≤ u.val ∧ u.val < 8380417 := by omega
  have bw : 0 ≤ (IScalar.cast .I64 u).val * hh.val ∧ (IScalar.cast .I64 u).val * hh.val < 2 ^ 47 := by rw [hc, ehh]; omega
  step as ⟨w, ew⟩
  rw [hc, ehh] at ew
  step as ⟨x, ex⟩
  refine spec_mono (freeze64_spec x (by rw [abs_lt]; omega)) fun y hy => ?_
  rw [hy, ← ei, ← eb, ← er, ← ea, ten_eq b a.val (by omega), ← e5, ex, ew, hu, hlo, hhi, hq]
  push_cast
  omega
theorem mask_poly_spec (blocks : Slice Refine.Gauss.Block) (hb : blocks.val.length = 138) (l : Usize) (hl : l.val < 7) (sign : I32)
    (hs : sign.val = 1 ∨ sign.val = -1) (acc : Poly) (ha : In1 0 q acc) : sample.add_poly blocks l sign acc ⦃ r => ∀ k < 256,
      co1 r k = (co1 acc k + sign.val * ((Rime.le (B.slice (10 * ((256 * l.val + k) % 13)) 10
        (fixed 136 (blocks.val[(256 * l.val + k) / 13]!).val)) : ℤ) % q)) % q ⦄ := by
  have hq : ((q : ℕ) : ℤ) = 8380417 := by norm_num [q]
  unfold sample.add_poly sample.add_poly_loop
  refine spec_mono (fill_loop _ (fun k (u : I32) => u.val = (co1 acc k + sign.val * ((Rime.le (B.slice (10 * ((256 * l.val + k) % 13)) 10
    (fixed 136 (blocks.val[(256 * l.val + k) / 13]!).val)) : ℤ) % q)) % q) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr j hj => hr.1 j (Nat.zero_le _) hj
  · rintro i it it' x - hi e - hx
    have hi' : i.val < 256 := by simpa using hi
    unfold sample.add_poly_loop.body
    simp only [nextOf] at e
    simp only [e, bind_tc_ok]
    refine spec_bind (array_index x i hi) fun y ey => ?_
    rw [hx i.val (.inr le_rfl)] at ey
    have by' := ha i.val hi'
    rw [co1, ← ey, hq] at by'
    step as ⟨a, ea⟩
    step as ⟨p, ep⟩
    refine spec_bind (value_spec blocks p (by omega)) fun v hv => ?_
    rw [ep, ea] at hv
    have bv : 0 ≤ v.val ∧ v.val < 8380417 := by rw [hv, hq]; omega
    have bs : -8380417 < sign.val * v.val ∧ sign.val * v.val < 8380417 := by rcases hs with h | h <;> rw [h] <;> omega
    step as ⟨w, ew⟩
    step as ⟨z, ez⟩
    refine spec_bind (freeze_spec z) fun u hu => ?_
    step as ⟨r, er⟩
    exact ⟨u, by rw [hu, ez, ew, hv, co1, ey], by rw [er]⟩
  · intro it it' x e; unfold sample.add_poly_loop.body; simp only [nextOf] at e; simp [e]
/-- Adds sign times the mask under a key, a first counter and a label, mod q. -/
@[step] theorem add_mask_spec (hX : Computes φ O) (k : Array U8 32#usize) (first : U32) (label : Array U8 64#usize) (sign : I32)
    (z : Slice Poly) {y : Vec 7 Fq} (hs : sign.val = 1 ∨ sign.val = -1) (hz : IsVq 7 z.val y) (h : first.val + 138 ≤ 2 ^ 32) :
    sample.add_mask k first label sign z ⦃ r => IsVq 7 r.val (y + (sign.val : Fq) • maskOf fun i => φ.F (key k) 3 (first.val + i) (dig label)) ⦄ := by
  obtain ⟨lz, rz, rfl⟩ := hz
  have hq : ((q : ℕ) : ℤ) = 8380417 := by norm_num [q]
  unfold sample.add_mask sample.add_mask_loop
  step as ⟨a, ea⟩
  step as ⟨n, en⟩
  have hn : n.val = 138 := by simp only [en, ea, Slice.len_val, Slice.length, lz]
  refine spec_bind (blocks_of hX k frame.MASK first n label (by omega) (by omega)) fun b ⟨hb, hf⟩ => ?_
  let v (l k : ℕ) : ℤ := (Rime.le (B.slice (10 * ((256 * l + k) % 13)) 10 (fixed 136 (b.val[(256 * l + k) / 13]!).val)) : ℤ)
  refine spec_mono (index_loop _ (fun i (s : Slice Poly × alloc.vec.Vec Refine.Gauss.Block) => s.2 = b ∧ s.1.val.length = 7 ∧
      (∀ l < i, ∀ k < 256, co1 s.1.val[l]! k = (co1 z.val[l]! k + sign.val * (v l k % q)) % q) ∧ ∀ l, i ≤ l → s.1.val[l]! = z.val[l]!)
    (fun r => r.val.length = 7 ∧ ∀ l < 7, ∀ k < 256, co1 r.val[l]! k = (co1 z.val[l]! k + sign.val * (v l k % q)) % q) _ _ _
    (by simp) ⟨rfl, lz, by simp, fun _ _ => rfl⟩ ?_ ?_) ?_
  · rintro i it it' ⟨o, b'⟩ hi e ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4
    subst b'
    have hi' : i.val < 7 := by simpa [lz] using hi
    unfold sample.add_mask_loop.body
    simp only [nextOf] at e
    simp only [e, bind_tc_ok]
    step as ⟨x, back, ex, eback⟩
    rw [← getElem!_pos o.val i.val (by omega), h4 _ le_rfl] at ex
    refine spec_bind (mask_poly_spec _ (by rw [deref_val]; omega) i hi' sign hs x (ex ▸ rz _ (get_mem (by omega)))) fun p hp => ?_
    refine (spec_ok _).2 ⟨_, rfl, rfl, by simp [eback, h2], fun l hl j hj => ?_, fun l hl => ?_⟩
    · simp only [eback, Slice.set_val_eq, get_set _ _ _ _ (h2 ▸ hi')]
      split_ifs with c
      · subst c; rw [hp j hj, ex, deref_val]
      · exact h3 l (by omega) j hj
    · simp only [eback, Slice.set_val_eq, get_set _ _ _ _ (h2 ▸ hi'), if_neg (show l ≠ i.val by omega)]; exact h4 l (by omega)
  · rintro it it' ⟨o, _⟩ e ⟨-, h2, h3, -⟩
    unfold sample.add_mask_loop.body; simp only [nextOf] at e; simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h2, by simpa [lz] using h3⟩
  · rintro r ⟨h1, h2⟩
    refine ⟨h1, fun p hp j hj => ?_, funext fun i => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := mem_get hp
      rw [h2 l (by omega) j hj, hq]; omega
    · have := i.isLt
      show ((co1 r.val[i.val / 256]! (i.val % 256) : ℤ) : Fq) = vq 7 z.val i + (sign.val : Fq) * _
      rw [h2 _ (by omega) _ (by omega), ZMod.intCast_mod, Int.cast_add, Int.cast_mul, ZMod.intCast_mod]
      simp only [v, Nat.div_add_mod, maskOf, hf _ (show i.val / 13 < n.val by omega), Int.cast_natCast, frame.MASK]
      rfl
end Rime.Mldsa87.MaskedForm.Tie
