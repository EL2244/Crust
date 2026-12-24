import Refine.Glaze.Proof.Nonce.Conv
import Refine.Glaze.Proof.Nonce.Bounds
import Refine.Mldsa.Proof.VerifyBase
/-! # The centres -/
noncomputable section
namespace Refine.Glaze.Nonce
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical Finset
open Common (Bytes Fq q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec)

open Mldsa.Verifier (slice_read)
variable {l k : ℕ} {t : Rest} {n : List R}

theorem map_ip (x : List Ints) (j : ℕ) (hj : j < x.length) : (x.map ip)[j]! = ip x[j]! := by
  rw [getElem!_pos _ j (by simpa using hj), getElem!_pos x j hj, List.getElem_map]
theorem shl_spec (x : I128) (y : U32) (hy : y.val < 128) (h : |x.val * 2 ^ y.val| < 2 ^ 127) :
    x <<< y ⦃ z => z.val = x.val * 2 ^ y.val ⦄ := by
  step as ⟨z, e⟩
  rw [e, Int.shiftLeft_eq, show I128.size = 2 ^ 128 by simp [I128.size, I128.numBits]]
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)
theorem Ico_succ (f : ℕ → ℤ) (a b j : ℕ) : ∑ e ∈ Ico a (min b (j + 1)), f e = ∑ e ∈ Ico a (min b j), f e + if a ≤ j ∧ j < b then f j else 0 := by
  split_ifs with c
  · rw [min_eq_right (by omega), min_eq_right (by omega), sum_Ico_succ_top c.1]
  · rw [add_zero]
    by_cases d : b ≤ j
    · rw [min_eq_left (by omega), min_eq_left d]
    · rw [Ico_eq_empty (by omega), Ico_eq_empty (by omega)]
theorem part_fits (h15 : l + k ≤ 15) (hm : ∀ j < l + k, ∀ i < 256, mass n[j]! (adjoint t.x[j]!) i ≤ 2 ^ 76) (a b : ℕ) (hb : b ≤ l + k) (i : Fin 256) : |part t n a b i| ≤ 2 ^ 80 := by
  rw [part]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ (2 ^ 76) fun j hj => ?_).trans ?_)
  · rw [get_fin]
    exact (product_le _ _ _ i.isLt).trans (hm _ (by have := (mem_Ico.1 hj).2; omega) _ i.isLt)
  · have : ((b - a : ℕ) : ℤ) ≤ 15 := by omega
    rw [Nat.card_Ico, nsmul_eq_mul]; nlinarith

theorem part_sums_spec (L : Usize) (x y : Slice Ints) (hl : L.val = l) (hx : x.val.map ip = t.x) (hy : y.val.map ip = n)
    (h : t.x.length = l + k ∧ n.length = l + k ∧ l + k ≤ 15) (small : ∀ j < l + k, Small 62 t.x[j]!)
    (hm : ∀ j < l + k, ∀ i < 256, mass n[j]! (adjoint t.x[j]!) i ≤ 2 ^ 76) : key.part_sums L x y ⦃ s => ∀ i : Fin 256,
      ((s.val[0]!).val[i.val]!).val = part t n 0 l i ∧ ((s.val[1]!).val[i.val]!).val = part t n l (l + k) i ⦄ := by
  have hN := N_val
  have lx : x.val.length = l + k := by rw [← h.1, ← hx, List.length_map]
  have ly : y.val.length = l + k := by rw [← h.2.1, ← hy, List.length_map]
  unfold key.part_sums key.part_sums_loop0
  refine index_loop _ (fun j s => ∀ i : Fin 256, ((s.val[0]!).val[i.val]!).val = part t n 0 (min l j) i ∧
    ((s.val[1]!).val[i.val]!).val = part t n l (min (l + k) j) i) _ _ _ _ (by simp) (fun i => ?_) ?_ ?_
  · rw [repeat_get _ _ 0 (by simp), repeat_get _ _ 1 (by simp), repeat_get _ _ _ (by simp)]
    simp [part]
  · intro j it it' s hj e hs
    have hj : j.val < l + k := by simpa [lx] using hj
    simp only [key.part_sums_loop0.body, e, bind_tc_ok]
    have pick : (if j < L then ok 0#usize else ok 1#usize : Result Usize) ⦃ p => p.val = if j.val < l then 0 else 1 ⦄ := by
      by_cases c : j.val < l
      · rw [if_pos (by scalar_tac), if_pos c]; simp
      · rw [if_neg (by scalar_tac), if_neg c]; simp
    step with pick as ⟨p, ep⟩
    have p2 : p.val < 2 := by rw [ep]; split_ifs <;> omega
    step with slice_read y j (by omega) as ⟨a, ea⟩
    step with slice_read x j (by omega) as ⟨b, eb⟩
    have ea : ip a = n[j.val]! := by rw [← hy, map_ip _ _ (by omega), ea]
    have eb : ip b = t.x[j.val]! := by rw [← hx, map_ip _ _ (by omega), eb]
    step with adjoint_spec b (eb ▸ small _ hj) as ⟨c, ec⟩
    rw [eb] at ec
    step with mul_ints_spec a c (fun i hi => by rw [ea, ec]; exact (hm _ hj i hi).trans_lt (by norm_num)) as ⟨m, em⟩
    rw [ea, ec] at em
    have next (i : Fin 256) : part t n 0 (min l (j.val + 1)) i = part t n 0 (min l j.val) i + (if p.val = 0 then (m.val[i.val]!).val else 0) ∧
        part t n l (min (l + k) (j.val + 1)) i = part t n l (min (l + k) j.val) i + (if p.val = 1 then (m.val[i.val]!).val else 0) := by
      rw [part, part, part, part, Ico_succ, Ico_succ, ← wide_val m _ i.isLt, em, ep, ← get_fin]
      generalize (intProduct (adjoint t.x[j.val]!) n[j.val]!)[i] = z
      by_cases c : j.val < l
      · simp [c, show ¬ l ≤ j.val by omega]
      · simp [c, show l ≤ j.val by omega, hj]
    have inner : key.part_sums_loop0_loop0 ⟨0#usize, ring.N⟩ s p m ⦃ r => ∀ a < 2, ∀ i < 256, ((r.val[a]!).val[i]!).val =
        ((s.val[a]!).val[i]!).val + if p.val = a then (m.val[i]!).val else 0 ⦄ := by
      unfold key.part_sums_loop0_loop0
      refine index_loop _ (fun u r => ∀ a < 2, ∀ i < 256, ((r.val[a]!).val[i]!).val =
        ((s.val[a]!).val[i]!).val + if p.val = a ∧ i < u then (m.val[i]!).val else 0) _ _ _ _ (by simp) (by simp) ?_ ?_
      · intro i it it' r hi e hr
        have hi : i.val < 256 := hN ▸ hi
        simp only [key.part_sums_loop0_loop0.body, e, bind_tc_ok]
        step with read_spec m i (by simpa using hi) as ⟨u, eu⟩
        step with read_spec r p (by simpa using p2) as ⟨w, ew⟩
        step with read_spec w i (by simpa using hi) as ⟨o, eo⟩
        have : |o.val + u.val| < 2 ^ 127 := by
          have h0 := hr _ p2 _ hi
          rw [if_neg (by omega), add_zero] at h0
          have h1 := hs ⟨_, hi⟩
          have h2 := next ⟨_, hi⟩
          have h3 := part_fits h.2.2 hm 0 (min l (j.val + 1)) (by omega) ⟨_, hi⟩
          have h4 := part_fits h.2.2 hm l (min (l + k) (j.val + 1)) (by omega) ⟨_, hi⟩
          rw [eo, ew, h0, eu]
          dsimp only at h1 h2
          by_cases c : p.val = 0
          · rw [c, h1.1]; rw [h2.1, if_pos c] at h3; exact h3.trans_lt (by norm_num)
          · have c : p.val = 1 := by omega
            rw [c, h1.2]; rw [h2.2, if_pos c] at h4; exact h4.trans_lt (by norm_num)
        have := fits128 this
        step as ⟨v, ev⟩
        step as ⟨w', back, ew', eb'⟩
        step as ⟨z, ez⟩
        refine ⟨_, rfl, fun a ha c hc => ?_⟩
        have ew' : w' = w := by rw [ew', ew, getElem!_pos]
        rw [eb', set_get r p z a (by simpa using p2)]
        by_cases d : a = p.val
        · rw [if_pos d, ez, ew', set_get w i v c (by simpa using hi)]
          by_cases f : c = i.val
          · rw [if_pos f, if_pos ⟨d.symm, by omega⟩, ev, eo, ew, eu, hr _ p2 _ hi, if_neg (by omega), add_zero, d, f]
          · rw [if_neg f, ew, ← d, hr a ha c hc]
            split_ifs <;> first | rfl | omega
        · rw [if_neg d, hr a ha c hc]
          split_ifs <;> first | rfl | omega
      · intro it it' r e hr
        simp only [key.part_sums_loop0_loop0.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨r, rfl, fun a ha i hi => ?_⟩
        rw [hr a ha i hi]
        split_ifs <;> first | rfl | omega
    step with inner as ⟨r, hr⟩
    refine ⟨r, rfl, fun i => ?_⟩
    rw [hr 0 (by omega) _ i.isLt, hr 1 (by omega) _ i.isLt, (hs i).1, (hs i).2, (next i).1, (next i).2]
    exact ⟨rfl, rfl⟩
  · intro it it' s e hs
    simp only [key.part_sums_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨s, rfl, fun i => ?_⟩
    have := hs i
    rwa [show (Slice.len x).val = l + k by simpa using lx, min_eq_left (by omega), min_self] at this

theorem weigh_wide_spec (s : Std.Array Wide 2#usize) (v : Std.Array (I64 × I64) 2#usize) (sc : I128)
    (hz : 1 ≤ sc.val ∧ sc.val < 2 ^ 46)
    (pos : ∀ p < 2, 0 < (v.val[p]!).1.val ∧ (v.val[p]!).1.val < 2 ^ 50 ∧ 0 < (v.val[p]!).2.val ∧ (v.val[p]!).2.val < 2 ^ 31)
    (cut : ℕ → ℕ → ℤ) (hc : ∀ p i, cut p i = (((s.val[p]!).val[i]!).val * ((v.val[p]!).2.val * 2 ^ 96)).tdiv ((v.val[p]!).1.val * sc.val))
    (cuts : ∀ p < 2, ∀ i < 256, |cut p i| ≤ 2 ^ 103) :
    key.weigh_wide s v sc ⦃ r => ∀ i < 256, (r.val[i]!).val = ∑ p ∈ range 2, cut p i ⦄ := by
  have hN := N_val
  have hW : ring.WIDE.val = 96 := by simp [ring.WIDE]
  unfold key.weigh_wide key.weigh_wide_loop0
  refine index_loop _ (fun u r => ∀ i < 256, (r.val[i]!).val = if i < u then ∑ p ∈ range 2, cut p i else 0) _ _ _ _ (by simp)
    (fun i hi => by rw [repeat_get _ _ _ (by simpa using hi)]; simp) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < 256 := hN ▸ hi
    simp only [key.weigh_wide_loop0.body, e, bind_tc_ok]
    have inner : key.weigh_wide_loop0_loop0 ⟨0#usize, 2#usize⟩ s v sc r i ⦃ z => ∀ c < 256, (z.val[c]!).val =
        if c = i.val then ∑ p ∈ range 2, cut p c else (r.val[c]!).val ⦄ := by
      unfold key.weigh_wide_loop0_loop0
      refine index_loop _ (fun u z => ∀ c < 256, (z.val[c]!).val =
        if c = i.val then ∑ p ∈ range u, cut p c else (r.val[c]!).val) _ _ _ _ (by simp) (fun c hc => ?_) ?_ ?_
      · split_ifs with d
        · rw [d, hr _ hi, if_neg (by omega)]; simp
        · rfl
      · intro p it it' z hp e hz'
        have hp : p.val < 2 := hp
        have pp := pos _ hp
        simp only [key.weigh_wide_loop0_loop0.body, e, bind_tc_ok]
        step with read_spec s p (by simpa using hp) as ⟨a, ea⟩
        step with read_spec a i (by simpa using hi) as ⟨u, eu⟩
        step with read_spec v p (by simpa using hp) as ⟨x0, d, ed⟩
        step as ⟨d', ed'⟩
        step with shl_spec 1#i128 ring.WIDE (by omega) (by rw [hW]; decide) as ⟨o, eo⟩
        have eo : o.val = 2 ^ 96 := by rw [eo, hW]; decide
        have ed' : d'.val = (v.val[p.val]!).2.val := by rw [ed', ← ed]; simp
        have := fits128 (x := d'.val * o.val) (by rw [eo, abs_lt]; omega)
        step as ⟨c, ec⟩
        step with read_spec v p (by simpa using hp) as ⟨m, x1, em⟩
        step as ⟨m', em'⟩
        have em' : m'.val = (v.val[p.val]!).1.val := by rw [em', ← em]; simp
        have : m'.val * sc.val ≤ 2 ^ 50 * 2 ^ 46 := mul_le_mul (by omega) (by omega) (by omega) (by norm_num)
        have : 0 < m'.val * sc.val := mul_pos (by omega) (by omega)
        have := fits128 (x := m'.val * sc.val) (by rw [abs_lt]; omega)
        step as ⟨w, ew⟩
        have cu : (u.val * c.val).tdiv w.val = cut p.val i.val := by rw [hc, eu, ea, ec, ed', eo, ew, em']
        have one := cuts _ hp _ hi
        step with mul_div_spec u c w (by omega) (by rw [cu]; exact one.trans_lt (by norm_num)) as ⟨y, ey⟩
        step with read_spec z i (by simpa using hi) as ⟨f, ef⟩
        have ef : f.val = ∑ p ∈ range p.val, cut p i.val := by rw [ef, hz' _ hi, if_pos rfl]
        have : |f.val| ≤ 2 * 2 ^ 103 := by
          rw [ef]
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun a ha => cuts a (by have := mem_range.1 ha; omega) _ hi).trans ?_)
          have : (p.val : ℤ) ≤ 2 := by omega
          rw [card_range, nsmul_eq_mul]; nlinarith
        have := fits128 (x := f.val + y.val) ((abs_add_le _ _).trans_lt (by rw [ey, cu]; linarith))
        step as ⟨b, eb⟩
        step as ⟨z', ez⟩
        refine ⟨_, rfl, fun c hc => ?_⟩
        rw [ez, set_get z i b c (by simpa using hi)]
        split_ifs with d
        · rw [eb, ef, ey, cu, d, sum_range_succ]
        · rw [hz' c hc, if_neg d]
      · intro it it' z e hz
        simp only [key.weigh_wide_loop0_loop0.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨z, rfl, fun c hc => ?_⟩
        exact hz c hc
    step with inner as ⟨z, hz⟩
    refine ⟨z, rfl, fun c hc => ?_⟩
    rw [hz c hc, hr c hc]
    split_ifs <;> first | rfl | omega
  · intro it it' r e hr
    simp only [key.weigh_wide_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, fun i hi => by rw [hr i hi, if_pos (by omega)]⟩

theorem weigh_three_spec (s : Std.Array Wide 3#usize) (v : Std.Array (I64 × I64) 3#usize) (sc : I128) (o : I128) (ho : 0 ≤ o.val ∧ o.val ≤ 2 ^ 96)
    (hz : 1 ≤ sc.val ∧ sc.val < 2 ^ 46)
    (pos : ∀ p < 3, 0 < (v.val[p]!).1.val ∧ (v.val[p]!).1.val < 2 ^ 50 ∧ 0 < (v.val[p]!).2.val ∧ (v.val[p]!).2.val < 2 ^ 31)
    (cut : ℕ → ℕ → ℤ) (hc : ∀ p i, cut p i = (((s.val[p]!).val[i]!).val * ((v.val[p]!).2.val * o.val)).tdiv ((v.val[p]!).1.val * sc.val))
    (cuts : ∀ p < 3, ∀ i < 256, |cut p i| ≤ 2 ^ 103) :
    key.weigh_three s v sc o ⦃ r => ∀ i < 256, (r.val[i]!).val = ∑ p ∈ range 3, cut p i ⦄ := by
  have hN := N_val
  have hW : ring.WIDE.val = 96 := by simp [ring.WIDE]
  unfold key.weigh_three key.weigh_three_loop0
  refine index_loop _ (fun u r => ∀ i < 256, (r.val[i]!).val = if i < u then ∑ p ∈ range 3, cut p i else 0) _ _ _ _ (by simp)
    (fun i hi => by rw [repeat_get _ _ _ (by simpa using hi)]; simp) ?_ ?_
  · intro i it it' r hi e hr
    have hi : i.val < 256 := hN ▸ hi
    simp only [key.weigh_three_loop0.body, e, bind_tc_ok]
    have inner : key.weigh_three_loop0_loop0 ⟨0#usize, 3#usize⟩ s v sc o r i ⦃ z => ∀ c < 256, (z.val[c]!).val =
        if c = i.val then ∑ p ∈ range 3, cut p c else (r.val[c]!).val ⦄ := by
      unfold key.weigh_three_loop0_loop0
      refine index_loop _ (fun u z => ∀ c < 256, (z.val[c]!).val =
        if c = i.val then ∑ p ∈ range u, cut p c else (r.val[c]!).val) _ _ _ _ (by simp) (fun c hc => ?_) ?_ ?_
      · split_ifs with d
        · rw [d, hr _ hi, if_neg (by omega)]; simp
        · rfl
      · intro p it it' z hp e hz'
        have hp : p.val < 3 := hp
        have pp := pos _ hp
        simp only [key.weigh_three_loop0_loop0.body, e, bind_tc_ok]
        step with read_spec s p (by simpa using hp) as ⟨a, ea⟩
        step with read_spec a i (by simpa using hi) as ⟨u, eu⟩
        step with read_spec v p (by simpa using hp) as ⟨x0, d, ed⟩
        step as ⟨d', ed'⟩
        have ed' : d'.val = (v.val[p.val]!).2.val := by rw [ed', ← ed]; simp
        have : d'.val * o.val ≤ 2 ^ 31 * 2 ^ 96 - 2 ^ 96 := by nlinarith [ho.1, ho.2, pp.2.2.1, pp.2.2.2]
        have : 0 ≤ d'.val * o.val := mul_nonneg (by omega) ho.1
        have := fits128 (x := d'.val * o.val) (by rw [abs_lt]; omega)
        step as ⟨c, ec⟩
        step with read_spec v p (by simpa using hp) as ⟨m, x1, em⟩
        step as ⟨m', em'⟩
        have em' : m'.val = (v.val[p.val]!).1.val := by rw [em', ← em]; simp
        have : m'.val * sc.val ≤ 2 ^ 50 * 2 ^ 46 := mul_le_mul (by omega) (by omega) (by omega) (by norm_num)
        have : 0 < m'.val * sc.val := mul_pos (by omega) (by omega)
        have := fits128 (x := m'.val * sc.val) (by rw [abs_lt]; omega)
        step as ⟨w, ew⟩
        have cu : (u.val * c.val).tdiv w.val = cut p.val i.val := by rw [hc, eu, ea, ec, ed', ew, em']
        have one := cuts _ hp _ hi
        step with mul_div_spec u c w (by omega) (by rw [cu]; exact one.trans_lt (by norm_num)) as ⟨y, ey⟩
        step with read_spec z i (by simpa using hi) as ⟨f, ef⟩
        have ef : f.val = ∑ p ∈ range p.val, cut p i.val := by rw [ef, hz' _ hi, if_pos rfl]
        have : |f.val| ≤ 2 * 2 ^ 103 := by
          rw [ef]
          refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ _ fun a ha => cuts a (by have := mem_range.1 ha; omega) _ hi).trans ?_)
          have : (p.val : ℤ) ≤ 2 := by omega
          rw [card_range, nsmul_eq_mul]; nlinarith
        have := fits128 (x := f.val + y.val) ((abs_add_le _ _).trans_lt (by rw [ey, cu]; linarith))
        step as ⟨b, eb⟩
        step as ⟨z', ez⟩
        refine ⟨_, rfl, fun c hc => ?_⟩
        rw [ez, set_get z i b c (by simpa using hi)]
        split_ifs with d
        · rw [eb, ef, ey, cu, d, sum_range_succ]
        · rw [hz' c hc, if_neg d]
      · intro it it' z e hz
        simp only [key.weigh_three_loop0_loop0.body, e, bind_tc_ok]
        refine (spec_ok _).2 ⟨z, rfl, fun c hc => ?_⟩
        exact hz c hc
    step with inner as ⟨z, hz⟩
    refine ⟨z, rfl, fun c hc => ?_⟩
    rw [hz c hc, hr c hc]
    split_ifs <;> first | rfl | omega
  · intro it it' r e hr
    simp only [key.weigh_three_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, fun i hi => by rw [hr i hi, if_pos (by omega)]⟩

theorem part_take (a b m : ℕ) (hb : b ≤ m) (i) : part { t with x := t.x.take m } (n.take m) a b i = part t n a b i :=
  sum_congr rfl fun j hj => by
    have := (mem_Ico.1 hj).2
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt (show j < m by omega)]
theorem part_drop (b m : ℕ) (i) : part { t with x := t.x.drop m } (n.drop m) 0 b i = part t n m (m + b) i := by
  rw [part, part, sum_Ico_eq_sum_range, sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.sub_zero]
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop, zero_add]
theorem three_sums_spec (L : Usize) (x y : Slice Ints) (hl : L.val = l) (hx : x.val.map ip = t.x) (hy : y.val.map ip = n)
    (h : t.x.length = l + k ∧ n.length = l + k ∧ l + k ≤ 15) (hk : 1 ≤ k) (small : ∀ j < l + k, Small 62 t.x[j]!)
    (hm : ∀ j < l + k, ∀ i < 256, mass n[j]! (adjoint t.x[j]!) i ≤ 2 ^ 76) : key.three_sums L x y ⦃ s => ∀ i : Fin 256,
      ((s.val[0]!).val[i.val]!).val = part t n 0 l i ∧ ((s.val[1]!).val[i.val]!).val = part t n l (l + 1) i ∧
      ((s.val[2]!).val[i.val]!).val = part t n (l + 1) (l + k) i ⦄ := by
  have lx : x.val.length = l + k := by rw [← h.1, ← hx, List.length_map]
  have ly : y.val.length = l + k := by rw [← h.2.1, ← hy, List.length_map]
  have := usize_big
  have tk (z : List R) (j) (hj : j < l + 1) : (z.take (l + 1))[j]! = z[j]! := by
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_take_of_lt hj]
  have dr (z : List R) (j) : (z.drop (l + 1))[j]! = z[l + 1 + j]! := by simp only [List.getElem!_eq_getElem?_getD, List.getElem?_drop]
  unfold key.three_sums
  step as ⟨i, ei⟩
  step as ⟨a, ea⟩
  step as ⟨i1, e1⟩
  step as ⟨b, eb⟩
  step with part_sums_spec (l := l) (k := 1) (t := { t with x := t.x.take (l + 1) }) (n := n.take (l + 1)) L a b hl
    (by rw [ea, ← hx, ei, hl]; simp [List.slice]) (by rw [eb, ← hy, e1, hl]; simp [List.slice])
    ⟨by simp; omega, by simp; omega, by omega⟩ (fun j hj => by rw [tk _ j hj]; exact small j (by omega))
    (fun j hj => by rw [tk _ j hj, tk _ j hj]; exact hm j (by omega)) as ⟨two, h2⟩
  step as ⟨i2, e2⟩
  step as ⟨c, ec⟩
  step as ⟨i3, e3⟩
  step as ⟨d, ed⟩
  step with part_sums_spec (l := 0) (k := k - 1) (t := { t with x := t.x.drop (l + 1) }) (n := n.drop (l + 1)) 0#usize c d rfl
    (by rw [ec, ← hx, e2, hl]; simp) (by rw [ed, ← hy, e3, hl]; simp)
    ⟨by simp; omega, by simp; omega, by omega⟩ (fun j hj => by rw [dr]; exact small _ (by omega))
    (fun j hj => by rw [dr, dr]; exact hm _ (by omega)) as ⟨last, h3⟩
  step with read_spec two 0#usize (by simp) as ⟨u, eu⟩
  step with read_spec two 1#usize (by simp) as ⟨w, ew⟩
  step with read_spec last 1#usize (by simp) as ⟨z, ez⟩
  intro i
  have a := h2 i
  have b := (h3 i).2
  rw [part_take _ _ _ (by omega), part_take _ _ _ le_rfl] at a
  rw [part_drop, show l + 1 + (0 + (k - 1)) = l + k by omega] at b
  exact ⟨eu ▸ a.1, ew ▸ a.2, ez ▸ b⟩
theorem pair_same (x y : I64 × I64) : Pair.Insts.CoreCmpPartialEqPair.eq core.cmp.PartialEqI64 core.cmp.PartialEqI64 x y =
    ok (decide ((x.1.val, x.2.val) = (y.1.val, y.2.val))) := by
  by_cases h : x.1.val = y.1.val <;> simp [Pair.Insts.CoreCmpPartialEqPair.eq, h, IScalar.eq_equiv]
/-- key::weigh_rest computes w, from bounds alone. -/
theorem weigh_rest_any (L : Usize) (x y : Slice Ints) (v : Std.Array (I64 × I64) 2#usize) (w : I64 × I64) (sc : I128) (hl : L.val = l)
    (hx : x.val.map ip = t.x) (hy : y.val.map ip = n) (hsc : sc.val = t.scale) (h1 : fraction v.val[0]! = t.v₁)
    (h2 : fraction v.val[1]! = t.v₂) (h0 : fraction w = t.v₀) (h : Weighs l k t n) :
    key.weigh_rest L x y v w sc ⦃ r => wideOf r = weighed l k t n ⦄ := by
  have hW : ring.WIDE.val = 96 := by simp [ring.WIDE]
  have p1 := h.vars t.v₁ (by simp)
  have p2 := h.vars t.v₂ (by simp)
  have p0 := h.vars t.v₀ (by simp)
  have back (u : I64 × I64) (f) (e : fraction u = f) (p : 0 < f.1 ∧ f.1 < 2 ^ 50 ∧ 0 < f.2 ∧ f.2 < 2 ^ 31) :
      u.1.val = f.1 ∧ u.2.val = f.2 := by
    subst e; simp only [fraction] at p ⊢; omega
  have b1 := back _ _ h1 p1
  have b2 := back _ _ h2 p2
  have b0 := back _ _ h0 p0
  unfold key.weigh_rest
  step with read_spec v 1#usize (by simp) as ⟨p, ep⟩
  have ep : p = v.val[1]! := ep
  have same : (w.1.val, w.2.val) = (p.1.val, p.2.val) ↔ t.v₀ = t.v₂ := by
    rw [ep, b0.1, b0.2, b2.1, b2.2, Prod.ext_iff, Prod.ext_iff]; simp
  simp only [pair_same, bind_tc_ok, decide_eq_true_eq, same]
  split
  · rename_i e
    step with part_sums_spec L x y hl hx hy h.lengths h.small h.mass as ⟨s, es⟩
    have c0 (i) (hi : i < 256) : (((s.val[0]!).val[i]!).val * ((v.val[0]!).2.val * 2 ^ 96)).tdiv ((v.val[0]!).1.val * sc.val) =
      cut t n 0 l t.v₁ ⟨i, hi⟩ := by rw [(es ⟨i, hi⟩).1, b1.1, b1.2, hsc]; rfl
    have c1 (i) (hi : i < 256) : (((s.val[1]!).val[i]!).val * ((v.val[1]!).2.val * 2 ^ 96)).tdiv ((v.val[1]!).1.val * sc.val) =
      cut t n l (l + k) t.v₂ ⟨i, hi⟩ := by rw [(es ⟨i, hi⟩).2, b2.1, b2.2, hsc]; rfl
    refine spec_mono (weigh_wide_spec s v sc (hsc ▸ h.scale) (fun p hp => ?_) _ (fun _ _ => rfl) fun p hp i hi => ?_)
      fun r hr => wide_ext fun i hi => ?_
    · obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
      all_goals omega
    · obtain rfl | rfl : p = 0 ∨ p = 1 := by omega
      · rw [c0 i hi]; exact (h.cuts _).1
      · rw [c1 i hi]; exact (h.cuts _).2.1 e
    · rw [hr i hi, sum_range_succ, sum_range_one, c0 i hi, c1 i hi, weighed, ofFn_get _ i hi, if_pos e]
  · rename_i e
    step with three_sums_spec L x y hl hx hy h.lengths (h.wide.resolve_left e) h.small h.mass as ⟨s, es⟩
    step with read_spec v 0#usize (by simp) as ⟨a, ea⟩
    step with read_spec v 1#usize (by simp) as ⟨b, eb⟩
    step with shl_spec 1#i128 ring.WIDE (by omega) (by rw [hW]; decide) as ⟨o, eo⟩
    have eo : o.val = 2 ^ 96 := by rw [eo, hW]; decide
    obtain rfl : a = v.val[0]! := ea
    obtain rfl : b = v.val[1]! := eb
    generalize ev : Array.make 3#usize [v.val[0]!, w, v.val[1]!] _ = u
    have u0 : u.val[0]! = v.val[0]! := by rw [← ev]; rfl
    have u1 : u.val[1]! = w := by rw [← ev]; rfl
    have u2 : u.val[2]! = v.val[1]! := by rw [← ev]; rfl
    have c0 (i) (hi : i < 256) : (((s.val[0]!).val[i]!).val * ((u.val[0]!).2.val * o.val)).tdiv ((u.val[0]!).1.val * sc.val) =
      cut t n 0 l t.v₁ ⟨i, hi⟩ := by rw [(es ⟨i, hi⟩).1, u0, b1.1, b1.2, hsc, eo]; rfl
    have c1 (i) (hi : i < 256) : (((s.val[1]!).val[i]!).val * ((u.val[1]!).2.val * o.val)).tdiv ((u.val[1]!).1.val * sc.val) =
      cut t n l (l + 1) t.v₀ ⟨i, hi⟩ := by rw [(es ⟨i, hi⟩).2.1, u1, b0.1, b0.2, hsc, eo]; rfl
    have c2 (i) (hi : i < 256) : (((s.val[2]!).val[i]!).val * ((u.val[2]!).2.val * o.val)).tdiv ((u.val[2]!).1.val * sc.val) =
      cut t n (l + 1) (l + k) t.v₂ ⟨i, hi⟩ := by rw [(es ⟨i, hi⟩).2.2, u2, b2.1, b2.2, hsc, eo]; rfl
    refine spec_mono (weigh_three_spec s u sc o (by omega) (hsc ▸ h.scale) (fun p hp => ?_) _ (fun _ _ => rfl) fun p hp i hi => ?_)
      fun r hr => wide_ext fun i hi => ?_
    · obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
      · rw [u0]; omega
      · rw [u1]; omega
      · rw [u2]; omega
    · obtain rfl | rfl | rfl : p = 0 ∨ p = 1 ∨ p = 2 := by omega
      · rw [c0 i hi]; exact (h.cuts _).1
      · rw [c1 i hi]; exact ((h.cuts _).2.2 e).1
      · rw [c2 i hi]; exact ((h.cuts _).2.2 e).2
    · rw [hr i hi, sum_range_succ, sum_range_succ, sum_range_one, c0 i hi, c1 i hi, c2 i hi, weighed, ofFn_get _ i hi, if_neg e,
        add_assoc]

theorem shr_eq (x : ℤ) (k : ℕ) : x >>> k = x / 2 ^ k := by rw [Int.shiftRight_eq_div_pow]; norm_cast

theorem centres_spec (hw : Words64) (T : key.Tested) (g0 : Slice I128) (y : Slice Ints) (hl : T.l.val = l) (h : KeyIn l k (restOf T))
    (hn : Drawn l k (restOf T) (y.val.map ip)) (h0 : g0.length = 256) (hg : Glaze.sq (lifted (ints g0.val)).toList ≤ (2 ^ 107) ^ 2) :
    nonce.centres T g0 y ⦃ r => r.val.map wideOf = centres l k (restOf T) (ints g0.val) (y.val.map ip) ⦄ := by
  have hN := N_val
  have big := hw.max
  have hW : ring.WIDE.val = 96 := by simp [ring.WIDE]
  have hB : latent.BITS.val = 80 := by simp [latent.BITS, normal.NORMAL_FRAC]
  have hF : fixed.FRAC.val = 64 := by simp [fixed.FRAC]
  have hs := h.scale
  have size := h.sizes
  have ly : y.val.length = l + k := by rw [← hn.1, List.length_map]
  have lx : T.rest.x.val.length = l + k := by rw [← h.length]; simp [restOf]
  generalize en : y.val.map ip = n at *
  unfold nonce.centres
  have first : nonce.centres_loop0 ⟨0#usize, ring.N⟩ g0 (Array.repeat 256#usize 0#i128) ⦃ r => wideOf r = lifted (ints g0.val) ⦄ := by
    unfold nonce.centres_loop0
    refine spec_mono (fill_loop _ (fun j (v : I128) => v.val = (lifted (ints g0.val))[j]!) _ _ _ (by simp) (by simp [hN]) ?_ ?_)
      fun r hr => wide_ext fun i hi => hr.1 i (by simp) (by omega)
    · intro i it it' x _ hi e _ _
      have hi : i.val < 256 := hN ▸ hi
      simp only [nonce.centres_loop0.body, e, bind_tc_ok]
      step with slice_read g0 i (by simpa [h0] using hi) as ⟨u, eu⟩
      step as ⟨s, es, _⟩
      have es : s.val = 16 := by omega
      have e' : (lifted (ints g0.val))[i.val]! = u.val * 2 ^ 16 := by
        have hi' : i.val < g0.val.length := by simpa [h0] using hi
        rw [lifted, ofFn_get _ _ hi, eu, getElem!_pos (ints g0.val) i.val (by simpa using hi'), getElem!_pos g0.val _ hi']
        simp [ints]
      have : (u.val * 2 ^ 16) ^ 2 ≤ (2 ^ 107) ^ 2 := by
        rw [← e']
        refine le_trans ?_ hg
        rw [sq_range]
        exact single_le_sum (f := fun e => (lifted (ints g0.val))[e]! ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hi)
      step with shl_spec u s (by omega) (by rw [es]; exact (abs_le_of_sq_le_sq this (by norm_num)).trans_lt (by norm_num)) as ⟨v, ev⟩
      step as ⟨z, ez⟩
      exact ⟨v, by rw [ev, es, e'], by rw [ez]⟩
    · intro it it' x e; simp [nonce.centres_loop0.body, e]
  step with first as ⟨gg, egg⟩
  step with mul_wide_spec T.inverse gg (fun i hi => by
    rw [egg]; exact (scaled_le hs.1 (wideMass_nonneg _ _ _) (head_le h hg i hi)).trans_lt (by norm_num)) as ⟨head, eh⟩
  step as ⟨sc, esc⟩
  step with weigh_rest_any T.l (alloc.vec.Vec.deref T.rest.x) y T.variances T.wide sc hl (by simp [restOf]) en
    (by rw [esc]; simp [restOf]) rfl rfl rfl (h.weighs hn) as ⟨w, ew⟩
  step with mul_wide_spec T.phi w (fun i hi => by
    rw [ew]; exact (scaled_le hs.1 (wideMass_nonneg _ _ _) (tail_le h hn i hi)).trans_lt (by norm_num)) as ⟨tail, et⟩
  rw [egg] at eh; rw [ew] at et
  have diff (i : ℕ) (hi : i < 256) : |(wideOf head)[i]! - (wideOf tail)[i]!| < 2 ^ 126 := by
    rw [eh, et]; exact (scaled_le hs.1 (abs_nonneg _) (diff_le h hn hg i hi)).trans_lt (by norm_num)
  step with sub_spec' head tail (fun i hi => (diff i hi).trans (by norm_num)) as ⟨d, ed⟩
  step as ⟨down, e16, _⟩
  have e16 : down.val = 16 := by omega
  have second : nonce.centres_loop1 ⟨0#usize, ring.N⟩ d down (Array.repeat 256#usize 0#i128) ⦃ r =>
      wideOf r = shift l k (restOf T) (ints g0.val) n ⦄ := by
    unfold nonce.centres_loop1
    refine spec_mono (fill_loop _ (fun j (v : I128) => v.val = (shift l k (restOf T) (ints g0.val) n)[j]!) _ _ _ (by simp)
      (by simp [hN]) ?_ ?_) fun r hr => wide_ext fun i hi => hr.1 i (by simp) (by omega)
    · intro i it it' x _ hi e _ _
      have hi : i.val < 256 := hN ▸ hi
      simp only [nonce.centres_loop1.body, e, bind_tc_ok]
      step with read_spec d i (by simpa using hi) as ⟨u, eu⟩
      step as ⟨s, es, _⟩
      have es : s.val = 15 := by omega
      step with shl_spec 1#i128 s (by omega) (by rw [es]; decide) as ⟨o, eo⟩
      have eo : o.val = 2 ^ 15 := by rw [eo, es]; decide
      have := abs_lt.1 (diff _ hi)
      rw [← ed _ hi, ← eu] at this
      have := fits128 (x := u.val + o.val) (by rw [abs_lt]; omega)
      step as ⟨y', ey⟩
      step as ⟨v, ev⟩
      step as ⟨z, ez⟩
      exact ⟨v, by rw [ev, shr_eq, ey, eo, e16, eu, ed _ hi, eh, et, shift_get _ hi]; rfl, by rw [ez]⟩
    · intro it it' x e; simp [nonce.centres_loop1.body, e]
  step with second as ⟨h80, e80⟩
  unfold nonce.centres_loop2
  refine index_loop _ (fun u (r : Vec Wide) => r.val.map wideOf = (centres l k (restOf T) (ints g0.val) n).take u) _ _ _ _ (by simp)
    (by simp [alloc.vec.Vec.with_capacity]) ?_ ?_
  · intro j it it' r hj e hr
    have hj : j.val < l + k := by simpa [ly] using hj
    have lc : (centres l k (restOf T) (ints g0.val) n).length = l + k := by simp [centres]
    have lr : r.val.length = j.val := by
      have := congrArg List.length hr
      rwa [List.length_map, List.length_take, lc, min_eq_left hj.le] at this
    simp only [nonce.centres_loop2.body, e, bind_tc_ok]
    step as ⟨x, ex⟩
    have ex : ip x = (restOf T).x[j.val]! := by rw [restOf, map_ip _ _ (by omega), ex, getElem!_pos]
    have moved := moved_le h hn hg hj
    step with mul_int_spec x h80 (fun i hi => by rw [ex, e80]; exact (moved i hi).trans_lt (by norm_num)) as ⟨xh, exh⟩
    rw [ex, e80] at exh
    have row : nonce.centres_loop2_loop0 ⟨0#usize, ring.N⟩ y j xh (Array.repeat 256#usize 0#i128) ⦃ c =>
        wideOf c = (centres l k (restOf T) (ints g0.val) n)[j.val]! ⦄ := by
      unfold nonce.centres_loop2_loop0
      refine spec_mono (fill_loop _ (fun i (v : I128) => v.val = ((centres l k (restOf T) (ints g0.val) n)[j.val]!)[i]!) _ _ _
        (by simp) (by simp [hN]) ?_ ?_) fun r hr => wide_ext fun i hi => hr.1 i (by simp) (by omega)
      · intro i it it' c _ hi e _ _
        have hi : i.val < 256 := hN ▸ hi
        have guard : nonce.centres.GUARD ⦃ s => s.val = 16 ⦄ := by
          unfold nonce.centres.GUARD
          step as ⟨s, es, _⟩
          omega
        simp only [nonce.centres_loop2_loop0.body, e, bind_tc_ok]
        step with slice_read y j (by omega) as ⟨b, eb⟩
        step with read_spec b i (by simpa using hi) as ⟨u, eu⟩
        step as ⟨u', eu'⟩
        have eu' : u'.val = (n[j.val]!)[i.val]! := by rw [← en, map_ip _ _ (by omega), ← eb, ip_get! _ _ hi, ← eu, eu']; simp
        have small := abs_lt.1 ((hn.get hj _ hi).trans_lt (h.var j.val).2.2.2.2.2)
        step with shl_spec u' fixed.FRAC (by omega) (by rw [hF, eu', abs_lt]; omega) as ⟨hi', ehi⟩
        step with read_spec xh i (by simpa using hi) as ⟨p, ep⟩
        have ep : p.val = (intProduct (shift l k (restOf T) (ints g0.val) n) (restOf T).x[j.val]!)[i.val]! := by
          rw [← exh, wide_val _ _ hi, ep]
        step with guard as ⟨s, es⟩
        step as ⟨s', es', _⟩
        have es' : s'.val = 15 := by omega
        step with shl_spec 1#i128 s' (by omega) (by rw [es']; decide) as ⟨o, eo⟩
        have pl := abs_le.1 ((product_le _ _ _ hi).trans (moved _ hi))
        have eo : o.val = 2 ^ 15 := by rw [eo, es']; decide
        have := fits128 (x := p.val + o.val) (by rw [abs_lt]; omega)
        step as ⟨p', ep'⟩
        step with guard as ⟨s2, es2⟩
        step as ⟨z, ez⟩
        have all : hi'.val + z.val = ((centres l k (restOf T) (ints g0.val) n)[j.val]!)[i.val]! := by
          rw [centres_get hj _ hi, ehi, hF, eu', ez, shr_eq, ep', ep, eo, es2, roundedUp]
        have := fits128 (x := hi'.val + z.val) (by rw [all]; exact (centres_le h hn hg hj _ hi).trans_lt (by norm_num))
        step as ⟨v, ev⟩
        step as ⟨c', ec⟩
        exact ⟨v, ev.trans all, by rw [ec]⟩
      · intro it it' x e; simp [nonce.centres_loop2_loop0.body, e]
    step with row as ⟨c, ec⟩
    step as ⟨r', er⟩
    refine ⟨r', rfl, ?_⟩
    rw [er, List.map_append, hr, List.take_add_one, List.getElem?_eq_getElem (by omega), List.map_singleton, ec,
      getElem!_pos _ _ (by omega)]; rfl
  · intro it it' r e hr
    simp only [nonce.centres_loop2.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, ?_⟩
    rw [hr, List.take_of_length_le (by simp [centres, ly])]

end Refine.Glaze.Nonce
