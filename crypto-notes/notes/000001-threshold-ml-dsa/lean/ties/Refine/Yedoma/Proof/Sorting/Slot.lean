import Refine.Yedoma.Proof.Sorting.Folds
/-! # Steps 5 to 9: ranks, fetched blocks, places, payloads and marks -/
namespace Refine.Yedoma.Proof.Sorting
open Finset yedoma
open _root_.ExactSeeds.Sorter (Row Bit above fill)
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {n k L : ℕ} {kind : profile.Kind}

theorem bounded {a b : Side W} {z : Sizes} (h : ∀ x ∈ [z.outer, z.rows, z.cols, z.inner], 0 < x ∧ x ≤ 2 ^ 20)
    (h1 : z.rows * z.cols * z.outer < 2 ^ 24) (h2 : z.inner * z.outer < 2 ^ 24)
    (h3 : ∀ x ∈ [a.start, a.row, a.step, b.start, b.row, b.step], 0 ≤ x ∧ x ≤ 2 ^ 20) : Bounded a b z :=
  ⟨h, h1, h2, fun x hx => by rw [abs_of_nonneg (h3 x hx).1]; exact (h3 x hx).2⟩

/-- A dot of rows of B entries each. -/
theorem rows_holds (hC : Units G V L) {a b : W} {B rows cols M : ℕ} (ha : V.Has u a (rows * (B * n))) (hb : V.Has u b (M * (B * n)))
    (hM : cols ≤ M) (h1 : 1 ≤ n) (hn : n ≤ 64) (hB : 64 ≤ B ∧ B ≤ 192) (hr : 0 < rows ∧ rows ≤ 96) (hc : 0 < cols ∧ cols ≤ 26)
    (hL : 4 * (B * n) ≤ L) : V.Gives 857 u (G.dot ⟨a, 0, B, 1⟩ ⟨b, 0, B, 1⟩ ⟨n, rows, cols, B⟩) fun w u' => V.Has u' w (rows * cols * n) ∧
      (V.Agrees u' → ∀ r < rows, ∀ c < cols, ∀ x < n, V.val w ((r * cols + c) * n + x) =
        ∑ p ∈ range B, V.val a (r * (B * n) + (p * n + x)) * V.val b (c * (B * n) + (p * n + x))) := by
  have := Nat.mul_le_mul (Nat.mul_le_mul hr.2 hc.2) hn
  have := Nat.mul_le_mul hB.2 hn
  have := Nat.mul_le_mul_right n hB.1
  have := Nat.mul_le_mul_right n (Nat.mul_le_mul hr.2 hc.2)
  have := Nat.mul_le_mul_right (B * n) (show max rows cols + 1 ≤ 97 by omega)
  refine (hC.dot u _ _ _ _ _ 856 ha hb ⟨rows * B, by ring⟩ ⟨M * B, by ring⟩ (bounded (by simp; omega) (by simp only; omega) (by simp only; omega)
    (by simp; omega)) (by simp only; omega) (by simp only [Sizes.price, unit]; omega)).imp fun w u' _ h => ⟨h.1, fun ag r hr' c hc' x hx => ?_⟩
  rw [h.2 ag _ (lane_lt (lane_lt hr' hc') hx), dotAt_lane V.val _ _ ⟨n, rows, cols, B⟩ _ _ hc' hx]
  refine sum_congr rfl fun p hp => ?_
  have hp := mem_range.1 hp
  rw [at_of (k := r * B + p) _ _ (by simp) (by rw [← Nat.mul_assoc, Nat.mul_div_cancel _ h1]; exact lane_lt hr' hp),
    at_of (k := c * B + p) _ _ (by simp) (by rw [← Nat.mul_assoc, Nat.mul_div_cancel _ h1]; exact lane_lt (by omega) hp)]
  congr 2 <;> ring

theorem ranks_holds (hC : Units G V L) {counts : List (Member W)} {before : W} {ν : Member W} (h1 : 1 ≤ n) (hn : n ≤ 64)
    (hL : 4 * ((shape kind).blocks * n) ≤ L)
    (hc : V.Fits u ((shape kind).blocks * n) counts) (hl : counts.length = (shape kind).caps[0]! + 1)
    (hb : V.Has u before ((shape kind).slots * ((shape kind).blocks * n))) (hν : V.Fits u ((shape kind).slots * n) [ν]) :
    V.Gives 1000 u (G.ranks (shape kind) n counts before ν) fun y u' => y.1.length = (shape kind).caps[0]! ∧
      V.Fits u' ((shape kind).slots * n) y.1 ∧ V.Is u' y.2 ((shape kind).slots * n) 0 ∧
      (V.Agrees u' → ∀ a < n, ∀ j < (shape kind).slots, row V y.1 (j * n + a) = fill (V.value ν (j * n + a)) (shape kind).caps[0]! fun r =>
        if r ≤ j then ∑ p ∈ range (shape kind).blocks, above (shape kind).caps[0]! (row V counts (p * n + a)) r *
          V.val before ((j - r) * ((shape kind).blocks * n) + (p * n + a)) else 0) := by
  obtain ⟨-, -, -, -, s5, s6, s7, -, s9, s10, -⟩ := shape_numbers kind
  have s11 := (blocks_facts kind).1
  unfold Gates.ranks
  generalize (shape kind).blocks = B at *
  generalize (shape kind).slots = J at *
  generalize (shape kind).caps[0]! = cap at *
  have := Nat.mul_le_mul s10 hn
  have := Nat.mul_le_mul s6 hn
  refine hC.bind (more_holds hC hc) (by omega) ?_
  rintro more u₁ a₁ ⟨m1, m2, m3⟩
  have tl : more.tail.length = cap - 1 := by simp; omega
  have : (cap - 1) * (B * n) ≤ 7 * (192 * 64) := Nat.mul_le_mul (by omega) (by omega)
  refine hC.bind (join_holds hC (m2.sub fun _ => List.mem_of_mem_tail) (by simp only [lanes]; omega) (by simp only [lanes]; omega)
    (by simp only [lanes, tl]; omega)) (by omega) ?_
  rintro left u₂ a₂ ⟨l1, l2⟩
  rw [tl] at l1 l2
  refine hC.bind (rows_holds hC l1 (a₂.has (a₁.has hb)) (by omega) h1 hn (by omega) (by omega) (by omega) hL) (by omega) ?_
  rintro all u₃ a₃ ⟨d1, d2⟩
  refine hC.bind (hC.zeros _ _ (by simp only [lanes]; omega)) (by omega) fun zeros u₄ a₄ hz => ?_
  refine hC.bind (hC.mapM (k := 1) (fun i (y : Member W) u' => V.Fits u' (J * n) [y] ∧ (V.Agrees u' → ∀ a < n, ∀ j < J,
      V.value y (j * n + a) = if 1 + i ≤ j then V.val all ((i * (J - 1) + (j - (1 + i))) * n + a) else 0))
      (fun _ _ _ _ _ l h => ⟨l.fits h.1, fun a => h.2 (l.agrees a)⟩) fun i hi u' l => ?_) (by simp; omega) ?_
  · simp only [List.length_range'] at hi
    simp only [List.getElem_range', Nat.one_mul, Nat.add_sub_cancel_left]
    have tot : (1 + i) * n + (J - (1 + i)) * n = J * n := by rw [← Nat.add_mul]; congr 1; omega
    refine hC.map ((hC.concat u' _ (by simp [lanes]) (by simp [tot, lanes]; omega) ?_).imp fun y u'' l' hy => ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨⟨_, l.has hz.1, by omega⟩, _, l.has (a₄.has d1), ?_⟩
      rw [← Nat.add_mul]
      have := Nat.mul_le_mul_right (J - 1) (show i + 1 ≤ cap - 1 from hi)
      rw [Nat.succ_mul] at this
      exact Nat.mul_le_mul_right _ (by omega)
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, tot] at hy
      refine ⟨by simpa using hy.1, fun ag a ha j hj => ?_⟩
      rw [Reading.value_is, hy.2 ag _ (lane_lt hj ha)]
      simp only [joined]
      split_ifs with c1 c2 c3 c4
      · have := Nat.mul_le_mul_right n c2; omega
      · exact hz.2 (l.agrees (l'.agrees ag)) _ (by simpa using lane_lt hj ha)
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le c4
        congr 1
        rw [Nat.add_sub_cancel_left, Nat.add_mul (1 + i), Nat.add_mul (i * (J - 1))]; omega
      · exact absurd (lane_lt (by omega) ha) c1
      · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ‹1 + i ≤ j›
        have := lane_lt (show d < J - (1 + i) by omega) ha
        rw [Nat.add_mul (1 + i)] at c3
        omega
      · rfl
  rintro ρ u₅ a₅ ⟨r1, r2⟩
  simp only [List.length_range'] at r1
  have fits : V.Fits u₅ (J * n) (ν :: .Zero :: ρ) := by
    refine Reading.fits_cons.2 ⟨a₅.fits (a₄.fits (a₃.fits (a₂.fits (a₁.fits hν)))), Reading.fits_cons.2 ⟨by simp, fun y hy => ?_⟩⟩
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hy
    simpa [e] using (r2 i hi).1
  refine hC.bind (fill_holds hC fits (by simp)) (by simp; omega) ?_
  rintro y u₆ a₆ ⟨y1, y2, y3⟩
  have e : (gates.Bit.Zero :: ρ).length = cap := by simp; omega
  refine hC.pure ⟨y1.trans e, y2, a₆.is (a₅.is hz), fun ag a ha j hj => ?_⟩
  have same (r) (h0 : 1 ≤ r) (hr : r < cap) : row V (.Zero :: ρ) (j * n + a) r = if r ≤ j then ∑ p ∈ range B,
      above cap (row V counts (p * n + a)) r * V.val before ((j - r) * (B * n) + (p * n + a)) else 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' h0
    have ag₃ := a₄.agrees (a₅.agrees (a₆.agrees ag))
    rw [row, List.getElem!_cons_succ, getElem!_pos ρ i (by omega), (r2 i (by omega)).2 (a₆.agrees ag) a ha j hj, Nat.add_comm 1 i]
    split_ifs
    · rw [d2 ag₃ i (by omega) _ (by omega) a ha]
      refine sum_congr rfl fun p hp => ?_
      have lt := lane_lt (mem_range.1 hp) ha
      rw [l2 (a₃.agrees ag₃) i (by omega) _ lt, ← show counts.length - 1 = cap by omega,
        ← m3 (a₂.agrees (a₃.agrees ag₃)) _ lt (i + 1) (by omega)]
      simp [row]
    · rfl
  rw [y3 ag _ (lane_lt hj ha), e]
  funext r
  simp only [fill]
  rw [sum_congr rfl fun s hs => same s (mem_Ico.1 hs).1 (mem_Ico.1 hs).2]
  split_ifs with c1 c2 <;> first | rfl | (rw [same r (by omega) c2]; simp [*])

theorem gather_holds (hC : Units G V L) {flags chosen : W} {payload : List W} (h1 : 1 ≤ n) (hn : n ≤ 64) (hl : payload.length ≤ 11)
    (hL : 4 * ((shape kind).blocks * n) ≤ L)
    (h : ∀ w ∈ flags :: payload, V.Has u w ((shape kind).places * n)) (hc : V.Has u chosen ((shape kind).slots * ((shape kind).blocks * n))) :
    V.Gives 858 u (G.gather (shape kind) n flags chosen payload) fun w u' => V.Has u' w (8 * (payload.length + 1) * ((shape kind).slots * n)) ∧
      (V.Agrees u' → ∀ a < n, ∀ j < (shape kind).slots, ∀ i ≤ payload.length, ∀ t < 8,
        V.val w ((i * 8 + t) * ((shape kind).slots * n) + (j * n + a)) = ∑ p ∈ range (shape kind).blocks,
          V.digit (flags :: payload) ((t * (shape kind).blocks + p) * n + a) i * V.val chosen (j * ((shape kind).blocks * n) + (p * n + a))) := by
  obtain ⟨-, s2, -, -, s5, s6, -, -, s9, s10, -⟩ := shape_numbers kind
  have s11 := (blocks_facts kind).1
  unfold Gates.gather
  rw [s2] at h
  generalize (shape kind).blocks = B at *
  generalize (shape kind).slots = J at *
  have := Nat.mul_le_mul s10 hn
  have tot : total ((flags :: payload).map (·, 0, 8 * (B * n))) = 8 * (payload.length + 1) * (B * n) := by
    rw [total_map (T := 8 * (B * n)) (by simp), List.length_cons]; ring
  have : 8 * (payload.length + 1) * (B * n) ≤ 96 * (192 * 64) := Nat.mul_le_mul (by omega) (by omega)
  refine hC.bind (hC.concat u _ (by simp [lanes]; omega) (by rw [← total, tot, lanes]; omega) fun x hx => ?_) (by omega) ?_
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    exact ⟨_, h w hw, by simp [Nat.mul_assoc]⟩
  rintro all u₁ a₁ ⟨c1, c2⟩
  rw [← total, tot] at c1 c2
  refine (rows_holds hC c1 (a₁.has hc) le_rfl h1 hn (by omega) (by omega) (by omega) hL).imp fun w u₂ a₂ h =>
    ⟨by simpa [Nat.mul_assoc] using h.1, fun ag a ha j hj i hi t ht => ?_⟩
  rw [show (i * 8 + t) * (J * n) + (j * n + a) = ((i * 8 + t) * J + j) * n + a by ring, h.2 ag _ (by omega) j hj a ha]
  refine sum_congr rfl fun p hp => ?_
  have lt := lane_lt ht (lane_lt (mem_range.1 hp) ha)
  rw [c2 (a₂.agrees ag) _ (lane_lt (by omega) (lane_lt (mem_range.1 hp) ha)),
    show (i * 8 + t) * (B * n) + (p * n + a) = i * (8 * (B * n)) + (t * (B * n) + (p * n + a)) by ring,
    joined_even _ _ (by simp; omega) lt, Reading.digit, List.getElem?_eq_getElem (by simp; omega)]
  congr 2; ring

theorem payloads_holds (hC : Units G V L) {one : List (Member W)} {got : W} {each size : ℕ} (he : 0 < each ∧ each ≤ 26 * 64)
    (hs : 0 < size ∧ size ≤ 11) (h : V.Fits u each one) (hl : one.length = 8) (hg : V.Has u got (8 * (size + 1) * each))
    (hL : 16 * each ≤ L) : V.Gives 160 u (G.payloads each one got size) fun l u' => l.length = size ∧ V.Fits u' each l ∧ V.Each u' each fun x => ∀ i < size,
      row V l x i = ∑ t ∈ range 8, row V one x t * V.val got (((i + 1) * 8 + t) * each + x) := by
  unfold Gates.payloads
  refine hC.bind (join_holds hC h (by simp only [lanes]; omega) (by simp only [lanes]; omega) (by simp only [lanes, hl]; omega)) (by omega) ?_
  rintro left u₁ a₁ ⟨l1, l2⟩
  rw [hl] at l1 l2
  have := Nat.mul_le_mul hs.2 he.2
  have := Nat.mul_le_mul_right each hs.2
  have := Nat.mul_le_mul_right (8 * each) (show max 1 size + 1 ≤ 12 by omega)
  refine hC.bind (hC.dot u₁ _ _ ⟨each, 1, size, 8⟩ _ _ 129 l1 (a₁.has hg) (by simp) (by simp) (bounded (by simp; omega) (by simp; omega)
    (by simp only; omega) (by simp)) (by simp only; omega) (by simp only [Sizes.price, unit, Nat.one_mul]; omega)) (by omega) ?_
  rintro w u₂ a₂ ⟨w1, w2⟩
  refine ((cuts_holds hC w1 (by simp)).more (by omega)).imp fun l u₃ a₃ h => ⟨h.1, h.2.1, fun ag x hx i hi => ?_⟩
  have e := dotAt_lane V.val ⟨left, 0, 0, 1⟩ ⟨got, 8, 8, 1⟩ ⟨each, 1, size, 8⟩ (8 * each) (8 * (size + 1) * each) (r := 0) hi hx
  simp only [Nat.zero_mul, Nat.zero_add] at e
  rw [h.2.2 ag x hx i hi, w2 (a₃.agrees ag) _ (by simpa using lane_lt hi hx), e]
  refine sum_congr rfl fun t ht => ?_
  have ht := mem_range.1 ht
  rw [at_of (k := t) _ _ (by simp) (by rwa [Nat.mul_div_cancel _ he.1]),
    at_of (k := (i + 1) * 8 + t) _ _ (by push_cast; ring) (by rw [Nat.mul_div_cancel _ he.1]; omega), l2 (a₂.agrees (a₃.agrees ag)) t ht x hx]

theorem marked_holds (hC : Units G V L) {lone full : Member W} {zeros : W} {J : ℕ} (hJ : 0 < J) (hn : J * n < lanes)
    (h1 : V.Fits u (J * n) [lone]) (h2 : V.Fits u n [full]) (hz : V.Is u zeros (J * n) 0) :
    V.Gives 8 u (G.marked lone full zeros n (J * n)) fun y u' => V.Fits u' (J * n) [y] ∧ (V.Agrees u' → ∀ a < n, ∀ j < J,
      V.value y (j * n + a) = V.value lone (j * n + a) + if j = 0 then V.value full a else 0) := by
  unfold Gates.marked
  have le : n ≤ J * n := Nat.le_mul_of_pos_left _ hJ
  refine hC.bind (wire_holds hC (by omega) h2) (by omega) fun w u₁ a₁ hw => ?_
  refine hC.bind (hC.concat u₁ _ (by simp [lanes]) (by simp; omega) ?_) (by omega) fun m u₂ a₂ hm => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨⟨_, hw.1, by omega⟩, _, a₁.has hz.1, by omega⟩
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_sub_cancel' le] at hm
  refine ((sum_holds hC (Reading.fits_cons.2 ⟨a₂.fits (a₁.fits h1), by simpa using hm.1⟩)).more (by simp)).imp
    fun y u₃ a₃ h => ⟨h.1, fun ag a ha j hj => ?_⟩
  rw [h.2.1 ag _ (lane_lt hj ha)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Reading.value_is, hm.2 (a₃.agrees ag) _ (lane_lt hj ha), joined]
  have ag₁ := a₂.agrees (a₃.agrees ag)
  have := lane_lt hj ha
  cases j with
  | zero => simp [ha, hw.2 ag₁ a ha]
  | succ j =>
    rw [if_neg (by rw [Nat.succ_mul]; omega), if_pos (by rw [Nat.succ_mul] at *; omega), hz.2 (a₁.agrees ag₁) _ (by omega)]
    simp

theorem placeBits_holds (hC : Units G V L) {one : List (Member W)} {chosen : W} {P c} {b : ℕ → ℕ → ℕ} (hn : n ≤ 64)
    (h : V.Fits u ((shape kind).slots * n) one) (hb : ∀ j a, b j a < (shape kind).blocks)
    (hc : Point V u chosen (shape kind).slots (shape kind).blocks n P c fun j a => (shape kind).position (b j a)) :
    V.Gives 1100 u (G.placeBits (shape kind) ((shape kind).slots * n) one chosen) fun l u' =>
      l.length = (shape kind).inner + (shape kind).outer ∧ (∀ w ∈ l, V.Has u' w ((shape kind).slots * n)) ∧
      (V.Agrees u' → ∀ a < n, P a → ∀ j < (shape kind).slots, ∀ i < l.length, V.digit l (j * n + a) i =
        if i < 3 then ∑ t ∈ range 8 with t.testBit i, row V one (j * n + a) t else if (b j a).testBit (i - 3) then c j a else 0) := by
  unfold Gates.placeBits
  have := Nat.mul_le_mul (shape_numbers kind).2.2.2.2.2.1 hn
  refine hC.bind (hC.mapM (k := 10) (fun (i : ℕ) w u' => V.Is u' w ((shape kind).slots * n) fun x => ∑ t ∈ range 8 with Nat.testBit t i, row V one x t)
    (fun _ _ _ _ _ l h => l.is h) fun i hi u' l => ?_) (by simp) ?_
  · rw [List.getElem_range]
    refine hC.bind (sum_holds hC (n := (shape kind).slots * n) fun w hw => ?_) (by simp) fun y u₁ a₁ hy => ?_
    · obtain ⟨t, -, e⟩ := List.mem_map.1 hw
      split_ifs at e
      exact (l.fits h).get t w (by simp [e])
    · refine ((wire_holds hC (by simp only [lanes]; omega) hy.1).more (by simp)).imp fun w u₂ a₂ hw => ⟨hw.1, fun ag x hx => ?_⟩
      rw [hw.2 ag x hx, hy.2.1 (a₂.agrees ag) x hx]
      simp only [sum_filter, List.map_map, Function.comp_def, apply_ite (V.value · x), Reading.value_zero]
      rfl
  rintro low u₁ a₁ ⟨l1, l2⟩
  simp only [List.length_range] at l1
  refine hC.bind (blockBits_holds hC hb (hc.later a₁)) (by simp) ?_
  rintro high u₂ a₂ ⟨h1, h2⟩
  refine hC.pure ⟨by simp; omega, fun w hw => ?_, fun ag a ha p j hj i hi => ?_⟩
  · rcases List.mem_append.1 hw with hw | hw <;> obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
    exacts [a₂.has (l2 i hi).1, (h2 i hi).1]
  · rw [Reading.digit, List.getElem?_eq_getElem hi]
    split_ifs with c'
    · rw [List.getElem_append_left (by omega)]; exact (l2 i (by omega)).2 (a₂.agrees ag) _ (lane_lt hj ha)
    all_goals
      rw [List.getElem_append_right (by omega)]
      simpa [l1, *] using (h2 (i - low.length) (by simp at hi; omega)).2 ag a ha p j hj
end Refine.Yedoma.Proof.Sorting
