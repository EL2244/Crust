import Refine.Yedoma.Proof.Sorting.Front
import Refine.Yedoma.Proof.Sorting.Slot
/-! # The slots are those of the model -/
namespace Refine.Yedoma.Proof.Sorting
open Finset yedoma
open _root_.ExactSeeds.Sorter _root_.ExactSeeds.Proof.Sorter
variable {σ W S : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {n k L : ℕ} {kind : profile.Kind}

/-- Place and payload of slot j of part a, from the values of the steps in its lanes. -/
theorem slot_values {T : Layout} {φ : Row} {pay' : ℕ → Row} {a j x : ℕ} {flags got chosen before ν : W} {payload place : List W}
    {counts ρ f one picked : List (Member W)} (hT : layoutOf kind = T) (fine : Fine T φ) (hj : j < (shape kind).slots) (hx : spot T φ j = x)
    (hφ' : (fun p => V.val flags ((shape kind).lane n p a)) = φ) (hpay : (fun p => V.payload kind payload ((shape kind).lane n p a)) = pay')
    (c3 : ∀ b < (shape kind).blocks, row V counts ((shape kind).position b * n + a) = T.leaf φ b)
    (b2 : ∀ b < (shape kind).blocks, ∀ e < (shape kind).slots,
      V.val before (e * ((shape kind).blocks * n) + ((shape kind).position b * n + a)) = T.before φ b e)
    (hν : V.val ν (j * n + a) = T.nu φ j)
    (pt : ∀ p < (shape kind).blocks, V.val chosen (j * ((shape kind).blocks * n) + (p * n + a)) =
      if p = (shape kind).position (x / 8) then T.nu φ j else 0)
    (r1 : ρ.length = (shape kind).caps[0]!)
    (r4 : row V ρ (j * n + a) = fill (V.value (.Is ν) (j * n + a)) (shape kind).caps[0]! fun r =>
      if r ≤ j then ∑ p ∈ range (shape kind).blocks, above (shape kind).caps[0]! (row V counts (p * n + a)) r *
        V.val before ((j - r) * ((shape kind).blocks * n) + (p * n + a)) else 0)
    (g2 : ∀ i ≤ payload.length, ∀ t < 8, V.val got ((i * 8 + t) * ((shape kind).slots * n) + (j * n + a)) = ∑ p ∈ range (shape kind).blocks,
      V.digit (flags :: payload) ((t * (shape kind).blocks + p) * n + a) i * V.val chosen (j * ((shape kind).blocks * n) + (p * n + a)))
    (f3 : ∀ t < 8, row V f (j * n + a) t = V.val got (t * ((shape kind).slots * n) + (j * n + a)))
    (o4 : ∀ t < 8, row V f (j * n + a) t = 1 → ones (row V f (j * n + a)) t < ρ.length → row V ρ (j * n + a) = just (ones (row V f (j * n + a)) t) →
      V.value (.Is ν) (j * n + a) = 1 → row V one (j * n + a) = just t)
    (o5 : row V ρ (j * n + a) = 0 → V.value (.Is ν) (j * n + a) = 0 → row V one (j * n + a) = 0)
    (p1 : place.length = (shape kind).inner + (shape kind).outer)
    (p3 : ∀ i < place.length, V.digit place (j * n + a) i = if i < 3 then ∑ t ∈ range 8 with t.testBit i, row V one (j * n + a) t
      else if (x / 8).testBit (i - 3) then T.nu φ j else 0)
    (q1 : picked.length = payload.length)
    (q3 : ∀ i < payload.length, row V picked (j * n + a) i =
      ∑ t ∈ range 8, row V one (j * n + a) t * V.val got (((i + 1) * 8 + t) * ((shape kind).slots * n) + (j * n + a))) :
    V.digit place (j * n + a) = T.place φ j ∧ pay V kind picked (j * n + a) = T.got φ pay' j := by
  obtain ⟨-, s2, -, -, -, -, -, -, s9, -⟩ := shape_numbers kind
  obtain ⟨-, l2, l3, -, l5, -⟩ := layout_facts kind
  rw [hT] at l2 l3 l5
  have blk : x / 8 < (shape kind).blocks := hx ▸ l5 ▸ spot_block (by omega)
  have fetch (i) (hi : i ≤ payload.length) (t) (ht : t < 8) : V.val got ((i * 8 + t) * ((shape kind).slots * n) + (j * n + a)) =
      V.digit (flags :: payload) ((shape kind).lane n (8 * (x / 8) + t) a) i * T.nu φ j := by
    rw [g2 i hi t ht, sum_congr rfl fun p hp => by rw [pt p (mem_range.1 hp)], lane_eq kind _ _ _ ht]
    simp only [mul_ite, mul_zero, sum_ite_eq', mem_range]
    rw [if_pos (position_below kind blk)]
  have rank : row V ρ (j * n + a) = T.rank φ j := by
    rw [r4, fill_long, Layout.rank, Reading.value_is, hν, l2, l5]
    congr 1
    funext r
    rw [sum_position]
    exact sum_congr rfl fun b hb => by rw [c3 b (mem_range.1 hb), b2 b (mem_range.1 hb) _ (by omega), mul_comm]
  obtain ⟨pl, gt⟩ := place_got fine (l3 ▸ hj) pay'
  have hnu := nu_eq (j := j) fine
  rw [pl, gt, hx]
  by_cases hN : j < ones φ (8 * T.size)
  · obtain ⟨x1, x2, -⟩ := spot_facts hN
    obtain ⟨x3, x4⟩ := rank_good fine hN
    rw [hx] at x1 x2 x3 x4
    rw [if_pos hN] at hnu
    rw [if_pos hN, if_pos hN]
    have flag (t) (ht : t < 8) : row V f (j * n + a) t = φ (8 * (x / 8) + t) := by
      have := fetch 0 (by omega) t ht
      rw [Nat.zero_mul, Nat.zero_add, hnu, mul_one] at this
      rw [f3 t ht, this, ← hφ']; rfl
    have cnt : ones (row V f (j * n + a)) (x % 8) = span φ (8 * (x / 8)) (x % 8) := ones_congr fun t ht => flag t (by omega)
    have hone := o4 (x % 8) (by omega) (by rw [flag _ (by omega), Nat.div_add_mod, x2]) (by omega)
      (by rw [rank, x4, cnt]) (by rw [Reading.value_is, hν, hnu])
    refine ⟨funext fun i => ?_, funext fun i => ?_⟩
    · by_cases hi : i < place.length
      · rw [p3 i hi, hone, hnu, bits, sum_only]
        split_ifs with c1 c2 c3 c4 c5 c6 c7 <;> first | rfl | exfalso
        · exact c3 (by simpa [c1] using (Nat.testBit_mod_two_pow x 3 i).symm.trans (mem_filter.1 c2).2)
        · exact c2 (mem_filter.2 ⟨mem_range.2 (by omega), (Nat.testBit_mod_two_pow x 3 i).trans (by simp [c1, c4])⟩)
        · exact c6 (by simpa [show i - 3 + 3 = i by omega] using (Nat.testBit_div_two_pow (n := 3) x (i - 3)).symm.trans c5)
        · exact c5 ((Nat.testBit_div_two_pow (n := 3) x (i - 3)).trans (by rwa [show i - 3 + 3 = i by omega]))
      · have := places_le kind
        have := Nat.pow_le_pow_right (show 0 < 2 by omega) (show (shape kind).inner + (shape kind).outer ≤ i by omega)
        rw [bits, Nat.testBit_lt_two_pow (by omega), Reading.digit, List.getElem?_eq_none (by omega)]
        rfl
    · have each (i) : row V picked (j * n + a) i = V.digit payload ((shape kind).lane n x a) i := by
        by_cases hi : i < payload.length
        · rw [q3 i hi, hone, sum_only_mul _ _ fun t => V.val got _, if_pos (mem_range.2 (by omega)), fetch _ hi _ (by omega), hnu,
            mul_one, Nat.div_add_mod]
          rfl
        · rw [row_out (by omega), Reading.digit, List.getElem?_eq_none (by omega)]; rfl
      simp only [pay, each, ← hpay, Reading.payload]
  · rw [if_neg hN] at hnu
    rw [if_neg hN, if_neg hN]
    have hone := o5 (by rw [rank, rank_empty fine (l3 ▸ hj) hN]) (by rw [Reading.value_is, hν, hnu])
    have each (i) : row V picked (j * n + a) i = 0 := by
      by_cases hi : i < payload.length
      · simp [q3 i hi, hone]
      · exact row_out (by omega)
    refine ⟨funext fun i => ?_, funext fun i => by simp [pay, each]⟩
    by_cases hi : i < place.length
    · simp [p3 i hi, hone, hnu]
    · simp [Reading.digit, List.getElem?_eq_none (show place.length ≤ i by omega)]

/-- Steps 5 to 9. -/
noncomputable def back (G : Gates σ W S) (kind : profile.Kind) (n : ℕ) (flags : W) (payload : List W) (counts : List (Member W)) (before : W)
    (ok : Member W) (ν chosen : W) : Does σ (Yedoma.Sorted W) := do
  let s := shape kind
  let (ρ, zeros) ← G.ranks s n counts before (.Is ν)
  let got ← G.gather s n flags chosen payload
  let one ← G.within (← G.cuts got 8 (s.slots * n)) ρ (.Is ν)
  let place ← G.placeBits s (s.slots * n) one chosen
  let picked ← G.payloads (s.slots * n) one got payload.length
  let everywhere ← G.join (.replicate s.slots ok) n
  let full ← G.no ok
  let (live, lone) ← G.trim kind picked (.Is ν) (.Is everywhere)
  let lambda ← G.marked lone full zeros n (s.slots * n)
  let payload ← G.wires picked (s.slots * n)
  let live ← G.wire (s.slots * n) live
  pure ⟨place, payload, live, ← G.wire (s.slots * n) lambda⟩

theorem back_holds (hC : Units G V L) {flags : W} {payload : List W} {φ : ℕ → Row} {counts : List (Member W)} {before ν chosen : W}
    {ok : Member W} (hφ : (fun a p => V.val flags ((shape kind).lane n p a)) = φ) (hF : Front V u kind n φ counts before ok ν chosen)
    (h1 : 1 ≤ n) (hn : n ≤ 64) (hL : 4 * ((shape kind).blocks * n) ≤ L) (hl : payload.length = payloadSize kind)
    (h : ∀ w ∈ flags :: payload, V.Has u w ((shape kind).places * n)) : let s := shape kind
    V.Gives 7000 u (back G kind n flags payload counts before ok ν chosen) fun r u' =>
      r.place.length = s.inner + s.outer ∧ r.payload.length = payload.length ∧
      (∀ w ∈ r.live :: r.lambda :: r.place ++ r.payload, V.Has u' w (s.slots * n)) ∧
      (V.Agrees u' → ∀ a < n, ∀ j < s.slots,
        let T := layoutOf kind
        let φ (p : ℕ) := V.val flags (s.lane n p a)
        let pay (p : ℕ) := V.payload kind payload (s.lane n p a)
        V.val r.live (j * n + a) = T.live φ pay j ∧ V.val r.lambda (j * n + a) = T.mark φ pay j ∧
        (T.ok φ = 1 → V.digit r.place (j * n + a) = T.place φ j ∧ V.payload kind r.payload (j * n + a) = T.got φ pay j)) := by
  obtain ⟨-, s2, -, -, s5, s6, s7, -, s9, s10, -⟩ := shape_numbers kind
  obtain ⟨-, l2, l3, -, l5, -⟩ := layout_facts kind
  have := Nat.mul_le_mul s6 hn
  have := Nat.mul_pos (show 0 < (shape kind).slots by omega) h1
  have size : 10 ≤ payload.length ∧ payload.length ≤ 11 := by rw [hl, payloadSize]; split_ifs <;> omega
  have few : 16 * ((shape kind).slots * n) ≤ L := by
    have := Nat.mul_le_mul_right n (blocks_facts kind).2.1
    rw [Nat.mul_assoc] at this; omega
  have hS : Units G V ((shape kind).slots * n) := hC.mono (by omega)
  have small : (shape kind).slots * n < lanes := by simp only [lanes]; omega
  intro s
  simp only [s]
  obtain ⟨⟨c1, c2, c3⟩, ⟨b1, b2⟩, ⟨k1, k2⟩, ⟨n1, n2⟩, pt⟩ := hF
  unfold back
  generalize hT : layoutOf kind = T at *
  have blk (j a) : spot T (φ a) j / 8 < (shape kind).blocks := l5 ▸ spot_block (by omega)
  refine hC.bind (ranks_holds hC h1 hn hL c2 c1 b1 (by simpa using n1)) (by omega) ?_
  rintro ⟨ρ, zeros⟩ u₁ a₁ ⟨r1, r2, r3, r4⟩
  refine hC.bind (gather_holds hC h1 hn size.2 hL (fun w hw => a₁.has (h w hw)) (a₁.has pt.1)) (by omega) ?_
  rintro got u₂ a₂ ⟨g1, g2⟩
  refine hC.bind (cuts_holds hC g1 (Nat.mul_le_mul_right _ (by omega))) (by omega) ?_
  rintro f u₃ a₃ ⟨f1, f2, f3⟩
  have d₃ := hC.next a₁ (hC.next a₂ a₃)
  refine hC.bind (within_holds hS (Reading.fits_cons.2 ⟨by simpa using d₃.has n1, Reading.fits_append.2 ⟨f2, a₃.fits (a₂.fits r2)⟩⟩)
    f1 (by simp only at r1; omega)) (by omega) ?_
  rintro one u₄ a₄ ⟨o1, o2, o3⟩
  have d₄ := hC.next d₃ a₄
  refine hC.bind (placeBits_holds hC hn o2 blk (pt.later d₄)) (by omega) ?_
  rintro place u₅ a₅ ⟨p1, p2, p3⟩
  refine hC.bind (payloads_holds hC (by omega) (by omega) (a₅.fits o2) o1 (a₅.has (a₄.has (a₃.has g1))) few) (by omega) ?_
  rintro picked u₆ a₆ ⟨q1, q2, q3⟩
  have d₆ := hC.next d₄ (hC.next a₅ a₆)
  refine hC.bind (join_holds hC (l := .replicate _ ok) ((d₆.fits k1).sub fun _ hx => by simp [List.eq_of_mem_replicate hx])
    (by simp [lanes]; omega) (by simp only [lanes]; omega) (by simpa using small)) (by simp; omega) ?_
  rintro all u₇ a₇ ⟨e1, e2⟩
  rw [List.length_replicate] at e1 e2
  refine hC.bind (no_holds hC (a₇.fits (d₆.fits k1))) (by simp; omega) ?_
  rintro full u₈ a₈ ⟨m1, m2, -⟩
  have d₈ := hC.next d₆ (hC.next a₇ a₈)
  refine hC.bind (trim_holds hS (Reading.fits_cons.2 ⟨by simpa using d₈.has n1, Reading.fits_cons.2 ⟨by simpa using a₈.has e1,
    a₈.fits (a₇.fits q2)⟩⟩) (q1.trans hl)) (by simp; omega) ?_
  rintro ⟨live, lone⟩ u₉ a₉ ⟨t1, t2⟩
  have z := a₉.is (a₈.is (a₇.is (a₆.is (a₅.is (a₄.is (a₃.is (a₂.is r3)))))))
  refine hC.bind (marked_holds hC (by omega) small (t1.one (by simp)) (a₉.fits m1) z) (by simp; omega) ?_
  rintro lam v₁ x₁ ⟨y1, y2⟩
  have w₆ := hC.next a₇ (hC.next a₈ (hC.next a₉ x₁))
  refine hC.bind (wires_holds hC small (w₆.fits q2)) (by simp; omega) ?_
  rintro pays v₂ x₂ ⟨i1, i2⟩
  refine hC.bind (wire_holds hC small (x₂.fits (x₁.fits (t1.one (a := live) (by simp))))) (by simp; omega) fun lv v₃ x₃ hlv => ?_
  refine hC.bind (wire_holds hC small (x₃.fits (x₂.fits y1))) (by simp; omega) fun lm v₄ x₄ hlm => ?_
  have w₁ := hC.next x₂ (hC.next x₃ x₄)
  refine hC.pure ⟨p1, i1.trans q1, fun w hw => ?_, fun ag a ha j hj => ?_⟩
  · simp only [List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | rfl | hw | hw
    · exact x₄.has hlv.1
    · exact hlm.1
    · exact w₁.has (w₆.has (a₆.has (p2 w hw)))
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact x₄.has (x₃.has (i2 i hi).1)
  have lt := lane_lt hj ha
  have g₁ := w₁.agrees ag
  have g₆ := w₆.agrees g₁
  have g₅ := a₆.agrees g₆
  have g₄ := a₅.agrees g₅
  have g₃ := a₄.agrees g₄
  have g₀ := d₃.agrees g₃
  have hν := n2 g₀ a ha j hj
  have hφ' : (fun p => V.val flags ((shape kind).lane n p a)) = φ a := by rw [← hφ]
  rw [hφ']
  generalize hpay : (fun p => V.payload kind payload ((shape kind).lane n p a)) = pay'
  have good (fine : Fine T (φ a)) : V.digit place (j * n + a) = T.place (φ a) j ∧ pay V kind picked (j * n + a) = T.got (φ a) pay' j := by
    have o := o3 g₄ _ lt
    exact slot_values hT fine hj rfl hφ' hpay (c3 g₀ a ha) (b2 g₀ a ha fine) hν (pt.2 g₀ a ha fine j hj) r1
      (r4 (a₂.agrees (a₃.agrees g₃)) a ha j hj) (g2 (a₃.agrees g₃) a ha j hj) (f3 g₃ _ lt) o.1 o.2 p1 (p3 g₅ a ha fine j hj) q1 (q3 g₆ _ lt)
  have hok := k2 g₀ a ha
  have g₉ := x₁.agrees g₁
  have tr := t2 g₉ _ lt
  beta_reduce at tr
  rw [Reading.value_is, Reading.value_is, hν, e2 (a₈.agrees (a₉.agrees g₉)) j hj a ha, show row V (.replicate (shape kind).slots ok) a j =
    T.ok (φ a) by simp [row, hj, hok]] at tr
  have same : trim (T.ok (φ a)) (T.nu (φ a) j) (pay V kind picked (j * n + a)) = trim (T.ok (φ a)) (T.nu (φ a) j) (T.got (φ a) pay' j) := by
    by_cases fine : Fine T (φ a)
    · rw [(good fine).2]
    · simp [trim, ok_bad fine]
  rw [same] at tr
  refine ⟨?_, ?_, fun hk => ⟨(good (ok_iff.1 hk)).1, ?_⟩⟩
  · rw [hlv.2 (x₄.agrees ag) _ lt]; exact congrArg Prod.fst tr
  · rw [hlm.2 ag _ lt, y2 g₁ a ha j hj, m2 (a₉.agrees g₉) a ha, Layout.mark, ← tr, ← show V.value ok a = _ from hok]
  · rw [← (good (ok_iff.1 hk)).2]
    have this (i) : V.digit pays (j * n + a) i = row V picked (j * n + a) i := by
      by_cases hi : i < pays.length
      · rw [Reading.digit, List.getElem?_eq_getElem hi]; exact (i2 i hi).2 (x₃.agrees (x₄.agrees ag)) _ lt
      · rw [row_out (by omega), Reading.digit, List.getElem?_eq_none (by omega)]; rfl
    funext i
    simp only [pay, Reading.payload, this]
theorem sort_holds (hC : Units G V L) {flags : W} {payload : List W} (h1 : 1 ≤ n) (hn : n ≤ 64) (hL : 4 * ((shape kind).blocks * n) ≤ L)
    (hl : payload.length = payloadSize kind) (h : ∀ w ∈ flags :: payload, V.Has u w ((shape kind).places * n)) : let s := shape kind
    V.Gives 19000 u (G.sort kind n flags payload) fun r u' =>
      r.place.length = s.inner + s.outer ∧ r.payload.length = payload.length ∧
      (∀ w ∈ r.live :: r.lambda :: r.place ++ r.payload, V.Has u' w (s.slots * n)) ∧
      (V.Agrees u' → ∀ a < n, ∀ j < s.slots,
        let T := layoutOf kind
        let φ (p : ℕ) := V.val flags (s.lane n p a)
        let pay (p : ℕ) := V.payload kind payload (s.lane n p a)
        V.val r.live (j * n + a) = T.live φ pay j ∧ V.val r.lambda (j * n + a) = T.mark φ pay j ∧
        (T.ok φ = 1 → V.digit r.place (j * n + a) = T.place φ j ∧ V.payload kind r.payload (j * n + a) = T.got φ pay j)) :=
  front_holds hC (f := back G kind n flags payload) h1 hn hL (h flags (by simp)) fun _ _ _ _ _ _ l F =>
    back_holds hC rfl F h1 hn hL hl fun w hw => l.has (h w hw)
end Refine.Yedoma.Proof.Sorting

namespace Refine.Yedoma.Proof
theorem sortHolds : SortHolds := fun _ _ _ _ _ hC =>
  ⟨fun _ kind n _ _ h1 hn hl h => (Sorting.sort_holds (hC.units (4 * ((shape kind).blocks * n))) h1 hn le_rfl hl h).up (by unfold unit; omega)
      (by rw [(Sorting.shape_numbers kind).2.1, Nat.mul_assoc]; unfold unit; omega),
    fun _ _ _ n hl h => (Sorting.tables_holds (hC.units n) hl h).lift (by omega)⟩
end Refine.Yedoma.Proof
