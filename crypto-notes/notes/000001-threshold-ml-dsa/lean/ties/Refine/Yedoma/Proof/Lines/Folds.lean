import Refine.Yedoma.Proof.Lines.Line
/-! # The folds, digits, masks, the bits of the key and flags -/
namespace Refine.Yedoma
open _root_.ExactSeeds.Lines _root_.ExactSeeds.Proof
variable {σ W S α β : Type} {G : Gates σ W S} {V : Reading σ W S} {u u' : V.World} {n : ℕ} {t : List W}

theorem size_ge {a b : ℕ} (h : 2 ^ a ≤ b) : a < b.size := Nat.lt_size.2 h
theorem Reading.Num.drop {ds f} (h : V.Num u n ds f) (a i : ℕ) : V.Val u n ((ds.drop a).getD i .Zero) fun l => bit (f l) (a + i) := by
  have := h.digit (a + i)
  rwa [List.getD_eq_getElem?_getD, ← List.getElem?_drop, ← List.getD_eq_getElem?_getD] at this
theorem Reading.Num.get {ds f} (h : V.Num u n ds f) (i : ℕ) : V.Val u n ds[i]! fun l => bit (f l) i := by
  have := h.digit i
  rwa [List.getD_eq_getElem?_getD, ← show ds[i]! = ds[i]?.getD .Zero from List.getElem!_eq_getElem?_getD] at this
/-- Columns whose weights are given. -/
theorem total_eq {cols : List (List (Member W))} {width l : ℕ} {g : ℕ → ℕ} (h : ∀ i < width, V.weight (cols.getD i []) l = g i) :
    V.total cols width l = ∑ i ∈ Finset.range width, g i * 2 ^ i :=
  Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi), mul_comm]
theorem short_sum {T keep : ℕ} (hf : T / 2 ^ 10 ≤ 19) (hk : keep = 10 ∨ keep = 11) :
    ∑ j ∈ Finset.range keep, (if j < 10 then (bit T j).val + (bit (T / 2 ^ 10) j).val +
      (if 0 < j then (bit (T / 2 ^ 10) (j - 1)).val else 0) + (if j < 2 then 1 else 0) else 0) * 2 ^ j = fold 10 3 T := by
  have e : ∑ j ∈ Finset.range 10, (if j < 10 then (bit T j).val + (bit (T / 2 ^ 10) j).val +
      (if 0 < j then (bit (T / 2 ^ 10) (j - 1)).val else 0) + (if j < 2 then 1 else 0) else 0) * 2 ^ j = fold 10 3 T := by
    rw [Finset.sum_congr rfl fun j hj => by rw [if_pos (Finset.mem_range.1 hj), add_mul, add_mul, add_mul]]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_range_succ' (fun j => (if 0 < j then _ else 0) * 2 ^ j)]
    have e1 : ∑ j ∈ Finset.range 10, (bit T j).val * 2 ^ j = T % 2 ^ 10 := num_bit 10 T
    have e2 : ∑ j ∈ Finset.range 10, (bit (T / 2 ^ 10) j).val * 2 ^ j = T / 2 ^ 10 % 2 ^ 10 := num_bit 10 _
    have e3 : ∑ j ∈ Finset.range 9, (if 0 < j + 1 then (bit (T / 2 ^ 10) (j + 1 - 1)).val else 0) * 2 ^ (j + 1) = 2 * (T / 2 ^ 10 % 2 ^ 9) := by
      rw [← num_bit, num, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [if_pos (by omega), Nat.add_sub_cancel]; ring
    have e4 : ∑ j ∈ Finset.range 10, (if j < 2 then 1 else 0) * 2 ^ j = 3 := by decide
    rw [e1, e2, e3, e4, fold, if_neg (lt_irrefl 0)]
    omega
  rcases hk with rfl | rfl
  · exact e
  · rw [Finset.sum_range_succ, e, if_neg (lt_irrefl 10), zero_mul, add_zero]
theorem Reading.Words.lanes {k width words} (h : V.Words u k n width words) (hw : 0 < width) :
    ∃ (h0 : 0 < words.length) (h1 : 0 < words[0].length), V.Has u words[0][0] n := by
  have := (top_facts h.1).2.1
  have h0 : 0 < words.length := h.2.2.1 ▸ this
  have := h.2.2.2 _ (List.getElem_mem h0)
  exact ⟨h0, this.1 ▸ hw, this.2 _ (List.getElem_mem _)⟩

namespace Units
variable (C : Units G V n)
include C
theorem lined {k width words} {f : ℕ → Does σ β} {q tb c} (h : V.Words u k n width words) (hw : 0 < width)
    (hf : n < lanes → V.Gives c u (f n) q tb) : V.Gives c u (G.linesOf words >>= f) q tb := by
  obtain ⟨h0, h1, h⟩ := h.lanes hw
  intro s hs
  unfold Gates.linesOf
  simp only [bind_assoc]
  exact C.entries h0 (C.entries h1 (C.counted h (hf (C.hasSmall hs h)))) s hs
theorem complement' {ds f} (h : V.Num u n ds f) (a i : ℕ) :
    V.Gives 2 u (G.complement (ds.drop a) i) fun r u' => V.Val u' n r fun l => 1 + bit (f l) (a + i) := by
  have := h.drop a i
  unfold Gates.complement
  rw [List.getD_eq_getElem?_getD] at this
  cases e : (ds.drop a)[i]? with
  | none => exact C.pure ⟨Reading.fits_one, (e ▸ this).2.mono fun _ _ e => by dsimp only at e ⊢; rw [← e]; simp⟩
  | some b => exact C.no' (by simpa [e] using this)
theorem foldLong' {x f keep} (h : V.IsWord u n x f) (low : 2 ^ 23 ≤ x.top) (high : x.top / 2 ^ 23 ≤ 126) (hk : keep ≤ 21) :
    V.Gives 2250 u (G.foldLong x keep) fun r u' => r.length = keep ∧ V.Fits u' n r ∧
      V.Each u' n fun l => ∀ i < keep, V.digitsAt r l i = foldQ (bit (f l)) i := by
  have hl : 23 < x.digits.length := h.2.1 ▸ size_ge low
  unfold Gates.foldLong
  refine C.needs ⟨hl.le, high⟩ (C.bind (C.mapM (k := 2) (fun i c u => V.Fits u n c ∧ c.length = 2 ∧
    V.Each u n fun l => V.weight c l = (below 23 (bit (f l)) i).val + (summandQ (bit (f l)) i).val)
    (fun _ _ _ _ _ l h => ⟨l.fits h.1, h.2.1, l.each h.2.2⟩) fun i hi u' l => ?_) (by simp; omega) fun all u' l ha => ?_)
  · have hi : i < keep := by simpa using hi
    simp only [List.getElem_range]
    have rest (o u'') (l' : V.Later 2 [] u' u'') (ho : V.Val u'' n o fun l => summandQ (bit (f l)) i) :
        V.Gives (2 - 2) u'' (Yedoma.entry x.digits i >>= fun y => Pure.pure [y, o] : Does σ _) fun c u => V.Fits u n c ∧ c.length = 2 ∧
          V.Each u n fun l => V.weight c l = (below 23 (bit (f l)) i).val + (summandQ (bit (f l)) i).val := by
      have d := (l'.num (l.num h.1)).digit i
      rw [List.getD_eq_getElem _ _ (show i < x.digits.length by omega)] at d
      exact C.entries (by omega) (C.pure ⟨Reading.fits_cons.2 ⟨d.1, ho.1⟩, rfl, (d.2.and ho.2).mono fun _ _ e => by
        simp [Reading.weight, e.1, e.2, below, show i < 23 by omega]⟩)
    split
    · next c => exact C.bind (C.complement' (l.num h.1) 23 i) le_rfl fun o u'' l' ho => rest o u'' l' (by simpa [summandQ, c] using ho)
    · next c => exact C.bind (C.pure (k := 2) ((l.num h.1).drop 23 _)) le_rfl fun o u'' l' ho => rest o u'' l' (by simpa [summandQ, c] using ho)
  · simp only [List.length_range] at ha ⊢
    refine C.map ((C.joined' (c := 2) (fun c m => ?_) (by omega)).mono (by omega) fun r u'' l' hr => ⟨⟨hr.1, hr.2.1, fun a k hk i hi => ?_⟩, rfl⟩)
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m
      exact ⟨(ha.2 i hi).1, (ha.2 i hi).2.1.le⟩
    · rw [hr.2.2 a k hk, bit_mod_of_lt _ hi, foldQ, add_eq_bit _ _ _ hi, total_eq fun j hj => by
        rw [List.getD_eq_getElem _ _ (ha.1 ▸ hj)]; exact (ha.2 j (ha.1 ▸ hj)).2.2 (l'.agrees a) k hk]
      simp [num, add_mul, Finset.sum_add_distrib]
theorem foldShort' {x f keep} (h : V.IsWord u n x f) (low : 2 ^ 10 ≤ x.top) (high : x.top / 2 ^ 10 ≤ 19) (hk : keep = 10 ∨ keep = 11) :
    V.Gives 2000 u (G.foldShort x keep) fun r u' => r.length = keep ∧ V.Fits u' n r ∧
      V.Each u' n fun l => f l / 2 ^ 10 ≤ 19 ∧ ∀ i < keep, V.digitsAt r l i = bit (fold 10 3 (f l)) i := by
  have hl : 10 < x.digits.length := h.2.1 ▸ size_ge low
  unfold Gates.foldShort
  refine C.needs ⟨hl.le, high⟩ (C.map ((C.joined' (c := 4) (fun c m => ?_) (by omega)).mono (by omega)
    fun r u' l hr => ⟨⟨hr.1, hr.2.1, fun a k hk' => ?_⟩, rfl⟩))
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 m
    refine ⟨Reading.fits_append.2 ⟨Reading.fits_append.2 ⟨Reading.fits_cons.2 ⟨(h.1.get i).1, (h.1.drop 10 i).1⟩, ?_⟩, ?_⟩, ?_⟩
    · split; exacts [(h.1.drop 10 _).1, Reading.fits_nil]
    · split; exacts [Reading.fits_one, Reading.fits_nil]
    · split <;> split <;> simp
  have a' := l.agrees a
  have hf : f k / 2 ^ 10 ≤ 19 := (Nat.div_le_div_right (h.2.2 a' k hk')).trans high
  refine ⟨hf, fun i hi => ?_⟩
  rw [hr.2.2 a k hk', bit_mod_of_lt _ hi, total_eq (g := fun j => if j < 10 then (bit (f k) j).val + (bit (f k / 2 ^ 10) j).val +
    (if 0 < j then (bit (f k / 2 ^ 10) (j - 1)).val else 0) + (if j < 2 then 1 else 0) else 0) fun j hj => ?_]
  · rw [short_sum hf hk]
  · by_cases c : j < 10
    · have d1 := (h.1.get j).2 a' k hk'
      have d2 := (h.1.drop 10 j).2 a' k hk'
      have d3 := (h.1.drop 10 (j - 1)).2 a' k hk'
      rw [List.getD_eq_getElem _ _ (by simpa using c), List.getElem_map, List.getElem_range, if_pos c, bit_div, bit_div]
      dsimp only at d1 d2 d3
      rw [← d1, ← d2, ← d3]
      unfold Reading.weight
      split <;> split <;> simp [add_assoc] <;> rfl
    · rw [List.getD_eq_default _ _ (by simpa using c), if_neg c]; rfl

theorem keyBits' {k words} (h : V.Words u k n 23 words) : V.Gives 16000 u (G.keyBits k words) fun r u' => V.All u' n 20 r ∧
    V.Each u' n fun l => V.line k n 23 words l / 2 ^ 23 ≤ 126 ∧ ∀ i < 20, V.row r l i = foldQ (bit (V.line k n 23 words l)) i := by
  have := top_facts h.1
  refine C.lined h (by omega) fun hn => C.bind (C.line' hn (further := []) 0 (.inr rfl) h .nil (by simp) (by simp)) (by omega) fun y u₁ l₁ hy => ?_
  simp only [List.map_nil, List.sum_nil, add_zero] at hy
  refine C.bind (C.foldLong' hy.1 (by omega) (by omega) (by omega)) (by omega) fun r u₂ l₂ hr => ?_
  refine (C.wires' hn hr.2.1).mono (by omega) fun w u₃ l₃ hw => ⟨⟨hr.1 ▸ hw.1, fun a l hl => ⟨?_, fun i hi => ?_⟩⟩, rfl⟩
  · have := hy.1.2.2 (l₂.agrees (l₃.agrees a)) l hl
    have : V.line k n 23 words l / 2 ^ 23 ≤ y.top / 2 ^ 23 := Nat.div_le_div_right this
    omega
  · rw [hw.2 a l hl, hr.2.2 (l₃.agrees a) l hl i hi]

theorem digit' {k words} {further : List W} (h : V.Words u k n 10 words) (few : further.length ≤ 10) (hf : ∀ w ∈ further, V.Has u w n) :
    V.Gives 9800 u (G.digit k words (if further = [] then [] else [(further, 2 ^ further.length - 1)])) fun r u' =>
      V.All u' n 6 r.1 ∧ V.AllShown u' n 4 r.2 ∧ V.Each u' n fun l => let t := V.line k n 10 words l + num further.length (V.row further l)
        t / 2 ^ 10 ≤ 19 ∧ (∀ i < 6, V.row r.1 l i = bit (fold 10 3 t) i) ∧ ∀ i < 4, V.shownRow r.2 l i = bit (fold 10 3 t) (6 + i) := by
  have := top_facts h.1
  have hp : 2 ^ further.length ≤ 2 ^ 10 := Nat.pow_le_pow_right two_pos few
  refine C.lined h (by omega) fun hn => C.bind (k₁ := 330 * (10 + 3) + (10 + 5) * (38 * (4 + 1) + 29)) (p := fun y u' => V.IsWord u' n y
    (fun l => V.line k n 10 words l + num further.length (V.row further l)) ∧ k.top 10 ≤ y.top ∧ y.top ≤ k.top 10 + 1024) ?_ (by omega)
      fun y u₁ l₁ hy => ?_
  · split
    · next e => subst e; exact (C.line' hn (further := []) 1 (.inl rfl) h .nil (by simp) (by simp)).imp fun y _ _ hy => ⟨hy.1, by simp [hy.2]⟩
    · exact (C.line' hn (further := [(further, 2 ^ further.length - 1)]) 1 (.inl rfl) h (.cons (Reading.All.word ⟨rfl, hf⟩) .nil) (by simp)
        (by simp; omega)).imp fun y _ _ hy => ⟨by simpa using hy.1, by simp [hy.2]; omega⟩
  refine C.bind (C.foldShort' hy.1 (by omega) (by omega) (.inl rfl)) (by omega) fun r u₂ l₂ hr => ?_
  refine C.bind (C.wires' hn hr.2.1) (by omega) fun w u₃ l₃ hw => C.needs (hr.1 ▸ hw.1.1) ?_
  have len : w.length = 10 := hr.1 ▸ hw.1.1
  refine C.bind (C.mapM (k := 33) (fun i p u => V.Opens u p n fun l => V.row w l (6 + i)) (fun _ _ _ _ _ l => l.opens) fun i hi u' l => ?_)
    (by simp; omega) fun p u₄ l₄ hp => C.pure ⟨⟨by simp [len], fun x m => l₄.has (hw.1.2 x (List.mem_of_mem_take m))⟩,
      ⟨by simp [hp.1, len], fun x m => ?_⟩, fun a l hl => ?_⟩
  · have hi' : 6 + i < w.length := by simp at hi; omega
    rw [List.getElem_drop]
    refine (C.open _ _ _ le_rfl (l.has (hw.1.2 _ (List.getElem_mem hi')))).imp fun _ _ _ h => ?_
    simpa [Reading.row, hi'] using h
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem m; exact (hp.2 i hi).1
  · have a₃ := l₄.agrees a
    have v := hr.2.2 (l₃.agrees a₃) l hl
    refine ⟨v.1, fun i hi => ?_, fun i hi => ?_⟩
    · rw [← v.2 i (by omega), ← hw.2 a₃ l hl]; simp [Reading.row, hi]
    · have hi' : i < p.length := by simp [hp.1, len]; omega
      rw [← v.2 _ (by omega), ← hw.2 a₃ l hl]; simpa [Reading.shownRow, hi'] using (hp.2 i hi').2 a l hl

theorem mask' {k words payload} (h : V.Words u k n 10 words) (hp : V.All u n 11 payload) :
    V.Gives 10200 u (G.mask k words payload) fun r u' => V.All u' n 11 r ∧ V.Each u' n fun l => let x := V.row payload l
      let t := V.line k n 10 words l + payNumber x + (1 + x 9).val
      t / 2 ^ 10 ≤ 19 ∧ ∀ i < 11, V.row r l i = bit (fold 10 3 t) i := by
  have := top_facts h.1
  have h10 : 10 < payload.length := by rw [hp.1]; omega
  have h9 : 9 < payload.length := by omega
  refine C.lined h (by omega) fun hn => C.entries h10 (C.bind (C.not _ _ _ (hp.2 _ (List.getElem_mem _))) (by omega) fun s u₁ l₁ hs =>
    C.entries h9 (C.bind (C.not _ _ _ (l₁.has (hp.2 _ (List.getElem_mem _)))) (by omega) fun b u₂ l₂ hb => ?_))
  have w1 : V.All u₂ n 10 (payload.take 9 ++ [s]) := ⟨by simp; omega, fun w m => by
    rcases List.mem_append.1 m with m | m
    · exact l₂.has (l₁.has (hp.2 _ (List.mem_of_mem_take m)))
    · exact List.mem_singleton.1 m ▸ l₂.has hs.1⟩
  have w2 : V.All u₂ n 1 [b] := ⟨rfl, by simpa using hb.1⟩
  have h' : V.Words u₂ k n 10 words := ⟨h.1, h.2.1, h.2.2.1, fun x m => l₂.all (l₁.all (h.2.2.2 x m))⟩
  refine C.bind (C.line' hn (further := [(payload.take 9 ++ [s], 1023), ([b], 1)]) 2 (.inl rfl) h' (.cons w1.word (.cons w2.word .nil)) (by simp)
    (by simp)) (by omega) fun y u₃ l₃ hy => ?_
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hy
  refine C.bind (C.foldShort' hy.1 (by omega) (by omega) (.inr rfl)) (by omega) fun r u₄ l₄ hr => ?_
  refine (C.wires' hn hr.2.1).mono (by omega) fun w u₅ l₅ hw => ⟨⟨hr.1 ▸ hw.1, fun a l hl => ?_⟩, rfl⟩
  have a₂ := l₃.agrees (l₄.agrees (l₅.agrees a))
  have e1 : num 10 (V.row (payload.take 9 ++ [s]) l) = payNumber (V.row payload l) := num_congr fun i hi => by
    split
    · next c => simp [Reading.row, List.getElem?_append_left (show i < (payload.take 9).length by simp; omega), c]
    · obtain rfl : i = 9 := by omega
      simpa [Reading.row, List.getElem?_append_right (show (payload.take 9).length ≤ 9 by simp), h9.le, h10] using hs.2 (l₂.agrees a₂) l hl
  have e2 : num 1 (V.row [b] l) = (1 + V.row payload l 9).val := by
    have := hb.2 a₂ l hl
    simp [num, Reading.row, h9, this]
  have v := hr.2.2 (l₅.agrees a) l hl
  simp only [e1, e2, add_zero, ← add_assoc] at v
  exact ⟨v.1, fun i hi => by rw [hw.2 a l hl, v.2 i hi]⟩

theorem flag' {digits} (h : V.All u n 20 digits) : V.Gives 400 u (G.flag digits) fun r u' =>
    V.Has u' r.1 n ∧ r.2 = digits.take 9 ++ digits.drop 19 ∧ V.Each u' n fun l => V.val r.1 l = agree (V.row digits l) 9 19 := by
  have len := h.1
  have h0 := h.2 _ (List.getElem_mem (show 0 < digits.length by omega))
  refine fun s hs => (?_ : n < lanes → V.Gives _ _ _ _) (C.hasSmall hs h0) s hs
  intro hn
  unfold Gates.flag
  refine C.entries (show 19 < digits.length by omega) (C.bind (C.equal' (h.fits.sub fun a m => ?_)) (by simp [len]) fun a u₁ l₁ ha => ?_)
  swap
  refine C.entries (show 0 < digits.length by omega) (C.counted (l₁.has h0) (C.bind (C.wire' hn ha) (by simp [len]) fun w u₂ l₂ hw =>
    C.pure ⟨hw.1, ?_, hw.each.mono fun l _ e => ?_⟩))
  rotate_right
  · exact List.map_subset _ (List.Subset.trans (List.take_subset _ _) (List.drop_subset _ _)) m
  · rw [List.drop_eq_getElem_cons (show 19 < digits.length by omega), List.drop_of_length_le (by omega)]
  · rw [e, Reading.digits_is, show 19 = 9 + 10 from rfl, agree_shift, List.length_map, List.length_take, List.length_drop, len]
    exact agree_congr fun i _ hi => by simp [Reading.row, show i < 11 by simp at hi; omega]
end Units
end Refine.Yedoma
