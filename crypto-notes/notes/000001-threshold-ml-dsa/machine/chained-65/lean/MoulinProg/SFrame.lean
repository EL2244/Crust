import MoulinProg.SBase
/-! Facts on stores that stay when other places are written. -/
namespace Threshold.JPf
open E2E hiding Vec Head
open E2E.RO Fields MM Threshold.Lang Threshold.Moulin Threshold.Moulin.Spec Threshold.Num Threshold.JCode Threshold.Code Classical
variable {a b pub sec hd hd' px px' sx sx' ks ks' kt : Vec} {x n : Nat} {R : Par} {i : Place} {o : Ops} {U : Setup}

theorem le_keep {y m : Nat} (e : ∀ k, k < m → rd b (y + k) = rd a (x + k)) : Num.le b.toList y m = Num.le a.toList x m :=
  le_same fun k hk => by rw [getD_toList, getD_toList, e k hk]
theorem word_keep (e : ∀ k, x ≤ k → k < x + 8 → rd b k = rd a k) : word b x = word a x :=
  le_keep fun k hk => e _ (by omega) (by omega)
/-- The same string, word or words at another place of another array. -/
theorem word_move {y : Nat} (e : ∀ k, k < 8 → rd b (y + k) = rd a (x + k)) : word b y = word a x := le_keep e
theorem Has.move {y : Nat} {s : Bytes} (h : Has a x s) (hs : y + s.length ≤ b.size) (e : ∀ k, k < s.length → rd b (y + k) = rd a (x + k)) :
    Has b y s := has_iff.2 ⟨hs, fun k hk => (e k hk).trans ((has_iff.1 h).2 k hk)⟩
theorem W8.move {y : Nat} {f : Nat → FP} (h : W8 a x n f) (hs : y + 8 * n ≤ b.size) (e : ∀ k, k < 8 * n → rd b (y + k) = rd a (x + k)) :
    W8 b y n f := ⟨hs, fun t ht => (le_keep fun k hk => by rw [Nat.add_assoc, Nat.add_assoc]; exact e _ (by omega)).trans (h.2 t ht)⟩
theorem W4.move {y : Nat} {f : Nat → Fq} (h : W4 a x n f) (hs : y + 4 * n ≤ b.size) (e : ∀ k, k < 4 * n → rd b (y + k) = rd a (x + k)) :
    W4 b y n f := ⟨hs, fun t ht => (le_keep fun k hk => by rw [Nat.add_assoc, Nat.add_assoc]; exact e _ (by omega)).trans (h.2 t ht)⟩
theorem W8.keep {f : Nat → FP} (h : W8 a x n f) (hs : b.size = a.size) (e : ∀ k, x ≤ k → k < x + 8 * n → rd b k = rd a k) : W8 b x n f :=
  h.move (hs ▸ h.1) fun k hk => e _ (by omega) (by omega)
theorem W4.keep {f : Nat → Fq} (h : W4 a x n f) (hs : b.size = a.size) (e : ∀ k, x ≤ k → k < x + 4 * n → rd b k = rd a k) : W4 b x n f :=
  h.move (hs ▸ h.1) fun k hk => e _ (by omega) (by omega)
theorem cut_keep {y : Nat} (ha : x + n ≤ a.size) (hb : y + n ≤ b.size) (e : ∀ k, k < n → rd b (y + k) = rd a (x + k)) :
    cut b.toList y n = cut a.toList x n := by
  rw [cut, cut, ← toList_slice, ← toList_slice, toList_slice_map ha, toList_slice_map hb]
  exact List.map_congr_left fun k hk => e k (List.mem_range.1 hk)
theorem word_le {v : Nat} (h : Has a x (Moulin.le 8 v)) (hv : v < 2 ^ 64) : word a x = v := by
  have g := (has_iff.1 h).2
  rw [length_le] at g
  have e : ∀ k, k < 8 → a.toList.getD (x + k) 0 = v / 256 ^ k % 256 := fun k hk => by
    rw [getD_toList, g k hk]; simp [Moulin.le, tab, hk]
  simp only [word, Num.le, e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega),
    e 7 (by omega)]
  omega

/-! The parts of a store. -/
theorem size_hdOf (h : 104704 ≤ pub.size) : (hdOf pub).size = 608 := size_slice (by omega)
theorem size_ktOf (h : 104704 ≤ pub.size) : (ktOf pub).size = 6560 := size_slice (by omega)
theorem size_pxOf (h : 104704 ≤ pub.size) : (pxOf pub).size = pub.size - 104704 := size_slice (by omega)
theorem size_ksOf (h : 75040 ≤ sec.size) : (ksOf sec).size = 75040 := size_slice (by omega)
theorem size_sxOf (h : 75040 ≤ sec.size) : (sxOf sec).size = sec.size - 75040 := size_slice (by omega)
theorem rd_hdOf (h : n < 608) : rd (hdOf pub) n = rd pub (6560 + n) := rd_slice_lt h
theorem rd_ksOf (h : n < 75040) : rd (ksOf sec) n = rd sec n := by rw [ksOf, rd_slice_lt h, Nat.zero_add]
theorem rd_pxOf : rd (pxOf pub) n = rd pub (104704 + n) := by
  rw [pxOf, rd_slice]; split
  · rfl
  · exact (rd_of_le (by omega)).symm
theorem rd_sxOf : rd (sxOf sec) n = rd sec (75040 + n) := by
  rw [sxOf, rd_slice]; split
  · rfl
  · exact (rd_of_le (by omega)).symm
theorem word_hdOf (h : x + 8 ≤ 608) : word (hdOf pub) x = word pub (6560 + x) :=
  word_move fun k hk => by rw [rd_hdOf (by omega), Nat.add_assoc]
theorem has_hdOf {s : Bytes} (h : 104704 ≤ pub.size) (hx : x + s.length ≤ 608) : Has (hdOf pub) x s ↔ Has pub (6560 + x) s :=
  Has.shift (by omega) hx
theorem has_ksOf {s : Bytes} (h : 75040 ≤ sec.size) (hx : x + s.length ≤ 75040) : Has (ksOf sec) x s ↔ Has sec x s := by
  have := Has.shift (a := sec) (o := 0) (n := 75040) (by omega) hx
  rwa [Nat.zero_add] at this
theorem has_sxOf {s : Bytes} (h : 75040 ≤ sec.size) : Has (sxOf sec) x s ↔ Has sec (75040 + x) s :=
  ⟨fun g => g.move (by have := g.1; rw [size_sxOf h] at this; omega) fun k _ => by rw [rd_sxOf, Nat.add_assoc],
   fun g => g.move (by have := g.1; rw [size_sxOf h]; omega) fun k _ => by rw [rd_sxOf, Nat.add_assoc]⟩
theorem ktOf_keep (hs : b.size = pub.size) (e : ∀ k, 1 ≤ k → k < 6561 → rd b k = rd pub k) : ktOf b = ktOf pub :=
  slice_congr hs fun j hj => e _ (by omega) (by omega)
theorem ksOf_keep (hs : b.size = sec.size) (e : ∀ k, k < 75040 → rd b k = rd sec k) : ksOf b = ksOf sec :=
  slice_congr hs fun j hj => e _ (by omega)

/-! Keys, parameters, outputs. -/
theorem pkAt_keep (j : Place) (hs : ks.size = 75040 ∧ ks'.size = 75040) (e : ∀ k, 1312 ≤ k → k < 17696 → rd ks' k = rd ks k) :
    pkAt ks' j = pkAt ks j := cut_keep (by omega) (by omega) fun k hk => e _ (by omega) (by omega)
theorem rkAt_keep (j : Place) (hs : ks.size = 75040 ∧ ks'.size = 75040) (e : ∀ k, 17696 ≤ k → k < 34080 → rd ks' k = rd ks k) :
    rkAt ks' j = rkAt ks j := cut_keep (by omega) (by omega) fun k hk => e _ (by omega) (by omega)
theorem ok_sorted (ok : R.Ok) : R.places.Pairwise (· < ·) := by
  by_cases k : R.kind = .reshare
  · obtain ⟨_, h, g, _⟩ := ok.N_ok k
    exact List.pairwise_append.2 ⟨ok.S_sorted, h, fun x hx y hy => Nat.lt_of_lt_of_le (ok.S_old x hx) (g y hy)⟩
  · by_cases p : R.pk
    · exact (ok.P_ok p).2.2.1
    · rw [Par.places, ok.N_nil k p, List.append_nil]; exact ok.S_sorted
theorem ok_places_le (ok : R.Ok) : R.places.length ≤ 256 := by
  have := List.Nodup.length_le_of_subset (show R.places.Nodup from (ok_sorted ok).imp fun x => Fin.ne_of_lt x) (l₂ := List.finRange 256)
    fun x _ => List.mem_finRange x
  rwa [List.length_finRange] at this
theorem Params.keep (h : Params R i hd) (hl : R.places.length ≤ 256) (hs : hd'.size = 608 ∧ Bnd hd' 256)
    (e : ∀ k, 1 ≤ k → k < 272 → k ≠ 9 → k ≠ 11 → k ≠ 12 → rd hd' k = rd hd k) : Params R i hd' where
  me := h.me
  size := hs.1
  bnd := hs.2
  par := by
    rw [e 1 (by omega) (by omega) (by omega) (by omega) (by omega), e 2 (by omega) (by omega) (by omega) (by omega) (by omega),
      e 3 (by omega) (by omega) (by omega) (by omega) (by omega), e 4 (by omega) (by omega) (by omega) (by omega) (by omega),
      e 5 (by omega) (by omega) (by omega) (by omega) (by omega), e 6 (by omega) (by omega) (by omega) (by omega) (by omega),
      e 7 (by omega) (by omega) (by omega) (by omega) (by omega), e 8 (by omega) (by omega) (by omega) (by omega) (by omega),
      e 10 (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact h.par
  places := h.places.keep (hs.1.trans h.size.symm) fun k h1 h2 => by
    rw [List.length_map] at h2; exact e k (by omega) (by omega) (by omega) (by omega) (by omega)
theorem Hdr.keep {ep es mx : Nat} (h : Hdr R i ep es mx hd px sx) (hs : hd'.size = 608 ∧ Bnd hd' 256)
    (e : ∀ k, 1 ≤ k → k < 296 → k ≠ 9 → k ≠ 11 → k ≠ 12 → rd hd' k = rd hd k) (hp : px'.size = px.size ∧ Bnd px' 256)
    (hx : sx'.size = sx.size ∧ Bnd sx' 256) : Hdr R i ep es mx hd' px' sx' := by
  have w : ∀ y, 272 ≤ y → y ≤ 288 → word hd' y = word hd y := fun y h1 h2 =>
    word_keep fun k a b => e k (by omega) (by omega) (by omega) (by omega) (by omega)
  exact { h.toParams.keep (ok_places_le h.ok) hs fun k a b => e k a (by omega) with
    ok := h.ok
    out := by rw [w 272 (by omega) (by omega), hp.1]; exact h.out
    eng := by rw [w 280 (by omega) (by omega), w 288 (by omega) (by omega), hx.1]; exact h.eng
    bpx := hp.2
    bsx := hx.2 }
theorem Keys.keep {rid : Y} {s : Strm} {key : E2E.Vec} (h : Keys o R i rid s key hd ks) (hh : hd'.size = hd.size ∧ ∀ k, 480 ≤ k → k < 544 → rd hd' k = rd hd k)
    (hs : ks'.size = 75040 ∧ Bnd ks' 256) (e : ∀ k, (1312 ≤ k ∧ k < 34080) ∨ 46368 ≤ k → rd ks' k = rd ks k) : Keys o R i rid s key hd' ks' := by
  have p : ∀ j, pkAt ks' j = pkAt ks j := fun j => pkAt_keep j ⟨h.size, hs.1⟩ fun k a b => e k (by omega)
  have r : ∀ j, rkAt ks' j = rkAt ks j := fun j => rkAt_keep j ⟨h.size, hs.1⟩ fun k a b => e k (by omega)
  have z := hs.1.trans h.size.symm
  exact ⟨hs.1, hs.2, h.rid_at.keep hh.1 fun k a b => hh.2 k a (by simpa [bytesOf] using b), by simpa only [r] using h.lane,
    by simpa only [r] using h.pad, by simpa only [p] using h.late, fun a b => ⟨(h.share a b).1,
      (h.share a b).2.1.keep z fun k c _ => e k (.inr c), (h.share a b).2.2.keep z fun k c _ => e k (.inr (by omega))⟩⟩
theorem K_le (ok : R.Ok) (h : R.kind = .batch) : R.K ≤ 32 := by
  have := ok.K_ok h
  omega
/-- The seal changes only sk and the round. -/
theorem Post.emit {P : SP} {rid : Y} {cs : List Common} (h : Post o U P rid cs px sx kt) (m : Inner) (keys : List Bytes) (file : Option File) :
    Post o U (emit o U P m keys file).2.1 rid cs px sx kt :=
  ⟨h.cs_eq, h.len, h.own, h.sent, h.out, h.kept, h.sum, h.seed, h.key⟩
end Threshold.JPf
