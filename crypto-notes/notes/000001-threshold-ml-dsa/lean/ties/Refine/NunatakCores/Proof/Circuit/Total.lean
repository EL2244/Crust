import Refine.NunatakCores.Proof.Circuit.TotalAdd
/-! # The scripts of the circuits return on steady gates -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
variable {C B P : Type}

theorem weight_const {α : Type} {l : List (List α)} {k : ℕ} (h : ∀ x ∈ l, x.length = k) : weight l = l.length * k := by
  induction l with
  | nil => simp [weight]
  | cons x l ih =>
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [weight, List.map_cons, List.sum_cons, List.length_cons] at this ⊢
    rw [this, h x (by simp)]; ring
theorem weight_append {α : Type} (a b : List (List α)) : weight (a ++ b) = weight a + weight b := by simp [weight]
theorem weight_zip {α : Type} : ∀ (a b : List (List α)), a.length = b.length → weight (List.zipWith (· ++ ·) a b) = weight a + weight b
  | [], [], _ => rfl
  | x :: a, y :: b, h => by
    have := weight_zip a b (by simpa using h)
    simp only [weight, List.zipWith_cons_cons, List.map_cons, List.sum_cons, List.length_append] at this ⊢
    omega
theorem forall₂_out {α β : Type} {R : α → β → Prop} {Q : β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b)
    (k : ∀ x y, R x y → Q y) : ∀ y ∈ b, Q y := by
  induction h with
  | nil => simp
  | cons r _ ih => intro y hy; rcases List.mem_cons.1 hy with rfl | hy; exacts [k _ _ r, ih y hy]

/-- Each addition names earlier words. -/
def NamesEarlier (a : Adds) (k : ℕ) : Prop := (∀ i (h : i < a.inner.length), a.inner[i] ≠ [] ∧ ∀ t ∈ a.inner[i], t.natAbs < k + i) ∧
  ∀ l ∈ a.lines, l ≠ [] ∧ ∀ t ∈ l, t.natAbs < k + a.inner.length

variable {G : circuit.Gates C B P} {St Ext Has Pub M} (S : Steady G St Ext Has Pub M) {c : C} {n : ℕ}
include S

theorem columns_total (words : List (List B)) (terms : List ℤ) (d : ℕ) (h : St c n) (hn : n + d * terms.length < 2 ^ 31) (h0 : words ≠ [])
    (hw : ∀ l ∈ words, l.length = d ∧ ∀ w ∈ l, Has c w) (ht : ∀ t ∈ terms, t.natAbs < words.length) :
    Gate.columns G words terms c ⦃ all c' => St c' (n + d * terms.length) ∧ Ext c c' ∧ all.length = d ∧
      ∀ l ∈ all, l.length = terms.length ∧ ∀ w ∈ l, Has c' w ⦄ := by
  unfold Gate.columns
  refine item_then (List.length_pos_iff.2 h0) ?_
  rw [(hw _ (List.getElem_mem _)).1]
  refine spec_mono (S.toCounted.mapM (List.range d) _ (fun _ (l : List B) c => l.length = terms.length ∧ ∀ w ∈ l, Has c w) terms.length h (by simpa using hn)
    (fun _ _ _ _ x y => ⟨y.1, fun w hw => S.has x (y.2 w hw)⟩) ?_) ?_
  · intro i hi c1 n1 x1 s1 hn1
    refine spec_mono (S.toCounted.mapM terms _ (fun _ w c => Has c w) 1 s1 (by simpa using hn1) (fun _ _ _ _ x y => S.has x y) ?_) ?_
    · intro t hm c2 n2 x2 s2 hn2
      have e := hw _ (List.getElem_mem (ht t hm))
      have hi' : i < (words[t.natAbs]'(ht t hm)).length := by rw [e.1]; simpa using hi
      refine item_then (ht t hm) (item_then hi' ?_)
      have g := S.has (S.trans x1 x2) (e.2 _ (List.getElem_mem hi'))
      split
      · exact S.not s2 hn2 g
      · exact .ret ⟨S.mono s2 (by omega), S.refl _, g⟩
    · rintro ⟨l, c2⟩ ⟨a, b, e⟩
      exact ⟨by simpa using a, b, e.length_eq.symm, forall₂_out e fun _ _ y => y⟩
  · rintro ⟨all, c2⟩ ⟨a, b, e⟩
    exact ⟨by simpa using a, b, by simpa using e.length_eq.symm, forall₂_out e fun _ _ y => y⟩

/-- One addition with further bits in its last columns. -/
theorem line_total (words : List (List B)) (terms : List ℤ) (further : List (List B)) (d : ℕ) (h : St c n)
    (hn : n + 6 * (terms.length * d + weight further) * (M + 1) < 2 ^ 31) (h2 : 2 ≤ d) (h0 : words ≠ [])
    (hw : ∀ l ∈ words, l.length = d ∧ ∀ w ∈ l, Has c w) (ht : terms ≠ [] ∧ ∀ t ∈ terms, t.natAbs < words.length)
    (hm : further.length ≤ d ∧ ∀ l ∈ further, ∀ w ∈ l, Has c w) {β : Type} (x : Script C β) (f : β → List (List B))
    (hx : ∀ c, x c ⦃ b d => d = c ∧ f b = further ⦄) :
    (do let all ← Gate.columns G words terms
        let b ← x
        Gate.add G (all.take (all.length - (f b).length) ++ List.zipWith (· ++ ·) (all.drop (all.length - (f b).length)) (f b)) : Script C (List B)) c
      ⦃ out c' => St c' (n + 6 * (terms.length * d + weight further) * (M + 1)) ∧ Ext c c' ∧ out.length = d ∧ ∀ w ∈ out, Has c' w ⦄ := by
  have big : d * terms.length + 5 * (d * terms.length + weight further) * (M + 1) ≤ 6 * (terms.length * d + weight further) * (M + 1) := by
    nlinarith [Nat.zero_le (d * terms.length * M), Nat.zero_le (weight further * M)]
  refine seq (columns_total S words terms d h (by omega) h0 hw ht.2) ?_
  rintro all c1 ⟨s1, x1, e1, g1⟩
  refine seq (hx c1) ?_
  rintro b _ ⟨rfl, eb⟩
  rw [eb]
  have el : (all.drop (all.length - further.length)).length = further.length := by simp; omega
  have ew : weight (all.take (all.length - further.length) ++ List.zipWith (· ++ ·) (all.drop (all.length - further.length)) further) =
      d * terms.length + weight further := by
    rw [weight_append, weight_zip _ _ el, ← Nat.add_assoc, ← weight_append, List.take_append_drop, weight_const fun x hx => (g1 x hx).1, e1]
  have tl := List.length_pos_iff.2 ht.1
  refine spec_mono (add_total S _ s1 (by rw [ew]; omega) (by simp; omega) fun l hl => ?_) ?_
  · rcases List.mem_append.1 hl with hl | hl
    · have := g1 l (List.mem_of_mem_take hl)
      exact ⟨List.ne_nil_of_length_pos (by omega), this.2⟩
    · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hl
      rw [List.getElem_zipWith]
      have := g1 _ (List.mem_of_mem_drop (List.getElem_mem (List.lt_length_left_of_zipWith hi)))
      refine ⟨List.ne_nil_of_length_pos (by rw [List.length_append]; omega), fun w hw => ?_⟩
      rcases List.mem_append.1 hw with hw | hw
      · exact this.2 w hw
      · exact S.has x1 (hm.2 _ (List.getElem_mem _) w hw)
  · rintro ⟨out, c2⟩ ⟨s2, x2, e2, g2⟩
    rw [ew] at s2
    exact ⟨S.mono s2 (by omega), S.trans x1 x2, by rw [e2]; simp; omega, g2⟩

theorem lines_total (a : Adds) (words : List (List B)) (more : List (List (List B))) (d : ℕ) (h : St c n)
    (hn : n + 6 * ((weight a.inner + weight a.lines) * d + (more.map weight).sum) * (M + 1) < 2 ^ 31) (h2 : 2 ≤ d) (ha : NamesEarlier a words.length)
    (h0 : words ≠ []) (hw : ∀ l ∈ words, l.length = d ∧ ∀ w ∈ l, Has c w) (hl : more.length = a.lines.length)
    (hm : ∀ m ∈ more, m.length ≤ d ∧ ∀ l ∈ m, ∀ w ∈ l, Has c w) :
    Gate.lines G a words more c ⦃ out c' => St c' (n + 6 * ((weight a.inner + weight a.lines) * d + (more.map weight).sum) * (M + 1)) ∧
      Ext c c' ∧ out.length = a.lines.length ∧ ∀ l ∈ out, l.length = d ∧ ∀ w ∈ l, Has c' w ⦄ := by
  have mono : ∀ {x y : ℕ}, x ≤ y → 6 * x * (M + 1) ≤ 6 * y * (M + 1) := fun h => Nat.mul_le_mul_right _ (by omega)
  have add : ∀ x y : ℕ, 6 * (x + y) * (M + 1) = 6 * x * (M + 1) + 6 * y * (M + 1) := fun _ _ => by ring
  unfold Gate.lines
  refine seq (foldlM_spec a.inner _ (fun pre ws c' => St c' (n + 6 * (weight pre * d) * (M + 1)) ∧ Ext c c' ∧
    ws.length = words.length + pre.length ∧ ∀ l ∈ ws, l.length = d ∧ ∀ w ∈ l, Has c' w) words c
    ⟨S.mono h (by omega), S.refl _, rfl, hw⟩ ?_) ?_
  · rintro pre x post ws c1 e ⟨s1, x1, e1, g1⟩
    have hx := ha.1 pre.length (by simp [e])
    have ex : a.inner[pre.length]'(by simp [e]) = x := by simp [e]
    rw [ex, ← e1] at hx
    have ew : weight (pre ++ [x]) * d = weight pre * d + (x.length * d + weight ([] : List (List B))) := by simp [weight]; ring
    have le : weight (pre ++ [x]) * d ≤ (weight a.inner + weight a.lines) * d + (more.map weight).sum :=
      (Nat.mul_le_mul_right _ (by rw [e]; simp [weight]; omega)).trans (Nat.le_add_right ..)
    have := mono le
    rw [ew, add] at this
    have l0 : ws ≠ [] := List.ne_nil_of_length_pos (by have := List.length_pos_iff.2 h0; omega)
    have key := line_total S ws x [] d s1 (by omega) h2 l0 g1 hx (by simp) (pure ()) (fun _ => []) fun _ => .ret ⟨rfl, rfl⟩
    simp only [pure_bind, List.length_nil, Nat.sub_zero, List.take_length, List.zipWith_nil_right, List.append_nil] at key
    rw [← bind_assoc]
    refine seq key ?_
    rintro out c2 ⟨s2, x2, e2, g2⟩
    refine .ret ⟨by rw [ew, add]; exact S.mono s2 (by omega), S.trans x1 x2, by simp [e1, Nat.add_assoc], fun l hl => ?_⟩
    rcases List.mem_append.1 hl with hl | hl
    · exact ⟨(g1 l hl).1, fun w hw => S.has x2 ((g1 l hl).2 w hw)⟩
    · obtain rfl := List.mem_singleton.1 hl; exact ⟨e2, g2⟩
  rintro ws c1 ⟨s1, x1, e1, g1⟩
  have l0 : ws ≠ [] := List.ne_nil_of_length_pos (by have := List.length_pos_iff.2 h0; omega)
  refine spec_mono (mapM_spec a.lines.zipIdx _ (fun pre out c' => St c' (n + 6 * ((weight a.inner + weight (a.lines.take pre.length)) * d +
    ((more.take pre.length).map weight).sum) * (M + 1)) ∧ Ext c1 c' ∧ out.length = pre.length ∧ ∀ l ∈ out, l.length = d ∧ ∀ w ∈ l, Has c' w) c1
    ⟨by simpa [weight] using s1, S.refl _, rfl, by simp⟩ ?_) ?_
  · rintro pre ⟨x, i⟩ post out c2 e ⟨s2, x2, e2, g2⟩
    have hi : pre.length < a.lines.length := by have := congrArg List.length e; simp at this; omega
    have ex : (a.lines[pre.length], pre.length) = (x, i) := by
      have : a.lines.zipIdx[pre.length]'(by simpa using hi) = (x, i) := by simp only [e]; simp
      simpa using this
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj ex
    have hi' : pre.length < more.length := hl ▸ hi
    have ew : (weight a.inner + weight (a.lines.take (pre.length + 1))) * d + ((more.take (pre.length + 1)).map weight).sum =
        (weight a.inner + weight (a.lines.take pre.length)) * d + ((more.take pre.length).map weight).sum +
          (a.lines[pre.length].length * d + weight more[pre.length]) := by
      rw [List.take_succ_eq_append_getElem hi, List.take_succ_eq_append_getElem hi', weight_append, List.map_append, List.sum_append]
      simp [weight]; ring
    have le : (weight a.inner + weight (a.lines.take (pre.length + 1))) * d + ((more.take (pre.length + 1)).map weight).sum ≤
        (weight a.inner + weight a.lines) * d + (more.map weight).sum := by
      have u : weight (a.lines.take (pre.length + 1)) ≤ weight a.lines := by
        conv_rhs => rw [← List.take_append_drop (pre.length + 1) a.lines, weight_append]
        omega
      have v : ((more.take (pre.length + 1)).map weight).sum ≤ (more.map weight).sum := by
        conv_rhs => rw [← List.take_append_drop (pre.length + 1) more, List.map_append, List.sum_append]
        omega
      exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) v
    have := mono le
    rw [ew, add] at this
    have x02 := S.trans x1 x2
    have hx := ha.2 _ (List.getElem_mem hi)
    rw [← e1] at hx
    have hy := hm _ (List.getElem_mem hi')
    refine spec_mono (line_total S ws _ more[pre.length] d s2 (by omega) h2 l0 (fun l hl => ⟨(g1 l hl).1, fun w hw => S.has x2 ((g1 l hl).2 w hw)⟩)
      hx ⟨hy.1, fun l hl w hw => S.has x02 (hy.2 l hl w hw)⟩ (item more pre.length) id
      fun c => spec_mono (item_spec c hi') fun _ y => ⟨y.2, y.1⟩) ?_
    rintro ⟨r, c3⟩ ⟨s3, x3, e3, g3⟩
    refine ⟨by rw [List.length_append, List.length_singleton, ew, add]; exact S.mono s3 (by omega), S.trans x2 x3, by simp [e2], fun l hl => ?_⟩
    rcases List.mem_append.1 hl with hl | hl
    · exact ⟨(g2 l hl).1, fun w hw => S.has x3 ((g2 l hl).2 w hw)⟩
    · obtain rfl := List.mem_singleton.1 hl; exact ⟨e3, g3⟩
  · rintro ⟨out, c2⟩ ⟨s2, x2, e2, g2⟩
    rw [List.length_zipIdx] at s2 e2
    rw [List.take_length, ← hl, List.take_length] at s2
    exact ⟨s2, S.trans x1 x2, e2, g2⟩

theorem group_total (y pairs : List B) (j : List P) (i : ℕ) (h : St c n) (hn : n + 8 < 2 ^ 31) (hi : 2 * i < y.length)
    (hp : y.length / 2 ≤ pairs.length) (hj : y.length ≤ j.length) (hy : ∀ w ∈ y ++ pairs, Has c w) (hu : ∀ u ∈ j, Pub c u) :
    Gate.group G y pairs j i c ⦃ r c' => St c' (n + 8) ∧ Ext c c' ∧ Has c' r.1 ∧ Has c' r.2 ⦄ := by
  unfold Gate.group
  refine item_then hi (item_then (show 2 * i < j.length by omega) ?_)
  have ha := hy _ (List.mem_append_left _ (List.getElem_mem hi))
  have hu0 := hu _ (List.getElem_mem (show 2 * i < j.length by omega))
  dsimp only
  split
  · rename_i h1
    refine item_then h1 (item_then (show 2 * i + 1 < j.length by omega) ?_)
    have hb := hy _ (List.mem_append_left _ (List.getElem_mem h1))
    have hv := hu _ (List.getElem_mem (show 2 * i + 1 < j.length by omega))
    have hq := hy _ (List.mem_append_right _ (List.getElem_mem (show i < pairs.length by omega)))
    refine seq (S.and h (by omega) ha hv) fun low c1 ⟨s1, x1, g1⟩ => ?_
    refine seq (S.and s1 (by omega) (S.has x1 hb) (S.pub x1 hv)) fun high c2 ⟨s2, x2, g2⟩ => ?_
    have y2 := S.trans x1 x2
    refine item_then (show i < pairs.length by omega) ?_
    refine seq (S.xor s2 (by omega) (S.has y2 hq) (S.has x2 g1)) fun t c3 ⟨s3, x3, g3⟩ => ?_
    have y3 := S.trans y2 x3
    refine seq (S.and s3 (by omega) g3 (S.pub y3 hu0)) fun both c4 ⟨s4, x4, g4⟩ => ?_
    have y4 := S.trans y3 x4
    refine seq (S.flip s4 (by omega) (S.has y4 hb) (S.pub y4 hv)) fun flipped c5 ⟨s5, x5, g5⟩ => ?_
    have y5 := S.trans y4 x5
    refine seq (S.xor s5 (by omega) (S.has x5 g4) (S.has (S.trans x3 (S.trans x4 x5)) g2)) fun g c6 ⟨s6, x6, g6⟩ => ?_
    have y6 := S.trans y5 x6
    refine seq (S.and s6 (by omega) (S.has x6 g5) (S.pub y6 hu0)) fun other c7 ⟨s7, x7, g7⟩ => ?_
    refine seq (S.xor s7 (by omega) (S.has (S.trans x4 (S.trans x5 (S.trans x6 x7))) g3) g7) fun p c8 ⟨s8, x8, g8⟩ => ?_
    exact .ret ⟨s8, S.trans y6 (S.trans x7 x8), S.has (S.trans x7 x8) g6, g8⟩
  · refine seq (S.and h (by omega) ha hu0) fun g c1 ⟨s1, x1, g1⟩ => ?_
    refine seq (S.flip s1 (by omega) (S.has x1 ha) (S.pub x1 hu0)) fun p c2 ⟨s2, x2, g2⟩ => ?_
    exact .ret ⟨S.mono s2 (by omega), S.trans x1 x2, S.has x2 g1, g2⟩

theorem carry_total (y pairs : List B) (j : List P) (h : St c n) (hn : n + 4 * y.length * (M + 2) < 2 ^ 31) (h0 : y ≠ [])
    (hp : y.length / 2 ≤ pairs.length) (hj : y.length ≤ j.length) (hy : ∀ w ∈ y ++ pairs, Has c w) (hu : ∀ u ∈ j, Pub c u) :
    Gate.carry G y pairs j c ⦃ w c' => St c' (n + 4 * y.length * (M + 2)) ∧ Ext c c' ∧ Has c' w ⦄ := by
  have l0 := List.length_pos_iff.2 h0
  have le : ∀ k, k ≤ y.length → 4 * k * (M + 2) ≤ 4 * y.length * (M + 2) := fun k h => Nat.mul_le_mul_right _ (by omega)
  unfold Gate.carry
  refine item_then l0 ?_
  refine spec_mono (foldlM_spec _ _ (fun pre w c' => St c' (n + 4 * pre.length * (M + 2)) ∧ Ext c c' ∧ Has c' w) _ c
    ⟨S.mono h (by simp), S.refl _, hy _ (List.mem_append_left _ (List.getElem_mem l0))⟩ ?_) ?_
  · rintro pre i post out c1 e ⟨s1, x1, g1⟩
    have hi : i < (y.length + 1) / 2 := List.mem_range.1 (by simp [e])
    have hl : pre.length + 1 ≤ y.length := by have := congrArg List.length e; simp at this; omega
    have big := le _ hl
    have ew : 4 * (pre.length + 1) * (M + 2) = 4 * pre.length * (M + 2) + 8 + 4 * M := by ring
    rw [List.length_append, List.length_singleton]
    rw [ew] at big ⊢
    refine seq (group_total S y pairs j i s1 (by omega) (by omega) hp hj (fun w hw => S.has x1 (hy w hw)) fun u hx => S.pub x1 (hu u hx)) ?_
    rintro ⟨g, p⟩ c2 ⟨s2, x2, g2, g3⟩
    dsimp only at g2 g3 ⊢
    split
    · exact .ret ⟨S.mono s2 (by omega), S.trans x1 x2, g2⟩
    · refine spec_mono (S.keep (l := [(p, out)]) (e := some g) s2 (by simp; omega) (by simp) (by simp [g3, S.has x2 g1]) (by simp [g2])) ?_
      rintro ⟨w, c3⟩ ⟨s3, x3, g4⟩
      exact ⟨S.mono s3 (by simp; omega), S.trans x1 (S.trans x2 x3), g4⟩
  · rintro ⟨w, c1⟩ ⟨s1, x1, g1⟩
    have := le ((y.length + 1) / 2) (by omega)
    rw [List.length_range] at s1
    exact ⟨S.mono s1 (by omega), x1, g1⟩

end Refine.NunatakCores.Proof
