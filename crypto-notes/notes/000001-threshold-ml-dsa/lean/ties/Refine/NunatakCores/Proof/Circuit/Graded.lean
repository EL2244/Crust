import Refine.NunatakCores.Proof.Circuit.Total
/-! # The scripts of the circuits on gates that count rounds -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
variable {C B P : Type}

/-- Steady gates on wires that stand by round t. A kept product stands one round later, up to the round cap. -/
structure Graded (G : circuit.Gates C B P) (St : C → ℕ → Prop) (Ext : C → C → Prop) (Has : ℕ → C → B → Prop)
    (Pub : ℕ → C → P → Prop) (M cap : ℕ) : Prop extends Counted St Ext where
  up : ∀ {t u c a}, t ≤ u → Has t c a → Has u c a
  upPub : ∀ {t u c a}, t ≤ u → Pub t c a → Pub u c a
  has : ∀ {t c c' a}, Ext c c' → Has t c a → Has t c' a
  pub : ∀ {t c c' a}, Ext c c' → Pub t c a → Pub t c' a
  ready : ∀ {t c n a}, St c n → Has t c a → Gate.ready G a c ⦃ _r c' => c' = c ⦄
  xor : ∀ {t c n a b}, St c n → n + 1 < 2 ^ 31 → Has t c a → Has t c b → Gate.xor G a b c ⦃ w c' => St c' (n + 1) ∧ Ext c c' ∧ Has t c' w ⦄
  not : ∀ {t c n a}, St c n → n + 1 < 2 ^ 31 → Has t c a → Gate.not G a c ⦃ w c' => St c' (n + 1) ∧ Ext c c' ∧ Has t c' w ⦄
  and : ∀ {t c n a p}, St c n → n + 1 < 2 ^ 31 → Has t c a → Pub t c p → Gate.and G a p c ⦃ w c' => St c' (n + 1) ∧ Ext c c' ∧ Has t c' w ⦄
  flip : ∀ {t c n a p}, St c n → n + 1 < 2 ^ 31 → Has t c a → Pub t c p → Gate.flip G a p c ⦃ w c' => St c' (n + 1) ∧ Ext c c' ∧ Has t c' w ⦄
  keep : ∀ {t c n l e}, t < cap → St c n → n + (l.length + 3) * M < 2 ^ 31 → l ≠ [] → (∀ x ∈ l, Has t c x.1 ∧ Has t c x.2) →
    (∀ a ∈ e, Has t c a) → Gate.keep G l e c ⦃ w c' => St c' (n + (l.length + 3) * M) ∧ Ext c c' ∧ Has (t + 1) c' w ⦄

/-- The same gates with a keep that hands back a factor. They serve for the scripts that keep nothing. -/
def plain (G : circuit.Gates C B P) : circuit.Gates C B P :=
  { G with keep := fun c l _ => match l.val with | x :: _ => ok (x.1, c) | [] => fail .panic }

variable {G : circuit.Gates C B P} {St Ext Has Pub M cap} (S : Graded G St Ext Has Pub M cap) {c : C} {n t : ℕ}
include S

theorem Graded.steady (t : ℕ) : Steady (plain G) St Ext (Has t) (Pub t) 1 := by
  refine ⟨S.toCounted, S.has, S.pub, S.ready, S.xor, S.not, S.and, S.flip, fun {c n l e} h hn h0 hl _ => ?_⟩
  obtain ⟨x, l, rfl⟩ := List.exists_cons_of_ne_nil h0
  have v : (Batch.Build.vec (x :: l)).val = x :: l := vec_val (by omega)
  simp only [Gate.keep, plain, v]
  exact .ret ⟨S.mono h (by omega), S.refl _, (hl x (by simp)).1⟩
theorem first_graded (column : List B) (h : St c n) (h0 : column ≠ []) (hc : ∀ w ∈ column, Has t c w) :
    Gate.first G column c ⦃ r c' => c' = c ∧ Has t c r.1 ∧ r.2.length + 1 = column.length ∧ ∀ w ∈ r.2, Has t c w ⦄ :=
  first_total (S.steady t) column h h0 hc
theorem total_graded (column : List B) (h : St c n) (hn : n + column.length < 2 ^ 31) (h0 : column ≠ []) (hc : ∀ w ∈ column, Has t c w) :
    Gate.total G column c ⦃ r c' => St c' (n + column.length) ∧ Ext c c' ∧ Has t c' r.1 ∧ r.2.length + 1 = column.length ∧
      ∀ x ∈ r.2, Has t c' x.1 ∧ Has t c' x.2 ⦄ := total_total (S.steady t) column h hn h0 hc
theorem columns_graded (words : List (List B)) (terms : List ℤ) (d : ℕ) (h : St c n) (hn : n + d * terms.length < 2 ^ 31) (h0 : words ≠ [])
    (hw : ∀ l ∈ words, l.length = d ∧ ∀ w ∈ l, Has t c w) (ht : ∀ t ∈ terms, t.natAbs < words.length) :
    Gate.columns G words terms c ⦃ all c' => St c' (n + d * terms.length) ∧ Ext c c' ∧ all.length = d ∧
      ∀ l ∈ all, l.length = terms.length ∧ ∀ w ∈ l, Has t c' w ⦄ := columns_total (S.steady t) words terms d h hn h0 hw ht
theorem group_graded (y pairs : List B) (j : List P) (i : ℕ) (h : St c n) (hn : n + 8 < 2 ^ 31) (hi : 2 * i < y.length)
    (hp : y.length / 2 ≤ pairs.length) (hj : y.length ≤ j.length) (hy : ∀ w ∈ y ++ pairs, Has t c w) (hu : ∀ u ∈ j, Pub t c u) :
    Gate.group G y pairs j i c ⦃ r c' => St c' (n + 8) ∧ Ext c c' ∧ Has t c' r.1 ∧ Has t c' r.2 ⦄ :=
  group_total (S.steady t) y pairs j i h hn hi hp hj hy hu

theorem shrink_graded (ht' : t < cap) (k : ℕ) : ∀ (column next : List B) {c n}, St c n → n + column.length / 2 * (4 * M + 3) < 2 ^ 31 → column ≠ [] →
    column.length ≤ k + 1 → (∀ w ∈ column, Has t c w) → (∀ w ∈ next, Has (t + 1) c w) →
    Gate.shrink G k column next c ⦃ r c' => St c' (n + column.length / 2 * (4 * M + 3)) ∧ Ext c c' ∧ r.1.length = 1 ∧
      next.length ≤ r.2.length ∧ r.2.length ≤ next.length + column.length / 2 ∧ (∀ w ∈ r.1, Has t c' w) ∧ ∀ w ∈ r.2, Has (t + 1) c' w ⦄ := by
  induction k with
  | zero =>
    intro column next c n h hn h0 hk hc hx
    have := List.length_pos_iff.2 h0
    exact .ret ⟨S.mono h (by omega), S.refl _, by show column.length = 1; omega, le_rfl, by show next.length ≤ _; omega, hc, hx⟩
  | succ k ih =>
    intro column next c n h hn h0 hk hc hx
    have := List.length_pos_iff.2 h0
    unfold Gate.shrink
    split
    · exact .ret ⟨S.mono h (by omega), S.refl _, by show column.length = 1; omega, le_rfl, by show next.length ≤ _; omega, hc, hx⟩
    obtain ⟨u, ht⟩ : ∃ u, column.length / 2 = u + 1 := ⟨column.length / 2 - 1, by omega⟩
    rw [ht, Nat.add_mul] at hn ⊢
    refine seq (first_graded S column h h0 hc) ?_
    rintro ⟨x, l1⟩ _ ⟨rfl, hx1, e1, h1⟩
    dsimp only at hx1 e1 h1 ⊢
    refine seq (first_graded S l1 h (List.ne_nil_of_length_pos (by omega)) h1) ?_
    rintro ⟨y, l2⟩ _ ⟨rfl, hy, e2, h2⟩
    dsimp only at hy e2 h2 ⊢
    split
    · rename_i he
      obtain rfl := List.isEmpty_iff.1 he
      simp only [List.length_nil] at e2
      refine seq (S.keep (l := [(x, y)]) ht' h (by simp; omega) (by simp) (by simp [hx1, hy]) (by simp)) ?_
      rintro carry c1 ⟨s1, x1, g1⟩
      refine seq (S.xor s1 (by simp; omega) (S.has x1 hx1) (S.has x1 hy)) ?_
      rintro sum c2 ⟨s2, x2, g2⟩
      refine spec_mono (ih [sum] (next ++ [carry]) s2 (by simp; omega) (by simp) (by simp) (by simpa using g2) ?_) ?_
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact S.has (S.trans x1 x2) (hx w hw)
        · obtain rfl := List.mem_singleton.1 hw; exact S.has x2 g1
      · rintro ⟨r, c3⟩ ⟨a1, a2, a3, a4, a5, a6⟩
        simp only [List.length_append, List.length_cons, List.length_nil] at a1 a4 a5
        exact ⟨S.mono a1 (by omega), S.trans (S.trans x1 x2) a2, a3, by omega, by omega, a6⟩
    · rename_i he
      refine seq (first_graded S l2 h (by simpa using he) h2) ?_
      rintro ⟨z, l3⟩ _ ⟨rfl, hz, e3, h3⟩
      dsimp only at hz e3 h3 ⊢
      refine seq (S.xor h (by omega) hx1 hz) ?_
      rintro left c1 ⟨s1, x1, g1⟩
      refine seq (S.xor s1 (by omega) (S.has x1 hy) (S.has x1 hz)) ?_
      rintro right c2 ⟨s2, x2, g2⟩
      have x12 := S.trans x1 x2
      refine seq (S.keep (l := [(left, right)]) (e := some z) ht' s2 (by simp; omega) (by simp) (by simp [g2, S.has x2 g1])
        (by simp [S.has x12 hz])) ?_
      rintro carry c3 ⟨s3, x3, g3⟩
      have x13 := S.trans x12 x3
      refine seq (S.xor s3 (by simp; omega) (S.has (S.trans x2 x3) g1) (S.has x13 hy)) ?_
      rintro sum c4 ⟨s4, x4, g4⟩
      have x14 := S.trans x13 x4
      have el : (l3 ++ [sum]).length / 2 = u := by simp; omega
      refine spec_mono (ih (l3 ++ [sum]) (next ++ [carry]) s4 (by rw [el]; simp; omega) (by simp) (by simp; omega) ?_ ?_) ?_
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact S.has x14 (h3 w hw)
        · obtain rfl := List.mem_singleton.1 hw; exact g4
      · intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact S.has x14 (hx w hw)
        · obtain rfl := List.mem_singleton.1 hw; exact S.has x4 g3
      · rintro ⟨r, c5⟩ ⟨a1, a2, a3, a4, a5, a6⟩
        rw [el] at a1 a5
        simp only [List.length_append, List.length_cons, List.length_nil] at a1 a4 a5
        exact ⟨S.mono a1 (by omega), S.trans x14 a2, a3, by omega, by omega, a6⟩

theorem addFrom_graded (rest : List (List B)) : ∀ (column : List B) {t c n}, t + rest.length ≤ cap → St c n →
    n + 5 * (column.length + weight rest) * (M + 1) < 2 ^ 31 → rest ≠ [] → column ≠ [] → (∀ w ∈ column, Has t c w) →
    (∀ l ∈ rest, l ≠ [] ∧ ∀ w ∈ l, Has t c w) →
    Gate.addFrom G column rest c ⦃ out c' => St c' (n + 5 * (column.length + weight rest) * (M + 1)) ∧ Ext c c' ∧
      out.length = rest.length + 1 ∧ ∀ w ∈ out, Has (t + rest.length) c' w ⦄ := by
  induction rest with
  | nil => intro _ _ _ _ _ _ _ h; exact absurd rfl h
  | cons next rest ih =>
    intro column t c n cp h hn _ h0 hc hr
    have cp' : t < cap := by simp at cp; omega
    have ha := List.length_pos_iff.2 h0
    have hb := List.length_pos_iff.2 (hr next (by simp)).1
    have hw : weight (next :: rest) = next.length + weight rest := by simp [weight]
    rw [hw] at hn ⊢
    cases rest with
    | nil =>
      have big : column.length + (column.length + 2) * M + (next.length + 1) ≤ 5 * (column.length + (next.length + weight ([] : List (List B)))) * (M + 1) := by
        simp only [weight, List.map_nil, List.sum_nil]; nlinarith
      unfold Gate.addFrom
      refine seq (total_graded S column h (by omega) h0 hc) ?_
      rintro ⟨digit, products⟩ c1 ⟨s1, x1, g1, e1, g2⟩
      dsimp only at g1 e1 g2 ⊢
      have last : ∀ (l : List B) d, St d (n + column.length + (column.length + 2) * M) → Ext c1 d → l ≠ [] → l.length ≤ next.length + 1 →
          (∀ w ∈ l, Has (t + 1) d w) → (do pure [digit, (← Gate.total G l).1] : Script C (List B)) d ⦃ out c' =>
            St c' (n + 5 * (column.length + (next.length + weight ([] : List (List B)))) * (M + 1)) ∧ Ext c c' ∧
              out.length = [next].length + 1 ∧ ∀ w ∈ out, Has (t + [next].length) c' w ⦄ := by
        intro l d s2 x2 l0 hl g3
        refine seq (total_graded S l s2 (by omega) l0 g3) ?_
        rintro r c3 ⟨s3, x3, g4, -⟩
        exact .ret ⟨S.mono s3 (by omega), S.trans x1 (S.trans x2 x3), rfl, by simp [g4, S.up (Nat.le_succ t) (S.has (S.trans x2 x3) g1)]⟩
      split
      · rw [pure_bind]
        exact last next c1 (S.mono s1 (by omega)) (S.refl _) (hr next (by simp)).1 (by omega) fun w hw => S.up (Nat.le_succ t) (S.has x1 ((hr next (by simp)).2 w hw))
      · rename_i he
        have e2 : products.length + 3 = column.length + 2 := by omega
        refine seq (S.keep (e := none) cp' s1 (by rw [e2]; omega) (by simpa using he) g2 (by simp)) ?_
        rintro carry c2 ⟨s2, x2, g3⟩
        rw [pure_bind]
        refine last _ c2 (e2 ▸ s2) x2 (by simp) (by simp) fun w hw => ?_
        rcases List.mem_append.1 hw with hw | hw
        · exact S.up (Nat.le_succ t) (S.has (S.trans x1 x2) ((hr next (by simp)).2 w hw))
        · obtain rfl := List.mem_singleton.1 hw; exact g3
    | cons more rest =>
      unfold Gate.addFrom
      obtain ⟨u, ht⟩ : ∃ u, column.length / 2 = u := ⟨_, rfl⟩
      have big : u * (4 * M + 3) + 5 * (next.length + u + weight (more :: rest)) * (M + 1) ≤
          5 * (column.length + (next.length + weight (more :: rest))) * (M + 1) := by
        have : 2 * u ≤ column.length := by omega
        nlinarith [Nat.mul_le_mul_right (M + 1) this]
      refine seq (shrink_graded S cp' _ column next h (by rw [ht]; omega) h0 (by omega) hc
        fun w hw => S.up (Nat.le_succ t) ((hr next (by simp)).2 w hw)) ?_
      rintro ⟨l1, l2⟩ c1 ⟨s1, x1, e1, e2, e3, g1, g2⟩
      dsimp only at e1 e2 e3 g1 g2 ⊢
      rw [ht] at s1 e3
      refine item_then (by omega) ?_
      have sm : 5 * (l2.length + weight (more :: rest)) * (M + 1) ≤ 5 * (next.length + u + weight (more :: rest)) * (M + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      refine seq (ih l2 (t := t + 1) (by simp at cp ⊢; omega) s1 (by omega) (by simp) (List.ne_nil_of_length_pos (by omega)) g2
        fun l hl => ⟨(hr l (by simp [hl])).1, fun w hw => S.up (Nat.le_succ t) (S.has x1 ((hr l (List.mem_cons_of_mem _ hl)).2 w hw))⟩) ?_
      rintro out c2 ⟨s2, x2, e4, g3⟩
      refine .ret ⟨S.mono s2 (by omega), S.trans x1 x2, by simp [e4], fun w hw => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact S.up (Nat.le_add_right ..) (S.has x2 (g1 _ (List.getElem_mem _)))
      · exact S.up (by simp; omega) (g3 w hw)

theorem add_graded (columns : List (List B)) (h : St c n) (hn : n + 5 * weight columns * (M + 1) < 2 ^ 31) (h2 : 2 ≤ columns.length)
    (ht : t + columns.length ≤ cap) (hc : ∀ l ∈ columns, l ≠ [] ∧ ∀ w ∈ l, Has t c w) :
    Gate.add G columns c ⦃ out c' => St c' (n + 5 * weight columns * (M + 1)) ∧ Ext c c' ∧ out.length = columns.length ∧
      ∀ w ∈ out, Has (t + columns.length) c' w ⦄ := by
  cases columns with
  | nil => simp at h2
  | cons a rest =>
    have hw : weight (a :: rest) = a.length + weight rest := by simp [weight]
    rw [hw] at hn ⊢
    refine spec_mono (addFrom_graded S rest a (by simp at ht; omega) h hn (List.ne_nil_of_length_pos (by simp at h2; omega)) (hc a (by simp)).1
      (hc a (by simp)).2 fun l hl => hc l (List.mem_cons_of_mem _ hl)) fun ⟨_, _⟩ u => ⟨u.1, u.2.1, u.2.2.1, fun w hw => S.up (by simp) (u.2.2.2 w hw)⟩

/-- One addition with further bits in its last columns. -/
theorem line_graded (words : List (List B)) (terms : List ℤ) (further : List (List B)) (d : ℕ) (h : St c n)
    (hn : n + 6 * (terms.length * d + weight further) * (M + 1) < 2 ^ 31) (h2 : 2 ≤ d) (cp : t + d ≤ cap) (h0 : words ≠ [])
    (hw : ∀ l ∈ words, l.length = d ∧ ∀ w ∈ l, Has t c w) (ht : terms ≠ [] ∧ ∀ t ∈ terms, t.natAbs < words.length)
    (hm : further.length ≤ d ∧ ∀ l ∈ further, ∀ w ∈ l, Has t c w) {β : Type} (x : Script C β) (f : β → List (List B))
    (hx : ∀ c, x c ⦃ b d => d = c ∧ f b = further ⦄) :
    (do let all ← Gate.columns G words terms
        let b ← x
        Gate.add G (all.take (all.length - (f b).length) ++ List.zipWith (· ++ ·) (all.drop (all.length - (f b).length)) (f b)) : Script C (List B)) c
      ⦃ out c' => St c' (n + 6 * (terms.length * d + weight further) * (M + 1)) ∧ Ext c c' ∧ out.length = d ∧ ∀ w ∈ out, Has (t + d) c' w ⦄ := by
  have big : d * terms.length + 5 * (d * terms.length + weight further) * (M + 1) ≤ 6 * (terms.length * d + weight further) * (M + 1) := by
    nlinarith [Nat.zero_le (d * terms.length * M), Nat.zero_le (weight further * M)]
  refine seq (columns_graded S words terms d h (by omega) h0 hw ht.2) ?_
  rintro all c1 ⟨s1, x1, e1, g1⟩
  refine seq (hx c1) ?_
  rintro b _ ⟨rfl, eb⟩
  rw [eb]
  have el : (all.drop (all.length - further.length)).length = further.length := by simp; omega
  have ew : weight (all.take (all.length - further.length) ++ List.zipWith (· ++ ·) (all.drop (all.length - further.length)) further) =
      d * terms.length + weight further := by
    rw [weight_append, weight_zip _ _ el, ← Nat.add_assoc, ← weight_append, List.take_append_drop, weight_const fun x hx => (g1 x hx).1, e1]
  have tl := List.length_pos_iff.2 ht.1
  have ed : (all.take (all.length - further.length) ++ List.zipWith (· ++ ·) (all.drop (all.length - further.length)) further).length = d := by
    simp; omega
  refine spec_mono (add_graded S (t := t) _ s1 (by rw [ew]; omega) (by omega) (by omega) fun l hl => ?_) ?_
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
    exact ⟨S.mono s2 (by omega), S.trans x1 x2, e2.trans ed, ed ▸ g2⟩

theorem lines_graded (a : Adds) (words : List (List B)) (more : List (List (List B))) (d : ℕ) (h : St c n)
    (hn : n + 6 * ((weight a.inner + weight a.lines) * d + (more.map weight).sum) * (M + 1) < 2 ^ 31) (h2 : 2 ≤ d) (ha : NamesEarlier a words.length)
    (ht : t + (a.inner.length + 1) * d ≤ cap)
    (h0 : words ≠ []) (hw : ∀ l ∈ words, l.length = d ∧ ∀ w ∈ l, Has t c w) (hl : more.length = a.lines.length)
    (hm : ∀ m ∈ more, m.length ≤ d ∧ ∀ l ∈ m, ∀ w ∈ l, Has t c w) :
    Gate.lines G a words more c ⦃ out c' => St c' (n + 6 * ((weight a.inner + weight a.lines) * d + (more.map weight).sum) * (M + 1)) ∧
      Ext c c' ∧ out.length = a.lines.length ∧ ∀ l ∈ out, l.length = d ∧ ∀ w ∈ l, Has (t + (a.inner.length + 1) * d) c' w ⦄ := by
  have mono : ∀ {x y : ℕ}, x ≤ y → 6 * x * (M + 1) ≤ 6 * y * (M + 1) := fun h => Nat.mul_le_mul_right _ (by omega)
  have add : ∀ x y : ℕ, 6 * (x + y) * (M + 1) = 6 * x * (M + 1) + 6 * y * (M + 1) := fun _ _ => by ring
  unfold Gate.lines
  refine seq (foldlM_spec a.inner _ (fun pre ws c' => St c' (n + 6 * (weight pre * d) * (M + 1)) ∧ Ext c c' ∧
    ws.length = words.length + pre.length ∧ ∀ l ∈ ws, l.length = d ∧ ∀ w ∈ l, Has (t + pre.length * d) c' w) words c
    ⟨S.mono h (by omega), S.refl _, rfl, by simpa using hw⟩ ?_) ?_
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
    have pl : (pre.length + 1) * d ≤ (a.inner.length + 1) * d := Nat.mul_le_mul_right _ (by rw [e]; simp)
    have el : t + (pre ++ [x]).length * d = t + pre.length * d + d := by simp [Nat.add_mul, Nat.add_assoc]
    have key := line_graded S ws x [] d s1 (by omega) h2 (by rw [Nat.add_mul] at pl; omega) l0 g1 hx (by simp) (pure ()) (fun _ => []) fun _ => .ret ⟨rfl, rfl⟩
    simp only [pure_bind, List.length_nil, Nat.sub_zero, List.take_length, List.zipWith_nil_right, List.append_nil] at key
    rw [← bind_assoc]
    refine seq key ?_
    rintro out c2 ⟨s2, x2, e2, g2⟩
    refine .ret ⟨by rw [ew, add]; exact S.mono s2 (by omega), S.trans x1 x2, by simp [e1, Nat.add_assoc], fun l hl => ?_⟩
    rw [el]
    rcases List.mem_append.1 hl with hl | hl
    · exact ⟨(g1 l hl).1, fun w hw => S.up (Nat.le_add_right ..) (S.has x2 ((g1 l hl).2 w hw))⟩
    · obtain rfl := List.mem_singleton.1 hl; exact ⟨e2, g2⟩
  rintro ws c1 ⟨s1, x1, e1, g1⟩
  have l0 : ws ≠ [] := List.ne_nil_of_length_pos (by have := List.length_pos_iff.2 h0; omega)
  refine spec_mono (mapM_spec a.lines.zipIdx _ (fun pre out c' => St c' (n + 6 * ((weight a.inner + weight (a.lines.take pre.length)) * d +
    ((more.take pre.length).map weight).sum) * (M + 1)) ∧ Ext c1 c' ∧ out.length = pre.length ∧
      ∀ l ∈ out, l.length = d ∧ ∀ w ∈ l, Has (t + a.inner.length * d + d) c' w) c1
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
    refine spec_mono (line_graded S ws _ more[pre.length] d s2 (by omega) h2 (by rw [Nat.add_mul] at ht; omega) l0 (fun l hl => ⟨(g1 l hl).1, fun w hw => S.has x2 ((g1 l hl).2 w hw)⟩)
      hx ⟨hy.1, fun l hl w hw => S.up (Nat.le_add_right ..) (S.has x02 (hy.2 l hl w hw))⟩ (item more pre.length) id
      fun c => spec_mono (item_spec c hi') fun _ y => ⟨y.2, y.1⟩) ?_
    rintro ⟨r, c3⟩ ⟨s3, x3, e3, g3⟩
    refine ⟨by rw [List.length_append, List.length_singleton, ew, add]; exact S.mono s3 (by omega), S.trans x2 x3, by simp [e2], fun l hl => ?_⟩
    rcases List.mem_append.1 hl with hl | hl
    · exact ⟨(g2 l hl).1, fun w hw => S.has x3 ((g2 l hl).2 w hw)⟩
    · obtain rfl := List.mem_singleton.1 hl; exact ⟨e3, g3⟩
  · rintro ⟨out, c2⟩ ⟨s2, x2, e2, g2⟩
    rw [List.length_zipIdx] at s2 e2
    rw [List.take_length, ← hl, List.take_length] at s2
    exact ⟨s2, S.trans x1 x2, e2, by rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc]; exact g2⟩

/-- A carry on three or more bits keeps a product. -/
theorem carry_half (L : C → Prop)
    (keep : ∀ {t c n a b e}, t < cap → St c n → n + 4 * M < 2 ^ 31 → Has t c a → Has t c b → Has t c e → Gate.keep G [(a, b)] (some e) c ⦃ _w c' => L c' ⦄)
    (y pairs : List B) (j : List P) (h : St c n) (hn : n + 4 * y.length * (M + 2) < 2 ^ 31) (h0 : 3 ≤ y.length) (ht : t + (y.length + 1) / 2 ≤ cap)
    (hp : y.length / 2 ≤ pairs.length) (hj : y.length ≤ j.length) (hy : ∀ w ∈ y ++ pairs, Has t c w) (hu : ∀ u ∈ j, Pub t c u) :
    Gate.carry G y pairs j c ⦃ w c' => St c' (n + 4 * y.length * (M + 2)) ∧ Ext c c' ∧ Has (t + (y.length + 1) / 2) c' w ∧ L c' ⦄ := by
  have le : ∀ k, k ≤ y.length → 4 * k * (M + 2) ≤ 4 * y.length * (M + 2) := fun k h => Nat.mul_le_mul_right _ (by omega)
  unfold Gate.carry
  refine item_then (show 0 < y.length by omega) ?_
  refine spec_mono (foldlM_spec _ _ (fun pre w c' => St c' (n + 4 * pre.length * (M + 2)) ∧ Ext c c' ∧ Has (t + pre.length) c' w ∧ (2 ≤ pre.length → L c')) _ c
    ⟨S.mono h (by simp), S.refl _, hy _ (List.mem_append_left _ (List.getElem_mem _)), by simp⟩ ?_) ?_
  · rintro pre i post out c1 e ⟨s1, x1, g1, -⟩
    have hi : i < (y.length + 1) / 2 := List.mem_range.1 (by simp [e])
    have hl' : pre.length + 1 ≤ (y.length + 1) / 2 := by have := congrArg List.length e; simp at this; omega
    have hl : pre.length + 1 ≤ y.length := by have := congrArg List.length e; simp at this; omega
    have ei : i = pre.length := by
      have := congrArg (·[pre.length]?) e
      have l := congrArg List.length e
      simp at this l
      rw [List.getElem?_range (by omega)] at this; exact (Option.some.inj this).symm
    have big := le _ hl
    have ew : 4 * (pre.length + 1) * (M + 2) = 4 * pre.length * (M + 2) + 8 + 4 * M := by ring
    rw [List.length_append, List.length_singleton]
    rw [ew] at big ⊢
    refine seq (group_graded S (t := t + pre.length) y pairs j i s1 (by omega) (by omega) hp hj
      (fun w hw => S.up (Nat.le_add_right ..) (S.has x1 (hy w hw))) fun u hx => S.upPub (Nat.le_add_right ..) (S.pub x1 (hu u hx))) ?_
    rintro ⟨g, p⟩ c2 ⟨s2, x2, g2, g3⟩
    dsimp only at g2 g3 ⊢
    split
    · exact .ret ⟨S.mono s2 (by omega), S.trans x1 x2, S.up (by omega) g2, by omega⟩
    · obtain ⟨⟨w, c3⟩, e3, s3, x3, g4⟩ := spec_imp_exists
        (S.keep (l := [(p, out)]) (e := some g) (show t + pre.length < cap by omega) s2 (by simp; omega) (by simp) (by simp [g3, S.has x2 g1]) (by simp [g2]))
      obtain ⟨_, e4, l4⟩ := spec_imp_exists (keep (show t + pre.length < cap by omega) s2 (by omega) g3 (S.has x2 g1) g2)
      obtain rfl := Result.ok_injective (e3.symm.trans e4)
      exact spec_of_eq e3 ⟨S.mono s3 (by simp; omega), S.trans x1 (S.trans x2 x3), g4, fun _ => l4⟩
  · rintro ⟨w, c1⟩ ⟨s1, x1, g1, l1⟩
    have := le ((y.length + 1) / 2) (by omega)
    rw [List.length_range] at s1 l1 g1
    exact ⟨S.mono s1 (by omega), x1, S.up (by omega) g1, l1 (by omega)⟩
theorem carry_graded (L : C → Prop)
    (keep : ∀ {t c n a b e}, t < cap → St c n → n + 4 * M < 2 ^ 31 → Has t c a → Has t c b → Has t c e → Gate.keep G [(a, b)] (some e) c ⦃ _w c' => L c' ⦄)
    (y pairs : List B) (j : List P) (h : St c n) (hn : n + 4 * y.length * (M + 2) < 2 ^ 31) (h0 : 3 ≤ y.length) (ht : t + y.length ≤ cap)
    (hp : y.length / 2 ≤ pairs.length) (hj : y.length ≤ j.length) (hy : ∀ w ∈ y ++ pairs, Has t c w) (hu : ∀ u ∈ j, Pub t c u) :
    Gate.carry G y pairs j c ⦃ w c' => St c' (n + 4 * y.length * (M + 2)) ∧ Ext c c' ∧ Has (t + y.length) c' w ∧ L c' ⦄ :=
  spec_mono (carry_half S L keep y pairs j h hn h0 (by omega) hp hj hy hu) fun ⟨_, _⟩ u => ⟨u.1, u.2.1, S.up (by omega) u.2.2.1, u.2.2.2⟩

end Refine.NunatakCores.Proof
