import Refine.NunatakCores.Proof.Circuit.Base
/-! # The scripts of the circuits return on steady gates -/
noncomputable section
namespace Refine.NunatakCores.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust nunatak_cores Refine.SeedEngine Classical
variable {C B P α β : Type}

theorem seq {x : Script C α} {f : α → Script C β} {c : C} {R : α → C → Prop} {Q : β × C → Prop} (h : x c ⦃ a d => R a d ⦄)
    (k : ∀ a d, R a d → f a d ⦃ r => Q r ⦄) : (x >>= f) c ⦃ r => Q r ⦄ := spec_bind h fun ⟨a, d⟩ h' => k a d h'
theorem item_spec {l : List α} {i : ℕ} (c : C) (h : i < l.length) : item l i c ⦃ x d => x = l[i] ∧ d = c ⦄ :=
  spec_of_eq (item_eq c h) ⟨rfl, rfl⟩
theorem item_then {l : List α} {i : ℕ} {f : α → Script C β} {c : C} {Q : β × C → Prop} (h : i < l.length) (k : f l[i] c ⦃ r => Q r ⦄) :
    (item l i >>= f) c ⦃ r => Q r ⦄ := seq (item_spec c h) fun _ _ ⟨a, b⟩ => a ▸ b ▸ k

variable {G : circuit.Gates C B P} {St Ext Has Pub M} (S : Steady G St Ext Has Pub M) {c : C} {n : ℕ}
include S

theorem first_total (column : List B) (h : St c n) (h0 : column ≠ []) (hc : ∀ w ∈ column, Has c w) :
    Gate.first G column c ⦃ r c' => c' = c ∧ Has c r.1 ∧ r.2.length + 1 = column.length ∧ ∀ w ∈ r.2, Has c w ⦄ := by
  unfold Gate.first
  refine seq (mapM_spec column _ (fun pre out d => d = c ∧ out.length = pre.length) c ⟨rfl, rfl⟩ ?_) ?_
  · rintro pre a post out _ e ⟨rfl, hl⟩
    exact spec_mono (S.ready h (hc a (by simp [e]))) fun ⟨r, d⟩ e' => ⟨e', by simp [hl]⟩
  rintro rounds _ ⟨rfl, hl⟩
  have hi : rounds.idxOf (rounds.min?.getD 0) < column.length := by
    rw [← hl, List.idxOf_lt_length_iff]
    cases e : rounds.min? with
    | none => rw [List.min?_eq_none_iff] at e; subst e; exact absurd (List.length_eq_zero_iff.1 hl.symm) h0
    | some m => exact List.min?_mem e
  refine seq (item_spec _ hi) ?_
  rintro _ _ ⟨rfl, rfl⟩
  exact .ret ⟨rfl, hc _ (List.getElem_mem _), by rw [List.length_eraseIdx_of_lt hi]; omega, fun w hw => hc w (List.mem_of_mem_eraseIdx hw)⟩

theorem shrink_total (k : ℕ) : ∀ (column next : List B) {c n}, St c n → n + column.length / 2 * (4 * M + 3) < 2 ^ 31 → column ≠ [] →
    column.length ≤ k + 1 → (∀ w ∈ column, Has c w) → (∀ w ∈ next, Has c w) →
    Gate.shrink G k column next c ⦃ r c' => St c' (n + column.length / 2 * (4 * M + 3)) ∧ Ext c c' ∧ r.1.length = 1 ∧
      next.length ≤ r.2.length ∧ r.2.length ≤ next.length + column.length / 2 ∧ (∀ w ∈ r.1, Has c' w) ∧ ∀ w ∈ r.2, Has c' w ⦄ := by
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
    obtain ⟨t, ht⟩ : ∃ t, column.length / 2 = t + 1 := ⟨column.length / 2 - 1, by omega⟩
    rw [ht, Nat.add_mul] at hn ⊢
    refine seq (first_total S column h h0 hc) ?_
    rintro ⟨x, l1⟩ _ ⟨rfl, hx1, e1, h1⟩
    dsimp only at hx1 e1 h1 ⊢
    refine seq (first_total S l1 h (List.ne_nil_of_length_pos (by omega)) h1) ?_
    rintro ⟨y, l2⟩ _ ⟨rfl, hy, e2, h2⟩
    dsimp only at hy e2 h2 ⊢
    split
    · rename_i he
      obtain rfl := List.isEmpty_iff.1 he
      simp only [List.length_nil] at e2
      refine seq (S.keep (l := [(x, y)]) h (by simp; omega) (by simp) (by simp [hx1, hy]) (by simp)) ?_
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
      refine seq (first_total S l2 h (by simpa using he) h2) ?_
      rintro ⟨z, l3⟩ _ ⟨rfl, hz, e3, h3⟩
      dsimp only at hz e3 h3 ⊢
      refine seq (S.xor h (by omega) hx1 hz) ?_
      rintro left c1 ⟨s1, x1, g1⟩
      refine seq (S.xor s1 (by omega) (S.has x1 hy) (S.has x1 hz)) ?_
      rintro right c2 ⟨s2, x2, g2⟩
      have x12 := S.trans x1 x2
      refine seq (S.keep (l := [(left, right)]) (e := some z) s2 (by simp; omega) (by simp) (by simp [g2, S.has x2 g1])
        (by simp [S.has x12 hz])) ?_
      rintro carry c3 ⟨s3, x3, g3⟩
      have x13 := S.trans x12 x3
      refine seq (S.xor s3 (by simp; omega) (S.has (S.trans x2 x3) g1) (S.has x13 hy)) ?_
      rintro sum c4 ⟨s4, x4, g4⟩
      have x14 := S.trans x13 x4
      have el : (l3 ++ [sum]).length / 2 = t := by simp; omega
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

theorem total_total (column : List B) (h : St c n) (hn : n + column.length < 2 ^ 31) (h0 : column ≠ []) (hc : ∀ w ∈ column, Has c w) :
    Gate.total G column c ⦃ r c' => St c' (n + column.length) ∧ Ext c c' ∧ Has c' r.1 ∧ r.2.length + 1 = column.length ∧
      ∀ x ∈ r.2, Has c' x.1 ∧ Has c' x.2 ⦄ := by
  obtain ⟨a, l, rfl⟩ := List.exists_cons_of_ne_nil h0
  unfold Gate.total
  refine item_then (by simp) ?_
  refine spec_mono (foldlM_spec l _ (fun pre (s : B × List (B × B)) d => St d (n + pre.length) ∧ Ext c d ∧ Has d s.1 ∧ s.2.length = pre.length ∧
    ∀ x ∈ s.2, Has d x.1 ∧ Has d x.2) _ c ⟨h, S.refl _, hc _ (by simp), rfl, by simp⟩ ?_) ?_
  · rintro pre x post s d e ⟨s1, x1, g1, e1, g2⟩
    have hx := S.has x1 (hc x (by simp [e]))
    refine seq (S.xor s1 (by simp [e] at hn; omega) g1 hx) ?_
    rintro w d' ⟨s2, x2, g3⟩
    refine .ret ⟨by simpa [Nat.add_assoc] using s2, S.trans x1 x2, g3, by simp [e1], fun y hy => ?_⟩
    rcases List.mem_append.1 hy with hy | hy
    · exact ⟨S.has x2 (g2 y hy).1, S.has x2 (g2 y hy).2⟩
    · obtain rfl := List.mem_singleton.1 hy; exact ⟨S.has x2 hx, S.has x2 g1⟩
  · rintro ⟨r, d⟩ ⟨a1, a2, a3, a4, a5⟩
    exact ⟨S.mono a1 (by simp), a2, a3, by simpa using a4, a5⟩

theorem addFrom_total (rest : List (List B)) : ∀ (column : List B) {c n}, St c n →
    n + 5 * (column.length + weight rest) * (M + 1) < 2 ^ 31 → rest ≠ [] → column ≠ [] → (∀ w ∈ column, Has c w) →
    (∀ l ∈ rest, l ≠ [] ∧ ∀ w ∈ l, Has c w) →
    Gate.addFrom G column rest c ⦃ out c' => St c' (n + 5 * (column.length + weight rest) * (M + 1)) ∧ Ext c c' ∧
      out.length = rest.length + 1 ∧ ∀ w ∈ out, Has c' w ⦄ := by
  induction rest with
  | nil => intro _ _ _ _ _ h; exact absurd rfl h
  | cons next rest ih =>
    intro column c n h hn _ h0 hc hr
    have ha := List.length_pos_iff.2 h0
    have hb := List.length_pos_iff.2 (hr next (by simp)).1
    have hw : weight (next :: rest) = next.length + weight rest := by simp [weight]
    rw [hw] at hn ⊢
    cases rest with
    | nil =>
      have big : column.length + (column.length + 2) * M + (next.length + 1) ≤ 5 * (column.length + (next.length + weight ([] : List (List B)))) * (M + 1) := by
        simp only [weight, List.map_nil, List.sum_nil]; nlinarith
      unfold Gate.addFrom
      refine seq (total_total S column h (by omega) h0 hc) ?_
      rintro ⟨digit, products⟩ c1 ⟨s1, x1, g1, e1, g2⟩
      dsimp only at g1 e1 g2 ⊢
      have last : ∀ (l : List B) d, St d (n + column.length + (column.length + 2) * M) → Ext c1 d → l ≠ [] → l.length ≤ next.length + 1 →
          (∀ w ∈ l, Has d w) → (do pure [digit, (← Gate.total G l).1] : Script C (List B)) d ⦃ out c' =>
            St c' (n + 5 * (column.length + (next.length + weight ([] : List (List B)))) * (M + 1)) ∧ Ext c c' ∧
              out.length = [next].length + 1 ∧ ∀ w ∈ out, Has c' w ⦄ := by
        intro l d s2 x2 l0 hl g3
        refine seq (total_total S l s2 (by omega) l0 g3) ?_
        rintro r c3 ⟨s3, x3, g4, -⟩
        exact .ret ⟨S.mono s3 (by omega), S.trans x1 (S.trans x2 x3), rfl, by simp [g4, S.has (S.trans x2 x3) g1]⟩
      split
      · rw [pure_bind]
        exact last next c1 (S.mono s1 (by omega)) (S.refl _) (hr next (by simp)).1 (by omega) fun w hw => S.has x1 ((hr next (by simp)).2 w hw)
      · rename_i he
        have e2 : products.length + 3 = column.length + 2 := by omega
        refine seq (S.keep (e := none) s1 (by rw [e2]; omega) (by simpa using he) g2 (by simp)) ?_
        rintro carry c2 ⟨s2, x2, g3⟩
        rw [pure_bind]
        refine last _ c2 (e2 ▸ s2) x2 (by simp) (by simp) fun w hw => ?_
        rcases List.mem_append.1 hw with hw | hw
        · exact S.has (S.trans x1 x2) ((hr next (by simp)).2 w hw)
        · obtain rfl := List.mem_singleton.1 hw; exact g3
    | cons more rest =>
      unfold Gate.addFrom
      obtain ⟨t, ht⟩ : ∃ t, column.length / 2 = t := ⟨_, rfl⟩
      have big : t * (4 * M + 3) + 5 * (next.length + t + weight (more :: rest)) * (M + 1) ≤
          5 * (column.length + (next.length + weight (more :: rest))) * (M + 1) := by
        have : 2 * t ≤ column.length := by omega
        nlinarith [Nat.mul_le_mul_right (M + 1) this]
      refine seq (shrink_total S _ column next h (by rw [ht]; omega) h0 (by omega) hc (hr next (by simp)).2) ?_
      rintro ⟨l1, l2⟩ c1 ⟨s1, x1, e1, e2, e3, g1, g2⟩
      dsimp only at e1 e2 e3 g1 g2 ⊢
      rw [ht] at s1 e3
      refine item_then (by omega) ?_
      have sm : 5 * (l2.length + weight (more :: rest)) * (M + 1) ≤ 5 * (next.length + t + weight (more :: rest)) * (M + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      refine seq (ih l2 s1 (by omega) (by simp) (List.ne_nil_of_length_pos (by omega)) g2
        fun l hl => ⟨(hr l (by simp [hl])).1, fun w hw => S.has x1 ((hr l (List.mem_cons_of_mem _ hl)).2 w hw)⟩) ?_
      rintro out c2 ⟨s2, x2, e4, g3⟩
      refine .ret ⟨S.mono s2 (by omega), S.trans x1 x2, by simp [e4], fun w hw => ?_⟩
      rcases List.mem_cons.1 hw with rfl | hw
      · exact S.has x2 (g1 _ (List.getElem_mem _))
      · exact g3 w hw

theorem add_total (columns : List (List B)) (h : St c n) (hn : n + 5 * weight columns * (M + 1) < 2 ^ 31) (h2 : 2 ≤ columns.length)
    (hc : ∀ l ∈ columns, l ≠ [] ∧ ∀ w ∈ l, Has c w) :
    Gate.add G columns c ⦃ out c' => St c' (n + 5 * weight columns * (M + 1)) ∧ Ext c c' ∧ out.length = columns.length ∧ ∀ w ∈ out, Has c' w ⦄ := by
  cases columns with
  | nil => simp at h2
  | cons a rest =>
    have hw : weight (a :: rest) = a.length + weight rest := by simp [weight]
    rw [hw] at hn ⊢
    exact addFrom_total S rest a h hn (List.ne_nil_of_length_pos (by simp at h2; omega)) (hc a (by simp)).1 (hc a (by simp)).2
      fun l hl => hc l (List.mem_cons_of_mem _ hl)

end Refine.NunatakCores.Proof
