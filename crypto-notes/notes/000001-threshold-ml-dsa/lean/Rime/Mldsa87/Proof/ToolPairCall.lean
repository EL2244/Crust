import Rime.Mldsa87.Proof.ToolLookClashBase
import Rime.Mldsa87.Proof.ToolLookQuiet
import Rime.Mldsa87.Proof.ToolPairPlan
noncomputable section
namespace Quantum.Deep.Pairs
open Classical Finset Function
namespace Counting
open Quantum.Deep.Looks Quantum.Deep.Looks.Clashing
variable {C Y T : Type} {mk : C → Y → T} {L : Finset C} {x : C} {D : DB C Y}

def Loose (mk : C → Y → T) (L : Finset C) (x : C) (D : DB C Y) : Prop :=
  ∃ c u u', c ∉ L ∧ c ≠ x ∧ D c = some u ∧ D x = some u' ∧ mk c u = mk x u'
def Listed (mk : C → Y → T) (L : Finset C) (x : C) (D : DB C Y) : Prop :=
  ∃ c u u', c ∈ L ∧ D c = some u ∧ D x = some u' ∧ mk c u = mk x u'
theorem off {c : C} {u : Y} (h : update D x none c = some u) : c ≠ x ∧ D c = some u := by
  have ne : c ≠ x := by rintro rfl; simp at h
  exact ⟨ne, by rwa [update_of_ne ne] at h⟩
theorem onRest {c : C} {u : Y} (ne : c ≠ x) (h : D c = some u) : update D x none c = some u := by rwa [update_of_ne ne]
theorem met_of_one (h : One mk L D) : Met mk D := let ⟨c, c', u, u', _, k⟩ := h; ⟨c, c', u, u', k⟩
theorem one_of_both (h : Both mk L D) : One mk L D := let ⟨c, c', u, u', n, _, k⟩ := h; ⟨c, c', u, u', n, k⟩
theorem met_new (h : Met mk D) : Met mk (update D x none) ∨
    (¬ One mk L (update D x none) ∧ Loose mk L x D ∨ ¬ One mk L (update D x none) ∧ Listed mk L x D) := by
  refine or_iff_not_imp_left.2 fun r => ?_
  have r' : ¬ One mk L (update D x none) := fun o => r (met_of_one o)
  obtain ⟨c, c', u, u', ne, e, e', m⟩ := h
  have side {a b : C} {v v' : Y} (ha : a = x) (hb : b ≠ x) (ea : D a = some v) (eb : D b = some v') (mm : mk a v = mk b v') :
      ¬ One mk L (update D x none) ∧ Loose mk L x D ∨ ¬ One mk L (update D x none) ∧ Listed mk L x D := by
    subst ha
    by_cases k : b ∈ L
    · exact .inr ⟨r', b, v', v, k, eb, ea, mm.symm⟩
    · exact .inl ⟨r', b, v', v, k, hb, eb, ea, mm.symm⟩
  by_cases a : c = x
  · exact side a (fun b => ne (a.trans b.symm)) e e' m
  by_cases b : c' = x
  · exact side b a e' e m.symm
  · exact absurd ⟨c, c', u, u', ne, onRest a e, onRest b e', m⟩ r
theorem one_new (h : One mk (insert x L) D) : One mk L (update D x none) ∨ ¬ One mk L (update D x none) ∧ Loose mk L x D := by
  refine or_iff_not_imp_left.2 fun r => ⟨r, ?_⟩
  obtain ⟨c, c', u, u', n, ne, e, e', m⟩ := h
  rw [mem_insert, not_or] at n
  by_cases k : c' = x
  · subst k; exact ⟨c, u, u', n.2, n.1, e, e', m⟩
  · exact absurd ⟨c, c', u, u', n.2, ne, onRest n.1 e, onRest k e', m⟩ r
theorem both_new (h : Both mk (insert x L) D) : Both mk L (update D x none) := by
  obtain ⟨c, c', u, u', n, n', ne, e, e', m⟩ := h
  rw [mem_insert, not_or] at n n'
  exact ⟨c, c', u, u', n.2, n'.2, ne, onRest n.1 e, onRest n'.1 e', m⟩
theorem met_old (h : Met mk (update D x none)) : Met mk D := by
  obtain ⟨c, c', u, u', ne, e, e', m⟩ := h
  exact ⟨c, c', u, u', ne, (off e).2, (off e').2, m⟩
theorem both_old (hx : x ∉ L) (h : Both mk L (update D x none) ∨ ¬ One mk L (update D x none) ∧ Loose mk L x D) :
    Both mk L D := by
  rcases h with ⟨c, c', u, u', n, n', ne, e, e', m⟩ | ⟨-, c, u, u', n, ne, e, e', m⟩
  exacts [⟨c, c', u, u', n, n', ne, (off e).2, (off e').2, m⟩, ⟨c, x, u, u', n, hx, ne, e, e', m⟩]
theorem one_old (hx : x ∉ L) (h : One mk L (update D x none) ∨ ¬ One mk L (update D x none) ∧ Listed mk L x D) :
    One mk L D := by
  rcases h with ⟨c, c', u, u', n, ne, e, e', m⟩ | ⟨-, c, u, u', n, e, e', m⟩
  exacts [⟨c, c', u, u', n, ne, (off e).2, (off e').2, m⟩, ⟨x, c, u', u, hx, fun k => hx (k ▸ n), e', e, m.symm⟩]
variable [Fintype C] [Fintype Y] [Nonempty Y]
omit [Fintype C] [Nonempty Y] in
theorem count_marks {γ : ℝ} (hm : Spread mk γ) (S : Finset C) (hS : ∀ c ∈ S, c ≠ x) (f : C → Y) :
    (#{y | ∃ c ∈ S, mk x y = mk c (f c)} : ℝ) ≤ #S * (γ * Fintype.card Y) := by
  have sub : ({y | ∃ c ∈ S, mk x y = mk c (f c)} : Finset Y) ⊆ S.biUnion fun c => {y | mk x y = mk c (f c)} := fun y hy => by
    obtain ⟨c, hc, e⟩ := (mem_filter.1 hy).2
    exact mem_biUnion.2 ⟨c, hc, mem_filter.2 ⟨mem_univ _, e⟩⟩
  have := (card_le_card sub).trans card_biUnion_le
  calc (#{y | ∃ c ∈ S, mk x y = mk c (f c)} : ℝ) ≤ ∑ c ∈ S, (#{y | mk x y = mk c (f c)} : ℝ) := by exact_mod_cast this
    _ ≤ ∑ _c ∈ S, γ * Fintype.card Y := sum_le_sum fun c hc => hm x c (f c) (hS c hc).symm
    _ = _ := by rw [sum_const, nsmul_eq_mul]
omit [Fintype C] [Fintype Y] [Nonempty Y] in
theorem floor_term {a : ℝ} (ha : 0 ≤ a) (M : ℕ) : 4 * (⌊a⌋₊ : ℝ) / M ≤ 4 * (a / M) := by
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.floor_le ha) (Nat.cast_nonneg _)) (by norm_num)
theorem block {γ β : ℝ} (hγ : 0 ≤ γ) (hβ : 0 ≤ β) (hm : Spread mk γ) (hx : x ∉ L) {m : ℕ} (w : DB C Y → ℂ)
    (hw : ∀ D, w D ≠ 0 → #{c | c ∉ L ∧ D c ≠ none} ≤ m) :
    heft (Met mk) (opened x w) + 2 * heft (One mk (insert x L)) (opened x w) + 6 * heft (Both mk (insert x L)) (opened x w) +
      β * heft (fun _ => True) (opened x w) ≤
    heft (Met mk) w + 2 * heft (One mk L) w + 6 * heft (Both mk L) w +
      (β + (12 * m + 4 * #L) * γ) * heft (fun _ => True) w := by
  have hM : 0 < Fintype.card Y := Fintype.card_pos
  have sP (P : DB C Y → Prop) : heft (fun D => P (update D x none)) (opened x w) ≤ heft (fun D => P (update D x none)) w :=
    shrinks C Y x w _ fun D o => by rw [update_idem]
  have sT : heft (fun _ => True) (opened x w) ≤ heft (fun _ => True) w := shrinks C Y x w _ fun _ _ => Iff.rfl
  have fl1 := floor_term (show 0 ≤ (m : ℝ) * (γ * Fintype.card Y) by positivity) (Fintype.card Y)
  have fl2 := floor_term (show 0 ≤ (#L : ℝ) * (γ * Fintype.card Y) by positivity) (Fintype.card Y)
  have u := heft_opened x w (P := fun D => ¬ One mk L (update D x none) ∧ Loose mk L x D) (k := ⌊(m : ℝ) * (γ * Fintype.card Y)⌋₊)
    (fun D ⟨_, _, _, _, _, _, _, e, _⟩ => by simp [e]) fun D o h ho => by
      refine Nat.le_floor (le_trans (Nat.cast_le.2 (card_le_card fun y hy => ?_))
        ((count_marks hm ({c | c ∉ L ∧ c ≠ x ∧ D c ≠ none} : Finset C) (fun c hc => (mem_filter.1 hc).2.2.1)
          fun c => (D c).getD (Classical.arbitrary Y)).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))))
      · obtain ⟨-, c, v, v', n, ne, e, e', mm⟩ := ((@mem_filter _ _ (_) _ _).1 hy).2
        rw [update_of_ne ne] at e; rw [update_self] at e'; cases e'
        exact mem_filter.2 ⟨mem_univ _, c, mem_filter.2 ⟨mem_univ _, n, ne, by simp [e]⟩, by simp [e, mm]⟩
      · refine Nat.cast_le.2 ((card_le_card fun c hc => ?_).trans (hw _ ho))
        obtain ⟨n, ne, e⟩ := (mem_filter.1 hc).2
        exact mem_filter.2 ⟨mem_univ _, n, by rwa [update_of_ne ne]⟩
  have l := heft_opened x w (P := fun D => ¬ One mk L (update D x none) ∧ Listed mk L x D) (k := ⌊(#L : ℝ) * (γ * Fintype.card Y)⌋₊)
    (fun D ⟨_, _, _, _, _, _, e, _⟩ => by simp [e]) fun D o h _ => by
      refine Nat.le_floor ((Nat.cast_le.2 (card_le_card fun y hy => ?_)).trans
        (count_marks hm L (fun c hc e => hx (by subst e; exact hc)) fun c => (D c).getD (Classical.arbitrary Y)))
      obtain ⟨-, c, v, v', n, e, e', mm⟩ := ((@mem_filter _ _ (_) _ _).1 hy).2
      rw [update_of_ne (by rintro rfl; exact hx n)] at e; rw [update_self] at e'; cases e'
      exact mem_filter.2 ⟨mem_univ _, c, n, by simp [e, mm]⟩
  have a := heft_cover (fun D => met_new (L := L) (x := x) (mk := mk) (D := D)) (opened x w)
  have a' := heft_cover (fun D (h : ¬ One mk L (update D x none) ∧ Loose mk L x D ∨ ¬ One mk L (update D x none) ∧
    Listed mk L x D) => h) (opened x w)
  have b := heft_cover (fun D => one_new (L := L) (x := x) (mk := mk) (D := D)) (opened x w)
  have c := heft_mono (fun D => both_new (L := L) (x := x) (mk := mk) (D := D)) (opened x w)
  have d := heft_parts (fun D => both_old (D := D) (mk := mk) hx) (fun D h b => h.1 (one_of_both b)) w
  have e := heft_parts (fun D => one_old (D := D) (mk := mk) hx) (fun D h => h.1) w
  have f := heft_mono (fun D => met_old (x := x) (mk := mk) (D := D)) w
  have g0 := sP (Met mk); have g1 := sP (One mk L); have g2 := sP (Both mk L)
  have hT : 0 ≤ heft (fun _ => True) w := sum_nonneg fun _ _ => sq_nonneg _
  have k1 := mul_le_mul_of_nonneg_right fl1 hT
  have k2 := mul_le_mul_of_nonneg_right fl2 hT
  have k3 := mul_le_mul_of_nonneg_left sT hβ
  have eM : (m : ℝ) * (γ * Fintype.card Y) / Fintype.card Y = m * γ := by field_simp
  have eL : (#L : ℝ) * (γ * Fintype.card Y) / Fintype.card Y = #L * γ := by field_simp
  rw [eM] at k1; rw [eL] at k2
  nlinarith
end Counting
open Quantum.Deep.Looks Quantum.Deep.Looks.Clashing Quantum.Deep.Pairs.Counting in
theorem calls : Calls := by
  intro B C Y U A T _ _ _ _ _ _ mk γ β L x m ψ hγ hβ hm hx hψ
  have few (b Γ D) (h : ψ (b, D, Γ) ≠ 0) : #{c | c ∉ L ∧ D c ≠ none} ≤ m := by simpa [Few] using hψ _ h
  unfold weight
  simp only [size_sq, len_sq_eq, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun b _ => sum_le_sum fun Γ _ => Pairs.Counting.block hγ hβ hm hx _ (few b Γ)
end Quantum.Deep.Pairs
