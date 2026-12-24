import Quantum.Proof.WalkCollide
open Compressed
noncomputable section
open Classical Finset
namespace MoulinMajority.Mix
open Common.Walk
variable {C V T : Type} [Fintype C] [Fintype V] [Nonempty V]

def HClash (f : C → V → T) (Rc D : DB C V) : Prop :=
  ∃ a ∈ entries D, ∃ b ∈ entries D, a.1 ≠ b.1 ∧ f a.1 a.2 = f b.1 b.2 ∧ Rc a.1 ≠ none
def wt (f : C → V → T) (Rc D : DB C V) : ℝ := if Clash f Rc then 1 else 3 * ind (Clash f) D - ind (HClash f Rc) D

omit [Nonempty V] in
theorem hclash_clash {f : C → V → T} {Rc D : DB C V} (h : HClash f Rc D) : Clash f D := by
  obtain ⟨a, ha, b, hb, hne, he, -⟩ := h
  exact ⟨a, ha, b, hb, hne, he⟩
omit [Nonempty V] in
theorem wt_nonneg (f : C → V → T) (Rc D : DB C V) : 0 ≤ wt f Rc D := by
  unfold wt ind
  by_cases h1 : Clash f Rc
  · simp [h1]
  · by_cases h2 : Clash f D
    · by_cases h3 : HClash f Rc D <;> simp [h1, h2, h3]
    · have h3 : ¬ HClash f Rc D := fun h => h2 (hclash_clash h)
      simp [h1, h2, h3]
omit [Nonempty V] in
theorem wt_start (f : C → V → T) : wt f (fun _ => none) (fun _ => none) = 0 := by
  have e : ∀ a : C × V, a ∉ entries (fun _ => none : DB C V) := fun a ha => by simp [entries] at ha
  have h1 : ¬ Clash f (fun _ => none : DB C V) := fun ⟨a, ha, _⟩ => e a ha
  have h2 : ¬ HClash f (fun _ => none) (fun _ => none : DB C V) := fun ⟨a, ha, _⟩ => e a ha
  simp [wt, ind, h1, h2]
omit [Nonempty V] in
theorem wt_last (f : C → V → T) {Rc : DB C V} (h : Clash f Rc) (D : DB C V) : 1 ≤ wt f Rc D := by simp [wt, h]

def Pair (f : C → V → T) (Q : C → Prop) (D : DB C V) : Prop :=
  ∃ a ∈ entries D, ∃ b ∈ entries D, a.1 ≠ b.1 ∧ f a.1 a.2 = f b.1 b.2 ∧ Q a.1

theorem entries_put {E : DB C V} {j : C} {u : V} (hj : E j = none) (x : C × V) :
    x ∈ entries (E.put j u) ↔ x = (j, u) ∨ (x ∈ entries E ∧ x.1 ≠ j) := by
  constructor
  · intro hx
    rw [mem_entries] at hx
    by_cases hxj : x.1 = j
    · left
      obtain ⟨x1, x2⟩ := x
      simp only at hxj
      subst hxj
      simp only [DB.put, Function.update_self, Option.some.injEq] at hx
      simp [hx]
    · right
      refine ⟨mem_entries.2 ?_, hxj⟩
      simpa [DB.put, Function.update, hxj] using hx
  · rintro (rfl | ⟨hx, hxj⟩)
    · rw [mem_entries]; simp [DB.put]
    · rw [mem_entries] at hx ⊢
      simpa [DB.put, Function.update, hxj] using hx

theorem pair_put (f : C → V → T) (Q : C → Prop) {E : DB C V} {j : C} {u : V} (hj : E j = none) :
    Pair f Q (E.put j u) ↔ Pair f Q E ∨ ∃ b ∈ entries E, f j u = f b.1 b.2 ∧ (Q j ∨ Q b.1) := by
  have ne : ∀ b ∈ entries E, b.1 ≠ j := fun b hb h => by
    have := mem_entries.1 hb; rw [h, hj] at this; cases this
  constructor
  · rintro ⟨a, ha, b, hb, hne, he, hq⟩
    rcases (entries_put hj a).1 ha with rfl | ⟨ha', -⟩ <;> rcases (entries_put hj b).1 hb with rfl | ⟨hb', -⟩
    · exact absurd rfl hne
    · exact Or.inr ⟨b, hb', he, Or.inl hq⟩
    · exact Or.inr ⟨a, ha', he.symm, Or.inr hq⟩
    · exact Or.inl ⟨a, ha', b, hb', hne, he, hq⟩
  · rintro (⟨a, ha, b, hb, hne, he, hq⟩ | ⟨b, hb, he, hq | hq⟩)
    · exact ⟨a, (entries_put hj a).2 (Or.inr ⟨ha, ne a ha⟩), b, (entries_put hj b).2 (Or.inr ⟨hb, ne b hb⟩), hne, he, hq⟩
    · exact ⟨(j, u), (entries_put hj _).2 (Or.inl rfl), b, (entries_put hj b).2 (Or.inr ⟨hb, ne b hb⟩),
        (ne b hb).symm, he, hq⟩
    · exact ⟨b, (entries_put hj b).2 (Or.inr ⟨hb, ne b hb⟩), (j, u), (entries_put hj _).2 (Or.inl rfl),
        ne b hb, he.symm, hq⟩

omit [Nonempty V] in
theorem pair_congr (f : C → V → T) {Q Q' : C → Prop} {D : DB C V} (h : ∀ a ∈ entries D, Q a.1 ↔ Q' a.1) :
    Pair f Q D ↔ Pair f Q' D := by
  constructor
  · rintro ⟨a, ha, b, hb, hne, he, hq⟩; exact ⟨a, ha, b, hb, hne, he, (h a ha).1 hq⟩
  · rintro ⟨a, ha, b, hb, hne, he, hq⟩; exact ⟨a, ha, b, hb, hne, he, (h a ha).2 hq⟩

omit [Nonempty V] in
theorem clash_pair (f : C → V → T) (D : DB C V) : Clash f D ↔ Pair f (fun _ => True) D := by
  simp [Clash, Pair]
omit [Nonempty V] in
theorem hclash_pair (f : C → V → T) (Rc D : DB C V) : HClash f Rc D ↔ Pair f (fun c => Rc c ≠ none) D := Iff.rfl
theorem clash_put (f : C → V → T) {E : DB C V} {j : C} {u : V} (hj : E j = none) :
    Clash f (E.put j u) ↔ Clash f E ∨ ∃ b ∈ entries E, f j u = f b.1 b.2 := by
  rw [clash_pair, clash_pair, pair_put f _ hj]; simp
theorem hclash_put (f : C → V → T) {Rc E : DB C V} {j : C} {u : V} (hj : E j = none) (hRj : Rc j = none) :
    HClash f Rc (E.put j u) ↔ HClash f Rc E ∨ ∃ b ∈ entries E, f j u = f b.1 b.2 ∧ Rc b.1 ≠ none := by
  rw [hclash_pair, hclash_pair, pair_put f _ hj]; simp [hRj]
theorem hclash_put_rec (f : C → V → T) {Rc E : DB C V} {j : C} {u : V} (hj : E j = none) :
    HClash f (Rc.put j u) (E.put j u) ↔ HClash f Rc E ∨ ∃ b ∈ entries E, f j u = f b.1 b.2 := by
  rw [hclash_pair, hclash_pair, pair_put f _ hj]
  have e : Pair f (fun c => Rc.put j u c ≠ none) E ↔ Pair f (fun c => Rc c ≠ none) E := by
    refine pair_congr f fun a ha => ?_
    have : a.1 ≠ j := fun h => by have := mem_entries.1 ha; rw [h, hj] at this; cases this
    simp [DB.put, Function.update_of_ne this]
  rw [e]; simp [DB.put]
theorem clash_rec_put (f : C → V → T) {Rc E : DB C V} {j : C} {u : V} (hRj : Rc j = none) (hW : Rc.Within E) :
    Clash f (Rc.put j u) ↔ Clash f Rc ∨ ∃ b ∈ entries E, f j u = f b.1 b.2 ∧ Rc b.1 ≠ none := by
  rw [clash_pair, clash_pair, pair_put f _ hRj]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨b, hb, he, -⟩
    have hb' := mem_entries.1 hb
    exact ⟨b, mem_entries.2 (hW _ _ hb'), he, by rw [hb']; simp⟩
  · rintro ⟨b, hb, he, hr⟩
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hr
    have h1 := hW _ _ hv
    rw [mem_entries.1 hb] at h1
    cases h1
    exact ⟨b, mem_entries.2 hv, he, Or.inl trivial⟩

theorem chance_meet {f : C → V → T} {γ : ℝ} (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ)
    {E : DB C V} {j : C} (hj : E j = none) :
    (chance {u | ∃ b ∈ entries E, f j u = f b.1 b.2} : ℝ) ≤ (entries E).card * γ := by
  rw [chance_eq]
  calc _ ≤ (∑ u, ∑ a ∈ entries E, if f j u = f a.1 a.2 then (1 : ℝ) else 0) / Fintype.card V := by
        gcongr with u
        split_ifs with h
        · obtain ⟨a, ha, he⟩ := h
          refine le_trans (by simp [he]) (single_le_sum (f := fun a : C × V => if f j u = f a.1 a.2 then (1 : ℝ) else 0)
            (fun _ _ => by positivity) ha)
        · positivity
    _ = ∑ a ∈ entries E, (∑ u, if f j u = f a.1 a.2 then (1 : ℝ) else 0) / Fintype.card V := by
        rw [sum_comm, sum_div]
    _ ≤ ∑ _a ∈ entries E, γ := by
        refine sum_le_sum fun a ha => ?_
        have haj : a.1 ≠ j := fun h => by have := mem_entries.1 ha; rw [h, hj] at this; cases this
        have := hf j a.1 a.2 (Ne.symm haj)
        rw [chance_eq] at this
        refine le_trans (le_of_eq ?_) this
        congr 1
    _ = (entries E).card * γ := by rw [sum_const, nsmul_eq_mul]

theorem weights_step (cR cE hE J JR : Prop) (h1 : hE → cE) (h2 : JR → J) :
    let wE : ℝ := if cR then 1 else 3 * (if cE then 1 else 0) - (if hE then 1 else 0)
    let w : ℝ := if cR then 1 else 3 * (if cE ∨ J then 1 else 0) - (if hE ∨ JR then 1 else 0)
    let w' : ℝ := if cR ∨ JR then 1 else 3 * (if cE ∨ J then 1 else 0) - (if hE ∨ J then 1 else 0)
    (¬ J → w' = wE) ∧ (w' = wE → wE ≤ w) ∧ (w' ≠ wE → w' + 1 ≤ w ∧ |w' - wE| ≤ 2) := by
  intro wE w w'
  by_cases a : cR <;> by_cases b : cE <;> by_cases c : hE <;> by_cases d : J <;> by_cases e : JR <;>
    simp only [wE, w, w', a, b, c, d, e, or_true, or_false, if_true, if_false,
      not_true_eq_false, not_false_eq_true, IsEmpty.forall_iff, forall_const] <;>
    first | (exact absurd (h1 c) b) | (exact absurd (h2 e) d) | norm_num
theorem wt_cond (f : C → V → T) (γ : ℝ) (hγ : 0 ≤ γ) (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ)
    (Rc E : DB C V) (j : C) (hj : Rc j = none) (hE : E j = none) (hW : Rc.Within E) (s : ℕ)
    (hs : ((entries E).card : ℝ) ≤ s) :
    (chance {u | wt f (Rc.put j u) (E.put j u) ≠ wt f Rc E} : ℝ) ≤ s * γ ∧
      (∀ u, wt f (Rc.put j u) (E.put j u) = wt f Rc E → wt f Rc E ≤ wt f Rc (E.put j u)) ∧
      ∀ u, wt f (Rc.put j u) (E.put j u) ≠ wt f Rc E →
        wt f (Rc.put j u) (E.put j u) + 1 ≤ wt f Rc (E.put j u) ∧ |wt f (Rc.put j u) (E.put j u) - wt f Rc E| ≤ 2 := by
  have key : ∀ u, ((¬ ∃ b ∈ entries E, f j u = f b.1 b.2) → wt f (Rc.put j u) (E.put j u) = wt f Rc E) ∧
      (wt f (Rc.put j u) (E.put j u) = wt f Rc E → wt f Rc E ≤ wt f Rc (E.put j u)) ∧
      (wt f (Rc.put j u) (E.put j u) ≠ wt f Rc E →
        wt f (Rc.put j u) (E.put j u) + 1 ≤ wt f Rc (E.put j u) ∧ |wt f (Rc.put j u) (E.put j u) - wt f Rc E| ≤ 2) := by
    intro u
    have k := weights_step (Clash f Rc) (Clash f E) (HClash f Rc E) (∃ b ∈ entries E, f j u = f b.1 b.2)
      (∃ b ∈ entries E, f j u = f b.1 b.2 ∧ Rc b.1 ≠ none) hclash_clash (fun ⟨b, hb, he, _⟩ => ⟨b, hb, he⟩)
    simp only [wt, ind, clash_put f hE, hclash_put f hE hj, hclash_put_rec f hE, clash_rec_put f hj hW]
    simpa using k
  refine ⟨?_, fun u => (key u).2.1, fun u => (key u).2.2⟩
  refine (chance_le_of_subset fun u hu => ?_).trans ((chance_meet hf hE).trans (mul_le_mul_of_nonneg_right hs hγ))
  by_contra h
  exact hu ((key u).1 h)
end MoulinMajority.Mix
