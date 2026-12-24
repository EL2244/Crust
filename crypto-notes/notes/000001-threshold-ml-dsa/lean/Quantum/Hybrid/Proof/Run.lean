import Quantum.Hybrid.Proof.Totals
/-! # Three walks on a finite run

The first walk follows the databases with a clash of two unrecorded cells, the second those with a clash that has one
such cell at least, and the third all clashes. At a classical call the values that a walk pays for in squares are those
that leave the sets of the walks before it. -/
noncomputable section
set_option linter.unusedSectionVars false
open Classical Finset
namespace Common.Walk
open Compressed
variable {C V B T : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B]
variable (f : C → V → T)

/-- A clash whose two cells meet P. -/
def ClashOn (P : C → C → Prop) (D : DB C V) : Prop :=
  ∃ a ∈ entries D, ∃ b ∈ entries D, a.1 ≠ b.1 ∧ f a.1 a.2 = f b.1 b.2 ∧ P a.1 b.1
/-- The values at j that have the mark of an entry of E at a cell that meets Q. -/
def meets (Q : C → Prop) (j : C) (E : DB C V) : Set V := {u | ∃ a ∈ entries E, Q a.1 ∧ f j u = f a.1 a.2}
variable {f} {P : C → C → Prop} {Q : C → Prop} {D D' E : DB C V} {j : C} {u : V} {γ : ℝ}
theorem ClashOn.within (h : D.Within D') : ClashOn f P D → ClashOn f P D' := by
  rintro ⟨a, ha, b, hb, r⟩
  exact ⟨a, mem_entries.2 (h _ _ (mem_entries.1 ha)), b, mem_entries.2 (h _ _ (mem_entries.1 hb)), r⟩
theorem entry_ne (hj : E j = none) {a : C × V} (ha : a ∈ entries E) : a.1 ≠ j := fun h => by
  have := mem_entries.1 ha; rw [h, hj] at this; cases this
theorem entry_put {x : C × V} (hx : x ∈ entries (E.put j u)) : x = (j, u) ∨ (x ∈ entries E ∧ x.1 ≠ j) := by
  rw [mem_entries] at hx
  by_cases hxj : x.1 = j
  · obtain ⟨x1, x2⟩ := x
    simp only at hxj
    subst hxj
    simp only [DB.put, Function.update_self, Option.some.injEq] at hx
    simp [hx]
  · exact .inr ⟨mem_entries.2 (by simpa [DB.put, Function.update, hxj] using hx), hxj⟩
/-- A clash of the larger database lies in E, or the new value meets an entry of E. -/
theorem ClashOn.new (h : ClashOn f P (E.put j u)) : (∃ a ∈ entries E, ∃ b ∈ entries E, a.1 ≠ j ∧ b.1 ≠ j ∧ a.1 ≠ b.1 ∧
    f a.1 a.2 = f b.1 b.2 ∧ P a.1 b.1) ∨ u ∈ meets f (fun a => a ≠ j ∧ (P j a ∨ P a j)) j E := by
  obtain ⟨a, ha, b, hb, hne, he, hp⟩ := h
  rcases entry_put ha with rfl | ⟨ha', haj⟩ <;> rcases entry_put hb with rfl | ⟨hb', hbj⟩
  · exact absurd rfl hne
  · exact .inr ⟨b, hb', ⟨hbj, .inl hp⟩, he⟩
  · exact .inr ⟨a, ha', ⟨haj, .inr hp⟩, he.symm⟩
  · exact .inl ⟨a, ha', b, hb', haj, hbj, hne, he, hp⟩
theorem clashOn_put (hj : E j = none) (h : u ∈ meets f Q j E) (hp : ∀ a, Q a → P j a) : ClashOn f P (E.put j u) := by
  obtain ⟨a, ha, hq, he⟩ := h
  exact ⟨(j, u), mem_entries.2 (by simp [DB.put]), a, mem_entries.2 (within_put hj u _ _ (mem_entries.1 ha)),
    (entry_ne hj ha).symm, he, hp _ hq⟩
theorem chance_meets (hγ : 0 ≤ γ) (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ) (hj : E j = none) {s : ℕ}
    (hs : Set.encard {c | E c ≠ none ∧ Q c} ≤ s) : (chance (meets f Q j E) : ℝ) ≤ s * γ := by
  let E' : DB C V := fun c => if Q c then E c else none
  have hc : ((entries E').card : ℝ) ≤ s := card_entries_le (le_trans (Set.encard_le_encard fun c h => by
    by_cases q : Q c <;> simp_all [E']) hs)
  rw [chance_eq]
  calc (∑ u, if u ∈ meets f Q j E then (1 : ℝ) else 0) / Fintype.card V
      ≤ (∑ u, ∑ a ∈ entries E', if f j u = f a.1 a.2 then (1 : ℝ) else 0) / Fintype.card V := by
        gcongr with u
        split_ifs with h
        · obtain ⟨a, ha, hq, he⟩ := h
          refine le_trans (by simp [he]) (single_le_sum (f := fun a : C × V => if f j u = f a.1 a.2 then (1 : ℝ) else 0)
            (fun _ _ => by positivity) (a := a) (mem_entries.2 (by simp [E', hq, mem_entries.1 ha])))
        · positivity
    _ = ∑ a ∈ entries E', (∑ u, if f j u = f a.1 a.2 then (1 : ℝ) else 0) / Fintype.card V := by rw [sum_comm, sum_div]
    _ ≤ ∑ _a ∈ entries E', γ := by
        refine sum_le_sum fun a ha => ?_
        have := hf j a.1 a.2 (entry_ne (E := E') (by simp [E', hj]) ha).symm
        rw [chance_eq] at this
        refine le_trans (le_of_eq ?_) this
        congr 1
    _ ≤ s * γ := by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hc hγ
/-- The rate of a layer is the same for each of the three sets. -/
theorem rate_clashOn (hγ : 0 ≤ γ) (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ) (P : C → C → Prop)
    (Rc : DB C V) (s : ℕ) : Rate (ind (ClashOn f P)) (block (fun _ => True) Rc) s √(2 * s * γ) 0 := by
  have hb : block (fun _ : C => True) Rc = Rc := by funext x; simp [block]
  rw [hb]
  refine rate_mono (ClashOn f P) Rc s _ ?_ fun E j u _ hj h => h.within (within_put hj u)
  have := bil_count (Cre (ClashOn f P) Rc s) (s * γ) 2 (by positivity) (fun E j u h => h.2.1) (fun E j => ?_) (fun D => ?_)
  · refine Bil.mono this (fun _ _ _ h => h) (le_of_eq ?_)
    congr 1; push_cast; ring
  · by_cases hne : ∃ u, Cre (ClashOn f P) Rc s E j u
    · obtain ⟨u0, hu0⟩ := hne
      refine (chance_le_of_subset (S' := meets f (fun _ => True) j E) fun u hu => ?_).trans
        (chance_meets hγ hf hu0.2.1 (by simpa using enc_put u0 hu0.2.1 hu0.2.2.1))
      rcases hu.2.2.2.2.new with ⟨a, ha, b, hb, -, -, r⟩ | ⟨a, ha, -, he⟩
      · exact absurd ⟨a, ha, b, hb, r⟩ hu.2.2.2.1
      · exact ⟨a, ha, trivial, he⟩
    · rw [not_exists] at hne
      have : {u | Cre (ClashOn f P) Rc s E j u} = (∅ : Set V) := by ext u; simp [hne u]
      rw [this]; simp [chance]; positivity
  · by_cases hD : ClashOn f P D
    · obtain ⟨a, ha, b, hb, r⟩ := hD
      have sub : (univ.filter fun j => ∃ u, D j = some u ∧ Cre (ClashOn f P) Rc s (D.drop j) j u) ⊆ {a.1, b.1} := by
        intro j hj
        obtain ⟨u, -, hcre⟩ := (mem_filter.1 hj).2
        by_contra hx
        simp only [mem_insert, mem_singleton, not_or] at hx
        apply hcre.2.2.2.1
        refine ⟨a, mem_entries.2 ?_, b, mem_entries.2 ?_, r⟩
        · simp [DB.drop, Function.update, Ne.symm hx.1, mem_entries.1 ha]
        · simp [DB.drop, Function.update, Ne.symm hx.2, mem_entries.1 hb]
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
    · have : (univ.filter fun j => ∃ u, D j = some u ∧ Cre (ClashOn f P) Rc s (D.drop j) j u) = ∅ := by
        refine filter_eq_empty_iff.2 fun j _ => ?_
        rintro ⟨u, hu, hcre⟩
        exact hD (put_drop hu ▸ hcre.2.2.2.2)
      rw [this]; simp

/-! ## The three plans -/
def both (Rc : DB C V) (a b : C) : Prop := Rc a = none ∧ Rc b = none
def some' (Rc : DB C V) (a b : C) : Prop := Rc a = none ∨ Rc b = none
variable (f) in
/-- Outside the set of clashes on P, the values in L. -/
def outside (P : C → C → Prop) (L : DB C V → Set V) (E : DB C V) : Set V := if ClashOn f P E then ∅ else L E
variable (f) in
def loose (Rc : DB C V) (j : C) : DB C V → Set V := meets f (Rc · = none) j
omit [Fintype C] [Fintype V] [Nonempty V] in
theorem put_none {Rc : DB C V} {a : C} (h : Rc.put j u a = none) : a ≠ j ∧ Rc a = none := by
  by_cases e : a = j
  · simp [e, DB.put] at h
  · exact ⟨e, by simpa [DB.put, Function.update_of_ne e] using h⟩
/-- The step of a plan at a classical call, with no part that adds in roots. -/
theorem call_squares (P : DB C V → C → C → Prop) (Rc : DB C V) (j : C) (c : ℕ) (L2 L3 : DB C V → Set V) (ε : ℝ) (hj : Rc j = none)
    (hε : 0 ≤ ε) (hE : ∀ E : DB C V, E j = none → Loose Rc E c → ¬ ClashOn f (P Rc) E → Disjoint (L2 E) (L3 E) ∧
      (∀ u ∈ L2 E ∪ L3 E, ClashOn f (P Rc) (E.put j u)) ∧ (∀ u, ClashOn f (P (Rc.put j u)) (E.put j u) → u ∈ L2 E) ∧
      (chance (L2 E) : ℝ) ≤ ε) (Ψ : St B C V) (hA : Agrees Rc Ψ) (hT : Thin Rc c Ψ) :
    √(∑ v, pot (ind (ClashOn f (P (Rc.put j v)))) (Rc.put j v) (cut j v Ψ) + weight Rc j (outside f (P Rc) L3) Ψ) ≤
      √(pot (ind (ClashOn f (P Rc))) Rc Ψ + (ε * nrm Ψ + 2 * √(weight Rc j (outside f (P Rc) L2) Ψ * (ε * nrm Ψ)))) +
        0 * √(nrm Ψ) := by
  have key := call_three (ClashOn f (P Rc)) (fun v => ClashOn f (P (Rc.put j v))) Rc j c (fun _ => ∅) (outside f (P Rc) L2)
    (outside f (P Rc) L3) 0 ε hj le_rfl hε (fun E hEj _ hL => ?_) Ψ hA hT
  · rw [Real.sqrt_zero] at key
    rwa [show ε * weight Rc j (outside f (P Rc) L2) Ψ * nrm Ψ = weight Rc j (outside f (P Rc) L2) Ψ * (ε * nrm Ψ) by ring] at key
  · by_cases h : ClashOn f (P Rc) E
    · exact .inl ⟨h, fun u => h.within (within_put hEj u), if_pos h, if_pos h⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hE E hEj hL h
      simp only [outside, if_neg h]
      exact .inr ⟨by simp, by simp, h1, by simpa using h2, by simpa using h3, by simp [chance], h4⟩
variable {c d n : ℕ} (t : Run B C V) (ψ : B → ℂ)
/-- One walk, with a cost ε in squares and a yield. -/
theorem walk_squares (hγ : 0 ≤ γ) (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ)
    (P : DB C V → C → C → Prop) (F : DB C V → Prop) (L2 L3 : DB C V → C → DB C V → Set V) (ε : DB C V → ℝ)
    (hε : ∀ Rc, 0 ≤ ε Rc) (last : ∀ Rc D, F Rc → Rc.Within D → ClashOn f (P Rc) D)
    (hE : ∀ Rc j (E : DB C V), Rc j = none → E j = none → Loose Rc E c → ¬ ClashOn f (P Rc) E →
      Disjoint (L2 Rc j E) (L3 Rc j E) ∧ (∀ u ∈ L2 Rc j E ∪ L3 Rc j E, ClashOn f (P Rc) (E.put j u)) ∧
      (∀ u, ClashOn f (P (Rc.put j u)) (E.put j u) → u ∈ L2 Rc j E) ∧ (chance (L2 Rc j E) : ℝ) ≤ ε Rc)
    (hs : t.Sound fun _ => True) (hc : t.Fit (fun _ => false) (start ψ) c d n 0) :
    let tot (φ : DB C V → C → St B C V → ℝ) := t.total φ (start ψ) fun _ => none
    let e := tot fun Rc _ Ψ => ε Rc * nrm Ψ
    √(t.win F (start ψ) (fun _ => none) + tot fun Rc j Ψ => weight Rc j (outside f (P Rc) (L3 Rc j)) Ψ) ≤
      2 * √(2 * d * c * (c + n) * γ) * √(nrm (start ψ : St B C V)) +
        √(e + 2 * √(tot (fun Rc j Ψ => weight Rc j (outside f (P Rc) (L2 Rc j)) Ψ) * e)) := by
  intro tot e
  have en : ∀ Rc (Ψ : St B C V), 0 ≤ ε Rc * nrm Ψ := fun Rc Ψ => mul_nonneg (hε Rc) (nrm_nonneg Ψ)
  have plan : Plan (B := B) (C := C) (V := V) (fun _ => True) (fun _ => false) F c n 0 (fun Rc => ClashOn f (P Rc))
      √(2 * (c + n : ℕ) * γ) 0
      (fun Rc j Ψ => ε Rc * nrm Ψ + 2 * √(weight Rc j (outside f (P Rc) (L2 Rc j)) Ψ * (ε Rc * nrm Ψ)))
      fun Rc j Ψ => weight Rc j (outside f (P Rc) (L3 Rc j)) Ψ := by
    refine ⟨⟨Real.sqrt_nonneg _, le_rfl, fun Rc j Ψ => ⟨add_nonneg (en _ _) (by positivity), weight_nonneg' _ _ _ _⟩,
      fun Rc j => by simp [weight, comp]⟩, ?_, last, fun Rc _ => rate_clashOn hγ hf _ Rc _, fun Rc j Ψ hj _ hA hT _ =>
      call_squares P Rc j c _ _ _ hj (hε Rc) (fun E a b c => hE Rc j E hj a b c) Ψ hA hT⟩
    rintro ⟨a, ha, -⟩; simp [entries] at ha
  have W := walk plan t ψ hs hc
  rw [total_lin] at W
  refine W.trans (add_le_add (le_of_eq ?_) (Real.sqrt_le_sqrt (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (total_cs (fun _ _ _ => weight_nonneg' _ _ _ _) (fun Rc _ Ψ => en Rc Ψ) t _ _) zero_le_two))))
  rw [mul_zero, add_zero, mul_assoc 2, ← Real.sqrt_mul (by positivity)]
  congr 3; push_cast; ring
end Common.Walk
