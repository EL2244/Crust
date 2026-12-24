import Quantum.Proof.WalkDefs
import Common.Prog
/-! # HashChain on a finite run: databases that hold a clash or a witness, and the chances of new values -/
noncomputable section
set_option linter.unusedSectionVars false
open Classical Finset
namespace Common.Walk.LinkRun
open Compressed
variable {C V T : Type} [Fintype C] [Fintype V] [Nonempty V] {D D' E : DB C V} {j : C} {u : V}

theorem mem_entries {a : C × V} : a ∈ entries D ↔ D a.1 = some a.2 := by simp [entries]
theorem mem_put (hE : E j = none) {a : C × V} : a ∈ entries (E.put j u) ↔ a = (j, u) ∨ a ∈ entries E := by
  obtain ⟨c, v⟩ := a
  simp only [mem_entries, DB.put, Prod.mk.injEq]
  by_cases h : c = j
  · subst h; simp [hE, eq_comm]
  · simp [h]
theorem entries_mono (h : D.Within D') : entries D ⊆ entries D' := fun _ ha =>
  mem_entries.2 (h _ _ (mem_entries.1 ha))
theorem entries_put (hE : E j = none) : entries E ⊆ entries (E.put j u) := fun _ ha => (mem_put hE).2 (.inr ha)
theorem put_drop (h : D j = some u) : (D.drop j).put j u = D := by simp [DB.put, DB.drop, ← h]
theorem drop_self : (D.drop j) j = none := by simp [DB.drop]
theorem mem_drop {a : C × V} (ha : a ∈ entries D) (h : a.1 ≠ j) : a ∈ entries (D.drop j) := by
  rw [mem_entries] at *; simp [DB.drop, h, ha]
theorem ne_of_mem (hE : E j = none) {a : C × V} (ha : a ∈ entries E) : a.1 ≠ j := by
  rintro rfl; rw [mem_entries, hE] at ha; cases ha
theorem card_entries {s : ℕ} (h : D.AtMost s) : (entries D).card ≤ s := by
  have i : Set.InjOn Prod.fst (entries D : Set (C × V)) := by
    rintro ⟨c, v⟩ ha ⟨c', v'⟩ hb (rfl : c = c')
    have h1 := mem_entries.1 ha; have h2 := mem_entries.1 hb
    simp only at h1 h2
    rw [h1] at h2; cases h2; rfl
  have e : (((entries D).image Prod.fst : Finset C) : Set C) ⊆ {c | D c ≠ none} := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hc
    simp [mem_entries.1 ha]
  have := (Set.encard_le_encard e).trans h
  rw [Set.encard_coe_eq_coe_finsetCard, card_image_of_injOn i] at this
  exact_mod_cast this
theorem atMost_of_put {s : ℕ} (h : (E.put j u).AtMost s) : E.AtMost s := by
  refine (Set.encard_le_encard fun c hc => ?_).trans h
  by_cases e : c = j
  · subst e; simp [DB.put]
  · simpa [DB.put, e] using hc

/-! ## Chances -/
theorem chance_mono {S S' : Set V} (h : S ⊆ S') : (chance S : ℝ) ≤ chance S' := by
  rw [chance_eq, chance_eq]
  refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) card_pos'.le
  by_cases hu : u ∈ S
  · simp [hu, h hu]
  · simp only [hu, if_false]; split_ifs <;> norm_num
theorem chance_empty : (chance (∅ : Set V) : ℝ) = 0 := by simp [chance_eq]
theorem chance_of_unif {S : Set V} {x : ℝ} (hx : 0 ≤ x) (h : (unif V).toOuterMeasure S ≤ .ofReal x) :
    (chance S : ℝ) ≤ x := by
  rw [PMF.toOuterMeasure_uniformOfFintype_apply] at h
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal hx, ENNReal.toReal_div] at this
  refine le_trans (le_of_eq ?_) this
  simp [chance, Set.ncard_eq_toFinset_card', Set.toFinset_card]
theorem chance_heads (head : V → T) {γ : ℝ} (h : ∀ t, (chance {y | head y = t} : ℝ) ≤ γ) (H : Finset T) :
    (chance {y | head y ∈ H} : ℝ) ≤ H.card * γ := by
  have : (chance {y | head y ∈ H} : ℝ) ≤ ∑ t ∈ H, (chance {y | head y = t} : ℝ) := by
    simp only [chance_eq]
    rw [← sum_div, sum_comm]
    refine div_le_div_of_nonneg_right (sum_le_sum fun u _ => ?_) card_pos'.le
    by_cases hu : head u ∈ H <;> simp [hu, sum_ite_eq]
  exact this.trans ((sum_le_card_nsmul _ _ _ fun t _ => h t).trans_eq (nsmul_eq_mul _ _))

variable (Γ : HashChain.Game Unit C V T) {z : HashChain.Sizes}
/-- The database holds a witness whose last point meets p. -/
def Has (p : C → Prop) (D : DB C V) : Prop := ∃ W ⊆ entries D, ∃ x, Γ.wit () W x ∧ p x
def Cl (D : DB C V) : Prop := HashChain.Clash Γ.head (entries D)
def Bad (p : C → Prop) (D : DB C V) : Prop := Cl Γ D ∨ Has Γ p D
/-- The heads of the entries of E, and the heads that the points of E name. -/
def heads (E : DB C V) : Finset T := (entries E).image fun a => Γ.head a.2
def named (E : DB C V) : Finset T := (entries E).biUnion fun a => Γ.names () a.1
variable {Γ} {p p' : C → Prop}
theorem Bad.mono (h : Bad Γ p D) (hD : entries D ⊆ entries D') (hp : ∀ x, p x → p' x) : Bad Γ p' D' := by
  rcases h with ⟨a, ha, b, hb, h⟩ | ⟨W, hW, x, h, hx⟩
  · exact .inl ⟨a, hD ha, b, hD hb, h⟩
  · exact .inr ⟨W, hW.trans hD, x, h, hp x hx⟩
theorem gamma_nonneg (hΓ : Γ.Ok z) : 0 ≤ z.γ := by
  by_contra h
  have := hΓ.spread (Γ.head (Classical.arbitrary V))
  rw [ENNReal.ofReal_of_nonpos (not_le.1 h).le, nonpos_iff_eq_zero, PMF.toOuterMeasure_apply_eq_zero_iff] at this
  exact Set.disjoint_left.1 this (PMF.mem_support_uniformOfFintype (Classical.arbitrary V)) rfl
theorem chance_head (hΓ : Γ.Ok z) (t : T) : (chance {y | Γ.head y = t} : ℝ) ≤ z.γ :=
  chance_of_unif (gamma_nonneg hΓ) (hΓ.spread t)
theorem card_heads {s : ℕ} (h : E.AtMost s) : (heads Γ E).card ≤ s := card_image_le.trans (card_entries h)
theorem card_named (hΓ : Γ.Ok z) {s : ℕ} (h : E.AtMost s) : (named Γ E).card ≤ s * z.ν :=
  (card_biUnion_le_card_mul _ _ _ fun a _ => hΓ.few () a.1).trans (Nat.mul_le_mul_right _ (card_entries h))
/-- A new clash reads the head of an entry of E. -/
theorem new_clash (hE : E j = none) (h0 : ¬ Cl Γ E) (h : Cl Γ (E.put j u)) : Γ.head u ∈ heads Γ E := by
  obtain ⟨a, ha, b, hb, hn, he⟩ := h
  rcases (mem_put hE).1 ha with rfl | ha <;> rcases (mem_put hE).1 hb with rfl | hb
  · exact (hn rfl).elim
  · exact mem_image.2 ⟨b, hb, he.symm⟩
  · exact mem_image.2 ⟨a, ha, he⟩
  · exact (h0 ⟨a, ha, b, hb, hn, he⟩).elim
/-- A new entry of a witness that is not last has a head that a point of E names. -/
theorem new_named (hΓ : Γ.Ok z) (hE : E j = none) {W : Finset (C × V)} {x : C} (hW : W ⊆ entries (E.put j u))
    (h : Γ.wit () W x) (h0 : ¬ W ⊆ entries E) (hx : x ≠ j) : Γ.head u ∈ named Γ E := by
  obtain ⟨a, ha, hn⟩ := not_subset.1 h0
  obtain rfl := ((mem_put hE).1 (hW ha)).resolve_right hn
  obtain ⟨b, hb, hbj, hh⟩ := hΓ.linked () W x h _ ha hx.symm
  refine mem_biUnion.2 ⟨b, ((mem_put hE).1 (hW hb)).resolve_left ?_, hh⟩
  rintro rfl; exact hbj rfl
/-- The values that end a witness at j are rare. -/
theorem chance_last (hΓ : Γ.Ok z) {ε : ℝ} (hε : 0 ≤ ε) (hz : ∀ r < z.R, z.ε r ≤ ε) (hE : E j = none) (h0 : ¬ Cl Γ E) :
    (chance {u | ∃ W ⊆ entries (E.put j u), Γ.wit () W j} : ℝ) ≤ if (Γ.part () j).isSome then ε else 0 := by
  cases hr : Γ.part () j with
  | none =>
    refine (chance_mono (S' := ∅) fun u hu => ?_).trans chance_empty.le
    obtain ⟨W, _, h⟩ := hu
    have := (hΓ.last () W j h).2
    simp [hr] at this
  | some r =>
    have := hΓ.rare () (entries E) j r (fun a ha b hb e => ?_) h0 (fun y hy => ne_of_mem hE hy rfl) hr
    · refine le_trans (chance_mono fun u hu => ?_)
        (chance_of_unif hε (this.trans (ENNReal.ofReal_le_ofReal (hz r (hΓ.parts () j r hr)))))
      obtain ⟨W, hW, h⟩ := hu
      exact ⟨W, fun a ha => mem_insert.2 ((mem_put hE).1 (hW ha)), h⟩
    · obtain ⟨c, v⟩ := a; obtain ⟨c', v'⟩ := b
      obtain rfl : c = c' := e
      have h1 := mem_entries.1 ha; have h2 := mem_entries.1 hb
      simp only at h1 h2
      rw [h1] at h2; cases h2; rfl
/-- A witness has at most R + l entries. -/
theorem card_wit (hΓ : Γ.Ok z) {W : Finset (C × V)} {x : C} (h : Γ.wit () W x) : W.card ≤ z.R + z.l := by
  have a1 : (W.filter fun a => ¬ Γ.part () a.1 = none).card ≤ (range z.R).card := by
    refine card_le_card_of_injOn (fun a => (Γ.part () a.1).getD 0) (fun a ha => ?_) (fun a ha b hb e => ?_)
    · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 ha).2
      simpa [hr] using hΓ.parts () _ r hr
    · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 ha).2
      obtain ⟨r', hr'⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hb).2
      simp only [hr, hr', Option.getD_some] at e
      exact hΓ.one () W x h a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 (by simp [hr]) (by rw [hr, hr', e])
  have a2 : (W.filter fun a => Γ.part () a.1 = none).card ≤ z.l := by convert hΓ.rest () W x h
  have a3 := card_filter_add_card_filter_not (s := W) fun a => Γ.part () a.1 = none
  rw [card_range] at a1
  omega
end Common.Walk.LinkRun
