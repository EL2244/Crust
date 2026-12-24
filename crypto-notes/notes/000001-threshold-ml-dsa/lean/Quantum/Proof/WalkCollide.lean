import Quantum.Proof.WalkCall
import Quantum.Proof.WalkRun
import Quantum.Proof.WalkEdges
/-! # Collide on a finite run -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Compressed
variable {C V B B' B'' : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] [Fintype B'] [Fintype B'']
variable {op : C → Prop} {r r' k : ℕ}

variable {T : Type} {c d n m : ℕ} (t : Run B C V) (ψ : B → ℂ)

/-- Two entries at unequal cells with equal marks. -/
def Clash (f : C → V → T) (D : DB C V) : Prop := ∃ a ∈ entries D, ∃ b ∈ entries D, a.1 ≠ b.1 ∧ f a.1 a.2 = f b.1 b.2

theorem mem_entries {D : DB C V} {a : C × V} : a ∈ entries D ↔ D a.1 = some a.2 := by simp [entries]

theorem clash_within {f : C → V → T} {D D' : DB C V} (h : D.Within D') : Clash f D → Clash f D' := by
  rintro ⟨a, ha, b, hb, hne, he⟩
  exact ⟨a, mem_entries.2 (h _ _ (mem_entries.1 ha)), b, mem_entries.2 (h _ _ (mem_entries.1 hb)), hne, he⟩

theorem within_put {E : DB C V} {j : C} (hj : E j = none) (u : V) : E.Within (E.put j u) := by
  intro x v h
  by_cases hx : x = j
  · subst hx; rw [hj] at h; cases h
  · simp [DB.put, Function.update, hx, h]

theorem put_drop {D : DB C V} {j : C} {u : V} (h : D j = some u) : (D.drop j).put j u = D := by
  funext x
  by_cases hx : x = j
  · subst hx; simp [DB.put, h]
  · simp [DB.put, DB.drop, Function.update, hx]

theorem clash_new {f : C → V → T} {E : DB C V} {j : C} {u : V} (hE : ¬ Clash f E) (hj : E j = none)
    (h : Clash f (E.put j u)) : ∃ a ∈ entries E, a.1 ≠ j ∧ f j u = f a.1 a.2 := by
  obtain ⟨a, ha, b, hb, hne, he⟩ := h
  have key : ∀ x ∈ entries (E.put j u), x = (j, u) ∨ (x ∈ entries E ∧ x.1 ≠ j) := by
    intro x hx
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
  rcases key a ha with rfl | ⟨ha', haj⟩ <;> rcases key b hb with rfl | ⟨hb', hbj⟩
  · exact absurd rfl hne
  · exact ⟨b, hb', hbj, he⟩
  · exact ⟨a, ha', haj, he.symm⟩
  · exact absurd ⟨a, ha', b, hb', hne, he⟩ hE

theorem chance_le_of_subset {S S' : Set V} (h : S ⊆ S') : (chance S : ℝ) ≤ chance S' := by
  rw [chance_eq, chance_eq]
  gcongr with u
  by_cases h1 : u ∈ S
  · simp [h1, h h1]
  · simp only [h1, if_false]; split_ifs <;> norm_num

theorem chance_clash {f : C → V → T} {γ : ℝ} (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ)
    {E : DB C V} {j : C} (hE : ¬ Clash f E) (hj : E j = none) :
    (chance {u | Clash f (E.put j u)} : ℝ) ≤ (entries E).card * γ := by
  rw [chance_eq]
  calc (∑ u, if u ∈ {u | Clash f (E.put j u)} then (1 : ℝ) else 0) / Fintype.card V
      ≤ (∑ u, ∑ a ∈ entries E, if f j u = f a.1 a.2 then (1 : ℝ) else 0) / Fintype.card V := by
        gcongr with u
        simp only [Set.mem_ofPred_eq]
        split_ifs with h
        · obtain ⟨a, ha, _, he⟩ := clash_new hE hj h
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

theorem card_entries_le {D : DB C V} {s : ℕ} (h : Set.encard {c | D c ≠ none} ≤ s) : ((entries D).card : ℝ) ≤ s := by
  have e : (entries D).card = (univ.filter fun c => D c ≠ none).card := by
    refine card_bij (fun a _ => a.1) (fun a ha => by simp [mem_entries.1 ha]) (fun a ha b hb h => ?_) (fun c hc => ?_)
    · have h1 := mem_entries.1 ha
      have h2 := mem_entries.1 hb
      refine Prod.ext h ?_
      rw [h] at h1; rw [h1] at h2; exact Option.some_injective _ h2
    · obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (mem_filter.1 hc).2
      exact ⟨(c, v), mem_entries.2 hv, rfl⟩
  have h2 : ((univ.filter fun c => D c ≠ none).card : ℕ∞) ≤ s := by
    rw [← Set.encard_coe_eq_coe_finsetCard]
    convert h using 2
    ext c; simp
  have h3 : (univ.filter fun c => D c ≠ none).card ≤ s := by exact_mod_cast h2
  rw [e]; exact_mod_cast h3

theorem enc_put {E : DB C V} {j : C} (u : V) {s : ℕ} (hj : E j = none) (hs : (E.put j u).AtMost s) :
    Set.encard {x | E x ≠ none} ≤ s := by
  refine le_trans (Set.encard_le_encard fun x hx => ?_) hs
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hx
  simp [within_put hj u x v hv]

theorem total_nil (t : Run B C V) (Ψ : St B C V) (Rc : DB C V) : t.total (fun _ _ _ => 0) Ψ Rc = 0 := by
  induction t generalizing Ψ Rc with
  | stop => rfl
  | call j next ih => simp [Run.total, ih]
  | step r k m f next ih => simp [Run.total, ih]

theorem collide_run (f : C → V → T) (γ : ℝ) (hγ : 0 ≤ γ)
    (hf : ∀ x x' y', x ≠ x' → (chance {y | f x y = f x' y'} : ℝ) ≤ γ) (hψ : ∑ b, ‖ψ b‖ ^ 2 ≤ 1)
    (hs : t.Sound fun _ => True) (hc : t.Fit (fun _ => false) (start ψ) c d n 0) :
    t.chance ψ (fun D => ∃ a ∈ entries D, ∃ b ∈ entries D, a.1 ≠ b.1 ∧ f a.1 a.2 = f b.1 b.2) ≤ collideRoot c d n γ ^ 2 := by
  have hcn : (0 : ℝ) ≤ (c + n) * γ := by positivity
  have P : Plan (B := B) (C := C) (V := V) (fun _ => True) (fun _ => false) (Clash f) c n 0 (fun _ D => Clash f D)
      √(2 * (c + n) * γ) √((c + n) * γ) (fun _ _ _ => 0) (fun _ _ _ => 0) := by
    refine ⟨⟨Real.sqrt_nonneg _, Real.sqrt_nonneg _, fun _ _ _ => ⟨le_rfl, le_rfl⟩, fun _ _ => rfl⟩, ?_, ?_, ?_, ?_⟩
    · rintro ⟨a, ha, -⟩; simp [entries] at ha
    · exact fun Rc D h hw => clash_within hw h
    · intro Rc _
      have hb : block (fun _ : C => True) Rc = Rc := by funext x; simp [block]
      rw [hb]
      refine rate_mono (Clash f) Rc (c + n) _ ?_ fun E j u _ hj h => clash_within (within_put hj u) h
      have := bil_count (Cre (Clash f) Rc (c + n)) ((c + n) * γ) 2 hcn (fun E j u h => h.2.1) (fun E j => ?_) (fun D => ?_)
      · refine Bil.mono this (fun _ _ _ h => h) (le_of_eq ?_)
        congr 1; push_cast; ring
      · by_cases hne : ∃ u, Cre (Clash f) Rc (c + n) E j u
        · obtain ⟨u0, hu0⟩ := hne
          have hcl : ¬ Clash f E := hu0.2.2.2.1
          have hj : E j = none := hu0.2.1
          refine (chance_le_of_subset fun u hu => hu.2.2.2.2).trans ((chance_clash hf hcl hj).trans ?_)
          have := card_entries_le (enc_put u0 hj hu0.2.2.1)
          push_cast at this ⊢
          exact mul_le_mul_of_nonneg_right this hγ
        · rw [not_exists] at hne
          have : {u | Cre (Clash f) Rc (c + n) E j u} = (∅ : Set V) := by ext u; simp [hne u]
          rw [this]; simp [chance]; positivity
      · by_cases hD : Clash f D
        · obtain ⟨a, ha, b, hb, hne, he⟩ := hD
          have sub : (univ.filter fun j => ∃ u, D j = some u ∧ Cre (Clash f) Rc (c + n) (D.drop j) j u) ⊆ {a.1, b.1} := by
            intro j hj
            obtain ⟨u, -, hcre⟩ := (mem_filter.1 hj).2
            by_contra hx
            simp only [mem_insert, mem_singleton, not_or] at hx
            apply hcre.2.2.2.1
            refine ⟨a, mem_entries.2 ?_, b, mem_entries.2 ?_, hne, he⟩
            · simp [DB.drop, Function.update, Ne.symm hx.1, mem_entries.1 ha]
            · simp [DB.drop, Function.update, Ne.symm hx.2, mem_entries.1 hb]
          exact (card_le_card sub).trans ((card_insert_le _ _).trans (by simp))
        · have : (univ.filter fun j => ∃ u, D j = some u ∧ Cre (Clash f) Rc (c + n) (D.drop j) j u) = ∅ := by
            refine filter_eq_empty_iff.2 fun j _ => ?_
            rintro ⟨u, hu, hcre⟩
            exact hD (put_drop hu ▸ hcre.2.2.2.2)
          rw [this]; simp
    · intro Rc j Ψ hj hs hA hT _
      have hRc : Rc.AtMost n := enc_put (Classical.arbitrary V) hj (hs _).1
      have key := call_three (Clash f) (fun _ => Clash f) Rc j c
        (fun E => if Clash f E then ∅ else {u | Clash f (E.put j u)}) (fun _ => ∅) (fun _ => ∅) ((c + n) * γ) 0 hj hcn le_rfl
        (fun E hEj hW hL => ?_) Ψ hA hT
      · have hw : weight Rc j (fun _ => ∅) Ψ = 0 := by simp [weight]
        simpa [hw] using key
      · by_cases hcl : Clash f E
        · exact Or.inl ⟨hcl, fun u => clash_within (within_put hEj u) hcl, rfl, rfl⟩
        · refine Or.inr ⟨by simp, by simp, by simp, fun u hu => ?_, fun u hu => ?_, ?_, by simp [chance]⟩
          · simpa [hcl] using hu
          · simpa [hcl] using hu
          · simp only [hcl, if_false]
            refine (chance_clash hf hcl hEj).trans ?_
            have hen : Set.encard {x | E x ≠ none} ≤ (c + n : ℕ) := by
              have : {x | E x ≠ none} ⊆ {x | E x ≠ none ∧ Rc x = none} ∪ {x | Rc x ≠ none} := by
                intro x hx; by_cases h : Rc x = none
                · exact Or.inl ⟨hx, h⟩
                · exact Or.inr h
              refine (Set.encard_le_encard this).trans ((Set.encard_union_le _ _).trans ?_)
              have h1 : Set.encard {x | E x ≠ none ∧ Rc x = none} ≤ c := hL
              have h2 : Set.encard {x | Rc x ≠ none} ≤ n := hRc
              push_cast
              exact add_le_add h1 h2
            have := card_entries_le hen
            push_cast at this
            exact mul_le_mul_of_nonneg_right this hγ
  have W := walk P t ψ hs hc
  rw [total_nil, add_zero, Real.sqrt_zero, add_zero] at W
  have hK : 2 * √(2 * (c + n) * γ) * √(d * c) + n * √((c + n) * γ) = collideRoot c d n γ := by
    unfold collideRoot
    rw [mul_assoc 2, ← Real.sqrt_mul (by positivity)]
    congr 3; ring
  rw [hK] at W
  have hM : (0 : ℝ) < Fintype.card (C → V) := by exact_mod_cast Fintype.card_pos
  have hn : nrm (start ψ : St B C V) = Fintype.card (C → V) * ∑ b, ‖ψ b‖ ^ 2 := by
    simp [nrm, start, sum_const, card_univ, nsmul_eq_mul, mul_sum]
  have hR : 0 ≤ collideRoot c d n γ := by unfold collideRoot; positivity
  have hwin : t.win (Clash f) (start ψ) (fun _ => none) ≤ collideRoot c d n γ ^ 2 * nrm (start ψ : St B C V) := by
    by_cases h0 : t.win (Clash f) (start ψ) (fun _ => none) ≤ 0
    · exact h0.trans (mul_nonneg (sq_nonneg _) (nrm_nonneg _))
    · rw [not_le] at h0
      rw [← Real.sq_sqrt h0.le]
      calc √(t.win (Clash f) (start ψ) fun _ => none) ^ 2 ≤ (collideRoot c d n γ * √(nrm (start ψ : St B C V))) ^ 2 :=
            pow_le_pow_left₀ (Real.sqrt_nonneg _) W 2
        _ = collideRoot c d n γ ^ 2 * nrm (start ψ : St B C V) := by
            rw [mul_pow, Real.sq_sqrt (nrm_nonneg _)]
  show t.win (Clash f) (start ψ) (fun _ => none) / Fintype.card (C → V) ≤ collideRoot c d n γ ^ 2
  rw [div_le_iff₀ hM]
  refine hwin.trans ?_
  rw [hn]
  have : 0 ≤ collideRoot c d n γ ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left hψ (mul_nonneg this hM.le)]
end Common.Walk
