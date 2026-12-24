import RobustTables.Proof.Luck.Plan
import RobustTables.Proof.Luck.Flat

/-! # Calls that come after the roots rarely meet them -/
noncomputable section
namespace RobustTables.Luck
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
open scoped ENNReal
namespace Late

section General
variable {Z : Type} {V : Z → Type}
/-- The table `T'` is `T` with the value `v` at `z`. -/
def Put (T T' : Tab V) (z : Z) (v : V z) : Prop := T' z = some v ∧ ∀ y, y ≠ z → T' y = T y
theorem filled_off {K : Z → Prop} {T T' : Tab V} {z : Z} {v : V z} (h : Put T T' z v) (hz : ¬ K z) : filled K T' = filled K T := by
  unfold filled; congr 1; ext y
  by_cases e : y = z
  · subst e; simp [hz]
  · simp [h.2 y e]
theorem filled_on {K : Z → Prop} {T T' : Tab V} {z : Z} {v : V z} (h : Put T T' z v) (hz : K z) (e₀ : T z = none) : filled K T' = filled K T + 1 := by
  unfold filled
  rw [← Set.encard_insert_of_notMem (a := z) (by simp [e₀])]
  congr 1; ext y
  by_cases e : y = z
  · subst e; simp [hz, h.1]
  · simp [h.2 y e, e]
/-- A potential on the table falls at a call if it falls at each new cell. -/
theorem step_le {ν : (z : Z) → PMF (V z)} {P : Z → Prop} {g : (z : Z) → V z} {Ψ : Tab V → ℝ≥0∞} (z : Z) (T : Tab V)
    (h : ¬ P z → T z = none → ∀ put : V z → Tab V, (∀ v, Put T (put v) z v) → mean (ν z) (fun v => Ψ (put v)) ≤ Ψ T) :
    mean (mixed ν P g z T) (fun r => Ψ r.2) ≤ Ψ T := by
  by_cases hz : P z
  · rw [mixed_fixed ν P g hz, mean_pure]
  · rcases e : T z with _ | v
    · rw [mixed_none ν P g hz e, mean_map]
      exact h hz e (fun v => update T z (some v)) fun v => ⟨by simp, fun y hy => by simp [update_of_ne hy]⟩
    · rw [mixed_some ν P g hz e, mean_pure]
theorem zip_unique {α β : Type} {l : List α} (hn : l.Nodup) {l' : List β} {a : α} {d d' : β} (h : (a, d) ∈ l.zip l') (h' : (a, d') ∈ l.zip l') : d = d' := by
  induction l generalizing l' with
  | nil => simp at h
  | cons x l ih =>
    cases l' with
    | nil => simp at h
    | cons y l' =>
      rw [List.nodup_cons] at hn
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h h'
      rcases h with ⟨e, f⟩ | h <;> rcases h' with ⟨e', f'⟩ | h'
      · rw [f, f']
      · exact absurd (e ▸ (List.of_mem_zip h').1) hn.1
      · exact absurd (e' ▸ (List.of_mem_zip h).1) hn.1
      · exact ih hn.2 h h'
end General

variable {p : Profile} {X : Firm p} {C : Finset p.Party} {R : Roots X} {T T' : Tabs X} {ε : ℝ}
theorem leaves_nodup (ok : X.Ok ε) (b : Name) (j : p.Party) : (X.leaves b j).Nodup := by
  refine List.Nodup.filter _ ((ok.items b).1.filterMap fun y y' a h h' => ?_)
  cases y <;> cases y' <;> simp_all
theorem batch_of_leaves (ok : X.Ok ε) {a b : Name} {j : p.Party} (h : a ∈ X.leaves b j) : X.batch (.attempt a) = b := by
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.1 (List.mem_filter.1 h).1
  cases y <;> simp at e
  exact ((ok.items b).2 _).1 (e ▸ hy)
theorem late_off {z : Cell X} {v : z.Val} (h : Put T T' z v) (hz : ¬ MineCell C z) (l : Late C R T') : Late C R T := by
  have e (x : X.Early) (hx : Mine C x) : T' (fore x) = T (fore x) := h.2 _ fun e => hz ⟨x, e.symm, hx⟩
  obtain ⟨b, j, hj, ⟨l, r, h1, h2, h3⟩ | ⟨l, a, d, s, m, h1, h2, h3, h4⟩⟩ := l
  · exact ⟨b, j, hj, .inl ⟨l, r, h1, e (.root b j l) hj ▸ h2, h3⟩⟩
  · exact ⟨b, j, hj, .inr ⟨l, a, d, s, m, h1, h2, e (.leaf a j s m) hj ▸ h3, h4⟩⟩
theorem late_root {b j l} {v : Dig} (h : Put T T' (fore (.root b j l)) v) (hl : Late C R T') : Late C R T ∨ v ∈ {d | (R b).1 j = some d} := by
  obtain ⟨b', j', hj, ⟨l', r, h1, h2, h3⟩ | ⟨l', a, d, s, m, h1, h2, h3, h4⟩⟩ := hl
  · by_cases e : (fore (.root b' j' l') : Cell X) = fore (.root b j l)
    · simp only [Sum.inr.injEq, Sum.inl.injEq, Early.root.injEq] at e
      obtain ⟨rfl, rfl, rfl⟩ := e
      have : some r = some v := h2.symm.trans h.1
      exact .inr (h1.trans this)
    · exact .inl ⟨b', j', hj, .inl ⟨l', r, h1, h.2 _ e ▸ h2, h3⟩⟩
  · exact .inl ⟨b', j', hj, .inr ⟨l', a, d, s, m, h1, h2, h.2 (fore (.leaf a j' s m)) (by simp) ▸ h3, h4⟩⟩
theorem late_leaf {a j s m} {v : Dig} (h : Put T T' (fore (.leaf a j s m)) v) (hl : Late C R T') :
    Late C R T ∨ v ∈ {d | ∃ b l, (R b).2 (.root b j l) ≠ none ∧ (a, d) ∈ (X.leaves b j).zip l} := by
  obtain ⟨b', j', hj, ⟨l', r, h1, h2, h3⟩ | ⟨l', a', d, s', m', h1, h2, h3, h4⟩⟩ := hl
  · exact .inl ⟨b', j', hj, .inl ⟨l', r, h1, h.2 (fore (.root b' j' l')) (by simp) ▸ h2, h3⟩⟩
  · by_cases e : (fore (.leaf a' j' s' m') : Cell X) = fore (.leaf a j s m)
    · simp only [Sum.inr.injEq, Sum.inl.injEq, Early.leaf.injEq] at e
      obtain ⟨rfl, rfl, rfl, rfl⟩ := e
      have : some d = some v := h3.symm.trans h.1
      exact .inr ⟨b', l', h1, Option.some.inj this ▸ h2⟩
    · exact .inl ⟨b', j', hj, .inr ⟨l', a', d, s', m', h1, h2, h.2 _ e ▸ h3, h4⟩⟩
/-- A leaf has at most one value to meet for each root that was called. -/
theorem targets (ok : X.Ok ε) (hR : ∀ b, Holds C (R b).2 T) (a : Name) {j : p.Party} (hj : j ∈ C) :
    {d | ∃ b l, (R b).2 (.root b j l) ≠ none ∧ (a, d) ∈ (X.leaves b j).zip l}.encard ≤ filled (MineCell C) T := by
  let f : Dig → Cell X := fun d => if h : ∃ y : Name × List Dig, (R y.1).2 (.root y.1 j y.2) ≠ none ∧ (a, d) ∈ (X.leaves y.1 j).zip y.2 then
    fore (.root h.choose.1 j h.choose.2) else fore (.root 0 j [])
  have spec (d : Dig) (hd : ∃ b l, (R b).2 (.root b j l) ≠ none ∧ (a, d) ∈ (X.leaves b j).zip l) :
      ∃ b l, f d = fore (.root b j l) ∧ (R b).2 (.root b j l) ≠ none ∧ (a, d) ∈ (X.leaves b j).zip l := by
    obtain ⟨b, l, h⟩ := hd
    have h' : ∃ y : Name × List Dig, (R y.1).2 (.root y.1 j y.2) ≠ none ∧ (a, d) ∈ (X.leaves y.1 j).zip y.2 := ⟨(b, l), h⟩
    exact ⟨_, _, dif_pos h', h'.choose_spec⟩
  refine Set.encard_le_encard_of_injOn (f := f) (fun d hd => ?_) fun d hd d' hd' e => ?_
  · obtain ⟨b, l, e, h, -⟩ := spec d hd
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 h
    rw [e]
    exact ⟨⟨_, rfl, hj⟩, by rw [hR b (.root b j l) v hj hv]; simp⟩
  · obtain ⟨b, l, e1, -, h⟩ := spec d hd
    obtain ⟨b', l', e2, -, h'⟩ := spec d' hd'
    rw [e1, e2] at e
    simp only [Sum.inr.injEq, Sum.inl.injEq, Early.root.injEq] at e
    obtain ⟨rfl, -, rfl⟩ := e
    exact zip_unique (leaves_nodup ok b j) h h'
/-- A new cell of a cheater with few values to meet. -/
theorem new_le {h' : ℕ} (put : Dig → Tabs X) (S : Set Dig) (hS : S.encard ≤ filled (MineCell C) T + 1)
    (hf : ∀ v, filled (MineCell C) (put v) = filled (MineCell C) T + 1) (hl : ∀ v, Late C R (put v) → Late C R T ∨ v ∈ S) :
    mean (unif Dig) (fun v => lateCost C h' R (put v)) ≤ lateCost C h' R T := by
  by_cases ho : (h' : ℕ∞) < filled (MineCell C) T + 1
  · exact mean_le _ fun v _ => by rw [lateCost, if_pos (hf v ▸ ho)]; exact zero_le
  have hle := not_lt.1 ho
  obtain ⟨k, hk⟩ : ∃ k : ℕ, filled (MineCell C) T = k :=
    ⟨_, (ENat.coe_toNat (ne_top_of_le_ne_top (ENat.coe_ne_top h') (le_self_add.trans hle))).symm⟩
  rw [hk] at hle hS
  have hk' : k + 1 ≤ h' := by exact_mod_cast hle
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk'
  have c1 (v) : lateCost C (k + 1 + n) R (put v) ≤
      (ind (Late C R T) + (((k + 1 + n : ℕ) : ℝ≥0∞) + 1) / 2 ^ 512 * n) + ind (v ∈ S) := by
    rw [lateCost, if_neg (hf v ▸ ho), hf v, hk]
    have : ((k + 1 + n : ℕ) : ℝ≥0∞) - (((k : ℕ∞) + 1 : ℕ∞) : ℝ≥0∞) = n := by
      rw [← Nat.cast_succ, ENat.toENNReal_coe, ← ENNReal.natCast_sub]; congr 1; omega
    rw [this, add_right_comm (ind (Late C R T))]
    exact add_le_add_left ((ind_mono (hl v)).trans (ind_or_le _ _)) _
  have c2 : lateCost C (k + 1 + n) R T = ind (Late C R T) + (((k + 1 + n : ℕ) : ℝ≥0∞) + 1) / 2 ^ 512 * (n + 1) := by
    rw [lateCost, if_neg (by rw [hk]; exact_mod_cast (by omega : ¬ k + 1 + n < k)), hk, ENat.toENNReal_coe, ← ENNReal.natCast_sub]
    congr 2; rw [← Nat.cast_succ]; congr 1; omega
  refine (mean_mono _ fun v _ => c1 v).trans ?_
  rw [mean_add, mean_const, c2, mul_add, mul_one, add_assoc]
  refine add_le_add_right (add_le_add_right ?_ _) _
  refine (mean_unif_set S (k + 1) (by exact_mod_cast hS)).trans ?_
  rw [card_Dig]
  exact ENNReal.div_le_div_right (by exact_mod_cast (by omega : k + 1 ≤ k + 1 + n + 1)) _
end Late
open Late

theorem lateFalls : LateFalls := fun p X ε C g H ν h' R α c T ok hR => by
  refine mean_le_inv (h := ahead H ν g) (Ψ := lateCost C h' R) (Inv := fun T => ∀ b, Holds C (R b).2 T) (fun z T hT r hr b x v hx e => ?_)
    (fun z T hT => step_le z T fun hz e put hp => ?_) c hR
  · exact grown_mixed (c := call z) (by rwa [lawWith_call]) _ _ (hT b x v hx e)
  by_cases hm : MineCell C z
  · obtain ⟨x, rfl, hx⟩ := hm
    cases x with
    | leaf a j s m =>
      exact new_le put _ ((targets ok hT a hx).trans le_self_add) (fun v => filled_on (hp v) ⟨_, rfl, hx⟩ e) fun v => late_leaf (hp v)
    | root b j l =>
      refine new_le put _ ?_ (fun v => filled_on (hp v) ⟨_, rfl, hx⟩ e) fun v => late_root (hp v)
      refine le_trans (Set.encard_le_one_iff_subsingleton.2 fun d hd d' hd' => ?_) le_add_self
      exact Option.some.inj (hd.symm.trans hd')
    | _ => exact hx.elim
  · refine mean_le _ fun v _ => ?_
    unfold lateCost
    rw [filled_off (hp v) hm]
    split
    · exact le_rfl
    · exact add_le_add_left (ind_mono (late_off (hp v) hm)) _

end RobustTables.Luck
