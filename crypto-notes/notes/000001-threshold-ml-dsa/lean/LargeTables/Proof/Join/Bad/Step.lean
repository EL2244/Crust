import LargeTables.Proof.Join.Bad.Pass

/-! # The cost of one turn -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}
variable {c l : ℕ} {s : Mid F} {T : Tb F}

/-- The price of an early name, until the first batch has passed. -/
def owed (c : ℕ) (f : F.setting.Func) : ℝ≥0∞ := if ∃ g, Passed f .first g then 0 else c * (1 / 2 ^ 297)
def tests : Move' F → ℕ | .take .. => 1 | _ => 0
/-- A name on the true slots stands in the table. -/
def Early (f : F.setting.Func) (T : Tb F) : Prop := ∃ g, Passed f .first g ∧ ∃ g' x, nameAt T (.inl (.second g' (trueOpened f g), x)) ≠ none
theorem owed_fill (w : Cells F) (f : F.setting.Func) : owed c (fillF C' w f) = owed c f := by simp only [owed, passed_fill]
theorem passed_firstAt {f : F.setting.Func} {i n rid g o o' g'} {B : F.setting.Record} (h : Passed (firstAt f i n rid g B o) o' g') :
    Passed f o' g' ∨ (g' = g ∧ ∃ x, B.x = .inl (o', x)) := by
  obtain ⟨rid', B', x, a, b, d⟩ := h
  by_cases n : rid' = rid
  · subst n; simp only [firstAt, update_self, Option.some.injEq] at a; subst a; exact .inr ⟨(Option.some.inj d).symm, x, b⟩
  · exact .inl ⟨rid', B', x, by simpa only [firstAt, update_of_ne n] using a, b, d⟩
theorem passed_mid (ok : Setup F X C C') (h : Inv C C' X key c s.1 s.2.1 T) (x : Move' F) {o g} (a : Passed s.2.1 o g) :
    ∀ r ∈ (lawWith (ro law) (mid C C' N X ν key x s) T).support, Passed r.1.2.2.1 o g := fun r hr => by
  obtain ⟨rid, B, y, e, ex, eg⟩ := a
  obtain ⟨B', e', -, -, -, k⟩ := (h.reach.grows ok (rewrites_setKey key) (moves_mid ok h x r hr)).records rid B e
  exact ⟨rid, B', y, e', k g eg ▸ ex, k g eg ▸ eg⟩

/-- A turn other than the first pass of a first batch. -/
theorem mid_cost (ok : Setup F X C C') (short : Short key) (h : Inv C C' X key c s.1 s.2.1 T) (x : Move' F) (hx : Brief l x) (few : used T + weight l x ≤ c)
    (old : (∃ i n e a y, x = .engine (.pass i n e a y)) → ∃ g, Passed s.2.1 .first g) :
    mean (lawWith (ro law) (mid C C' N X ν key x s) T) (fun r => ind (¬ After C C' X key c r) + owed c r.1.2.2.1) ≤
      weight l x * price F c + tests x * (1 / Fintype.card F.Mac) + owed c s.2.1 := by
  have pr := priced_mid (C := C) (C' := C') (N := N) (X := X) (ν := ν) (key := key) (c := c) x hx s
  refine (mean_mono _ (g' := fun r => ind (¬ After C C' X key c r) + owed c s.2.1) fun r hr => ?_).trans ((mean_add_const _ _ _).le.trans ?_)
  · refine add_le_add le_rfl ?_; unfold owed
    split_ifs with a b
    · exact zero_le
    · exact zero_le
    · rename_i b; obtain ⟨g, b⟩ := b; exact (a ⟨g, passed_mid ok h x b r hr⟩).elim
    · rfl
  refine add_le_add ?_ le_rfl
  by_cases tk : ∃ j a y, x = .take j a y
  · obtain ⟨j, a, y, rfl⟩ := tk
    exact le_add_left (by simpa only [tests, Nat.cast_one, one_mul] using take_chance ok h short j a y)
  refine le_add_right (h.chance ok _ (·.2) (fun r hr cl => ?_) fun g Old n k => pr.pays T _ g Old n k)
  by_cases ps : ∃ i n e a y, x = .engine (.pass i n e a y)
  · obtain ⟨g₀, h₀⟩ := old ps
    obtain ⟨i, n, e, a, y, rfl⟩ := ps
    refine pass_keeps ok h i n e a y r hr cl ((pr.uses T r hr).trans few) fun g b nb => (nb ?_).elim
    exact (reach_mid ok h _ r hr).one_first ok (passed_mid ok h _ h₀ r hr) b ▸ h₀
  · exact mid_keeps ok h x (fun j a y e => tk ⟨j, a, y, e⟩) (fun i n e a y k => ps ⟨i, n, e, a, y, k⟩) r hr cl

/-- The value at the end of a pass, if no first batch has passed before. -/
def worth (c : ℕ) (f : F.setting.Func) (T : Tb F) : ℝ≥0∞ := if ∃ g, Passed f .first g then ind (Early f T) else c * (1 / 2 ^ 297)
theorem worth_after (ok : Setup F X C C') {s₁ : F.Home} {f : F.setting.Func} (h : Inv C C' X key c s₁ f T) (no : ¬ ∃ g, Passed f .first g) {i n rid g a y U}
    {B : F.setting.Record} (hj : f.joined i n = some rid) (hB : f.records rid = some B) (all : ∀ j ∉ C, (B.priv j).isSome) (few : used U ≤ c) :
    mean (unif (Cells F)) (fun w => mean (afterPass C' key (fillF C' w f) i n rid (((fillF C' w f).records rid).getD B) a y g) fun f' => worth c f' U) ≤ c * (1 / 2 ^ 297) := by
  have same (w : Cells F) : let B' := ((fillF C' w f).records rid).getD B; B'.first = B.first ∧ B'.prog = B.prog ∧ B'.x = B.x := by
    simp only [fillF, hB, Option.map_some, Option.getD_some]; split_ifs <;> exact ⟨rfl, rfl, rfl⟩
  have stay (w : Cells F) {f' : F.setting.Func} (e : f'.records = (fillF C' w f).records) : worth c f' U = c * (1 / 2 ^ 297) :=
    if_neg fun ⟨g, k⟩ => no ⟨g, (passed_fill w).1 (by simpa only [Passed, e] using k)⟩
  by_cases k : B.first ≠ some g ∧ (B.first = none ∧ f.made g = none ∧ B.prog.Within a) ∧ orderOf f i n = some .first
  · obtain ⟨⟨x, hx, hp⟩, -⟩ := h.reach.1.record rid B hB
    have ox : x.1 = .first := Option.some.inj ((order_of hj hB hx).symm.trans k.2.2)
    obtain ⟨o, x⟩ := x; subst ox
    obtain ⟨S, card, hS⟩ := names_few few
    calc _ ≤ mean (unif (Cells F)) fun w => ∑ o ∈ S, (let f' := fillF C' w f; let B' := (f'.records rid).getD B
          mean B.prog.pieces fun piece => ind (trueOpened (setKey C' key (firstAt f' i n rid g B' (B.prog.outs C' (valuesOf C' f' B' piece a) y)) g) g = o)) := by
          refine mean_mono _ fun w _ => ?_
          obtain ⟨e₁, e₂, e₃⟩ := same w
          rw [afterPass, if_neg (e₁ ▸ k.1), if_pos ⟨e₁ ▸ k.2.1.1, k.2.1.2.1, e₂ ▸ k.2.1.2.2⟩, mean_map, ← mean_sum, e₂]
          refine mean_mono _ fun piece _ => ?_
          rw [if_pos ((orderOf_fillF ..).trans k.2.2), worth]
          split_ifs
          · by_cases er : Early (setKey C' key (firstAt (fillF C' w f) i n rid g (((fillF C' w f).records rid).getD B)
                (B.prog.outs C' (valuesOf C' (fillF C' w f) (((fillF C' w f).records rid).getD B) piece a) y)) g) U
            · obtain ⟨g₁, p₁, g', z, nm⟩ := id er
              obtain rfl : g₁ = g := (passed_firstAt (i := i) (n := n) (o := fun _ _ _ => none) p₁).elim (fun b => (no ⟨g₁, (passed_fill w).1 b⟩).elim) (·.1)
              rw [ind_pos er]
              exact le_trans (ind_pos rfl).ge (single_le_sum (f := fun o => ind (_ = o)) (fun _ _ => zero_le) (hS _ _ _ nm))
            · rw [ind_neg er]; exact zero_le
          · rename_i b; exact (b ⟨g, rid, { ((fillF C' w f).records rid).getD B with first := some g }, x, by simp only [setKey, firstAt, update_self], e₃.trans hx, rfl⟩).elim
      _ ≤ ∑ _o ∈ S, 1 / 2 ^ 297 := by
          rw [mean_sum]; exact sum_le_sum fun o _ => early_mass ok hB hx hp k.2.1.1 all ok.sets.1 k.2.1.2.2 y o
      _ ≤ _ := by rw [sum_const, nsmul_eq_mul]; gcongr
  · refine mean_le _ fun w _ => mean_le _ fun f' hf' => ?_
    obtain ⟨e₁, e₂, e₃⟩ := same w
    simp only [afterPass] at hf'
    split_ifs at hf' with k₁ k₂ k₃
    · rw [PMF.mem_support_pure_iff] at hf'; subst hf'; exact (stay w rfl).le
    · exact (k ⟨e₁ ▸ k₁, ⟨e₁ ▸ k₂.1, k₂.2.1, e₂ ▸ k₂.2.2⟩, (orderOf_fillF ..).symm.trans k₃⟩).elim
    · obtain ⟨piece, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hf'
      refine (if_neg fun ⟨g', b⟩ => ?_).le
      rcases passed_firstAt b with b | ⟨-, x, b⟩
      · exact no ⟨g', (passed_fill w).1 b⟩
      · exact k₃ ((orderOf_fillF ..).trans (order_of hj hB (e₃.symm.trans b)))
    · rw [PMF.mem_support_pure_iff] at hf'; subst hf'; exact (stay w rfl).le

end LargeTables.Run.Over.Bad
