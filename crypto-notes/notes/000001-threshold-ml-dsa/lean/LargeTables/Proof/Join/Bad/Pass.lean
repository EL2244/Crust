import LargeTables.Proof.Join.Bad.Start

/-! # Passes keep the invariant, but for an early name -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}
variable {c : ℕ} {s : F.Home} {f : F.setting.Func} {T T' : Tb F}

theorem order_of {i n rid} {B : F.setting.Record} (hj : f.joined i n = some rid) (hB : f.records rid = some B) {x} (hx : B.x = .inl x) : orderOf f i n = some x.1 := by
  simp only [orderOf, hj, hB, Option.bind_some]; rw [hx]; rfl
/-- A first pass, with the outputs o. -/
theorem first_keeps (ok : Setup F X C C') (h : Inv C C' X key c s f T) {i n rid g o f'} {B : F.setting.Record} (hB : f.records rid = some B) (fresh : B.first = none)
    (made : f.made g = none) (hf : f' = firstAt f i n rid g B o) (ad : Adds (fun z => ∃ a b e, z = primed (.chain a b e)) T T') (ld : Leads T' rid g)
    (reach : Reach C C' X (star C' false key) (shownKey key) (s, f')) (cl : Cleared key c f T')
    (new : ∀ x, B.x = .inl (.first, x) → ∃ Old, #Old ≤ c ∧ Clear key f' T' g Old) : Inv C C' X key c s f' T' := by
  have so := h.sound.resolve_left Bool.false_ne_true
  have e : Ext f T f' T' := ⟨fun g' o' i => by rw [hf]; exact (update_of_ne (fun n => by simp [n, made] at i) ..).trans i, ad.1⟩
  have recs {rid' B'} (i : f'.records rid' = some B') : f.records rid' = some B' ∨ (rid' = rid ∧ B' = { B with first := some g }) := by
    rw [hf] at i
    by_cases n : rid' = rid
    · subst n; simp only [firstAt, update_self, Option.some.injEq] at i; exact .inr ⟨rfl, i.symm⟩
    · exact .inl (by simpa only [firstAt, update_of_ne n] using i)
  have ps {o' g'} (i : Passed f' o' g') : Passed f o' g' ∨ (g' = g ∧ ∃ x, B.x = .inl (o', x)) := by
    obtain ⟨rid', B', x, a, b, d⟩ := i
    rcases recs a with a | ⟨-, rfl⟩
    · exact .inl ⟨rid', B', x, a, b, d⟩
    · exact .inr ⟨(Option.some.inj d).symm, x, b⟩
  have up {o' g'} (i : Passed f o' g') : Passed f' o' g' := by
    obtain ⟨rid', B', x, a, b, d⟩ := i
    refine ⟨rid', B', x, ?_, b, d⟩
    rw [hf]; exact (update_of_ne (fun n => by rw [n, hB] at a; cases a; simp [fresh] at d) ..).trans a
  have md {o' g'} (i : Passed f o' g') := made_of_passed h.reach ok (rewrites_setKey key) i
  have sec {rid' B' g' o' x} (a : f.records rid' = some B') (k : B'.x = .inl (.second g' o', x)) : o' = trueOpened f' g' :=
    (so.1 rid' B' g' o' x a k).trans (e.opened (md (h.reach.second_first a k))).symm
  refine h.next e reach (fun rid' B' i => ?_) (fun rid' B' g' i k => ?_) (fun _ => le_rfl) (fun l i k y n => .inl ?_) (fun _ => .inl rfl) (fun rid' B' g' o' x i k => ?_)
    (fun g' i => ?_) (.inr ⟨fun rid' B' g' o' x i k => ?_, fun n => ⟨(so.2.1 n).1, fun g₁ o₁ g₂ i => ?_⟩, so.2.2⟩)
  · rcases recs i with i | ⟨rfl, rfl⟩
    exacts [ad.1 _ _ (h.named rid' B' i), ad.1 _ _ (h.named rid' B hB)]
  · rcases recs i with i | ⟨rfl, rfl⟩
    · exact (h.leads rid' B' g' i k).mono ad
    · cases k; exact ld
  · rwa [macAt, ← ad.2 _ (by rintro ⟨_, _, _, e⟩; cases e)]
  · rcases recs i with i | ⟨rfl, rfl⟩
    exacts [h.top rid' B' g' o' x i k, h.top rid' B g' o' x hB k]
  · rcases ps i with i | ⟨rfl, x, i⟩
    · obtain ⟨Old, n, k⟩ := cl g' i; exact ⟨Old, n, e.clear (md i) k⟩
    · exact new x i
  · rcases recs i with i | ⟨rfl, rfl⟩
    exacts [sec i k, sec hB k]
  · obtain ⟨j, g₀, o₀, g₃, hold⟩ := h.reach.2.seeded n
    have old := hold.passed h.reach.1
    obtain ⟨-, -, rfl⟩ := reach.one_second ok (up old) i
    rw [e.slotsAt (md old)]; exact (so.2.1 n).2 _ _ _ old

variable {d : F.Dg → Option (Items F)}
/-- The end of a pass, by its cases. -/
theorem pass_keeps (ok : Setup F X C C') (h : Inv C C' X key c s f T) (i n e a y) :
    ∀ r ∈ (lawWith (ro law) (mid C C' N X ν key (.engine (.pass i n e a y)) (s, f, d)) T).support, Cleared key c f r.2 → used r.2 ≤ c →
      (∀ g, Passed r.1.2.2.1 .first g → ¬ Passed f .first g → ∀ g' x, nameAt r.2 (.inl (.second g' (trueOpened r.1.2.2.1 g), x)) = none) → After C C' X key c r := by
  intro r hr cl few none
  have reach := reach_mid (s := (s, f, d)) ok h _ r hr
  have md {o' g'} (i : Passed f o' g') := made_of_passed h.reach ok (rewrites_setKey key) i
  have hb : ∀ rid B g, f.records rid = some B → B.first = some g → (f.made g).isSome := fun rid B g k m => by
    obtain ⟨⟨x, hx, -⟩, -⟩ := h.reach.1.record rid B k; exact md ⟨rid, B, x.2, k, hx, m⟩
  rw [mid_engine] at hr
  obtain ⟨b, hb', rfl⟩ := mem_lawWith_map.1 hr
  rw [eng_pass (f, d) i n e a y T (fun g k => let ⟨rid, R, _, m, o⟩ := h.reach.1.passed i n g k; hb rid R g m o) hb] at hb'
  split at hb'
  · rename_i rid B hj hB
    have hj : f.joined i n = some rid := hj
    have hB : f.records rid = some B := by have : (f.joined i n).bind f.records = some B := hB; rwa [hj] at this
    split_ifs at hb'
    · obtain ⟨u, hu, hb'⟩ := (PMF.mem_support_bind_iff _ _ _).1 hb'
      obtain ⟨f', hf', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hb'
      obtain ⟨ad, ld, -⟩ := descend_adds e 0 rid u hu
      have mc : ∀ l i j y, ¬ ∃ a b e, (keyed (.mac l i j y) : Z F) = primed (.chain a b e) := by rintro _ _ _ _ ⟨_, _, _, e⟩; cases e
      simp only [afterPass] at hf'
      split_ifs at hf' with k₁ k₂ k₃
      · rw [PMF.mem_support_pure_iff] at hf'; subst hf'
        exact h.quiet ad reach rfl rfl rfl rfl rfl rfl mc cl
      · obtain ⟨piece, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hf'
        refine first_keeps ok h hB k₂.1 k₂.2.1 (o := refill C' _ u.1 _) (by simp only [setKey, firstAt, update_idem]; rfl) ad ld reach cl fun x hx => ?_
        refine clear_now few (none u.1 ⟨rid, { B with first := some u.1 }, x, by simp only [setKey, firstAt, update_self], hx, rfl⟩ fun m => ?_)
        simpa [k₂.2.1] using md m
      · obtain ⟨piece, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hf'
        exact first_keeps ok h hB k₂.1 k₂.2.1 rfl ad ld reach cl fun x hx => (k₃ (order_of hj hB hx)).elim
      · rw [PMF.mem_support_pure_iff] at hf'; subst hf'
        exact h.quiet ad reach rfl rfl rfl rfl rfl rfl mc cl
    · rw [PMF.mem_support_pure_iff] at hb'; subst hb'; exact h
  · rw [PMF.mem_support_pure_iff] at hb'; subst hb'; exact h

end LargeTables.Run.Over.Bad
