import LargeTables.Proof.Join.Bad.Turns

/-! # Starts and quiet turns keep the invariant -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}
variable {c : ℕ} {s : Mid F} {T : Tb F} (ok : Setup F X C C') (h : Inv C C' X key c s.1 s.2.1 T)

theorem passed_joined {f : F.setting.Func} {j rid x prog a} {B : F.setting.Record} (hB : B = (f.records rid).getD { x, prog }) {o g} :
    Passed (joinedAt f j rid B a) o g ↔ Passed f o g := by
  constructor
  · rintro ⟨rid', B', y, e, ex, eg⟩
    by_cases n : rid' = rid
    · subst n
      simp only [joinedAt, update_self, Option.some.injEq] at e; subst e
      cases hr : f.records rid' with
      | none => simp [hB, hr] at eg
      | some B₀ => obtain rfl : B = B₀ := by rw [hB, hr]; rfl
                   exact ⟨rid', B, y, hr, ex, eg⟩
    · exact ⟨rid', B', y, by simpa only [joinedAt, update_of_ne n] using e, ex, eg⟩
  · rintro ⟨rid', B', y, e, ex, eg⟩
    by_cases n : rid' = rid
    · subst n
      obtain rfl : B = B' := by rw [hB, e]; rfl
      exact ⟨rid', { B with priv := update B.priv j (some a) }, y, by simp only [joinedAt, update_self], ex, eg⟩
    · exact ⟨rid', B', y, by simpa only [joinedAt, update_of_ne n] using e, ex, eg⟩
theorem adds_eq {U : Tb F} (e : U = T) : Adds (fun _ => False) T U := e ▸ Adds.refl _ _
include ok h
theorem joined_keeps {j next rid prog a T'} {x : F.Order × (p.Party → F.Dg)} {B : F.setting.Record} (hn : (s.1.stage j).next x.1 = some next)
    (hB : B = (s.2.1.records rid).getD { x := .inl x, prog }) (hx : B.x = .inl x) (ad : Adds (· = primed (.name (.inl x))) T T') (nm : nameAt T' (.inl x) = some rid)
    {s'} (stage : s'.stage = update s.1.stage j next) (sd : s'.seeded = s.1.seeded) (sp : s'.split = s.1.split) (bk : s'.desk = s.1.desk)
    (reach : Reach C C' X (star C' false key) (shownKey key) (s', joinedAt s.2.1 j rid B a)) (cl : Cleared key c s.2.1 T') :
    Inv C C' X key c s' (joinedAt s.2.1 j rid B a) T' := by
  have so := h.sound.resolve_left Bool.false_ne_true
  have e : Ext s.2.1 T (joinedAt s.2.1 j rid B a) T' := ⟨fun _ _ i => i, ad.1⟩
  have recs {rid' B'} (i : (joinedAt s.2.1 j rid B a).records rid' = some B') : s.2.1.records rid' = some B' ∨ (rid' = rid ∧ B'.x = .inl x ∧ B'.first = B.first) := by
    by_cases n : rid' = rid
    · subst n; simp only [joinedAt, update_self, Option.some.injEq] at i; subst i; exact .inr ⟨rfl, hx, rfl⟩
    · exact .inl (by simpa only [joinedAt, update_of_ne n] using i)
  have st := h.reach.2.stage j
  have sec {g o} (i : x.1 = .second g o) : o = trueOpened s.2.1 g ∧ ∀ i, o.number i ≠ 2 ^ 64 - 1 := by
    rw [i] at hn
    cases hs : s.1.stage j <;> rw [hs] at hn st <;> simp only [Stage.next, reduceCtorEq, Option.ite_none_right_eq_some] at hn
    rename_i l o₁ o'
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hn
    obtain ⟨v, hv, rfl⟩ := st.2.2.2.2.2.1
    exact ⟨by rw [(h.shown j l (by rw [hs]; rfl) 0 v (by rw [hv]; rfl)).2, opened_one], h.below j l o₁ _ hs⟩
  have nx : level (s.1.stage j) ≤ level next ∧ Told key s.2.1 T j next := by
    cases hs : s.1.stage j <;> rw [hs] at hn <;> cases hx : x.1 <;> rw [hx] at hn <;>
      simp only [Stage.next, reduceCtorEq, Option.ite_none_right_eq_some, Option.some.injEq] at hn
    · subst hn; exact ⟨le_rfl, told_end rfl⟩
    · obtain ⟨-, rfl⟩ := hn
      exact ⟨le_rfl, fun _ _ _ _ e => (by cases e), fun l e => h.shown j l (by rw [hs]; exact e), fun _ _ _ e => (by cases e)⟩
    · obtain ⟨-, rfl⟩ := hn; exact ⟨le_rfl, told_end rfl⟩
    · obtain ⟨-, rfl⟩ := hn; exact ⟨le_rfl, told_end rfl⟩
  refine h.next e reach (fun rid' B' i => ?_) (fun rid' B' g i k => ?_) (fun i => ?_) (fun l i k y n => .inl ?_) (fun i => ?_) (fun rid' B' g o y i k => ?_)
    (fun g i => ?_) (.inr ⟨fun rid' B' g o y i k => ?_, fun n => ⟨(so.2.1 (sd ▸ n)).1, fun g o g₂ i => (so.2.1 (sd ▸ n)).2 g o g₂ ((passed_joined hB).1 i)⟩, ?_⟩)
  · rcases recs i with i | ⟨rfl, i, -⟩
    · exact ad.1 _ _ (h.named rid' B' i)
    · rwa [i]
  · rcases recs i with i | ⟨rfl, -, i⟩
    · exact (h.leads rid' B' g i k).mono ad
    · cases hr : s.2.1.records rid' with
      | none => simp [i, hB, hr] at k
      | some B₀ => obtain rfl : B = B₀ := by rw [hB, hr]; rfl
                   exact (h.leads rid' B g hr (i ▸ k)).mono ad
  · rw [stage]; by_cases n : i = j
    · rw [n, update_self]; exact nx.1
    · rw [update_of_ne n]
  · rwa [macAt, ← ad.2 _ (by intro e; cases e)]
  · rw [stage]; by_cases n : i = j
    · rw [n, update_self]; exact .inr (nx.2.ext e)
    · exact .inl (update_of_ne n ..)
  · rcases recs i with i | ⟨-, i, -⟩
    · exact h.top rid' B' g o y i k
    · exact (sec (congrArg Prod.fst (Sum.inl.inj (i.symm.trans k)))).2
  · obtain ⟨Old, n, k⟩ := cl g ((passed_joined hB).1 i)
    exact ⟨Old, n, ⟨k.name, k.chain, k.weights⟩⟩
  · rcases recs i with i | ⟨-, i, -⟩
    · exact so.1 rid' B' g o y i k
    · exact (sec (congrArg Prod.fst (Sum.inl.inj (i.symm.trans k)))).1
  · rw [bk, sp]; exact so.2.2

theorem start_keeps (j x) : ∀ r ∈ (lawWith (ro law) (mid C C' N X ν key (.start j x) s) T).support, Cleared key c s.2.1 r.2 → After C C' X key c r := by
  intro r hr cl
  have reach := reach_mid ok h _ r hr
  rw [mid_start] at hr
  split at hr
  · rename_i next hn
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    have eT : a.2 = T := by
      split_ifs at ha
      · exact (mem_lawWith_sample.1 ha).2
      · rw [mem_lawWith_pure.1 ha]
    rw [eT, lawWith_map, PMF.mem_support_map_iff] at hr
    obtain ⟨b, hb, rfl⟩ := hr
    rw [eng_start] at hb
    split at hb
    · rw [mem_lawWith_pure.1 hb]; exact h
    · rename_i y _
      split_ifs at hb
      · obtain ⟨d, hd, rfl⟩ := mem_lawWith_map.1 hb
        rw [lawWith_call] at hd
        obtain ⟨ad, nm, -⟩ := call_adds (primed (.name (.inl x))) d hd
        dsimp only at reach cl ⊢
        by_cases k : ((s.2.1.records d.1).getD { x := Sum.inl x, prog := y.prog }).x = .inl x ∧ ((s.2.1.records d.1).getD { x := Sum.inl x, prog := y.prog }).priv j = none
        · simp only [After, if_pos k, Option.isSome_some, if_true] at reach ⊢
          exact joined_keeps ok h hn rfl k.1 ad nm rfl rfl rfl rfl reach cl
        · simp only [After, if_neg k, Option.isSome_none, Bool.false_eq_true, if_false] at reach ⊢
          exact h.quiet ad reach rfl rfl rfl rfl rfl rfl (fun _ _ _ _ e => by cases e) cl
      · rw [mem_lawWith_pure.1 hb]; exact h
  · rw [mem_lawWith_pure.1 hr]; exact h

/-- All turns but takes and passes. -/
theorem mid_keeps (x : Move' F) (h₁ : ∀ j a y, x ≠ .take j a y) (h₂ : ∀ i n e a y, x ≠ .engine (.pass i n e a y)) :
    ∀ r ∈ (lawWith (ro law) (mid C C' N X ν key x s) T).support, Cleared key c s.2.1 r.2 → After C C' X key c r := by
  intro r hr cl
  have reach := reach_mid ok h _ r hr
  have one {z : Z F} {d} (hd : d ∈ (lawWith (ro law) (call (R := ZV F) z) T).support) : Adds (· = z) T d.2 := (call_adds z d (by rwa [lawWith_call] at hd)).1
  cases x with
  | key | share | matrix => rw [mem_lawWith_pure.1 hr]; exact h
  | start j x => exact start_keeps ok h j x r hr cl
  | collect j n => exact collect_keeps ok h j n r hr cl
  | take j a y => exact (h₁ _ _ _ rfl).elim
  | draw j =>
    rw [mid_draw, eng_draw] at hr
    obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hr
    split_ifs at hb
    · obtain ⟨d, hd, rfl⟩ := mem_lawWith_map.1 hb
      obtain e := (mem_lawWith_sample.1 hd).2
      exact h.quiet (adds_eq e) reach rfl rfl rfl rfl rfl rfl (fun _ _ _ _ => id) cl
    · rw [mem_lawWith_pure.1 hb]; exact h
  | weights g =>
    rw [mid_weights] at hr
    obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hr
    exact h.quiet (one (z := keyed (.weights g)) hb) reach rfl rfl rfl rfl rfl rfl (fun _ _ _ _ e => by cases e) cl
  | move x =>
    by_cases k : ∃ κ l i, x = .late (.plus κ l i)
    · obtain ⟨κ, l, i, rfl⟩ := k
      rw [mid_plus] at hr
      obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hr
      exact h.quiet (adds_eq (mem_lawWith_sample.1 hb).2) reach rfl rfl rfl rfl rfl rfl (fun _ _ _ _ => id) cl
    · rw [mid_move _ _ _ _ _ _ _ _ fun κ l i e => k ⟨κ, l, i, e⟩] at hr
      obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hr
      exact h.quiet (move_adds b hb) reach rfl rfl rfl rfl rfl (((move_keeps C N _ ν _ x).via _).mem _ T b hb).2 (fun _ _ _ _ e => e.2 _ rfl) cl
  | engine z =>
    rw [mid_engine] at hr
    obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hr
    cases z with
    | hash z =>
      rw [eng_hash] at hb
      obtain ⟨d, hd, rfl⟩ := mem_lawWith_map.1 hb
      exact h.quiet (one hd) reach rfl rfl rfl rfl rfl rfl (fun _ _ _ _ e => by cases e) cl
    | pass i n e a y => exact (h₂ _ _ _ _ _ rfl).elim
    | ready => rw [mem_lawWith_pure.1 hb] at reach ⊢; exact h.quiet (.refl (fun _ => False) T) reach rfl rfl rfl rfl rfl rfl (fun _ _ _ _ => id) h.clear
    | points | chosen => rw [mem_lawWith_pure.1 hb]; exact h

end LargeTables.Run.Over.Bad
