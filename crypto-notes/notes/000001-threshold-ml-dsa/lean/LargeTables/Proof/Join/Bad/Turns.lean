import LargeTables.Proof.Join.Bad.Lists

/-! # Turns other than passes keep the invariant -/
noncomputable section
namespace LargeTables.Run.Over.Bad
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame
open MoulinTables (Shares KeyTest)
open scoped ENNReal
variable {p : Profile} {F : Frame p} {C C' : Finset p.Party} {N : ℕ} {X : F.Rules} {ν : Shares → PMF Pair} {key : KeyOnly.Key}
variable {c : ℕ} {s : Mid F} {T : Tb F} (ok : Setup F X C C') (h : Inv C C' X key c s.1 s.2.1 T)

/-- The invariant at the end of a turn. -/
abbrev After (C C' : Finset p.Party) (X : F.Rules) (key : KeyOnly.Key) (c : ℕ) {β : Type} (r : (β × Mid F) × Tb F) : Prop := Inv C C' X key c r.1.2.1 r.1.2.2.1 r.2
/-- The table at the end is clear for the first batch that had passed. -/
abbrev Cleared (key : KeyOnly.Key) (c : ℕ) (f : F.setting.Func) (T : Tb F) : Prop := ∀ g, Passed f .first g → ∃ Old, #Old ≤ c ∧ Clear key f T g Old
theorem hold_key (B : Book p) (j y) : (Wire.still C N B (.hold j y)).key = B.key := by
  simp only [Wire.still, Book.step]
  cases hk : B.key with
  | none => simp [hk, pure]
  | some k => simp only [Book.act, pure]; split_ifs <;> simp [Book.setMarks, hk]
theorem holds_key (l : List MoulinTables.Item) (B : Book p) (j) : (l.foldl (fun B y => Wire.still C N B (.hold j y)) B).key = B.key := by
  induction l generalizing B with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, ih, hold_key]
theorem slots_one (f : F.setting.Func) (T T' : Tb F) (g g₂ g₂') : trueSlots key f T (0 + 1) g g₂ = trueSlots key f T' (0 + 1) g g₂' := by
  have e (U : Tb F) (o) : trueList key f U (0 + 1) g o = fun l => firstList (f.outs l g) := funext fun _ => by simp only [trueList, Nat.zero_add, if_true]
  funext a; simp only [trueSlots, e]
theorem opened_one (f : F.setting.Func) (T : Tb F) (g g₂) : opened (trueSlots key f T (0 + 1) g g₂) = trueOpened f g := by
  have e : trueList key f T (0 + 1) g g₂ = fun l => firstList (f.outs l g) := funext fun _ => by simp only [trueList, Nat.zero_add, if_true]
  unfold trueSlots trueOpened; rw [e]
theorem result_mem {j n} {t : F.setting.Func × (F.Dg → Option (Items F))} : ∀ a ∈ (lawWith (ro law) (engineM C C' X key (.inl (.result j n)) t) T).support,
    a.2 = T ∧ a.1.2.1 = t.1 ∧ ∀ r, a.1.1 = some r → t.1.passed j n = some r.1 ∧ ((orderOf t.1 j n).bind size? = none → r.2 = t.1.outs j r.1) := by
  intro a ha
  simp only [engineM] at ha
  split at ha
  · rename_i g m hg hm
    obtain ⟨x, hx, rfl⟩ := mem_lawWith_map.1 ha
    exact ⟨(mem_lawWith_sample.1 hx).2, rfl, fun r e => by cases e; exact ⟨hg, fun e => by simp [hm] at e⟩⟩
  · rw [mem_lawWith_pure.1 ha]
    refine ⟨rfl, rfl, fun r e => ?_⟩
    obtain ⟨g, hg, rfl⟩ := Option.map_eq_some_iff.1 e
    exact ⟨hg, fun _ => rfl⟩
include ok h
theorem reach_mid (x : Move' F) : ∀ r ∈ (lawWith (ro law) (mid C C' N X ν key x s) T).support, Reach C C' X (star C' false key) (shownKey key) (r.1.2.1, r.1.2.2.1) :=
  fun r hr => h.reach.step ok (rewrites_setKey key) ((middle_moves false key x s h.reach).mem _ T r hr)
theorem moves_mid (x : Move' F) : ∀ r ∈ (lawWith (ro law) (mid C C' N X ν key x s) T).support,
    Moves C C' N X (star C' false key) (shownKey key) (s.1, s.2.1) (r.1.2.1, r.1.2.2.1) := (middle_moves false key x s h.reach).mem _ T

theorem take_chance (short : Short key) (j sum y) :
    mean (lawWith (ro law) (mid C C' N X ν key (.take j sum y) s) T) (fun r => ind ¬ After C C' X key c r) ≤ 1 / Fintype.card F.Mac := by
  have reach := reach_mid (N := N) (ν := ν) ok h (.take j sum y)
  rw [mid_take] at reach ⊢
  split at reach
  · rename_i l o₁ o₂ own hs
    have rd {r} (hr : r ∈ (lawWith (ro law) (tagsO C l j fun i => Entries.at y (.inl i)) T).support) : Adds (Read l j) T r.2 :=
      (tags_adds r hr).mono fun _ ⟨i, e⟩ => ⟨i, _, e⟩
    have stop {r} (hr : r ∈ (lawWith (ro law) (tagsO C l j fun i => Entries.at y (.inl i)) T).support) (no : Entries.at y (.inl j) ≠ own ∨ sum ≠ ∑ i, r.1 i) :
        Inv C C' X key c (s.1.at j .stopped) s.2.1 r.2 :=
      h.stop hs (rd hr) (reach ((none, s.1.at j .stopped, s.2), r.2) (mem_lawWith_seq.2 ⟨r, hr, by rw [if_pos no]; exact mem_lawWith_pure.2 rfl⟩))
    rw [mean_lawWith_seq]
    by_cases new : ∃ i ∈ Cᶜ.erase j, macAt T l i j (Entries.at y (.inl i)) = none
    · obtain ⟨i, hi, new⟩ := new
      refine (mean_mono _ fun r hr => ?_).trans (tags_mass hi new sum)
      by_cases e : sum = ∑ i, r.1 i
      · rw [ind_pos e]; exact mean_le_one _ fun _ => ind_le_one _
      · rw [if_pos (.inr e), map_pure, mean_lawWith_pure, ind_neg (not_not.2 (stop hr (.inr e)))]; exact zero_le
    · refine (mean_le _ fun r hr => mean_le _ fun a ha => (ind_neg (not_not.2 ?_)).le).trans zero_le
      have ra := reach a (mem_lawWith_seq.2 ⟨r, hr, ha⟩)
      obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 ha
      split_ifs at hb with no
      · rw [mem_lawWith_pure.1 hb]; exact stop hr no
      · exact h.passes ok hs short (rd hr) (h.slots ok hs (not_not.1 fun n => no (.inl n)) fun i hi n => new ⟨i, hi, n⟩) b hb ra
  · rw [mean_lawWith_pure, ind_neg (not_not.2 h)]; exact zero_le

theorem collect_keeps (j n) : ∀ r ∈ (lawWith (ro law) (mid C C' N X ν key (.collect j n) s) T).support, Cleared key c s.2.1 r.2 → After C C' X key c r := by
  intro r hr cl
  have reach := reach_mid ok h _ r hr
  rw [mid_collect] at hr
  cases ho : s.1.runs j n with
  | none => rw [ho] at hr; rw [mem_lawWith_pure.1 hr]; exact h
  | some o =>
    simp only [ho, Option.elim] at hr
    obtain ⟨a, ha, hr⟩ := mem_lawWith_seq.1 hr
    obtain ⟨eT, ef, res⟩ := result_mem a ha
    obtain ⟨b, hb, rfl⟩ := mem_lawWith_map.1 hr
    have ord := h.reach.2.runs j n o ho
    simp only [After, ef] at reach cl ⊢
    rw [eT] at hb
    rcases e : a.1.1 with _ | r <;> rw [e] at hb
    · rw [mem_lawWith_pure.1 hb]; exact h
    obtain ⟨hp, out⟩ := res r e
    cases hs : s.1.stage j <;> rw [hs] at hb <;> cases o
    case joined.first =>
      have hold : Holds s.2.1 j .first r.1 := ⟨n, ord, hp⟩
      obtain ⟨e, ad⟩ := send_adds b hb
      have me : Ready s.2.1 b.2 1 r.1 none ∧ firstList r.2 = trueList key s.2.1 b.2 1 r.1 none j :=
        ⟨⟨made_of_passed h.reach ok (rewrites_setKey key) (hold.passed h.reach.1), fun n => (n rfl).elim⟩, by rw [out (by rw [ord]; rfl)]; rfl⟩
      rw [e] at reach ⊢
      refine h.moved ad reach rfl (by rw [hs]; exact Nat.zero_le _) (fun _ _ _ _ ⟨_, e⟩ => by cases e; exact .inr me) ⟨?_, ?_, fun _ _ _ e => (by cases e)⟩ cl (sound_at h.sound)
      · intro _ _ _ _ e; cases e; exact me
      · intro _ e k v hv; cases e; simp at hv
    case second.second l o₁ g₁ o _ =>
      have hold : Holds s.2.1 j (.second g₁ o) r.1 := ⟨n, ord, hp⟩
      have st := h.reach.2.stage j; rw [hs] at st
      obtain ⟨w, hw, hb⟩ := mem_lawWith_seq.1 hb
      rw [onKeys, lawWith_call] at hw
      obtain ⟨ad₁, hw, -⟩ := call_adds (keyed (.weights r.1)) w hw
      obtain ⟨e, ad⟩ := send_adds b hb
      have hw' : weightsAt b.2 r.1 = some w.1 := ad.1 _ _ hw
      have m₁ := made_of_passed h.reach ok (rewrites_setKey key) (st.2.1.passed h.reach.1)
      have me : Ready s.2.1 b.2 2 l.first (some r.1) ∧ secondList o₁ r.2 w.1 = trueList key s.2.1 b.2 2 l.first (some r.1) j :=
        ⟨⟨m₁, fun _ => ⟨_, rfl, made_of_passed h.reach ok (rewrites_setKey key) (hold.passed h.reach.1), by rw [hw']; rfl⟩⟩,
          by rw [out (by rw [ord]; rfl), st.2.2.1]; simp only [trueList, Option.getD_some, hw']; rfl⟩
      rw [e] at reach ⊢
      refine h.moved (ad₁.or ad) reach rfl (by rw [hs]; exact le_rfl) (fun _ _ _ _ e => ?_) ⟨?_, ?_, fun _ _ _ e => (by cases e)⟩ cl (sound_at h.sound)
      · rcases e with e | ⟨_, e⟩ <;> cases e; exact .inr me
      · intro _ _ _ _ e; cases e; exact me
      · intro _ e k v hv; cases e
        obtain ⟨v', hl, -⟩ := st.2.2.2.2.2.1
        obtain rfl : k = 0 := by by_contra n; rw [List.getElem?_eq_none (by simp [hl]; omega)] at hv; cases hv
        exact ⟨⟨m₁, fun n => (n rfl).elim⟩, (h.shown j l (by rw [hs]; rfl) 0 v hv).2.trans (slots_one ..)⟩
    all_goals
      rw [mem_lawWith_pure.1 hb] at reach ⊢
      first | exact h | exact h.quiet (.refl (fun _ => False) T) reach rfl rfl rfl rfl rfl (holds_key ..) (fun _ _ _ _ => id) h.clear

end LargeTables.Run.Over.Bad
