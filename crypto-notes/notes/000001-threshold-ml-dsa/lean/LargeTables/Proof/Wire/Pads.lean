import LargeTables.Proof.Wire.Pads.Forms

/-! # Pads, and the sums of weighted points -/
noncomputable section
namespace LargeTables.Wire
namespace Pads
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Blur Chal coupled_maps coupled_seq coupled_right)
open MoulinCores.Wire.Pads (ro_eq coupled_and coupled_of_law)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)
attribute [-instance] instDecidableEqSum

abbrev Host (R : Rings p) (Z : Type) (V : Z → Type) := (x : Post R) → Rec R × Mem R → Prog Z V (x.Reply × Rec R × Mem R)
def realC : Host R (Z R) (V R) := fun x s => flat C C' (realO C C' x s)
def padC : Host R (Z R) (V R) := fun x s => flat C C' (padO C C' x s)
/-- The real board, where all blinds and keys are read first. -/
def mid : Host R (Z R) (V R)
  | .send j l J c, s => if s.1.Allows C (.send j l J c) ∧ Signs j l then do
      let k ← secrets C C' l; let w ← call (R := V R) (.table (.pads l)); let r ← rest C C' j J c l
      pure ((plain C C' J j l k w, r.1) + r.2, s.1.sent C j l J c, s.2) else realC C C' (.send j l J c) s
  | x, s => realC C C' x s
def pairs (j : p.Party) : List (Sym2 p.Party) := univ.toList.filter fun s => @decide (j ∈ s) (propDecidable _)
theorem mem_pairs {j : p.Party} {s : Sym2 p.Party} : s ∈ pairs j ↔ j ∈ s := by simp [pairs]
/-- The same, where a party reads its own pads alone. -/
def few : Host R (Z' R) (V' R)
  | .send j l J c, s => if s.1.Allows C (.send j l J c) ∧ Signs j l then do
      let k ← (secrets C C' l).via up; let w ← readList l (pairs j); let r ← (rest C C' j J c l).via up
      pure ((plain C C' J j l k w, r.1) + r.2, s.1.sent C j l J c, s.2) else (realC C C' (.send j l J c) s).via split
  | x, s => (realC C C' x s).via split
/-- The board with no pads, where all blinds and keys are read first. -/
def eager : Host R (Z R) (V R)
  | .send j l J c, s => if s.1.Allows C (.send j l J c) then do
      let k ← secrets C C' l; let u ← sample (l.any R); let r ← rest C C' j J c l
      let m := completed C s.1 s.2 j l J (J.total C k.1 l k.2) u
      pure ((m, r.1) + r.2, s.1.sent C j l J c, s.2.keep j l m r.1) else pure (0, s)
  | x, s => padC C C' x s

/-! ## What the rules of the board give -/
/-- The last view of a party is on a list that it signs. -/
def Sound (B : Rec R) : Prop := ∀ j n v, B.last j n = some v → j ∈ v.list.signers ∧ #v.list.signers = p.T
theorem before_list (v : View p) : (before v).list = v.list := by unfold before; split_ifs <;> rfl
variable {C C'}
theorem Sound.facts {B : Rec R} (h : Sound B) {j l J c} (ok : B.Allows C (.send j l J c)) : Signs j l ∧ Ready l ∧ Sound (B.sent C j l J c) := by
  have step (v : View p) (k : j ∈ v.list.signers ∧ #v.list.signers = p.T) (i n w)
      (e : update B.last j (update (B.last j) v.list.coin (some v)) i n = some w) : i ∈ w.list.signers ∧ #w.list.signers = p.T := by
    by_cases k₀ : i = j ∧ n = v.list.coin
    · obtain ⟨rfl, rfl⟩ := k₀
      simp only [update_self, Option.some.injEq] at e
      subst e; exact k
    · refine h i n w (e ▸ ?_)
      by_cases k' : i = j
      · subst k'; rw [update_self, update_of_ne fun e => k₀ ⟨rfl, e⟩]
      · rw [update_of_ne k']
  cases l with
  | commit a => exact ⟨trivial, trivial, h⟩
  | list l => obtain ⟨-, -, -, a, b, -⟩ := ok; exact ⟨a, b, step { list := l } ⟨a, b⟩⟩
  | number v => obtain ⟨-, -, -, -, -, a, -⟩ := ok; have k := h _ _ _ a; exact ⟨k.1, k.2, step v k⟩
  | release v =>
    obtain ⟨-, -, -, -, -, -, -, -, a, -⟩ := ok
    have k := h _ _ _ a
    rw [before_list] at k
    exact ⟨k.1, k.2, step v k⟩
theorem sent_who (B : Rec R) (j l J c) : (B.sent C j l J c).who = update B.who l (insert j (B.who l)) := by cases l <;> rfl
theorem sent_jobs (B : Rec R) (j l J c) : (B.sent C j l J c).jobs = update B.jobs l (some (J, c)) := by cases l <;> rfl

/-! ## Reads that move -/
theorem real_send {j l J c} {s : Rec R × Mem R} (ok : s.1.Allows C (.send j l J c)) : realC C C' (.send j l J c) s = (do
    let b ← flat C C' (blindsO l); let w ← call (R := V R) (.table (.pads l)); let k ← onTables (keyed j l); let r ← rest C C' j J c l
    pure ((l.gather j fun O => J.term C' b j l O + k + ∑ i ∈ (O \ C).erase j, signed j i (w s(j, i)), r.1) + r.2, s.1.sent C j l J c, s.2)) := by
  simp only [realC, realO, board, if_pos ok, realSend, rest, flat_bind, flat_pure, flat_pads, flat_ops, flat_opens, bind_assoc, pure_bind]
theorem blur_mid (x : Post R) (s : Rec R × Mem R) : Blur (ν R) (realC C C' x s) (mid C C' x s) := by
  rcases x with z | ⟨j, l, J, c⟩ | _ | _
  any_goals exact .refl _
  by_cases ok : s.1.Allows C (.send j l J c) ∧ Signs j l
  swap
  · rw [mid, if_neg ok]; exact .refl _
  rw [real_send ok.1, mid, if_pos ok]
  simp only [secrets, bind_assoc, pure_bind]
  refine Blur.right _ fun b => (Blur.drop (flat C C' (allKeys C l)) _).symm.trans ?_
  have nd := (secrets_shape (R := R) C C' NoDraw noDraw_pure noDraw_bind noDraw_each (fun c _ => noDraw_call c) l).2
  have := blur_known (ν := ν R) (q := do let k ← flat C C' (allKeys C l); let w ← call (R := V R) (.table (.pads l)); pure (k, w))
    (noDraw_bind nd fun _ => noDraw_bind (noDraw_call _) fun _ => trivial) (q' := onTables (keyed j l)) (fun a => own j l a.1)
    (fun T a e => by
      simp only [reads_bind, reads_pure] at e
      obtain ⟨k, hk, w, -, rfl⟩ := e
      exact reads_own ok.1.1 ok.2 hk)
    fun a k => do
      let r ← rest C C' j J c l
      pure (((l.gather j fun O => J.term C' b j l O + k + ∑ i ∈ (O \ C).erase j, signed j i (a.2 s(j, i)), r.1) + r.2, s.1.sent C j l J c, s.2) :
        (l.Msg R × l.Shut R) × Rec R × Mem R)
  simp only [bind_assoc, pure_bind] at this
  exact this
theorem blur_few (x : Post R) (s : Rec R × Mem R) : Blur (ν' R) ((mid C C' x s).via split) (few C C' x s) := by
  rcases x with z | ⟨j, l, J, c⟩ | _ | _
  any_goals exact .refl _
  simp only [mid, few]
  split_ifs
  · simp only [via_bind, via_call, via_pure, (avoids_secrets C C' l).via_congr split_other, (avoids_rest C C' j J c l).via_congr split_other, split]
    exact Blur.right _ fun k => blur_read l (j ∈ ·) _ _ fun w w' e => by rw [plain_congr J j l k e]
  · exact .refl _
theorem blur_pad (x : Post R) (s : Rec R × Mem R) : Blur (ν R) (eager C C' x s) (padC C C' x s) := by
  rcases x with z | ⟨j, l, J, c⟩ | _ | _
  any_goals exact .refl _
  by_cases ok : s.1.Allows C (.send j l J c)
  swap
  · simp only [padC, padO, board, eager, if_neg ok]; exact .refl _
  simp only [padC, padO, board, eager, if_pos ok, padSend]
  by_cases last : s.1.Last C l l.signers j
  · simp only [if_pos last, secrets, rest, flat_bind, flat_pure, flat_sample, flat_opens, bind_assoc, pure_bind]; exact .refl _
  · have e (t t' u) : completed C s.1 s.2 j l J t u = completed C s.1 s.2 j l J t' u := by
      cases l with
      | commit a => exact (last (by simp [Rec.Last, Label.signers])).elim
      | _ => simp only [Label.signers] at last; simp only [completed, Label.gather, last, if_false]
    simp only [if_neg last, rest, flat_bind, flat_pure, flat_sample, flat_opens, bind_assoc, pure_bind, e _ (J.total C 0 l 0)]
    exact Blur.drop _ _

/-! ## Step by step -/
variable (C C') in
/-- The two boards agree but for the terms that were kept, which are the terms on the pads that were drawn. -/
structure Inv (B : Rec R) (T' : Tab (V' R)) (M : Mem R) (T : Tab (V R)) : Prop where
  sound : Sound B
  inl : ∀ z, T' (.inl z) = T z
  cells : ∀ l s, T' (.inr (l, s)) ≠ none → ∃ i ∈ s, i ∈ B.who l
  sent : ∀ l, ∀ i ∈ B.who l, ∃ J c k, B.jobs l = some (J, c) ∧ Reads T (secrets C C' l) k ∧ Signs i l ∧
    (∀ e, i ∈ e → T' (.inr (l, e)) ≠ none) ∧ M.sent l i = plain C C' J i l k fun e => (T' (.inr (l, e))).getD 0
theorem Inv.grow {B : Rec R} {M : Mem R} {T' U' : Tab (V' R)} {T U : Tab (V R)} (h : Inv C C' B T' M T) (k : Lifted T T' U' U) : Inv C C' B U' M U := by
  refine ⟨h.sound, k.1, fun l s e => h.cells l s (by rwa [k.2.1] at e), fun l i hi => ?_⟩
  obtain ⟨J, c, s, a, b, c', d, e⟩ := h.sent l i hi
  exact ⟨J, c, s, a, b.grow k.2.2, c', fun s m => by rw [k.2.1]; exact d s m, e.trans (congrArg _ (funext fun s => by rw [k.2.1]))⟩
theorem same_job {B : Rec R} {j l J c J' c'} (ok : B.Allows C (.send j l J c)) (e : B.jobs l = some (J', c')) : J' = J := by
  rcases ok.2.2.1 with z | z <;> rw [z] at e
  · cases e
  · cases e; rfl
theorem Inv.send {B : Rec R} {M : Mem R} {T' : Tab (V' R)} {T : Tab (V R)} (h : Inv C C' B T' M T) {j l J c}
    (ok : B.Allows C (.send j l J c)) {s} (has : Reads T (secrets C C' l) s) (ω : Sym2 p.Party → l.Msg R) (z : l.Shut R) :
    Inv C C' (B.sent C j l J c) (fill l ω (pairs j) T') (M.keep j l (plain C C' J j l s (got l ω (pairs j) T')) z) T := by
  obtain ⟨snd, -, sound⟩ := h.sound.facts ok
  refine ⟨sound, fun z => (fill_other _ _ _ _ (by simp)).trans (h.inl z), fun l' e z => ?_, fun l' i hi => ?_⟩
  · rw [sent_who]
    by_cases k : l' = l
    · subst k
      rw [fill_cell] at z
      rw [update_self]
      split_ifs at z with m
      · exact ⟨j, mem_pairs.1 m, mem_insert_self _ _⟩
      · obtain ⟨i, hi, w⟩ := h.cells _ e z
        exact ⟨i, hi, mem_insert_of_mem w⟩
    · rw [fill_other _ _ _ _ (by simp [k])] at z
      rw [update_of_ne k]; exact h.cells l' e z
  · rw [sent_who] at hi
    rw [sent_jobs, Mem.keep]
    by_cases k : l' = l
    · subst k
      rw [update_self] at hi
      simp only [update_self]
      by_cases e : i = j
      · subst e
        refine ⟨J, c, s, rfl, has, snd, fun s m => by simp [fill_cell, mem_pairs, m], ?_⟩
        rw [update_self]
        exact plain_congr J i l' s fun s m => by simp [got, fill_cell, mem_pairs, m]
      · obtain ⟨J', c', s', a₁, a₂, a₃, a₄, a₅⟩ := h.sent l' i ((mem_insert.1 hi).resolve_left e)
        obtain rfl := same_job ok a₁
        have same (s) (m : i ∈ s) : fill l' ω (pairs j) T' (.inr (l', s)) = T' (.inr (l', s)) := by
          obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (a₄ s m)
          rw [fill_cell, hv]; simp
        refine ⟨J', c, s', rfl, a₂, a₃, fun s m => by rw [same s m]; exact a₄ s m, ?_⟩
        rw [update_of_ne e]
        exact a₅.trans (plain_congr J' i l' s' fun s m => by rw [same s m])
    · rw [update_of_ne k] at hi
      obtain ⟨J', c', s', a₁, a₂, a₃, a₄, a₅⟩ := h.sent l' i hi
      have same (s) : fill l ω (pairs j) T' (.inr (l', s)) = T' (.inr (l', s)) := fill_other _ _ _ _ (by simp [k])
      simp only [update_of_ne k, same]
      exact ⟨J', c', s', a₁, a₂, a₃, a₄, a₅⟩
variable (C C') in
def Rel (u : (Rec R × Mem R) × Tab (V' R)) (u' : (Rec R × Mem R) × Tab (V R)) : Prop :=
  u.1.1 = u'.1.1 ∧ u.1.2.set = u'.1.2.set ∧ Inv C C' u.1.1 u.2 u'.1.2 u'.2
/-- A step that runs one piece of code with no pad on both sides. -/
theorem quiet {β γ : Type} {T' : Tab (V' R)} {T : Tab (V R)} (h : ∀ z, T' (.inl z) = T z) (q : OnCells R β) (f : β → γ) (g g' : β → Rec R × Mem R)
    (k : ∀ b U' U, Lifted T T' U' U → Rel C C' (g b, U') (g' b, U)) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Rel C C' (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (ro (ν' R)) ((fun b => (f b, g b)) <$> q.via up) T') (lawWith (ro (ν R)) ((fun b => (f b, g' b)) <$> q) T) := by
  rw [lawWith_map, lawWith_map]
  exact Coupled.map ((lift q h).mono (fun a b e => ⟨congrArg f e.1, e.1 ▸ k _ _ _ e.2⟩) le_rfl le_rfl)

theorem completed_eq (B : Rec R) (M : Mem R) (j l J t u) : completed C B M j l J t u = l.gather j fun O => if (O \ C).erase j ⊆ B.who l then
    t - ∑ i ∈ O ∩ C, (J.mine i).term i J.A 0 l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u :=
  congrArg (l.gather j) (funext fun O => by
    by_cases h : (O \ C).erase j ⊆ B.who l
    · rw [if_pos h, if_pos (show B.Last C l O j from h)]
    · rw [if_neg h, if_neg (show ¬ B.Last C l O j from h)])
theorem send_rest {B : Rec R} {M M' : Mem R} {T' : Tab (V' R)} {T : Tab (V R)} (set : M.set = M'.set) {j l J c} (m : l.Msg R)
    (h : ∀ z, Inv C C' (B.sent C j l J c) T' (M'.keep j l m z) T) :
    Coupled (fun r r' => r.1.1 = r'.1.1 ∧ Rel C C' (r.1.2, r.2) (r'.1.2, r'.2)) 1 0
      (lawWith (ro (ν' R)) (do let r ← (rest C C' j J c l).via up; pure ((m, r.1) + r.2, B.sent C j l J c, M)) T')
      (lawWith (ro (ν R)) (do let r ← rest C C' j J c l; pure ((m, r.1) + r.2, B.sent C j l J c, M'.keep j l m r.1)) T) := by
  rw [bind_pure_comp, bind_pure_comp]
  exact quiet (h 0).inl (rest C C' j J c l) (fun r => (m, r.1) + r.2) (fun _ => (B.sent C j l J c, M)) (fun r => (B.sent C j l J c, M'.keep j l m r.1))
    fun r _ _ k => ⟨rfl, set, (h r.1).grow k⟩
theorem few_sim (F : Fine (R := R) C C') : MoulinCores.Sim (Rel C C') (under (ro (ν' R)) (few C C')) (under (ro (ν R)) (eager C C')) := by
  rintro x ⟨⟨B, M⟩, T'⟩ ⟨⟨_, M'⟩, T⟩ ⟨rfl, set, h⟩
  refine Coupled.map ?_
  dsimp only at set h ⊢
  by_cases hx : ∀ j l J c, x ≠ .send j l J c
  · obtain ⟨q, after, av, cl, e, e'⟩ := other_post (C := C) (C' := C') (realSend C C') (padSend C C') x hx B M M' set
    have a : few C C' x (B, M) = (fun r => (r, after r, M)) <$> q.via up := by
      rw [← av.via_congr split_other, ← via_map, ← e]; rcases x with _ | _ | _ | _ <;> first | rfl | exact (hx _ _ _ _ rfl).elim
    have b : eager C C' x (B, M') = (fun r => (r, after r, M')) <$> q := by
      rw [← e']; rcases x with _ | _ | _ | _ <;> first | rfl | exact (hx _ _ _ _ rfl).elim
    rw [a, b]
    refine quiet h.inl q id _ _ fun r U' U k => ⟨rfl, set, ?_⟩
    obtain ⟨X, eX⟩ := cl r
    have := h.grow k
    exact eX ▸ ⟨this.sound, this.inl, this.cells, this.sent⟩
  obtain ⟨j, l, J, c, rfl⟩ : ∃ j l J c, x = .send j l J c := by simpa using hx
  by_cases ok : B.Allows C (.send j l J c)
  swap
  · simp only [few, eager, realC, realO, board, if_neg ok, ok, false_and, if_false]
    exact Coupled.pure ⟨rfl, rfl, set, h⟩
  obtain ⟨snd, ready, -⟩ := h.sound.facts ok
  rw [few, eager, if_pos ⟨ok, snd⟩, if_pos ok, lawWith_seq, lawWith_seq]
  refine coupled_seq (coupled_and (lift (secrets C C' l) h.inl) (reads_run (noDraw_secrets C C' l) T)) ?_
  rintro ⟨s, U'⟩ ⟨_, U⟩ ⟨⟨rfl, k⟩, has⟩
  dsimp only at k has ⊢
  replace h := h.grow k
  rw [lawWith_seq, read_law, PMF.bind_map, lawWith_sample_seq]
  refine coupled_seq (coupled_of_law (fun ω => plain C C' J j l s (got l ω (pairs j) U'))
    (fun u => completed C B M' j l J (J.total C s.1 l s.2) u) fun G => ?_) ?_
  · refine Eq.trans (mean_congr _ fun ω _ => congrArg G (plain_congr J j l s (w' := fun e => (U' (.inr (l, e))).getD (ω e)) fun e m => if_pos (mem_pairs.2 m)))
      ((message_law (C := C) l snd (B.who l) (fun e => U' (.inr (l, e)))
        (fun O => J.term C' s.1 j l O + own j l s.2)
        (fun O => J.total C s.1 l s.2 - ∑ i ∈ O ∩ C, (J.mine i).term i J.A 0 l O - ∑ i ∈ (O \ C).erase j, M'.sent l i)
        (fun i hi => ?_) (fun O hO sub ω => ?_) G).trans (by rw [law_any]; simp only [completed_eq]))
    · by_contra e
      obtain ⟨i', m, n⟩ := h.cells l _ e
      rcases Sym2.mem_iff.1 m with rfl | rfl
      exacts [ok.2.1 n, hi n]
    · have each (i) (hi : i ∈ (O \ C).erase j) : (∀ e, i ∈ e → U' (.inr (l, e)) ≠ none) ∧ Signs i l ∧
          M'.sent l i = plain C C' J i l s fun e => (U' (.inr (l, e))).getD 0 := by
        obtain ⟨J', c', s', a₁, a₂, a₃, a₄, a₅⟩ := h.sent l i (sub hi)
        obtain rfl := same_job ok a₁
        obtain rfl := a₂.unique has
        exact ⟨a₄, a₃, a₅⟩
      rw [← completes J F.ok F.rings F.sub F.card l ready s (keyed_of_reads has) (mem_sdiff.2 ⟨hO, ok.1⟩) _ _ fun i hi => (each i hi).2]
      refine congrArg _ (congrArg _ (sum_congr rfl fun i hi => ?_))
      obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 ((each i hi).1 s(j, i) (Sym2.mem_mk_right _ _))
      simp only [hv, Option.getD_some]
  · intro ω u e
    dsimp only [Function.comp]
    rw [← e]
    exact send_rest set _ (h.send ok has ω)

end Pads
open Common Finset in
theorem stepPads : StepPads := fun p R C C' D F => by
  have e₀ : Pads.Rel (R := R) C C' (({}, {}), fun _ => none) (({}, {}), fun _ => none) :=
    ⟨rfl, rfl, fun _ _ _ e => (by cases e), fun _ => rfl, fun _ _ e => (e rfl).elim, fun _ _ e => by cases e⟩
  have a := MoulinCores.Blur.run (Pads.blur_mid (R := R) (C := C) (C' := C')) ({}, {}) (fun _ => none) Prop D ind ind_le_one
  have b := Pads.under_split (Pads.mid (R := R) C C') ({}, {}) Prop D ind ind_le_one
  have c := MoulinCores.Blur.run (Pads.blur_few (R := R) (C := C) (C' := C')) ({}, {}) (fun _ => none) Prop D ind ind_le_one
  have d := (Pads.few_sim F).under e₀ Prop D ind ind_le_one
  have e := MoulinCores.Blur.run (Pads.blur_pad (R := R) (C := C) (C' := C')) ({}, {}) (fun _ => none) Prop D ind ind_le_one
  rw [Pads.win₁_eq, Pads.win₁_eq]
  exact a.trans (b.trans (c.trans (d.trans e)))

end LargeTables.Wire
