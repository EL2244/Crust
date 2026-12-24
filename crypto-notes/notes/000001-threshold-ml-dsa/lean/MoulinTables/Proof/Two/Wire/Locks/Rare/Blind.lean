import MoulinTables.Proof.Two.Wire.Locks.Rare.BlindDress
import MoulinTables.Proof.Two.Wire.Locks.Rare.Inv

/-! # A call reads nothing that is shut after it -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Rare
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} {C C' : Finset p.Party} {O : Offs R} {ω : Kept R} {j : p.Party} {ε : ℝ} {α β : Type} {S : Side R} {B : Board R}

/-! ## Calls of `Hash` and showings -/
theorem point_mask (h : Link C' S O) {z : Hash R} (m : (spotOf z).Mine R C') (s : Shaped z) (o : ∀ g ∈ guesses C' z, g.1 ∈ S.opened) :
    S.pointAt C C' (mask C' O ω) (spotOf z) = S.pointAt C C' ω (spotOf z) := by
  have tie {a j b k} (e : tieGuess C' a j b k ∈ guesses C' z) : S.bunchAt C C' (mask C' O ω) a j b = S.bunchAt C C' ω a j b :=
    bunch_mask (.inr (gave_of_tie ((h _ fun n l e => absurd e (tieKey_gate n l)).1 (tieGuess_key k ▸ o _ e))))
  cases z with
  | body v i j k =>
    have g : val C' (mask C' O ω) (.gate v.list.coin j) = val C' ω (.gate v.list.coin j) :=
      val_mask ((h _ fun n l e => by cases e; exact m).1 (o _ List.mem_cons_self)) nofun
    simp only [spotOf, Side.pointAt, g]
    refine congrArg (fun l => Hash.body v i j (_, l)) (List.map_congr_left fun n hn => ?_)
    have lt := List.mem_range.1 hn
    have s' : k.2.length = i := s
    refine tie (k := k.2[n]'(s' ▸ lt)) (List.mem_cons_of_mem _ (List.mem_map.2 ⟨(n, k.2[n]'(s' ▸ lt)), ?_, rfl⟩))
    exact List.mem_iff_getElem.2 ⟨n, by simp [s', lt], by simp⟩
  | lock v i j k => exact congrArg (Hash.lock v i j) (tie List.mem_cons_self)
  | first a g i x k => exact congrArg (Hash.first a g i x) (val_mask ((h _ fun _ _ e => by cases e).1 (o _ List.mem_cons_self)) nofun)
  | last a g d k => exact congrArg (Hash.last a g d) (val_mask ((h _ fun _ _ e => by cases e).1 (o _ List.mem_cons_self)) nofun)
  | row a g t l k => exact congrArg (Hash.row a g t l) (val_mask ((h _ fun _ _ e => by cases e).1 (o _ List.mem_cons_self)) nofun)
  | bundle a g b k => exact congrArg (Hash.bundle a g b) (val_mask ((h _ fun _ _ e => by cases e).1 (o _ List.mem_cons_self)) nofun)
theorem hash_mask (h : Link C' S O) (z : Hash R) : hashC C C' (mask C' O ω) z S = hashC C C' ω z S := by
  unfold hashC
  by_cases c : (spotOf z).Mine R C' ∧ Shaped z
  · rw [if_pos c, if_pos c]
    by_cases e : ∀ g ∈ guesses C' z, g.1 ∈ S.opened
    · rw [point_mask h c.1 c.2 e]
    · generalize q : (guesses C' z).find? (fun g => decide (g.1 ∉ S.opened)) = o
      cases o
      · exact absurd (fun g m => by simpa using List.find?_eq_none.1 q g m) e
      · rfl
  · rw [if_neg c, if_neg c]
theorem test_mask (h : Link C' S O) (a j k) : testC C C' (mask C' O ω) a j k S = testC C C' ω a j k S := by
  unfold testC
  split_ifs with c
  · exact congrArg (fun b => (S.named a ≠ none ∧ k = b, S))
      (bunch_mask (.inr (gave_of_tie ((h _ fun n l e => absurd e (tieKey_gate n l)).1 c))))
  · rfl

/-! ## Messages -/
variable {v : View p} {J : Job R}
theorem attempt_inj {l : Listing p} (f : Formed l) (e : v.list = l) {i i' : ℕ} (h : i < l.positions.length) (h' : i' < l.positions.length)
    (x : attemptAt v i = attemptAt v i') : i = i' := by
  subst e
  simp only [attemptAt, List.getD_eq_getElem _ _ h, List.getD_eq_getElem _ _ h'] at x
  exact (List.Nodup.getElem_inj_iff f.2 (hi := by simpa using h) (hj := by simpa using h')).1 (by simpa using x)
/-- What has shown after the last message on a view. -/
theorem after_xs (f : ∀ l, B.bases l ≠ none → Formed l) (a : B.Allows C (.send j (.step v) J) ∧ ¬ B.broken) {i : Fin 16}
    (o : J.Opens C B.toNotes j v i) : (after C O B (.send j (.step v) J)).xs (attemptAt v i) = some (residues (J.number v i), (J.answer v i).isSome) := by
  obtain ⟨-, -, -, base, fits, -⟩ := a.1.2.2.2.2.2
  have ex : ∃ i' : Fin 16, J.Opens C B.toNotes j v i' ∧ attemptAt v i' = attemptAt v i := ⟨i, o, rfl⟩
  have : ex.choose = i := Fin.ext (attempt_inj (f _ (base ▸ nofun)) rfl (ex.choose_spec.1.1.2.trans_le fits) (o.1.2.trans_le fits) ex.choose_spec.2)
  simp only [after, if_pos (show Ends C B j v J from ⟨a, o.2.1⟩), dif_pos ex, this]
theorem after_es (e : Ends C B j v J) (h : v.steps.length = 1) {l} (hl : l ∈ v.list.signers) :
    (after C O B (.send j (.step v) J)).es v.list.coin l = some (R.enc J.coin - R.enc v.toss) := by
  simp only [after, if_pos e, h, hl, and_self, if_true]
theorem opening_answers {i : Fin 16} {y} (e : (opening C J B.toNotes j (.step v)).answers v i = some y) :
    J.Opens C B.toNotes j v i ∧ y = (J.number v i, J.answer v i) := by
  simp only [opening, Job.answered, update_self] at e
  split_ifs at e with c
  exact ⟨c, (Option.some.inj e).symm⟩
theorem terms_mask (F : Locks.Fine (R := R) C C' ε) (f : ∀ l, B.bases l ≠ none → Formed l) {l : Label p} (a : B.Allows C (.send j l J) ∧ ¬ B.broken) (u) :
    terms C C' (mask C' (after C O B (.send j l J)) ω) ⟨true, true, true⟩ J (opening C J B.toNotes j l) j l u =
      terms C C' ω ⟨true, true, true⟩ J (opening C J B.toNotes j l) j l u := by
  simp only [terms, if_true, known_mem F.rings F.sub J.setting (secs (mask C' (after C O B (.send j l J)) ω) l) (secs ω l)]
  cases l with
  | commit a | list l => rfl
  | step v =>
    simp only [Label.gather]
    by_cases last : (v.list.signers \ C).erase j ⊆ (opening C J B.toNotes j (.step v)).who (.step v)
    swap
    · simp only [if_neg last]
    simp only [if_pos last, Notes.hide]
    refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
    · dsimp only
      split_ifs with c
      swap
      · rfl
      simp only [Prod.fst_sub, Pi.sub_apply]
      congr 2
      simp only [Notes.total, secs, Named.gateKey]
      split_ifs with k
      · rw [coin_mask k]
      · rw [gate_mask (after_es ⟨a, last⟩ c.1 c.2) k]
        simp [opening, Job.answered, Job.notes]
    · dsimp only
      rcases e : (opening C J B.toNotes j (.step v)).answers v i with _ | y
      · simp only [if_true]
      · obtain ⟨o, rfl⟩ := opening_answers e
        have : ((opening C J B.toNotes j (.step v)).total C' J.setting (secs (mask C' (after C O B (.send j (.step v) J)) ω) (.step v)) (.step v)).2 i =
            ((opening C J B.toNotes j (.step v)).total C' J.setting (secs ω (.step v)) (.step v)).2 i := by
          simp only [Notes.total, e, Option.elim_some, secs, labelAt_mask (after_xs f a o)]
        simp only [Prod.snd_sub, Pi.sub_apply, this]
theorem bind_congr_leaves {Q : Type} {A : Q → Type} {P : α → Prop} {x : Prog Q A α} {f g : α → Prog Q A β} (h : Leaves P x) (e : ∀ a, P a → f a = g a) :
    x >>= f = x >>= g := by
  induction x with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun b => ih b (h b))
theorem leaves_after {Q : Type} {A : Q → Type} {P : β → Prop} (x : Prog Q A α) {f : α → Prog Q A β} (h : ∀ a, Leaves P (f a)) : Leaves P (x >>= f) := by
  induction x with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem fold_answers {γ : Type} {f : Notes R → γ → Notes R} (h : ∀ M y, (f M y).answers = M.answers) (L : List γ) (M : Notes R) :
    (L.foldl f M).answers = M.answers := by
  induction L generalizing M with
  | nil => rfl
  | cons y L ih => exact (ih _).trans (h M y)
theorem unlock_answers (σ : Setting R) (i x z) (M : Notes R) :
    Leaves (·.answers = M.answers) ((unlockO C C' ⟨true, true, true⟩ σ v i x z M).via (still ω S)) := by
  simp only [unlockO, via_bind, still_secrets, pure_bind, if_true, via_pure, bind_assoc]
  refine leaves_after _ fun rows => leaves_after _ fun tables => ?_
  have path (m h a x b g y) (M : Notes R) : (M.path C C' m h a x b g y).answers = M.answers := by
    unfold Notes.path; exact Eq.trans rfl (fold_answers (by intros; rfl) _ M)
  show Notes.answers (z.elim _ _) = _
  cases z with
  | none =>
    rw [Option.elim_none, fold_answers (by intros; rfl), fold_answers (by intros; exact path ..)]
  | some z =>
    rw [Option.elim_some, fold_answers (by intros; rfl)]
    dsimp only
    rw [fold_answers (by intros; rfl), fold_answers (by intros; exact path ..)]
attribute [local irreducible] unlockO in
theorem unlocks_mask (F : Locks.Fine (R := R) C C' ε) (σ : Setting R) (l : Label p) (M : Notes R)
    (h : ∀ v, l = .step v → ∀ i y, M.answers v i = some y → O.xs (attemptAt v i) = some (residues y.1, y.2.isSome)) :
    (unlocks C C' ⟨true, true, true⟩ σ M l).via (still ω S) = (unlocks C C' ⟨true, true, true⟩ σ M l).via (still (mask C' O ω) S) := by
  cases l with
  | commit a | list l => rfl
  | step v =>
    replace h := h v rfl
    simp only [unlocks]
    generalize List.finRange 16 = L
    induction L generalizing M with
    | nil => rfl
    | cons i L ih =>
      simp only [List.foldlM_cons, via_bind]
      rcases e : M.answers v i with _ | y
      · exact ih M h
      · simp only [Option.elim_some]
        rw [← unlock_mask F.rings F.sub σ v i y.1 y.2 M (h i y e)]
        have k := unlock_answers (C := C) (C' := C') (ω := ω) (S := S) (v := v) σ i y.1 y.2 M
        exact bind_congr_leaves (P := fun M' : Notes R => M'.answers = M.answers) k fun M' e' => ih M' fun i y q => h i y (e' ▸ q)

attribute [local irreducible] dress unlocks terms mask in
theorem send_mask (F : Locks.Fine (R := R) C C' ε) (f : ∀ l, B.bases l ≠ none → Formed l) {l : Label p} (a : B.Allows C (.send j l J) ∧ ¬ B.broken) :
    sendC C C' ω ⟨true, true, true⟩ j l J B S = sendC C C' (mask C' (after C O B (.send j l J)) ω) ⟨true, true, true⟩ j l J B S := by
  unfold sendC
  refine bind_congr fun u => bind_congr fun w => ?_
  dsimp only
  rw [terms_mask F f a, dress_mask, ← via_mask (plain_dress ..)]
  refine bind_congr fun r => ?_
  rw [← unlocks_mask F]
  rintro v rfl i y e
  obtain ⟨o, rfl⟩ := opening_answers (B := B) e
  exact after_xs f a o

theorem blind : Blind := fun p R C C' ε B S O x ω F link f => by
  by_cases a : B.Allows C x ∧ ¬ B.broken
  swap
  · rw [full_refuse a, full_refuse a]
  cases x with
  | hash z => rw [full_hash a.2, full_hash a.2, show after C O B (.hash z) = O from rfl, hash_mask link]
  | «show» j b k =>
    rw [full_show a, full_show a, show after C O B (.show j b k) = O from rfl, test_mask link]
    by_cases c : j ∈ C'
    · rw [if_pos c, if_pos c, bunch_mask (.inl c)]
    · rw [if_neg c, if_neg c]
  | send j l J => rw [full_send a, full_send a]; exact send_mask F f a

end MoulinTables.Two.Wire.Locks.Rare
