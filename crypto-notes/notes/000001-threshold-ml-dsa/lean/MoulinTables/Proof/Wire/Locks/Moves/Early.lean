import MoulinTables.Proof.Wire.Locks.Moves.Tools

/-! # The board between: the last sender completes the terms in bodies against a cell that stands for the terms of the keeper apart -/
noncomputable section
namespace MoulinTables.Wire.Locks
open Common Common.KeyOnly Finset Function Classical
open MoulinCores (Blur coupled_seq coupled_maps coupled_binds)
open MoulinCores.Wire.Locks (blur_test)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)

abbrev St (R : Rings p) := Side R × Cells R
abbrev Inner (R : Rings p) := Fin 16 → p.Party → R.K
abbrev ICode (R : Rings p) := Prog (View p) fun _ => Inner R
abbrev host := second (R := R) C' false
/-- The terms of a message of the translator, from the uniform value `u`. -/
def plainM (σ : Setting R) (M : Notes R) (s : Secrets R) (j : p.Party) (l : Label p) (u : l.Msg R) : l.Msg R :=
  l.gather j fun O => l.hide (if (O \ C).erase j ⊆ M.who l then
    M.total C' σ s l - ∑ i ∈ O ∩ C, term C' σ {} 0 s i l O - ∑ i ∈ (O \ C).erase j, M.sent l i else u) u
def noted (M : Notes R) (j : p.Party) (l : Label p) (m : l.Msg R) (z : Fin 16 → Vec 5 Fq) : Notes R := { M with
  who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m), points := update M.points l (update (M.points l) j z) }
def asks (J : Job R) (v : View p) (M : Notes R) (i : Fin 16) : Ops R (Notes R) :=
  if Released v i ∧ v.list.signers \ C ⊆ M.who (.step v) ∧ J.Live v i then unlockO C C' J.setting v i (J.answer v i) M else pure M
/-- The answers to all positions, and the keys that open. -/
def closing (J : Job R) (M : Notes R) (l : Label p) : Ops R (Notes R) := do
  let M ← match l with | .step v => (List.finRange 16).foldlM (asks C C' J v) M | _ => pure M
  opening C J M l
  pure M
def lockedOr (σ : Setting R) (s : Secrets R) (j : p.Party) (w : Fin 16 → Vec 5 Fq) : Label p → Ops R (Fin 16 → Vec 5 Fq)
  | .step v => if j ∈ C' then lockedO C' σ {} s j (.step v) else pure fun i : Fin 16 => if Released v i then w i else 0
  | _ => pure 0
/-- All that follows the terms `m`. -/
def tail (J : Job R) (M : Notes R) (s : Secrets R) (j : p.Party) (l : Label p) (m : l.Msg R) :
    Ops R ((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) := do
  let w ← sample (unif (Fin 16 → Vec 5 Fq)); let z ← lockedOr C' J.setting s j w l; let b ← streamsO C' J.setting s j l
  let M ← closing C C' J (noted M j l m z) l
  pure ((if ∃ v, l = .step v ∧ Apart C' v.list.signers j then m else m + b.1, z + b.2), M)
theorem lockSend_eq (j : p.Party) (l : Label p) (J : Job R) (M : Notes R) : lockSend C C' j l J M = (do
    let s ← secretsO l; let u ← sample (uniform l)
    tail C C' J (J.notes C M l) s j l (plainM C C' J.setting (J.notes C M l) s j l u)) := by
  cases l with
  | step v => by_cases c : j ∈ C' <;> simp only [lockSend, fakeO, tail, closing, lockedOr, c, if_true, if_false, bind_assoc, pure_bind] <;> rfl
  | _ => simp only [lockSend, fakeO, tail, closing, lockedOr, bind_assoc, pure_bind]; rfl

/-- What the terms in bodies of the last sender and of the keeper apart sum to. -/
def target (J : Job R) (M : Notes R) (s : Secrets R) (j : p.Party) (v : View p) : Inner R := let S := v.list.signers
  Prod.snd (Prod.snd (Prod.snd (J.total C C' s (.step v) - ∑ i ∈ S ∩ C, term C' J.setting {} 0 s i (.step v) S -
    ∑ i ∈ (S \ C).erase j with ¬ Apart C' S i, M.sent (.step v) i : Terms R)))
def adjust (touch : Bool) (J : Job R) (M : Notes R) (s : Secrets R) (j : p.Party) : (l : Label p) → l.Msg R → ICode R (l.Msg R)
  | .step v, u => if (v.list.signers \ C).erase j ⊆ M.who (.step v) then
      if Apart C' v.list.signers j then pure u else (fun ι => (u.1, u.2.1, u.2.2.1, target C C' J M s j v - ι)) <$> call v
    else if touch ∧ Apart C' v.list.signers j then call v >>= fun _ => pure u else pure u
  | _, u => pure u
def earlySend (touch : Bool) (j : p.Party) (l : Label p) (J : Job R) (M : Notes R) (t : St R) :
    ICode R (((l.Msg R × (Fin 16 → Vec 5 Fq)) × Notes R) × St R) := do
  let r ← sample (lawWith (host C') (secretsO l) t); let u ← sample (uniform l); let u ← adjust C C' touch J M r.1 j l u
  sample (lawWith (host C') (tail C C' J (J.notes C M l) r.1 j l (plainM C C' J.setting (J.notes C M l) r.1 j l u)) r.2)
def early (touch : Bool) : (x : Post R) → Board R × St R → ICode R (x.Reply × Board R × St R)
  | .send j l J, s => if s.1.Allows C (.send j l J) then
      (fun r => (r.1.1, s.1.note r.1.2 j l J, r.2)) <$> earlySend C C' touch j l J s.1.toNotes s.2 else pure (0, s)
  | x, s => sample (under (host C') (lockO C C') x s)
abbrev innerLaw (_ : View p) : PMF (Inner R) := unif _
abbrev earlyHost (touch : Bool) := under (ro (innerLaw (R := R))) (early C C' touch)

theorem blur_early (x : Post R) (s : Board R × St R) : Blur innerLaw (early C C' true x s) (early C C' false x s) := by
  cases x with
  | hash z | «show» j v i k => exact .refl _
  | send j l J =>
    simp only [early]
    split_ifs
    swap; · exact .refl _
    simp only [map_eq_pure_bind, earlySend]
    refine MoulinCores.Blur.left (MoulinCores.Blur.right _ fun r => MoulinCores.Blur.right _ fun u => MoulinCores.Blur.left ?_ _) _
    cases l with
    | commit a | list l => exact .refl _
    | step v =>
      simp only [adjust, true_and, Bool.false_eq_true, false_and, if_false]
      split_ifs
      exacts [.refl _, .refl _, MoulinCores.Blur.drop _ _, .refl _]

variable {C C'}
theorem who_notes (J : Job R) (M : Notes R) (l : Label p) : (J.notes C M l).who = M.who := by cases l <;> rfl
theorem notes_sent (J : Job R) (M : Notes R) (l : Label p) : (J.notes C M l).sent = M.sent := by cases l <;> rfl
theorem leaves_then {Q α β : Type} {A : Q → Type} {P : α → Prop} {P' : β → Prop} {c : Prog Q A α} {f : α → Prog Q A β} (h : Leaves P c)
    (h' : ∀ a, P a → Leaves P' (f a)) : Leaves P' (c >>= f) := by
  induction c with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_any {Q α β : Type} {A : Q → Type} {P : β → Prop} (c : Prog Q A α) {f : α → Prog Q A β} (h : ∀ a, Leaves P (f a)) :
    Leaves P (c >>= f) := by
  induction c with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem unlock_who {σ v i z} {M : Notes R} : Leaves (·.who = M.who) (unlockO C C' σ v i z M) := by
  have f (L : List p.Party) (g : Notes R → p.Party → Ops R (Notes R)) (hg : ∀ N j, Leaves (·.who = N.who) (g N j)) (N : Notes R) :
      Leaves (·.who = N.who) (L.foldlM g N) := by
    induction L generalizing N with
    | nil => exact rfl
    | cons a L ih => exact leaves_then (hg N a) fun N' e => e ▸ ih N'
  refine leaves_any _ fun s => leaves_then (f _ _ ?_ M) fun N e => ?_
  · exact fun N j _ => rfl
  cases z <;> exact e
theorem closing_who {J : Job R} {M : Notes R} {l} : Leaves (·.who = M.who) (closing C C' J M l) := by
  have f (v) (L : List (Fin 16)) (N : Notes R) : Leaves (·.who = N.who) (L.foldlM (asks C C' J v) N) := by
    induction L generalizing N with
    | nil => exact rfl
    | cons a L ih =>
      refine leaves_then (P := (·.who = N.who)) ?_ fun N' e => e ▸ ih N'
      unfold asks; split_ifs; exacts [unlock_who, rfl]
  cases l with
  | commit a | list l => exact rfl
  | step v =>
    refine leaves_then (f v _ M) fun N e => ?_
    simp only [opening]; split_ifs
    exacts [fun _ => e, e]
theorem tail_who {J : Job R} {M : Notes R} {s j l m} : Leaves (·.2.who = update M.who l (insert j (M.who l))) (tail C C' J M s j l m) :=
  leaves_any _ fun _ => leaves_any _ fun _ => leaves_any _ fun _ => leaves_then closing_who fun _ e => e
theorem note_who (B : Board R) (M j l J) : (B.note M j l J).who = M.who := by cases l <;> rfl
theorem note_jobs (B : Board R) (M j l J) : (B.note M j l J).jobs = update B.jobs l (some J) := by cases l <;> rfl

/-- Inner terms are drawn at complete views alone. -/
def InnerDrawn (C : Finset p.Party) (B : Board R) (I : View p → Option (Inner R)) : Prop := ∀ v, I v ≠ none → v.list.signers \ C ⊆ B.who (.step v)

theorem lock_other {x : Post R} (hx : ∀ j l J, x ≠ .send j l J) (s : Board R × St R) :
    ∀ r ∈ (under (host C') (lockO C C') x s).support, r.2.1 = s.1 := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  refine lawWith_leaves (P := (·.2 = s.1)) ?_ _ a ha
  unfold lockO boardO
  split_ifs
  swap; · exact rfl
  cases x with
  | send j l J => exact absurd rfl (hx _ _ _)
  | hash z => dsimp only; cases s.1.set z <;> [exact fun _ => rfl; exact rfl]
  | «show» j v i k => dsimp only; split_ifs <;> exact fun _ => rfl

/-- With no early read, the terms of the last sender are uniform. -/
theorem early_lock : MoulinCores.Sim (fun (s : (Board R × St R) × (View p → Option (Inner R))) t => s.1 = t ∧ (∃ U, Inv C t.1 U) ∧ InnerDrawn C t.1 s.2)
    (earlyHost C C' false) (under (host C') (lockO C C')) := by
  rintro x ⟨_, I⟩ ⟨B, t⟩ ⟨rfl, ⟨U, inv⟩, dr⟩
  by_cases hx : ∀ j l J, x ≠ .send j l J
  · have e : early C C' false x (B, t) = sample (under (host C') (lockO C C') x (B, t)) := by
      cases x with
      | send j l J => exact absurd rfl (hx _ _ _)
      | _ => rfl
    rw [earlyHost, under, e, lawWith_sample, PMF.map_comp]
    conv_rhs => rw [← PMF.map_id (under _ _ _ _)]
    exact coupled_maps _ fun r hr => by
      have := lock_other hx _ r hr
      exact ⟨rfl, rfl, ⟨U, this ▸ inv⟩, this ▸ dr⟩
  push Not at hx
  obtain ⟨j, l, J, rfl⟩ := hx
  by_cases a : B.Allows C (.send j l J)
  swap
  · simp only [earlyHost, under, early, lockO, boardO, if_neg a, lawWith_pure, PMF.pure_map]
    exact Coupled.pure ⟨rfl, rfl, ⟨U, inv⟩, dr⟩
  simp only [earlyHost, under, early, lockO, boardO, if_pos a, lockSend_eq, earlySend, lawWith_map, PMF.map_comp, lawWith_sample_seq]
  rw [lawWith_seq]
  refine Coupled.map (coupled_binds _ fun r _ => ?_)
  rw [lawWith_sample_seq]
  have last (u : l.Msg R) (I' : View p → Option (Inner R)) (hI : ∀ v, I' v ≠ none → I v ≠ none ∨ (l = .step v ∧ (v.list.signers \ C).erase j ⊆ B.who l)) :
      Coupled (fun (a b) => a.1.1.1 = b.1.1 ∧ (B.note a.1.1.2 j l J, a.1.2) = (B.note b.1.2 j l J, b.2) ∧ (∃ U, Inv C (B.note b.1.2 j l J) U) ∧
        InnerDrawn C (B.note b.1.2 j l J) a.2) 1 0
      (lawWith (ro innerLaw) (sample (lawWith (host C') (tail C C' J (J.notes C B.toNotes l) r.1 j l
        (plainM C C' J.setting (J.notes C B.toNotes l) r.1 j l u)) r.2) : ICode R _) I')
      (lawWith (host C') (tail C C' J (J.notes C B.toNotes l) r.1 j l (plainM C C' J.setting (J.notes C B.toNotes l) r.1 j l u)) r.2) := by
    rw [lawWith_sample]
    conv_rhs => rw [← PMF.map_id (lawWith _ _ _)]
    refine coupled_maps _ fun o ho => ?_
    have w := lawWith_leaves tail_who _ o ho
    rw [who_notes] at w
    refine ⟨rfl, rfl, ⟨_, inv.send a w⟩, fun v n => ?_⟩
    rw [note_who]; erw [w]
    rcases hI v n with n' | ⟨rfl, n'⟩
    · by_cases e : Label.step v = l
      · subst e; rw [update_self]; exact (dr v n').trans (subset_insert _ _)
      · rw [update_of_ne e]; exact dr v n'
    · rw [update_self]; exact subset_insert_iff.2 n'
  have same (h : ∀ u, adjust C C' false J B.toNotes r.1 j l u = pure u) := coupled_binds (uniform (R := R) l) fun u _ => last u I fun _ n => .inl n
  cases l with
  | commit _ | list _ => exact same fun _ => rfl
  | step v =>
    by_cases c : (v.list.signers \ C).erase j ⊆ B.who (.step v) ∧ ¬ Apart C' v.list.signers j
    swap
    · have h (u) : adjust C C' false J B.toNotes r.1 j (.step v) u = pure u := by
        simp only [adjust, Bool.false_eq_true, false_and, if_false]; split_ifs with x y
        exacts [rfl, absurd ⟨x, y⟩ c, rfl]
      simp only [h, pure_bind]; exact same h
    have fresh : I v = none := by_contra fun n => a.2.1 (dr v n (inv.formed a).2)
    simp only [adjust, if_pos c.1, if_neg c.2, bind_map_left, lawWith_call_seq, ro_none _ fresh, PMF.bind_map, comp_def]
    have cp : Coupled (fun (x : Terms R × Inner R) (u : Terms R) => (x.1.1, x.1.2.1, x.1.2.2.1, target C C' J B.toNotes r.1 j v - x.2) = u) 1 0
        (unif (Terms R × Inner R)) (unif (Terms R)) := by
      let e : Terms R × Inner R ≃ Terms R × Inner R :=
        ⟨fun x => ((x.1.1, x.1.2.1, x.1.2.2.1, target C C' J B.toNotes r.1 j v - x.2), x.1.2.2.2),
          fun x => ((x.1.1, x.1.2.1, x.1.2.2.1, x.2), target C C' J B.toNotes r.1 j v - x.1.2.2.2), fun x => by simp, fun x => by simp⟩
      refine Coupled.of_map (f := fun x => (e x).1) (g := id) (Rel := Eq) (.of_eq ?_)
      rw [PMF.map_id, show (fun x => (e x).1) = Prod.fst ∘ e from rfl, ← PMF.map_comp, unif_map_equiv, unif_prod, PMF.map_bind]
      simp only [PMF.map_comp, comp_def]
      exact (congrArg _ (funext fun _ => PMF.map_const _ _)).trans (PMF.bind_pure _)
    rw [unif_prod] at cp
    refine fun F F' h1 hF => ?_
    have := cp (fun x => mean (lawWith (ro innerLaw) (sample (lawWith (host C') (tail C C' J (J.notes C B.toNotes (.step v)) r.1 j (.step v)
        (plainM C C' J.setting (J.notes C B.toNotes (.step v)) r.1 j (.step v) (x.1.1, x.1.2.1, x.1.2.2.1, target C C' J B.toNotes r.1 j v - x.2))) r.2) :
          ICode R _) (update I v (some x.2))) F)
      (fun u => mean (lawWith (host C') (tail C C' J (J.notes C B.toNotes (.step v)) r.1 j (.step v)
        (plainM C C' J.setting (J.notes C B.toNotes (.step v)) r.1 j (.step v) u)) r.2) F') (fun _ => mean_le_one _ h1) fun x u e => by
      subst e
      simpa only [one_mul, add_zero] using last _ (update I v (some x.2)) (fun v' n => by
        by_cases e : v' = v
        · exact .inr ⟨e ▸ rfl, e ▸ c.1⟩
        · rw [update_of_ne e] at n; exact .inl n) F F' h1 hF
    simpa only [mean_bind, mean_map, uniform] using this

end MoulinTables.Wire.Locks
