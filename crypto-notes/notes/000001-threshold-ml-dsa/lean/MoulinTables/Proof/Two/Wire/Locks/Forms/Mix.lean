import MoulinTables.Proof.Two.Wire.Locks.Forms.Sends

/-! # A message of a stage: the names, and then operations that keep them -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks.Form
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinTables.Wire.Locks (via_foldlM)
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) (g : Stage) {ω : Kept R} {α β : Type} {N : Names R} {ε : ℝ}
attribute [local irreducible] each List.finRange

/-- A message after the names. -/
def after (j : p.Party) (l : Label p) (J : Job R) (M : Notes R) : Ops R ((l.Msg R × Bare R) × Notes R) := do
  let M := J.answered C (J.notes C M l) j l; let σ := J.setting
  let s ← lift C' (secretsOf l); let u ← sample (uniform l); let w ← sample (unif (Fin 16 → Vec 5 Fq))
  let rest (O : Finset p.Party) := ∑ i ∈ O ∩ C, term C' σ {} 0 s i l O
  let m := l.gather j fun O => if g.dead then M.hide l (if (O \ C).erase j ⊆ M.who l then
      M.total C' σ s l - rest O - ∑ i ∈ (O \ C).erase j, M.sent l i else u) u
    else if (O \ C).erase j ⊆ M.who l then J.total C C' s l - rest O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
  let (out, z) ← dress C C' g J s w j l m
  let M := { M with
    who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m), points := update M.points l (update (M.points l) j z) }
  match l with
  | .step v => do
    let M ← (List.finRange 16).foldlM (fun M i => (M.answers v i).elim (pure M) fun z => unlockO C C' g σ v i z.1 z.2 M) M
    if v.list.signers \ C ⊆ M.who (.step v) then op (.open (shows J M v))
    pure (out, M)
  | _ => pure (out, M)
variable {C C' g} {j : p.Party}
theorem mixSend_eq (l : Label p) (J : Job R) (M : Notes R) : mixSend C C' g j l J M = names J l >>= fun _ => after C C' g j l J M := rfl

/-! ## Calls that name nothing and ask for own spots alone -/
section Reads
variable {Q : Type} {A : Q → Type} {P : Q → Prop}
theorem reads_each {n : ℕ} {f : Fin n → Prog Q A α} (h : ∀ i, Reads P (f i)) : Reads P (each n f) := by
  induction n with
  | zero => rw [each_zero]; trivial
  | succ n ih => rw [each_succ]; exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem reads_ite {c : Prop} [Decidable c] {a b : Prog Q A α} (h : c → Reads P a) (h' : ¬ c → Reads P b) : Reads P (if c then a else b) := by
  split_ifs with e; exacts [h e, h' e]
theorem reads_foldlM {f : α → β → Prog Q A α} (h : ∀ a b, Reads P (f a b)) (l : List β) (a : α) : Reads P (l.foldlM f a) := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih => rw [List.foldlM_cons]; exact (h a b).bind ih
theorem reads_via {Q' : Type} {A' : Q' → Type} {h : (x : Q') → Prog Q A (A' x)} (e : ∀ x, Reads P (h x)) (c : Prog Q' A' α) : Reads P (c.via h) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact (e x).bind ih
theorem reads_mono {P' : Q → Prop} (m : ∀ x, P x → P' x) {c : Prog Q A α} (h : Reads P c) : Reads P' c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨m x h.1, fun r => ih r (h.2 r)⟩
theorem only_of_reads {c : Prog Q A α} (h : Reads P c) : Only P c := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
end Reads
variable (C') in
abbrev Tame (x : Op R) : Prop := Calm x ∧ Owned C' x
theorem tame_op {x : Op R} (h : Tame C' x) : Reads (Tame C') (op x) := ⟨h, fun _ => trivial⟩
theorem tame_toOp (z : Table R) : Reads (Tame C') (toOp C' z) := by
  cases z with
  | rows a g => exact reads_ite (fun _ => tame_op ⟨trivial, trivial⟩) fun _ => tame_op ⟨trivial, trivial⟩
  | _ => exact tame_op ⟨trivial, trivial⟩
theorem tame_lift (c : With R Empty Nothing α) : Reads (Tame C') (lift C' c) :=
  reads_via (fun x => match x with | .inl x => x.elim | .inr z => tame_toOp z) c
theorem tame_every {ι : Type} [Fintype ι] {f : ι → Ops R β} (h : ∀ i, Reads (Tame C') (f i)) : Reads (Tame C') (every f) :=
  Reads.map _ (reads_each fun _ => h _)
theorem tame_streams (σ : Setting R) (s) (l : Label p) : Reads (Tame C') (streamsO C C' σ s j l) := by
  cases l with
  | commit a => exact reads_ite (fun e => Reads.map _ (tame_every fun _ => tame_op ⟨trivial, e⟩)) fun _ => tame_lift _
  | list l => trivial
  | step v => exact reads_ite (fun _ => tame_lift _) fun e => Reads.map _ (reads_each fun _ => reads_ite (fun _ => tame_op ⟨trivial, e⟩) fun _ => trivial)
theorem tame_pure (a : α) : Reads (Tame C') (pure a : Ops R α) := trivial
attribute [local irreducible] Reads lift toOp streamsO every op in
theorem tame_dress (J : Job R) (s w) (l : Label p) (m) : Reads (Tame C') (dress C C' g J s w j l m) := by
  cases l <;> simp only [dress, garbleO] <;> repeat' first
    | exact tame_lift _ | exact tame_toOp _ | exact tame_streams .. | exact tame_op ⟨trivial, trivial⟩ | exact tame_op ⟨trivial, ‹_›⟩
    | exact tame_pure _ | refine reads_ite (fun _ => ?_) fun _ => ?_ | refine tame_every fun _ => ?_ | refine reads_each fun _ => ?_
    | refine Reads.map _ ?_ | refine Reads.bind ?_ fun _ => ?_
attribute [local irreducible] Reads lift toOp streamsO every op in
theorem tame_unlock (σ : Setting R) (v i x z M) : Reads (Tame C') (unlockO C C' g σ v i x z M) := by
  simp only [unlockO]
  repeat' first
    | exact tame_lift _ | exact tame_toOp _ | exact tame_streams .. | exact tame_op ⟨trivial, trivial⟩ | exact tame_op ⟨trivial, ‹_›⟩
    | exact tame_pure _ | refine reads_ite (fun _ => ?_) fun _ => ?_ | refine tame_every fun _ => ?_ | refine reads_each fun _ => ?_
    | refine Reads.map _ ?_ | refine Reads.bind ?_ fun _ => ?_
theorem tame_after (l : Label p) (J : Job R) (M) : Reads (Tame C') (after C C' g j l J M) := by
  refine (tame_lift _).bind fun s => Reads.bind (fun _ => trivial) fun u => Reads.bind (fun _ => trivial) fun w => (tame_dress ..).bind fun r => ?_
  cases l with
  | commit a | list l => trivial
  | step v =>
    refine Reads.bind (reads_foldlM (fun M i => ?_) _ _) fun M => reads_ite (fun _ => Reads.bind (tame_op ⟨trivial, trivial⟩) fun _ => ?_) fun _ => ?_
    · cases M.answers v i; exacts [trivial, tame_unlock ..]
    all_goals trivial
theorem owned_names (J : Job R) (l : Label p) : Reads (Owned C') (names J l) := by
  have (l : List Position) : Reads (Owned C') (l.forM fun x => op (R := R) (.name x.attempt (J.setting.named (.attempt x.attempt)))) := by
    induction l with
    | nil => trivial
    | cons x l ih => exact ⟨trivial, fun _ => ih⟩
  cases l with
  | commit a => exact ⟨trivial, fun _ => trivial⟩
  | list l | step v => exact this _
theorem owned_mix (x : Post R) (B : Board R) : Reads (Owned C') (mix C C' g x B) := by
  refine reads_ite (fun _ => ?_) fun _ => trivial
  cases x with
  | hash z => refine Reads.map _ ?_; cases B.set z; exacts [⟨trivial, fun _ => trivial⟩, trivial]
  | send j l J => exact Reads.map _ ((owned_names J l).bind fun _ => reads_mono (fun _ h => h.2) (tame_after ..))
  | «show» j a k => exact reads_ite (fun _ => Reads.map _ (reads_mono (fun _ h => h.2) (tame_lift _))) fun e => Reads.map _ ⟨e, fun _ => trivial⟩

/-! ## The names -/
/-- The names after a message. -/
def renamed (N : Names R) (J : Job R) (l : Label p) : Names R := fun a =>
  if l.Reads a then some ((N a).getD (J.setting.named (.attempt a))) else N a
theorem serve_names (J : Job R) (l : Label p) : (names J l).serve (named C C' ω) N = pure ((), renamed N J l) := by
  have same {n n' : Names R} (e : ∀ a, n a = n' a) : (pure ((), n) : Code R (Unit × Names R)) = pure ((), n') := by rw [funext e]
  have (l : List Position) (N : Names R) : (l.forM fun x => op (R := R) (.name x.attempt (J.setting.named (.attempt x.attempt)))).serve (named C C' ω) N =
      pure ((), fun a => if ∃ x ∈ l, x.attempt = a then some ((N a).getD (J.setting.named (.attempt a))) else N a) := by
    induction l generalizing N with
    | nil => exact same fun a => by simp
    | cons x l ih =>
      refine (ih _).trans (same fun a => ?_)
      by_cases e : a = x.attempt
      · subst e; simp
      · simp [update_of_ne e, Ne.symm e]
  cases l with
  | commit a =>
    refine same fun b => ?_
    by_cases e : b = a
    · subst e; simp [renamed, Label.Reads]
    · simp [renamed, Label.Reads, e]
  | list l | step v => exact (this _ N).trans (same fun a => by simp only [renamed, Label.Reads]; congr)
theorem serve_mixSend (l : Label p) (J : Job R) (M : Notes R) : (mixSend C C' g j l J M).serve (named C C' ω) N =
    (·, renamed N J l) <$> (after C C' g j l J M).via (still C C' ω (renamed N J l)) := by
  rw [mixSend_eq, serve_seq, serve_names, pure_bind]
  exact serve_calm (reads_mono (fun _ h => h.1) (tame_after ..)) _

/-! ## The two ends -/
variable (C C' g) in
/-- The end of a message. -/
def tail (J : Job R) : (l : Label p) → l.Msg R × Bare R → Notes R → Ops R ((l.Msg R × Bare R) × Notes R)
  | .step v, out, M => do
    let M ← (List.finRange 16).foldlM (fun M i => (M.answers v i).elim (pure M) fun z => unlockO C C' g J.setting v i z.1 z.2 M) M
    if v.list.signers \ C ⊆ M.who (.step v) then op (.open (shows J M v))
    pure (out, M)
  | _, out, M => pure (out, M)
theorem after_eq (l : Label p) (J : Job R) (M : Notes R) : after C C' g j l J M = (do
    let M := J.answered C (J.notes C M l) j l; let σ := J.setting
    let s ← lift C' (secretsOf l); let u ← sample (uniform l); let w ← sample (unif (Fin 16 → Vec 5 Fq))
    let rest (O : Finset p.Party) := ∑ i ∈ O ∩ C, term C' σ {} 0 s i l O
    let m := l.gather j fun O => if g.dead then M.hide l (if (O \ C).erase j ⊆ M.who l then
        M.total C' σ s l - rest O - ∑ i ∈ (O \ C).erase j, M.sent l i else u) u
      else if (O \ C).erase j ⊆ M.who l then J.total C C' s l - rest O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
    let (out, z) ← dress C C' g J s w j l m
    let M := { M with
      who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m), points := update M.points l (update (M.points l) j z) }
    tail C C' g J l out M) := by cases l <;> rfl
theorem tail_step {c : Prop} [Decidable c] (U : Set (Key p)) (y : α) :
    (if c then (op (.open U) >>= fun _ => pure y : Ops R α) else pure y).via (still C C' ω N) = pure y := by
  split_ifs
  · rw [via_bind, via_op]; rfl
  · rfl
theorem tail_lock (J : Job R) (l : Label p) (out M) : (tail C C' ⟨true, true, true⟩ J l out M).via (still C C' ω N) =
    onCells C' ω mute ((out, ·) <$> unlockAll C C' J.setting M l) := by
  cases l with
  | commit a | list l => rfl
  | step v =>
    have (M : Notes R) (i : Fin 16) : ((M.answers v i).elim (pure M) fun z => unlockO C C' ⟨true, true, true⟩ J.setting v i z.1 z.2 M).via
        (still C C' ω N) = onCells C' ω mute ((M.answers v i).elim (pure M) fun z => unlock C C' J.setting v i z.1 z.2 M) := by
      cases M.answers v i; exacts [rfl, unlock_lock ..]
    simp only [tail, via_bind, via_foldlM, pure_bind, unlockAll, on_map, on_foldlM, this]
    rw [map_eq_pure_bind]
    exact congrArg _ (funext fun _ => tail_step ..)
theorem tail_pad (J : Job R) (l : Label p) (out M) :
    (fun r => (r.1, strip r.2)) <$> (tail C C' ⟨false, false, false⟩ J l out M).via (still C C' ω N) = pure (out, strip M) := by
  cases l with
  | commit a | list l => rfl
  | step v =>
    obtain ⟨M', a, b⟩ := unlocks_pad (C := C) (C' := C') (ω := ω) (N := N) J.setting v false (List.finRange 16) M
    simp only [tail, via_bind, a, pure_bind]
    erw [tail_step]
    rw [map_pure, b]
theorem after_lock {J : Job R} {l : Label p} (h : Fits N J.setting l) (M : Notes R) :
    (after C C' ⟨true, true, true⟩ j l J M).via (still C C' ω N) = onCells C' ω mute (do
      let (u, M) ← fake C C' J.setting (J.answered C (J.notes C M l) j l) j l
      (u, ·) <$> unlockAll C C' J.setting M l) := by
  simp only [after_eq, fake, via_bind, via_lift, on_secrets, via_sample, on_bind, on_sample, pure_bind, bind_assoc, dress_lock h, if_true, on_pure,
    on_ite, tail_lock]
  refine congrArg₂ _ (by cases l <;> rfl) (funext fun u => congrArg _ (funext fun w => ?_))
  split_ifs <;> simp only [bind_assoc, pure_bind]
theorem after_pad (hR : R.Ok ε) {J : Job R} {l : Label p} (h : Fits N J.setting l) (M : Notes R) :
    ((fun r => (r.1, strip r.2)) <$> (after C C' ⟨false, false, false⟩ j l J M).via (still C C' ω N)).Same (onCells C' ω mute (do
      let s ← secretsOf l
      let u : l.Msg R ← sample (match l with | .commit _ | .list _ | .step _ => unif _)
      let m := l.gather j fun O => if (O \ C).erase j ⊆ (strip M).who l then
        J.total C C' s l - ∑ i ∈ O ∩ C, term C' J.setting {} 0 s i l O - ∑ i ∈ (O \ C).erase j, (strip M).sent l i else u
      pure ((← ahead C C' J s j l m, ← bare C C' J.setting J.values s j l) + (← streams C C' J.setting s j l),
        { strip M with who := update (strip M).who l (insert j ((strip M).who l)), sent := update (strip M).sent l (update ((strip M).sent l) j m) }))) := by
  intro σ g s
  have d (w m) := dress_pad (C := C) (C' := C') (ω := ω) (j := j) hR h w m false
  simp only [on_bind, on_pure] at d
  have k₁ : (J.answered C (J.notes C M l) j l).who = M.who := by cases l <;> rfl
  have k₂ : (J.answered C (J.notes C M l) j l).sent = M.sent := by cases l <;> rfl
  have k₃ : (J.answered C (J.notes C M l) j l).set = M.set := by cases l <;> rfl
  simp only [after_eq, via_bind, via_lift, on_secrets, via_sample, on_bind, on_sample, pure_bind, map_bind, Bool.false_eq_true, if_false, on_pure,
    lawWith_sample_seq, tail_pad]
  simp only [strip, k₁, k₂, k₃]
  refine congrArg₂ _ (by cases l <;> rfl) (funext fun u => ?_)
  refine (congrArg _ (funext fun w => ?_)).trans (PMF.bind_const _ _)
  refine congrArg (lawWith g · s) ?_
  have e (m) (X : Notes R) := congrArg (fun c => c >>= fun out => (pure (out, X) : Code R _)) (d w m)
  simp only [bind_map_left, bind_assoc, pure_bind] at e
  exact e _ _

end MoulinTables.Two.Wire.Locks.Form
