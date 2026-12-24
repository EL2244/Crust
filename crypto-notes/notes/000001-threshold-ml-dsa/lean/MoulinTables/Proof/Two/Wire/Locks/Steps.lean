import MoulinTables.Proof.Two.Wire.Locks.Base

/-! # The joined host, call by call -/
noncomputable section
namespace MoulinTables.Two.Wire.Locks
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores.Wire.Locks (Reads)
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party) (ω : Kept R) {α β : Type}

/-! ## Operations that leave the side as it is -/
/-- The answers to such operations. -/
def still (S : Side R) : (x : Op R) → Code R x.Val
  | .kept z => pure (ω z) | .rows a g => cell (.rows a g) | .tables a g => cell (.tables a g) | .own y => ownC S y
  | .hash z => cell (.plain z) | .name .. | .open _ => pure () | .test .. => pure False
def Quiet : Op R → Prop | .kept _ | .rows .. | .tables .. | .own _ => True | .hash z => ¬ (spotOf z).Mine R C' | _ => False
section Reads
variable {Q Q' : Type} {A : Q → Type} {A' : Q' → Type} {o : Q → Prop}
theorem reads_each {n : ℕ} {f : Fin n → Prog Q A α} (h : ∀ i, Reads o (f i)) : Reads o (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem reads_ite {c : Prop} [Decidable c] {x y : Prog Q A α} (h : c → Reads o x) (h' : ¬ c → Reads o y) : Reads o (if c then x else y) := by
  split_ifs with e; exacts [h e, h' e]
theorem reads_via {o' : Q' → Prop} {g : (z : Q) → Prog Q' A' (A z)} (h : ∀ z, o z → Reads o' (g z)) {x : Prog Q A α} (hx : Reads o x) :
    Reads o' (x.via g) := by
  induction x with
  | ret a => trivial
  | draw l k ih => exact fun b => ih b (hx b)
  | ask z k ih => exact (h z hx.1).bind fun r => ih r (hx.2 r)
theorem reads_foldlM {f : α → β → Prog Q A α} (h : ∀ a b, Reads o (f a b)) (l : List β) (a : α) : Reads o (l.foldlM f a) := by
  induction l generalizing a with
  | nil => trivial
  | cons b l ih => rw [List.foldlM_cons]; exact (h a b).bind ih
theorem reads_sample (l : PMF α) : Reads o (sample l : Prog Q A α) := fun _ => trivial
theorem via_foldlM (h : (x : Q) → Prog Q' A' (A x)) (f : α → β → Prog Q A α) (l : List β) (a : α) :
    (l.foldlM f a).via h = l.foldlM (fun a b => (f a b).via h) a := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih => simp only [List.foldlM_cons, via_bind, ih]
theorem each_pure {n : ℕ} (f : Fin n → α) : each n (fun i => (pure (f i) : Prog Q A α)) = pure f := by
  induction n with
  | zero => exact congrArg pure (Subsingleton.elim _ _)
  | succ n ih => rw [each_succ, pure_bind, ih, pure_bind]; exact congrArg pure (Fin.cons_self_tail f)
end Reads
theorem reads_op {o : Op R → Prop} {x : Op R} (h : o x) : Reads o (op x) := ⟨h, fun _ => trivial⟩
theorem reads_every {o : Op R → Prop} {ι : Type} [Fintype ι] {f : ι → Ops R β} (h : ∀ i, Reads o (f i)) : Reads o (every f) :=
  Reads.map _ (reads_each fun _ => h _)
theorem serve_quiet {x : Ops R α} (h : Reads (Quiet C') x) (S : Side R) : x.serve (hostC C C' ω) S = (·, S) <$> x.via (still ω S) := by
  induction x with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask z k ih =>
    have : hostC C C' ω z S = (·, S) <$> still ω S z := by
      cases z with
      | hash z => exact if_neg fun c => h.1 c.1
      | name | «open» | test => exact h.1.elim
      | _ => rfl
    show hostC C C' ω z S >>= _ = (·, S) <$> (still ω S z >>= _)
    rw [this, bind_map_left, map_bind]; exact congrArg _ (funext fun r => ih r (h.2 r))
/-- The calls of tables that are quiet. -/
def Calm : Empty ⊕ Table R → Prop | .inr (.hash z) => ¬ (spotOf z).Mine R C' | _ => True
theorem quiet_toOp {z : Table R} (h : Calm C' (.inr z)) : Reads (Quiet C') (toOp C' z) := by
  cases z with
  | hash z => exact reads_op h
  | rows a g => exact reads_ite (fun _ => reads_op trivial) fun _ => reads_op trivial
  | _ => exact reads_op trivial
theorem quiet_lift {x : With R Empty Nothing α} (h : Reads (Calm C') x) : Reads (Quiet C') (lift C' x) :=
  reads_via (fun | .inl e, _ => e.elim | .inr _, h => quiet_toOp C' h) h
theorem reads_look {o : Empty ⊕ Table R → Prop} {z : Table R} (h : o (.inr z)) : Reads o (look z : With R Empty Nothing _) := ⟨h, fun _ => trivial⟩
theorem reads_all {o : Empty ⊕ Table R → Prop} {ι : Type} [Fintype ι] {f : ι → With R Empty Nothing β} (h : ∀ i, Reads o (f i)) : Reads o (all f) :=
  Reads.map _ (reads_each fun _ => h _)
theorem calm_hidden (a : Name) : Reads (Calm C') (hidden a : With R Empty Nothing _) := (reads_look trivial).bind fun _ => (reads_look trivial).bind fun _ => trivial
theorem calm_secrets (l : Label p) : Reads (Calm C') (secretsOf l : With R Empty Nothing _) := by
  cases l with
  | commit a => exact (calm_hidden C' a).map _
  | list l => trivial
  | step v => exact (reads_look trivial).bind fun _ => (reads_each fun _ => calm_hidden C' _).bind fun _ => trivial
theorem calm_bare (σ : Setting R) (o s) {j : p.Party} (l : Label p) (h : j ∈ C' ∨ ∃ a, l = .commit a ∧ j ∉ R.garblers a \ C') :
    Reads (Calm C') (bare C C' σ o s j l : With R Empty Nothing _) := by
  cases l with
  | commit a =>
    have n : j ∉ R.garblers a \ C' := h.elim (fun h c => (mem_sdiff.1 c).2 h) fun ⟨_, e, h⟩ => by cases e; exact h
    exact reads_ite (fun _ => Reads.map _ ((reads_all fun _ => Reads.map _ (reads_look n)).bind fun _ =>
      (reads_all fun _ => Reads.map _ (reads_look n)).bind fun _ => (reads_all fun _ => Reads.map _ (reads_look n)).bind fun _ => trivial)) fun _ => trivial
  | list l => trivial
  | step v =>
    have n : j ∈ C' := h.resolve_right fun ⟨_, e, _⟩ => nomatch e
    exact Reads.map _ (reads_each fun _ => reads_ite (fun _ => Reads.map _ (reads_look (not_not.2 n))) fun _ => trivial)
theorem quiet_streams (σ : Setting R) (s) (j : p.Party) (l : Label p) : Reads (Quiet C') (streamsO C C' σ s j l) := by
  cases l with
  | commit a =>
    exact reads_ite (fun _ => Reads.map _ (reads_every fun _ => reads_op trivial)) fun n =>
      quiet_lift C' (reads_ite (fun _ => Reads.map _ (reads_all fun _ => reads_look n)) fun _ => trivial)
  | list l => trivial
  | step v =>
    exact reads_ite (fun n => quiet_lift C' (Reads.map _ (reads_each fun _ => reads_ite (fun _ => reads_look (not_not.2 n)) fun _ => trivial)))
      fun _ => Reads.map _ (reads_each fun _ => reads_ite (fun _ => reads_op trivial) fun _ => trivial)
theorem quiet_garble (m : Named R) (s a j) : Reads (Quiet C') (garbleO C C' m s a j) :=
  (reads_every fun _ => Reads.map _ (reads_op trivial)).bind fun _ => (reads_every fun _ => Reads.map _ (reads_op trivial)).bind fun _ =>
    (reads_every fun _ => Reads.map _ (reads_op trivial)).bind fun _ => trivial
theorem reads_pure {Q : Type} {A : Q → Type} {o : Q → Prop} (a : α) : Reads o (pure a : Prog Q A α) := trivial
theorem quiet_dress (g : Stage) (J : Job R) (s w j l m) : Reads (Quiet C') (dress C C' g J s w j l m) := by
  cases l <;> simp only [dress]
  all_goals repeat' first
    | exact reads_pure _ | exact quiet_streams .. | exact quiet_garble .. | exact reads_op trivial | exact quiet_toOp C' trivial
    | exact quiet_lift C' (calm_bare C C' _ _ _ _ (.inl ‹_›)) | exact quiet_lift C' (calm_bare C C' _ _ _ _ (.inr ⟨_, rfl, ‹_›⟩))
    | refine reads_ite (fun _ => ?_) fun _ => ?_ | refine reads_every fun _ => ?_ | refine reads_each fun _ => ?_
    | refine Reads.map _ ?_ | refine Reads.bind ?_ fun _ => ?_
theorem quiet_unlock (g : Stage) (σ : Setting R) (v i x z M) : Reads (Quiet C') (unlockO C C' g σ v i x z M) := by
  simp only [unlockO]
  repeat' first
    | exact reads_pure _ | exact reads_op trivial | exact quiet_toOp C' trivial | exact quiet_lift C' (calm_secrets C' _)
    | refine reads_ite (fun _ => ?_) fun _ => ?_ | refine reads_every fun _ => ?_ | refine Reads.bind ?_ fun _ => ?_

@[simp] theorem still_op (S : Side R) (x : Op R) : (op x).via (still ω S) = still ω S x := via_call _ _
@[simp] theorem still_hidden (S : Side R) (a : Name) : (lift C' (hidden a)).via (still ω S) = pure (hid ω a) := rfl
@[simp] theorem still_secrets (S : Side R) (l : Label p) : (lift C' (secretsOf l)).via (still ω S) = pure (secs ω l) := by
  cases l with
  | commit a | list l => rfl
  | step v =>
    have e (f : Fin 16 → With R Empty Nothing (Hidden R)) : lift C' (each 16 f) = each 16 fun i => lift C' (f i) := via_each ..
    have c (x : With R Empty Nothing (CoinKeys R)) (f : CoinKeys R → With R Empty Nothing (Secrets R)) :
      lift C' (x >>= f) = lift C' x >>= fun a => lift C' (f a) := via_bind ..
    have d (x : With R Empty Nothing (Fin 16 → Hidden R)) (f : _ → With R Empty Nothing (Secrets R)) :
      lift C' (x >>= f) = lift C' x >>= fun a => lift C' (f a) := via_bind ..
    have k : (lift C' (look (.coinKeys v.list.coin))).via (still ω S) = pure (ω (.coinKeys v.list.coin)) := rfl
    rw [secretsOf, c, via_bind, k, pure_bind, d, via_bind, e, via_each]
    simp only [still_hidden, each_pure, pure_bind]
    rfl

/-! ## A message -/
/-- The side after the attempts of a label are named. -/
def Side.naming (S : Side R) (J : Job R) : Label p → Side R
  | .commit a => S.name a (J.setting.named (.attempt a))
  | .list l => l.positions.foldl (fun S x => S.name x.attempt (J.setting.named (.attempt x.attempt))) S
  | .step v => v.list.positions.foldl (fun S x => S.name x.attempt (J.setting.named (.attempt x.attempt))) S
theorem serve_names (J : Job R) (l : Label p) (S : Side R) : (names J l).serve (hostC C C' ω) S = pure ((), S.naming J l) := by
  have key (L : List Position) (S : Side R) : (L.forM fun x => op (.name x.attempt (J.setting.named (.attempt x.attempt)))).serve (hostC C C' ω) S =
      pure ((), L.foldl (fun S x => S.name x.attempt (J.setting.named (.attempt x.attempt))) S) := by
    induction L generalizing S with
    | nil => rfl
    | cons x L ih => exact ih _
  cases l; exacts [rfl, key _ S, key _ S]
/-- The notes at the start of a message. -/
def opening (J : Job R) (M : Notes R) (j : p.Party) (l : Label p) : Notes R := J.answered C (J.notes C M l) j l
/-- The terms of a message, from the notes at its start and the uniform value `u`. -/
def terms (g : Stage) (J : Job R) (M : Notes R) (j : p.Party) (l : Label p) (u : l.Msg R) : l.Msg R :=
  let σ := J.setting; let s := secs ω l; let rest (O : Finset p.Party) := ∑ i ∈ O ∩ C, term C' σ {} 0 s i l O
  l.gather j fun O => if g.dead then M.hide l (if (O \ C).erase j ⊆ M.who l then
      M.total C' σ s l - rest O - ∑ i ∈ (O \ C).erase j, M.sent l i else u) u
    else if (O \ C).erase j ⊆ M.who l then J.total C C' s l - rest O - ∑ i ∈ (O \ C).erase j, M.sent l i else u
def noted (M : Notes R) (j : p.Party) (l : Label p) (m : l.Msg R) (z : Fin 16 → Vec 5 Fq) : Notes R := { M with
  who := update M.who l (insert j (M.who l)), sent := update M.sent l (update (M.sent l) j m), points := update M.points l (update (M.points l) j z) }
def unlocks (g : Stage) (σ : Setting R) (M : Notes R) : Label p → Ops R (Notes R)
  | .step v => (List.finRange 16).foldlM (fun M i => (M.answers v i).elim (pure M) fun z => unlockO C C' g σ v i z.1 z.2 M) M
  | _ => pure M
theorem quiet_unlocks (g : Stage) (σ : Setting R) (M l) : Reads (Quiet C') (unlocks C C' g σ M l) := by
  cases l with
  | step v => exact reads_foldlM (fun M i => by cases M.answers v i; exacts [trivial, quiet_unlock ..]) _ _
  | _ => trivial
/-- The side after the last honest message on a view. -/
def Side.closing (S : Side R) (J : Job R) (M : Notes R) : Label p → Side R
  | .step v => if v.list.signers \ C ⊆ M.who (.step v) then S.open (shows J M v) else S
  | _ => S
/-- A message, on cells. -/
def sendC (g : Stage) (j : p.Party) (l : Label p) (J : Job R) (B : Board R) (S : Side R) : Code R ((l.Msg R × Bare R) × Board R × Side R) := do
  let S := S.naming J l; let M := opening C J B.toNotes j l
  let u ← sample (uniform l); let w ← sample (unif (Fin 16 → Vec 5 Fq))
  let m := terms C C' ω g J M j l u
  let r ← (dress C C' g J (secs ω l) w j l m).via (still ω S)
  let M ← (unlocks C C' g J.setting (noted M j l m r.2) l).via (still ω S)
  pure (r.1, B.note C M j l J, S.closing C J M l)

variable {C C' ω} {g : Stage} {B : Board R} {S : Side R}
theorem full_refuse {x : Post R} (h : ¬ (B.Allows C x ∧ ¬ B.broken)) : full C C' ω g x (B, S) = pure (x.refuse, { B with broken := True }, S) := by
  simp only [full, mix, if_neg h]; rfl
theorem full_hash {z : Hash R} (h : ¬ B.broken) :
    full C C' ω g (.hash z) (B, S) = (B.set z).elim ((fun r => (r.1, B, r.2)) <$> hashC C C' ω z S) fun y => pure (y, B, S) := by
  simp only [full, mix, if_pos (And.intro (show B.Allows C (.hash z) from trivial) h)]
  cases B.set z
  · simp only [Option.elim_none, serve_map, op, Functor.map_map]; erw [serve_call]; rfl
  · rfl
theorem full_show {j a k} (h : B.Allows C (.show j a k) ∧ ¬ B.broken) : full C C' ω g (.show j a k) (B, S) =
    pure (if j ∈ C' then (k = ((B.fixed a).elim {} (·.1)).bunch C C' (hid ω a) a j true, B, S) else
      ((testC C C' ω a j k S).1 ∧ (g.late → a ∈ B.passed), B, (testC C C' ω a j k S).2)) := by
  simp only [full, mix, if_pos h]
  split_ifs <;> rfl
theorem full_send {j l J} (h : B.Allows C (.send j l J) ∧ ¬ B.broken) : full C C' ω g (.send j l J) (B, S) = sendC C C' ω g j l J B S := by
  simp only [full, mix, if_pos h, mixSend, sendC, serve_map, serve_seq, serve_names, pure_bind, serve_quiet C C' ω (quiet_lift C' (calm_secrets C' l)),
    still_secrets, map_pure, serve_sample, bind_map_left, serve_quiet C C' ω (quiet_dress C C' ..), map_bind, Functor.map_map]
  refine congrArg _ (funext fun u => congrArg _ (funext fun w => congrArg _ (funext fun r => ?_)))
  cases l with
  | commit a | list l => rfl
  | step v =>
    have := serve_quiet C C' ω (quiet_unlocks C C' g J.setting (noted (opening C J B.toNotes j (.step v)) j (.step v)
      (terms C C' ω g J (opening C J B.toNotes j (.step v)) j (.step v) u) r.2) (.step v)) (S.naming J (.step v))
    simp only [serve_seq, map_bind]
    erw [this, bind_map_left]
    refine congrArg _ (funext fun M => ?_)
    simp only [Side.closing]
    split_ifs <;> rfl

end MoulinTables.Two.Wire.Locks
