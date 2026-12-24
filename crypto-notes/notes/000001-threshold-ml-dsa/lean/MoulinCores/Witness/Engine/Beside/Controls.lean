import MoulinCores.Witness.Engine.Beside.Plan

/-! # Controls: games that bar a kind of move beside a corrupt party sign no message -/
noncomputable section
namespace MoulinCores.Run.Mixed
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire MoulinCores.Honest Wired Honest
open SeedEngine.Setting hiding w B A E K F top deep star θ
open MoulinCores.Run.Frame hiding w B A E K F L e top deep star sums θ most home named

section Leaves
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {I : α → Prop} {J : β → Prop} {m : Prog Q R α}
theorem leaves_seq {k : α → Prog Q R β} (h : Common.Leaves I m) (hk : ∀ a, I a → Common.Leaves J (k a)) : Common.Leaves J (m >>= k) := by
  induction m with
  | ret a => exact hk a h
  | draw l f ih => exact fun b => ih b (h b)
  | ask z f ih => exact fun b => ih b (h b)
theorem leaves_any (m : Prog Q R α) : Common.Leaves (fun _ => True) m := by
  induction m with
  | ret a => trivial
  | draw l f ih => exact ih
  | ask z f ih => exact ih
theorem leaves_then {k : α → Prog Q R β} (hk : ∀ a, Common.Leaves J (k a)) : Common.Leaves J (m >>= k) := leaves_seq (leaves_any m) fun a _ => hk a
theorem leaves_kept {B : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (stay : ∀ x s, B s → Common.Leaves (fun r => B r.2) (h x s)) {s} (hs : B s) :
    Common.Leaves (fun r => B r.2) (m.serve h s) := by
  induction m generalizing s with
  | ret a => exact hs
  | draw l f ih => exact fun b => ih b hs
  | ask z f ih => exact leaves_seq (stay z s hs) fun r hr => ih r.1 hr
theorem leaves_served (hm : Common.Leaves I m) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s) : Common.Leaves (fun r => I r.1) (m.serve h s) := by
  induction m generalizing s with
  | ret a => exact hm
  | draw l f ih => exact fun b => ih b (hm b) s
  | ask z f ih => exact leaves_then fun r => ih r.1 (hm _) r.2
theorem leaves_aside {V' : Q' → Type} (ν : (z : Q') → PMF (V' z)) {m : Prog (Q ⊕ Q') (Two R V') α} (hm : Common.Leaves I m) : Common.Leaves I (aside ν m) :=
  leaves_seq (leaves_served hm _ _) fun _ h => h
theorem leaves_through (hm : Common.Leaves I m) (h : (x : Q) → Prog Q' R' (R x)) : Common.Leaves I (m.via h) := by
  induction m using Prog.induction_do with
  | hp a => rw [via_pure]; exact hm
  | hs γ l k ih => rw [via_bind, via_sample]; exact fun b => ih b (hm b)
  | hc x k ih => rw [via_bind]; exact leaves_then fun b => ih b (hm b)
theorem leaves_law (hm : Common.Leaves I m) (h : (x : Q) → σ → PMF (R x × σ)) (s) : ∀ r ∈ (lawWith h m s).support, I r.1 := by
  induction m generalizing s with
  | ret a => intro r hr; rw [(PMF.mem_support_pure_iff ..).1 hr]; exact hm
  | draw l f ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b (hm b) s r hr
  | ask z f ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr; exact ih b.1 (hm _) _ r hr
end Leaves

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts)
/-- The kind of move that is barred: starts on a request, taking the result of a pass, or the steps after the message. -/
inductive Bar | start | collect | late
/-- `turn`, where one kind of move is refused if the corrupt set is not empty. -/
def barred (b : Bar) (key : Key) : (x : F.Turn (F.Mail C C')) → F.Home C C' → F.Code (F.setting C C').Call (Call.Ans _) (Shows F C C' (.inr x) × F.Home C C')
  | .start j o, s => if b = .start ∧ C ≠ ∅ then pure (none, s) else turn N (F.mailPorts C C') key (.start j o) s
  | .collect j n, s => if b = .collect ∧ C ≠ ∅ then pure (False, s) else turn N (F.mailPorts C C') key (.collect j n) s
  | .late x m, s => if b = .late ∧ C ≠ ∅ then pure ((Call.refuse x, none), s) else turn N (F.mailPorts C C') key (.late x m) s
  | x, s => turn N (F.mailPorts C C') key x s
/-- `signing` in this game. -/
def barredSigning (b : Bar) (P : F.MailPlayer C C' (Option Sig)) (msg : Bytes) : Prog (F.setting C C').Call (Call.Ans _) Prop :=
  aside (fun _ => unif Out) <| aside Table.law do
    let key ← sample (ideal Stock.key)
    let (σ, s) ← P.serve (σ := F.Home C C') (fun | .inl z, s => (·, s) <$> hashed z | .inr x, s => barred N b key x s) {}
    match σ with
    | some σ => pure ((← accepts hashed 55 key.pub.pk msg σ) ∧ msg ∈ s.desk.book.signed)
    | none => pure False

/-- With no corrupt party nothing is barred. -/
theorem barred_empty (b : Bar) (P : F.MailPlayer ∅ C' (Option Sig)) (msg : Bytes) : barredSigning N b P msg = signing N P msg := by
  have one (key x s) : barred (F := F) (C := ∅) (C' := C') N b key x s = turn N (F.mailPorts ∅ C') key x s := by
    cases x <;> first | rfl | exact if_neg fun h => h.2 rfl
  simp only [barredSigning, signing, one]
  rfl

/-- Nothing is signed, and no attempt is open. -/
def Shut (B : Book p) : Prop := B.signed = [] ∧ ∀ j a, B.phase j a = none
theorem close_shut {B : Book p} (h : Shut B) (j a) : Shut (B.close j a) :=
  ⟨h.1, fun l b => by simp only [Book.close, Book.setPhase, Book.mark, update_apply]; split_ifs <;> simp [update_apply, h.2]⟩
theorem late_shut {B : Book p} (h : Shut B) {x} (hx : Frame.Late x) : Common.Leaves (fun r => Shut r.2) (Book.step C N x B) := by
  cases x with
  | key | propose => exact hx.elim
  | drop j y =>
    show Shut _
    split
    exacts [close_shut h .., h, h]
  | restart j => exact ⟨h.1, fun l a => by simp only [update_apply]; split_ifs <;> simp [h.2]⟩
  | act n x =>
    rw [Book.step]
    split
    swap
    · exact h
    cases x
    case top => simp only [Book.act, h.2]; rw [if_neg nofun]; exact h
    case close => exact close_shut h ..
    case hear => simp only [Book.act, h.2]; exact h
    case «open» => simp only [Book.act, h.2]; exact h
    case tell => simp only [Book.act, h.2]; exact h
    case release => simp only [Book.act, h.2]; exact h
    all_goals exact hx.elim
theorem local_same (s : F.Front) (n) {x : Act p} (hx : ∃ j, x = .join j ∨ x = .fail j) :
    (s.local' N C (.act n x)).2.signed = s.desk.book.signed ∧ (s.local' N C (.act n x)).2.phase = s.desk.book.phase := by
  have : Common.Leaves (fun r => r.2.signed = s.desk.book.signed ∧ r.2.phase = s.desk.book.phase) (Book.step C N (.act n x) s.desk.book) := by
    rw [Book.step]
    split
    · obtain ⟨j, rfl | rfl⟩ := hx <;> (simp only [Book.act]; split_ifs <;> exact ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
  unfold Front.local'
  split
  · next e => rw [e] at this; exact this
  · exact ⟨rfl, rfl⟩

/-- What each move keeps. -/
def Kept (b : Bar) (s : F.Home C C') : Prop := s.desk.book.signed = [] ∧ (b ≠ .late → ∀ j a, s.desk.book.phase j a = none) ∧ (b = .start → s.runs = fun _ _ => none)
theorem barred_keeps (hC : C ≠ ∅) (b : Bar) (key x) (s : F.Home C C') (h : Kept b s) : Common.Leaves (fun r => Kept b r.2) (barred N b key x s) := by
  cases x with
  | hash z => simp only [barred, turn]; split_ifs; exacts [leaves_then fun _ => h, h]
  | key a c =>
    simp only [barred, turn]
    split_ifs <;> first | exact h | exact leaves_then fun _ => h
  | draw j =>
    simp only [barred, turn]
    split_ifs
    · exact h
    · exact leaves_then fun g => by show Kept b _; dsimp only; split_ifs <;> exact h
  | engine z => exact leaves_then fun _ => h
  | fail j m =>
    show Kept b _
    cases e : s.runs j m with
    | none => exact h
    | some n =>
      have := local_same (C := C) N s.toFront n ⟨j, .inr rfl⟩
      exact ⟨this.1.trans h.1, fun z => this.2 ▸ h.2.1 z, h.2.2⟩
  | start j o =>
    rw [barred]
    split_ifs with z
    · exact h
    cases o with
    | inr o => exact leaves_then fun _ => h
    | inl o =>
      rw [turn]
      split_ifs
      swap
      · exact leaves_then fun _ => h
      split
      · exact h
      next s' e =>
      refine leaves_then fun y => leaves_then fun r => ?_
      cases r with
      | none => exact h
      | some r =>
        have := local_same (C := C) N (s.list o) (s.number o) ⟨j, .inl rfl⟩
        have l : (s.list o).desk.book.signed = s.desk.book.signed ∧ (s.list o).desk.book.phase = s.desk.book.phase := by
          unfold Front.list; split_ifs <;> exact ⟨rfl, rfl⟩
        unfold Front.join at e
        dsimp only at e
        split_ifs at e
        cases e
        exact ⟨this.1.trans (l.1.trans h.1), fun c => (this.2.trans l.2) ▸ h.2.1 c, fun c => (z ⟨c, hC⟩).elim⟩
  | collect j m =>
    rw [barred]
    split_ifs with z
    · exact h
    rw [turn]
    split
    swap
    · exact h
    next n r e =>
    split_ifs
    swap
    · exact h
    refine leaves_then fun o => ?_
    cases o with
    | none => exact h
    | some o =>
      cases b with
      | start => simp [h.2.2 rfl] at e
      | collect => exact (z ⟨rfl, hC⟩).elim
      | late => exact ⟨h.1, fun c => (c rfl).elim, nofun⟩
  | late x m =>
    rw [barred]
    split_ifs with z
    · exact h
    have nb : b ≠ .late := fun c => z ⟨c, hC⟩
    rw [turn]
    split_ifs with y
    swap
    · exact h
    refine leaves_seq (leaves_through (late_shut (C := C) N ⟨h.1, h.2.1 nb⟩ y.1) _) fun ⟨r, B⟩ hB => ?_
    have e : (s.desk.note (fun _ => default) m B x r).1.book = B := by unfold Desk.note; split <;> rfl
    have k : Kept b { s with desk := (s.desk.note (fun _ => default) m B x r).1 } := 
      ⟨(congrArg Book.signed e).trans hB.1, fun _ j a => (congrArg (·.phase j a) e).trans (hB.2 j a), h.2.2⟩
    dsimp only
    split
    exacts [leaves_then fun _ => k, k]

/-- **Control: in a game that bars all starts, all passes or all steps from Top on beside a corrupt party, no message is signed,** whatever the adversary does. So
`SignsBeside` fails in such a game, while each run with no corrupt party stays as it is (`barred_empty`). -/
theorem barred_fails (X : F.Rules C C') (hC : C.Nonempty) (b : Bar) (P : F.MailPlayer C C' (Option Sig)) (msg : Bytes) :
    (real X.profile).Pr (barredSigning N b P msg) = 0 := by
  have one : Common.Leaves Not (barredSigning N b P msg) := by
    refine leaves_aside _ (leaves_aside _ ?_)
    refine leaves_then fun key => leaves_seq (leaves_kept (B := Kept b) (fun x s h => ?_) ⟨rfl, fun _ _ _ => rfl, fun _ => rfl⟩) fun ⟨σ, s⟩ h => ?_
    · cases x
      exacts [leaves_then fun _ => h, barred_keeps N hC.ne_empty b key _ s h]
    · cases σ
      exacts [not_false, leaves_then fun _ z => List.not_mem_nil (h.1 ▸ z.2)]
  rw [Env.Pr, (PMF.apply_eq_zero_iff _ _).2, ENNReal.toReal_zero]
  intro z
  obtain ⟨s, -, z⟩ := (PMF.mem_support_bind_iff ..).1 z
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 z
  exact leaves_law one _ s r hr (e ▸ trivial)

end MoulinCores.Run.Mixed
