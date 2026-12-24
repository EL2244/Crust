import Pingo.Game.Wire.Logic
import Pingo.Game.Engine.Vault

/-! # Pingo: only Reveal binds a signer or steers a block on a message -/
noncomputable section
namespace Pingo.Game.Contents
open Classical Finset Function
open Common Common.Threshold Coin Relation
variable {Γ : Family} {α β : Type}

/-- The content, place and message of a step Reveal, if there is one. -/
abbrev Aim (Γ : Family) := Option (Dig × Place Γ × Bytes)
variable {o : Aim Γ}
/-- Each new binding and each new message is that of `o`. -/
structure Adds (o : Aim Γ) (s s' : Mir Γ) : Prop where
  ledger : s.ledger <:+ s'.ledger
  binds : ∀ ct j, s'.ledger.Has (.bind ct j) → s.ledger.Has (.bind ct j) ∨ ∃ m, o = some (ct, j, m)
  msgs : ∀ m ∈ s'.truth.msgs, m ∈ s.truth.msgs ∨ ∃ ct j p c, o = some (ct, j, m) ∧ s'.ledger.Has (.opens ct p (some (m, c)))
theorem Adds.same {s s' : Mir Γ} (e : s'.ledger = s.ledger) (e' : s'.truth.msgs = s.truth.msgs) : Adds o s s' :=
  ⟨e ▸ List.suffix_rfl, fun _ _ h => .inl (e ▸ h), fun _ h => .inl (e' ▸ h)⟩
theorem Adds.trans {s s' s'' : Mir Γ} (a : Adds o s s') (b : Adds o s' s'') : Adds o s s'' :=
  ⟨a.ledger.trans b.ledger, fun ct j h => (b.binds ct j h).elim (a.binds ct j) .inr, fun m h => (b.msgs m h).elim
    (fun h => (a.msgs m h).imp_right fun ⟨ct, j, p, c, e, v, k⟩ => ⟨ct, j, p, c, e, v, b.ledger.subset k⟩) .inr⟩
theorem Adds.aim {s s' : Mir Γ} (a : Adds none s s') : Adds o s s' :=
  ⟨a.ledger, fun ct j h => (a.binds ct j h).imp_right nofun, fun m h => (a.msgs m h).imp_right nofun⟩
theorem Adds.quiet {C} {s s' : Mir Γ} {L L'} (q : Quiet C s L s' L') : Adds o s s' := by
  obtain ⟨l, e, t⟩ := q.ledger
  refine ⟨e ▸ List.suffix_append _ _, fun ct j ⟨a, h⟩ => .inl ⟨a, ?_⟩, fun m h => .inl (by rwa [q.truth] at h)⟩
  exact (List.mem_append.1 (e ▸ h)).resolve_left fun h => t _ h

/-- The call binds or steers as `o` allows. -/
def Fits (o : Aim Γ) : Inner Γ → Prop
  | .bind ct j => ∃ m, o = some (ct, j, m)
  | .opens ct _ (some y) => ∃ j, o = some (ct, j, y.1)
  | _ => True
/-- The call of the vault by place `j` on the message `msg` does so. -/
def Suits (o : Aim Γ) (j : Place Γ) (msg : Bytes) : Ora Γ ⊕ Act Γ → Prop
  | .inr (.gate ct _) | .inr (.reply ct _) => o = some (ct, j, msg)
  | _ => True

/-- Each run of the piece adds only what `o` allows. -/
structure Adding (o : Aim Γ) (m : M Γ α) : Prop where
  adds : ∀ g s L, ∀ r ∈ (M.run g m s L).support, Adds o s r.1.2
namespace Adding
theorem sure {m : M Γ α} (h : ∀ g s L, ∃ r, M.run g m s L = .pure r ∧ Adds o s r.1.2) : Adding o m :=
  ⟨fun g s L r hr => by
    obtain ⟨u, e, k⟩ := h g s L
    rw [e, PMF.mem_support_pure_iff] at hr; exact hr ▸ k⟩
theorem pure (a : α) : Adding o (pure a : M Γ α) := sure fun _ _ _ => ⟨_, rfl, .same rfl rfl⟩
theorem seq {m : M Γ α} {f : α → M Γ β} (a : Adding o m) (b : ∀ x, Adding o (f x)) : Adding o (m >>= f) :=
  ⟨fun g s L r hr => by
    rw [M.run_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨u, hu, hr⟩ := hr
    exact (a.adds g s L u hu).trans ((b _).adds g _ _ r hr)⟩
theorem fmap {m : M Γ α} {f : α → β} (a : Adding o m) : Adding o (f <$> m) := by
  rw [← bind_pure_comp]; exact seq a fun _ => pure _
theorem cond {c : Prop} [Decidable c] {m m' : M Γ α} (a : Adding o m) (b : Adding o m') : Adding o (if c then m else m') := by
  split <;> assumption
theorem option {x : Option β} {m : M Γ α} {f : β → M Γ α} (a : Adding o m) (b : ∀ x, Adding o (f x)) : Adding o (x.elim m f) := by
  cases x; exacts [a, b _]
theorem folds {f : β → α → M Γ β} (a : ∀ r x, Adding o (f r x)) (l : List α) (r : β) : Adding o (l.foldlM f r) := by
  induction l generalizing r with
  | nil => exact pure _
  | cons x l ih => rw [List.foldlM_cons]; exact seq (a _ _) ih
theorem fors {f : α → M Γ PUnit} (a : ∀ x, Adding o (f x)) (l : List α) : Adding o (l.forM f) := by
  induction l with
  | nil => exact pure _
  | cons x l ih => exact seq (a _) fun _ => ih
theorem maps {f : α → M Γ β} (a : ∀ x, Adding o (f x)) (l : List α) : Adding o (l.mapM f) := by
  induction l with
  | nil => exact pure _
  | cons x l ih => rw [List.mapM_cons]; exact seq (a _) fun _ => seq ih fun _ => pure _
theorem get : Adding o (get : M Γ _) := sure fun _ _ _ => ⟨_, rfl, .same rfl rfl⟩
theorem book : Adding o (M.book : M Γ _) := sure fun _ _ _ => ⟨_, rfl, .same rfl rfl⟩
theorem change (f : Book Γ → Book Γ) : Adding o (M.change f) := sure fun _ _ _ => ⟨_, rfl, .same rfl rfl⟩
theorem alter {f : Truth Γ → Truth Γ} (h : ∀ t, (f t).msgs = t.msgs) : Adding o (M.alter f) :=
  sure fun _ _ _ => ⟨_, rfl, .same rfl (h _)⟩
theorem program (z : Other Γ) (a : z.Ans) : Adding o (M.program z a) := change _
theorem draw (p : PMF α) : Adding o (M.draw p : M Γ α) := ⟨fun g s L r hr => by
  rw [M.run_draw, PMF.mem_support_map_iff] at hr
  obtain ⟨a, -, rfl⟩ := hr; exact .same rfl rfl⟩
theorem fips (y : Bytes) : Adding o (M.cal (.fips y) : M Γ _) := sure fun _ _ _ => ⟨_, rfl, .same rfl rfl⟩
theorem note (d : List Dig) : Adding o (M.cal (.note d) : M Γ _) := sure fun _ _ _ => ⟨_, rfl, .same rfl rfl⟩
theorem bytes : Adding o (M.cal .bytes : M Γ _) := ⟨fun g s L r hr => by
  rw [M.run_bytes, PMF.mem_support_map_iff] at hr
  obtain ⟨a, -, rfl⟩ := hr; exact .same rfl rfl⟩
theorem mint (z : Ora Γ) : Adding o (M.mint z) := by
  unfold M.mint
  exact seq get fun _ => cond (draw _) (sure fun _ _ _ => ⟨_, rfl, .same rfl rfl⟩)
theorem serve {Q : Type} {R : Q → Type} {P : Q → Prop} {h : (x : Q) → M Γ (R x)} (a : ∀ x, P x → Adding o (h x))
    {p : Common.Prog Q R α} (hp : Engine.Only P p) : Adding o (fun s => p.serve h s : M Γ α) := by
  induction p with
  | ret a => exact ⟨(pure a).adds⟩
  | draw l k ih =>
    refine ⟨fun g s L r hr => ?_⟩
    obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    exact (ih b (hp b)).adds g s L r hr
  | ask x k ih => exact ⟨(seq (a x hp.1) fun r => ih r (hp.2 r)).adds⟩
variable (C : Finset (Party Γ)) (key : KeyOnly.Public) (part : Party Γ → Finset (Party Γ) → Part) (Y : Layout Γ) (j : Place Γ)
theorem truth_msgs (l : Ledger Γ) {x : Inner Γ} (h : Straight x) (s : Truth Γ) : Common.Leaves
    (fun r => ∀ m ∈ r.2.msgs, m ∈ s.msgs ∨ ∃ ct p c, x = .opens ct p (some (m, c))) (Game.truth C key part l x s) := by
  have elim : ∀ {γ δ : Type} {P : δ → Prop} (o : Option γ) {p : Common.P δ} {f : γ → Common.P δ},
      Common.Leaves P p → (∀ a, Common.Leaves P (f a)) → Common.Leaves P (o.elim p f) := fun o _ _ h h' => by cases o; exacts [h, h' _]
  have elim' : ∀ {γ δ : Type} {P : δ → Prop} (o : Option γ) {p : δ} {f : γ → δ}, P p → (∀ a, P (f a)) →
      Common.Leaves P (Pure.pure (o.elim p f) : Common.P δ) := fun o _ _ h h' => by cases o; exacts [h, h' _]
  cases x with
  | toss | cells | gate | reply | respond => exact h.elim
  | leaf => exact leaves_seq fun _ => leaves_seq fun _ _ => .inl
  | commit => exact leaves_fmap fun _ _ => .inl
  | opens ct p y =>
    refine elim _ (fun _ => .inl) fun _ => ?_
    cases y with
    | none => exact fun _ => .inl
    | some y => exact leaves_seq fun _ m hm => (List.mem_cons.1 hm).symm.imp_right fun e => ⟨ct, p, y.2, by rw [e]⟩
  | score => exact elim _ (fun _ => .inl) fun _ => leaves_seq fun _ _ => .inl
  | prove =>
    exact elim _ (fun _ => .inl) fun _ => leaves_seq fun _ => elim' _ (fun _ => .inl) fun _ => by
      dsimp only; split <;> exact fun _ => .inl
  | weights | coin => exact elim' _ (fun _ => .inl) fun _ _ => .inl
  | tryKey =>
    refine elim' _ (fun _ => .inl) fun _ => ?_
    dsimp only; split
    · split <;> exact fun _ => .inl
    · exact fun _ => .inl
  | _ => exact fun _ => .inl
attribute [local irreducible] StateT.bind StateT.pure StateT.map StateT.get StateT.modifyGet List.mapM List.forM List.foldlM
  Option.elim M.cal M.draw M.book M.change M.alter M.mint M.program
theorem covering (ct : Dig) (j i : Place Γ) : Adding o (M.covering Y ct j i) := by
  unfold M.covering
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply mint
    | exact alter fun _ => rfl | exact trivial | intro _ | split | dsimp only
attribute [local irreducible] M.covering
theorem truth (l : Ledger Γ) {x : Inner Γ} (h : ¬ Straight x) : Adding o (M.truth C key part l x) := by
  cases x
  case toss | cells | gate | reply | respond =>
    unfold M.truth
    repeat' first
      | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
      | apply mint | apply draw | apply covering
      | exact alter fun _ => rfl | exact trivial | intro _ | split | dsimp only
  all_goals exact (h trivial).elim
attribute [local irreducible] M.truth
theorem inner {x : Inner Γ} (f : Fits o x) : Adding o (M.inner C key part x) := ⟨fun g s L r hr => by
  by_cases h : s.ledger.Allows C s.truth.tapes s.truth.pick x
  swap
  · rw [M.run_foul g L h, PMF.mem_support_pure_iff] at hr
    subst hr; exact .same rfl rfl
  have push {t : Mir Γ} (a : x.Ans) (ct j) (k : Ledger.Has (⟨x, a⟩ :: t.ledger) (.bind ct j)) :
      t.ledger.Has (.bind ct j) ∨ ∃ m, o = some (ct, j, m) := by
    obtain ⟨u, k⟩ := k
    rcases List.mem_cons.1 k with k | k
    · cases k; exact .inr f
    · exact .inl ⟨u, k⟩
  by_cases st : Straight x
  · rw [M.run_straight g L h st, PMF.mem_support_map_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    refine ⟨List.suffix_cons _ _, push _, fun m hm => ?_⟩
    refine ((Steady.hashed_grows (truth_msgs C key part s.ledger st s.truth) g L u hu).1 m hm).imp_right ?_
    rintro ⟨ct, p, c, rfl⟩
    exact let ⟨j, e⟩ := f; ⟨ct, j, p, c, e, _, List.mem_cons_self⟩
  · rw [M.run_inner g L h, PMF.mem_support_map_iff] at hr
    obtain ⟨u, hu, rfl⟩ := hr
    exact ((truth C key part s.ledger st).adds g s L u hu).trans ⟨List.suffix_cons _ _, push _, fun _ => .inl⟩⟩
attribute [local irreducible] M.inner
theorem guess (z : Other Γ) : Adding o (M.guess C key part z) := by
  unfold M.guess
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply inner
    | exact alter fun _ => rfl | exact trivial | intro _ | split | dsimp only
attribute [local irreducible] M.guess
theorem again (P : Other Γ → Prop) : Adding o (M.again C key part P) := by
  unfold M.again
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply guess
    | exact alter fun _ => rfl | exact trivial | intro _ | split | dsimp only
theorem fresh (z : Ora Γ) : Adding o (M.fresh C key part z) := by
  unfold M.fresh
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply guess | apply mint
    | exact alter fun _ => rfl | exact trivial | intro _ | split | dsimp only
attribute [local irreducible] M.again M.fresh
theorem oracle (z : Ora Γ) : Adding o (M.oracle C key part z) := by
  rcases z with _ | _ | _ | _ | (_ | _ | _ | _ | _ | y)
  case other.fips => exact fips y
  all_goals exact seq book fun _ => option (seq (fresh C key part _) fun _ => seq (change _) fun _ => pure _) fun _ => pure _
theorem other (z : Other Γ) : Adding o (M.other C key part z) := oracle ..
attribute [local irreducible] M.oracle M.other
theorem opening (x m lst a) : Adding o (M.opening C key part Y x m lst a) := by
  unfold M.opening
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply mint | apply program | apply inner
    | exact alter fun _ => rfl | exact trivial | intro _ | split | dsimp only
theorem enter (pid ct b msg) : Adding (some (ct, j, msg)) (M.enter C key part j pid ct b) := by
  unfold M.enter
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply inner | apply again | exact ⟨_, rfl⟩
    | exact alter fun _ => rfl | exact trivial | intro _ | split | dsimp only
theorem closing (pid ct b p) : Adding o (M.closing C key part Y pid ct b p) := by
  unfold M.closing
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply other
    | exact alter fun _ => rfl | exact trivial | intro _ | split | dsimp only
attribute [local irreducible] M.closing
theorem expose (pid ct b msg p) : Adding (some (ct, j, msg)) (M.expose C key part Y pid ct b msg p) := by
  have f (x : Option Cells) : Fits (some (ct, j, msg)) (.opens ct p (x.map (msg, ·))) := by cases x; exacts [trivial, ⟨j, rfl⟩]
  unfold M.expose
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply closing | apply inner | apply program | exact f _
    | exact alter fun _ => rfl | exact trivial | intro _ | split | dsimp only
theorem folding (ct n l h v) : Adding o (M.folding C key part j ct n l h v) := by
  induction n generalizing l h v with
  | zero => exact pure _
  | succ n ih =>
    unfold M.folding
    repeat' first
      | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
      | apply oracle | apply inner | apply ih
      | exact alter fun _ => rfl | exact trivial | intro _ | split | dsimp only
attribute [local irreducible] M.opening M.enter M.expose M.folding
theorem vault (y u msg) {x} (f : Suits o j msg (.inr x)) : Adding o (M.vault C key part Y j y u msg x) := by
  cases x
  case' gate | reply => obtain rfl : o = _ := f
  all_goals
    unfold M.vault
    repeat' first
      | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
      | apply bytes | apply note | apply inner | apply again | apply draw | apply mint | apply opening | apply enter | apply program
      | apply expose | apply other | apply oracle | apply folding
      | exact alter fun _ => rfl | exact trivial | intro _ | split | dsimp only
attribute [local irreducible] M.vault
theorem mirrored (X : Ctx Γ) (y u msg) {code : Acts Γ α} (h : Engine.Only (Suits o j msg) code) :
    Adding o (X.mirrored Y j y u msg code) :=
  serve (fun x f => by cases x; exacts [oracle .., vault _ _ _ _ _ _ _ _ f]) h
theorem resource (p who x) : Adding o (M.resource C p part who x) := by
  unfold M.resource
  repeat' first
    | apply seq | apply fmap | apply option | apply cond | apply maps | apply fors | apply folds | apply pure | apply get | apply book | apply change
    | apply inner
    | exact alter fun _ => rfl | exact trivial | intro _ | split | dsimp only
end Adding
end Pingo.Game.Contents
