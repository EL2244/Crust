import Refine.FrazilRobust.Proof.Rules.Held
/-! # What a part can do to the memory -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Fits
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open frazil.profile (Profile)
open frazil.key (Group Share)
open frazil.sources (Want Expanded)
open frazil_robust.holder (Holder)
open seed_engine (Abort)
open Common (Bytes Vec)
open Refine.Mldsa (read Gives)
open Refine.SeedEngine.Large (P)
open Refine.Frazil.Proof.Lists (mem_rising rising_sorted rising_nodup umax shl_one grown push_at deref_mut_spec mapM_take nats_at copy_eq
  try_inj bind_some pure_some pure_ok)
open Refine.Frazil.Shelf (index_eq index_eq' index_mut_eq index_mut_eq' slice_index_eq vec_ext bytes_eq ident_inj)
set_option linter.unusedSectionVars false

open frazil_robust.ahead (Ahead)
variable [X : Ext] {aes : Cipher} {M N : Memory}

/-- Moves that free no item of a list, mask no kit, send no body and bring no batch. -/
inductive Calm (aes : Cipher) : Memory → Memory → Prop
  | refl M : Calm aes M M
  | trans {M N O} : Calm aes M N → Calm aes N O → Calm aes M O
  | fields M salt batches attempts served last s c : Calm aes M { M with
      salt, batches, attempts, served, last, holder := { M.holder with signer := s, crew := c } }
  | close M i : Calm aes M (M.close i none)
  | spend M short kind : kind < 4 → Calm aes M (M.spend short kind)
  | abandon M : Calm aes M M.abandon
  | discard M : Calm aes M M.discard
  | sub M L : L.Sublist M.lists → (∀ o ∈ M.lists, ¬ o.held → o ∈ L) → Calm aes M { M with lists := L }
  | touch M i o o' : M.lists[i]? = some o → Touch o o' → Calm aes M { M with lists := M.lists.set i o' }
  | join M A : (Sound aes → Loose M → FitBench ⟨A, M.holder, M.shelf⟩) → ¬ Running A → Calm aes M { M with work := some A }
  | bench M A (t : Bench) : M.work = some A → (Sound aes → Loose M → FitBench t) → t.holder = { M.holder with signer := t.holder.signer, crew := t.holder.crew } →
      ((names M.shelf).Nodup → (names t.shelf).Sublist (names M.shelf) ∧ Fades M.shelf t.shelf ∧ Stays (fun _ => True) (fun _ => True) M.shelf t.shelf) →
      (Running t.work → Running A ∧ t.work.digest = A.digest) → Calm aes M { M with work := some t.work, holder := t.holder, shelf := t.shelf }
omit X in
theorem close_counts (M : Memory) (i keep) : (M.close i keep).begun = M.begun ∧ (M.close i keep).word = M.word := by
  unfold Memory.close; cases M.lists[i]? <;> exact ⟨rfl, rfl⟩
theorem Calm.counts (h : Calm aes M N) : N.begun = M.begun ∧ N.word = M.word := by
  induction h with
  | trans _ _ a b => exact ⟨b.1.trans a.1, b.2.trans a.2⟩
  | close M i => exact close_counts ..
  | spend M short kind =>
    exact (closes (fun o => Hits short (kind = 3) (kind = 2) o.coin ∨
      ∃ x ∈ o.positions, Hits short (kind = 3) (kind = 0) x.1 ∨ Hits short (kind = 3) (kind = 1) x.2) id (fun _ => rfl) (fun N => N.begun = M.begun ∧ N.word = M.word)
      (fun N i q => ⟨(close_counts N i none).1.trans q.1, (close_counts N i none).2.trans q.2⟩) ⟨rfl, rfl⟩).1
  | _ => exact ⟨rfl, rfl⟩
theorem Calm.signer (M : Memory) (s c) : Calm aes M { M with holder := { M.holder with signer := s, crew := c } } := .fields M _ _ _ _ _ s c
theorem calm_touch {i o o' s c} (e : M.lists[i]? = some o) (t : Touch o o') :
    Calm aes M { M with lists := M.lists.set i o', holder := { M.holder with signer := s, crew := c } } := (Calm.touch M i o o' e t).trans (.signer ..)
theorem Closed.calm {i o keep} (e : M.lists[i]? = some o) (h : Closed M i o keep N) : Calm aes (M.close i keep) N := by
  obtain ⟨o', s, c, t, rfl⟩ := h
  have := calm_touch (aes := aes) (s := s) (c := c) (close_at e keep).1 t
  rwa [(close_at e keep).2] at this
theorem calm_withdraw (M : Memory) (n) : Calm aes M (M.withdraw n) ∧ ∀ o ∈ (M.withdraw n).lists, o.born ≤ n → o.held :=
  withdraw_ind n (Calm aes M) (fun N i q => q.trans (.close N i)) (fun N l q => q.trans (.fields N _ _ _ _ l N.holder.signer N.holder.crew)) (.refl M)
theorem calm_forget (M : Memory) (n) : Calm aes M (M.forget n) := (calm_withdraw M n).1.trans (.sub _ _ (List.dropWhile_sublist _) fun o ho c => by
  rw [← List.takeWhile_append_dropWhile (p := fun o => decide (o.born ≤ n)) (l := (M.withdraw n).lists)] at ho
  exact (List.mem_append.1 ho).resolve_left fun q => c ((calm_withdraw (aes := aes) M n).2 o (List.takeWhile_sublist _ |>.subset q)
    (by simpa using List.mem_takeWhile_imp q)))

/-- Each list has its masked positions and its bodies still. -/
def Level (M N : Memory) : Prop := ∀ (i : ℕ) o o', M.lists[i]? = some o → N.lists[i]? = some o' → o'.tale.masked = o.tale.masked ∧ o'.bodies.length = o.bodies.length
inductive Did (aes : Cipher) (M : Memory) (kind : ℕ) (b : Bytes) : Memory → Prop
  | calm N : Calm aes M N → (kind = 9 → Level M N) → Did aes M kind b N
  | stepped A v r t : kind = 2 → M.work = some A → (stepped aes v).run ⟨A, M.holder, M.shelf⟩ = .ok (r, t) →
      Did aes M kind b { M with work := some t.work, holder := t.holder, shelf := t.shelf }
  | began N : Began M N → Did aes M kind b N
  | step i o c reply y : kind = 9 → M.find b = some i → M.lists[i]? = some o → ¬ o.held → o.step aes M.holder M.shelf c reply = some (.ok y) →
      Did aes M kind b { M with lists := M.lists.set i y.2.1, shelf := y.2.2 }
  | shown i o N : kind ∈ [10, 13, 14] → M.find b = some i → M.lists[i]? = some o → True' o (b.drop 10) →
      Calm aes (M.close i (some (byteIn b 10 + 1))) N → N.lists[i]?.isSome → Did aes M kind b N

omit X in
theorem onWork_ends {α : Type} {x : Acts Bench α} {Q} (h0 : Q (.error .Order) M) (h : ∀ A r t, M.work = some A → x.run ⟨A, M.holder, M.shelf⟩ = .ok (r, t) →
    Q r { M with work := some t.work, holder := t.holder, shelf := t.shelf }) : Ends (onWork x) M Q := fun _ _ u => by
  change (match M.work with | none => _ | some A => _) = _ at u
  split at u
  · cases ok_inj u; exact h0
  · obtain ⟨⟨r, t⟩, v, w⟩ := map_ok u
    cases w; exact h _ r t ‹_› v
theorem calmed_ends {α : Type} {x : Acts Bench α} (h : ∀ b, Ends x b fun _ => Calmed aes b) : Ends (onWork x) M fun _ => Calm aes M :=
  onWork_ends (.refl M) fun A r t e u => have q := h _ r t u
    .bench M A t e (fun hX l => q.2.1 hX l.holder.1 (l.work A e)) q.2.2 (fun _ => q.1.1 ▸ ⟨.refl _, .refl _, .refl _⟩) fun c => ⟨q.1.2.2 c, q.1.2.1⟩
theorem taken_ends (v) : Ends (onWork (takes v)) M fun _ => Calm aes M :=
  onWork_ends (.refl M) fun A r t e u => .bench M A t e (fun hX l => takes_fit hX l.holder.1 (l.work A e) u)
    (by rcases takes_ends _ _ _ u with rfl | rfl <;> rfl) (fun n => takes_facts n u) fun c => by
      rcases takes_ends _ _ _ u with rfl | rfl
      exacts [⟨c, rfl⟩, absurd c (ended_ended _)]
theorem signing_ends (v f) : Ends (signing v f) M fun _ => Calm aes M :=
  .get (.inside (fun _ => .refl M) fun _ _ => .inside (fun _ => .refl M) fun _ _ => .becomes (.pure (.signer M _ M.holder.crew)))
theorem sealing_ends (b) : Ends (sealing aes b) M fun _ => Calm aes M := by
  have a (_ : Abort) := Calm.refl (aes := aes) M
  unfold sealing
  refine .get ?_
  dsimp only
  split
  · exact .inside a fun _ _ => .inside a fun _ _ => .inside a fun _ _ => .inside a fun _ _ => signing_ends _ _
  · intro _ _ u
    obtain ⟨z, -, c⟩ := map_ok u
    cases c; exact .signer M _ M.holder.crew
  · exact .inside a fun _ _ => signing_ends _ _
  · exact .throw (.refl M)
omit X in
theorem holderActs_ends {α : Type} {x : Acts holder.Holder α} {P} (h : Ends x M.holder P) :
    Ends (holderActs x) M fun r N => ∃ h', P r h' ∧ N = { M with holder := h' } := fun _ _ u => by
  obtain ⟨⟨r, t⟩, v, w⟩ := map_ok u
  cases w; exact ⟨t, h r t v, rfl⟩
theorem joins_ends (salt v) (h : holder.Holder) : Ends (joins salt v) h fun r t => t = { h with signer := t.signer, crew := t.crew } ∧
    ∀ y, r = .ok y → ¬ Running y.1 ∧ (Sound aes → FitHolder h → ∀ m : Shelf, FitShelf h.share.group m → m.length < 64 → FitBench ⟨y.1, h, m⟩) := fun r t e => by
  have : Ends (joins salt v) h fun r t => t = { h with signer := t.signer, crew := t.crew } ∧ ∀ y, r = .ok y → ¬ Running y.1 := by
    have a (e : Abort) : h = { h with signer := h.signer, crew := h.crew } ∧ ∀ y : Ahead × Bytes, Except.error e = .ok y → ¬ Running y.1 :=
      ⟨rfl, fun _ e => nomatch e⟩
    unfold joins
    refine .get (.inside a fun _ _ => .inside a fun _ _ => .inside a fun _ _ => .inside a fun _ _ => .inside a fun _ _ => .inside a fun _ _ =>
      .inside a fun ⟨L, G⟩ _ => ?_)
    dsimp -zeta only
    extract_lets rest
    have hr (c) : Ends (rest c) h fun r t => t = { h with signer := t.signer, crew := t.crew } ∧ ∀ y, r = .ok y → ¬ Running y.1 :=
      .becomes (.keep (I := fun t => t = { h with signer := t.signer, crew := t.crew }) (fun _ _ u => by obtain ⟨_, -, w⟩ := map_ok u; cases w; rfl)
        (fun _ _ q => ⟨q, fun _ e => nomatch e⟩) fun _ _ q => .inside (fun _ => ⟨q, fun _ e => nomatch e⟩) fun _ _ => .pure ⟨q, fun _ e ⟨_, _, z⟩ => by cases e; cases z⟩)
    exact .ite (fun _ => .value (hr _)) fun _ => .inside a fun _ _ => hr _
  refine ⟨(this r t e).1, fun y c => ⟨(this r t e).2 y c, fun hX hh => ?_⟩⟩
  obtain ⟨_, -, q, -⟩ := spec_imp_exists (((prepares_holds aes hX).2 h hh).1 salt v _ e)
  obtain ⟨_, -, q⟩ := matches_ok' (c ▸ q)
  exact q.2.2
omit X in
theorem find_some {b i} (e : M.find b = some i) : ∃ o, M.lists[i]? = some o :=
  ⟨_, List.getElem?_eq_getElem (List.findIdx?_eq_some_iff_getElem.1 e).1⟩
omit X in
theorem level_set {i o o'} (e : M.lists[i]? = some o) (a : o'.tale.masked = o.tale.masked ∧ o'.bodies.length = o.bodies.length) (h : N.lists = M.lists.set i o') :
    Level M N := fun j z z' p q => by
  rw [h] at q
  by_cases c : i = j
  · subst c; cases e.symm.trans p
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 e).1] at q; cases q; exact a
  · rw [List.getElem?_set_ne c] at q; cases p.symm.trans q; exact ⟨rfl, rfl⟩
omit X in
theorem Closed.level {i o keep} (e : M.lists[i]? = some o) (h : Closed M i o keep N) : Level M N ∧ N.lists[i]?.isSome := by
  obtain ⟨o', s, c, t, rfl⟩ := h
  rw [close_eq e]
  exact ⟨level_set e (o' := o') ⟨by rw [t.1]; rfl, by simpa [Opened.shut] using congrArg List.length t.2.1⟩ (by simp), by simp [(List.getElem?_eq_some_iff.1 e).1]⟩
theorem listed_did (kind b) {i} (f : M.find b = some i) : Ends (onList aes i kind (b.drop 10)) M fun _ => Did aes M kind b := by
  obtain ⟨o, e⟩ := find_some f
  refine (onList_ends kind _ e).mono ?_
  rintro r N (⟨y, a, c, d, rfl⟩ | ⟨a, c, d⟩ | ⟨a, -⟩ | ⟨a, o', s, c, d, rfl⟩ | ⟨a, rfl⟩)
  · exact .step i o _ _ y a f e c d
  · exact .shown i o N a f e c (by simpa [byteIn] using d.calm e) (d.level e).2
  · exact .calm _ ((Calm.close M i).trans (a.calm e)) fun _ => (a.level e).1
  · exact .calm _ (calm_touch e d) (by omega)
  · refine .calm _ ((Calm.close M i).trans (.sub _ _ (List.eraseIdx_sublist ..) fun z hz c => ?_)) (by omega)
    obtain ⟨j, q⟩ := List.getElem?_of_mem hz
    exact List.mem_eraseIdx_iff_getElem?.2 ⟨j, fun n => c (by cases (n ▸ q).symm.trans (close_at e none).1; rfl), q⟩
theorem onPart_did (kind b) (M : Memory) : Ends (onPart aes kind b) M fun _ => Did aes M kind b := by
  have same : Level M M := fun _ _ _ p q => by cases p.symm.trans q; exact ⟨rfl, rfl⟩
  have a (_ : Abort) : Did aes M kind b M := .calm M (.refl M) fun _ => same
  have calm {α : Type} {x : Acts Memory α} {s} (n : kind ≠ 9) (h : Ends x s fun _ => Calm aes M) : Ends x s fun _ => Did aes M kind b :=
    h.mono fun _ N q => .calm N q (absurd · n)
  have c (_ : Abort) := Calm.refl (aes := aes) M
  unfold onPart
  refine .get ?_
  dsimp only
  split
  · refine calm (by omega) (.inside c fun _ _ => .inside c fun _ _ => .keep (I := fun N => ∃ s, N = { M with holder.signer := s })
      ((holderActs_ends (P := fun _ t => ∃ s, t = { M.holder with signer := s }) fun _ _ u => ?_).mono fun _ _ ⟨_, ⟨s, p⟩, q⟩ => ⟨s, p ▸ q⟩)
      (fun _ _ ⟨s, q⟩ => q ▸ .signer M s _) fun _ _ ⟨s, q⟩ => q ▸ .inside (fun _ => .signer M s _) fun _ _ => .modify (.pure (.fields M _ _ _ _ _ s _)))
    obtain ⟨_, -, w⟩ := map_ok u
    cases w; exact ⟨_, rfl⟩
  · refine calm (by omega) (.test c fun l => .inside c fun salt _ => .becomes (.bind _ (holderActs_ends (joins_ends (aes := aes) salt _ _))
      (fun _ _ ⟨t, p, q⟩ => q ▸ p.1 ▸ .fields M _ _ _ _ _ _ _) fun y _ ⟨t, p, q⟩ => .modify (.pure ?_)))
    rw [q, p.1]
    exact (Calm.join M y.1 (fun hX f => (p.2 y rfl).2 hX f.holder.1 _ f.holder.2 l.2) (p.2 y rfl).1).trans (.fields _ _ _ _ _ _ _ _)
  · exact onWork_ends (a .Order) fun A r t e u => .stepped A _ r t rfl e u
  · exact calm (by omega) (calmed_ends (summing_ends _))
  · exact calm (by omega) (calmed_ends (keying_ends _))
  · exact calm (by omega) (.inside c fun _ _ => .caught _ (taken_ends (aes := aes) _) fun _ t q => .modify (.map (.last fun _ _ => q.trans (.abandon t))))
  · exact calm (by omega) (.inside c fun _ _ => .becomes (.pure ((Calm.fields M none _ _ _ _ M.holder.signer M.holder.crew).trans (.abandon _))))
  · exact calm (by omega) (.test c fun l => .becomes (.pure (.spend M _ _ l.2)))
  · exact calm (by omega) (.map (.last fun _ _ => .refl M))
  · refine calm (by omega) (.ite (fun _ => calmed_ends (accounting_ends _)) fun _ => .inside c fun _ _ => .inside c fun i e => ?_)
    obtain ⟨o, q⟩ := find_some (orElse_ok (ok_inj e))
    exact (onHeld_ends q (light_account _ _ _)).mono fun _ _ ⟨_, _, _, t, z⟩ => z ▸ calm_touch q t
  · exact calm (by omega) (.inside c fun _ _ => .inside c fun _ _ => .last fun _ _ => .refl M)
  · exact calm (by omega) (calmed_ends (asking_ends _))
  · exact calm (by omega) (.map (.last fun _ _ => .refl M))
  · exact calm (by omega) (sealing_ends _)
  · refine .inside a fun _ _ => ?_
    split
    · exact listed_did _ _ ‹_›
    · exact .ite (fun _ => .throw (a .Used)) fun _ => .pure (a .Used)
theorem listing_ends (b) (M : Memory) : Ends (listing aes b) M fun r N => match r with | .ok _ => Began M N | .error _ => Calm aes M N :=
  .catch' _ (begins_ends b M) (fun _ _ => id) fun _ _ q => .modify (.throw (by
    cases (q : _ = M)
    cases (Memory.coinIn b).bind M.find
    exacts [.refl M, .close M _]))
/-- The memory after a part is served. -/
def served (M : Memory) (kind : ℕ) : Memory := { M with served := M.served + if 13 ≤ kind then 1 else 0 }
theorem takesPart_did (a x) (M : Memory) : Ends (takesPart aes a x) M fun _ => Did aes (served M x.1) x.1 x.2 := by
  refine .modify (.caught (fun _ => Did aes (served M x.1) x.1 x.2) (.ite (fun c => (listing_ends _ _).mono fun r N q => ?_) fun _ => onPart_did _ _ _)
    fun r t q => ?_)
  · cases r
    exacts [.calm N q (by omega), .began N q]
  · cases r
    exacts [.ite (fun _ => .pure q) fun _ => .ite (fun _ => .pure q) fun _ => .throw q, .pure q]

end Refine.FrazilRobust.Proof.Fits
