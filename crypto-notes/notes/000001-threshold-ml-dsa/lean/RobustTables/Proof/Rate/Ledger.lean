import RobustTables.Proof.Rate.LedgerOffice
import RobustTables.Proof.Sound.Books

/-! # The committed attempts and the complete lists follow the books -/
noncomputable section
namespace RobustTables.Rate.Ledgers
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Luck.Frame (Walks)
open RobustTables.Sound.Session (mem_attempts nodup_attempts)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {α β : Type} {K K' : Book p} {ε : ℝ}

theorem still_of {post : α → Prop} {A : X.Office α} (w : Walks Calm post A) {a} (h : Path (Done C Q) A K a K') : post a ∧ Still Q K K' :=
  walks_path (L := Still Q) Grows.refl (fun _ _ _ => Grows.trans) (fun _ _ _ _ o e => e.1.mono
    (by rintro _ ⟨_, _, _, rfl, -⟩; exact o) (by rintro _ ⟨_, rfl⟩; exact o)) w h
/-- A calm step ends with an event or goes on. -/
theorem calm_step {x : X.Work α} {f : α → X.Work β} (w : Calmly x.run) {r} (h : Path (Done C Q) (x >>= f).run K r K') :
    (∃ e, r = .error e ∧ Still Q K K') ∨ ∃ a M, Still Q K M ∧ Path (Done C Q) (f a).run M r K' := by
  rcases path_run_bind.1 h with ⟨e, h₁, z⟩ | ⟨a, M, h₁, h'⟩
  exacts [.inl ⟨e, z, (still_of w h₁).2⟩, .inr ⟨a, M, (still_of w h₁).2, h'⟩]
/-- A round that ends with no event has all answers. -/
theorem round_done {S : Finset p.Party} {r : X.Round} {x} (h : Path (Done C Q) (round S r).run K x K') :
    ∃ a, Done C Q (.inr (.round S r)) K a K' ∧ ∀ m, x = .ok m → ∀ j ∈ S, a j ≠ none := by
  obtain ⟨a, M, h₁, h₂⟩ := path_run_lift_bind.1 h
  rcases path_run_bind.1 h₂ with ⟨e, h₃, rfl⟩ | ⟨_, M', h₃, -, rfl⟩
  · rcases path_run_ite.1 h₃ with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> exact ⟨a, path_call.1 h₁, nofun⟩
  · rcases path_run_ite.1 h₃ with ⟨-, e, -⟩ | ⟨n, -, rfl⟩
    · cases e
    · exact ⟨a, path_call.1 h₁, fun _ _ j hj e => n ⟨j, by simp [Event.all, hj, e]⟩⟩
theorem walks_taken (S : Finset p.Party) (g : Name → Stock) (hg : ∀ a, (g a).attempt = a) (l : List Name) :
    Walks Calm (fun r => ∀ x, r = .ok x → x.map (·.attempt) = l)
      (l.mapM fun a => (do orders (.notice S (.take a (g a).w)); pure (g a) : X.Work Stock)).run := by
  induction l with
  | nil => exact .pure (by rintro _ ⟨⟩; rfl)
  | cons a l ih =>
    rw [List.mapM_cons, LawfulMonad.bind_assoc]
    refine work_bind (fun _ _ z => by cases z) (work_orders _ trivial) fun _ => ?_
    rw [pure_bind]
    refine ih.bind fun r hr => ?_
    cases r with
    | error e => exact .pure nofun
    | ok y => exact .pure (by rintro _ ⟨⟩; simp [hg, hr y rfl])
theorem honest_in (fine : X.Fine C C' ε) {S : Finset p.Party} (h : p.T ≤ #S) : ∃ j, j ∈ S \ C := by
  have a := card_le_card fine.sub
  have b := le_card_sdiff C S
  have c := fine.card; have d := fine.ok.holders.2.1
  exact card_pos.1 (by omega)

/-- One batch commits at most the attempts outside the audited set, and all of them if it ends with no event. -/
theorem prepared (fine : X.Fine C C' ε) {A : Mat} {b size r} (sz : size ≤ (X.attempts b).length) (h : Path (Done C Q) (prepare (X := X) A b size).run K r K') :
    ∃ D : Finset Name, #D + size ≤ (X.attempts b).length ∧ Grows Q (· ∈ D) (fun _ => False) K K' ∧
      ∀ x, r = .ok x → (∀ a ∈ D, a ∈ x.map (·.attempt)) ∧ ∀ y ∈ x, y.attempt ∈ K'.committed := by
  have early {e} (s : Still Q K K') (z : r = .error e) : ∃ D : Finset Name, #D + size ≤ (X.attempts b).length ∧ Grows Q (· ∈ D) (fun _ => False) K K' ∧
      ∀ x, r = .ok x → (∀ a ∈ D, a ∈ x.map (·.attempt)) ∧ ∀ y ∈ x, y.attempt ∈ K'.committed := ⟨∅, by simpa using sz, s.any, by rw [z]; nofun⟩
  unfold prepare at h
  rcases calm_step (work_orders _ (by trivial)) h with ⟨e, z, s⟩ | ⟨slot, M₁, s₁, h⟩; · exact early s z
  rcases calm_step (calm_settle _ _) h with ⟨e, z, s⟩ | ⟨_, M₂, s₂, h⟩; · exact early (s₁.trans s) z
  rcases calm_step (calm_round _ _ (by trivial)) h with ⟨e, z, s⟩ | ⟨roots, M₃, s₃, h⟩; · exact early (s₁.trans (s₂.trans s)) z
  rcases calm_step (work_orders _ (by trivial)) h with ⟨e, z, s⟩ | ⟨_, M₄, s₄, h⟩; · exact early (s₁.trans (s₂.trans (s₃.trans s))) z
  obtain ⟨U, M₀, hU, h⟩ := path_run_lift_bind.1 h
  obtain ⟨hU, z⟩ := path_sample.1 hU
  rw [z] at h
  rcases calm_step (calm_settle _ _) h with ⟨e, z, s⟩ | ⟨_, M₅, s₅, h⟩; · exact early (s₁.trans (s₂.trans (s₃.trans (s₄.trans s)))) z
  have s : Still Q K M₅ := s₁.trans (s₂.trans (s₃.trans (s₄.trans s₅)))
  have card : #(X.attempts b).toFinset = (X.attempts b).length := List.toFinset_card_of_nodup (nodup_attempts fine.ok b)
  rw [subsets, dif_pos (powersetCard_nonempty.2 (card ▸ sz)), PMF.mem_support_uniformOfFinset_iff, mem_powersetCard] at hU
  have count : #((X.attempts b).toFinset \ U) + size ≤ (X.attempts b).length := by rw [← hU.2, card_sdiff_add_card_eq_card hU.1, card]
  have opens {a M M'} (d : Done (X := X) C Q (.inr (.round (X.crew b) (.opens b U))) M a M') : Grows Q (· ∈ (X.attempts b).toFinset \ U) (fun _ => False) M M' :=
    d.1.mono (by rintro _ ⟨_, _, _, e, u, v⟩; cases e; simp [u, v]) (by rintro _ ⟨_, e⟩; cases e)
  rcases path_run_bind.1 h with ⟨e, h₆, z⟩ | ⟨o, M₆, h₆, h⟩
  · obtain ⟨a, d, -⟩ := round_done h₆
    exact ⟨_, count, s.any.trans (opens d), by rw [z]; nofun⟩
  obtain ⟨a, d, all⟩ := round_done h₆
  obtain ⟨j, hj⟩ := honest_in fine (fine.ok.crews b)
  have got := d.2 j hj (all o rfl j (mem_sdiff.1 hj).1)
  have tail := still_of (post := fun r => ∀ x, r = .ok x → x.map (·.attempt) = (X.attempts b).filter (· ∉ U))
    (work_bind (fun _ _ z => by cases z) (work_does (Walks.sample _)) fun _ => work_bind (fun _ _ z => by cases z) (calm_round _ _ (by trivial)) fun _ =>
      work_bind (fun _ _ z => by cases z) (work_forM (fun _ => calm_examine _ _ _ _ _ _ _) _) fun _ => work_bind (fun _ _ z => by cases z) (work_does (Walks.each fun _ => calm_rootOf _ _ _ _ _)) fun _ =>
        work_bind (fun _ _ z => by cases z) (calm_raise _) fun _ => walks_taken (X.crew b) (fun a => X.stocked A a fun j => ((o j).1 a).2) (fun _ => rfl) _) h
  refine ⟨_, count, s.any.trans ((opens d).trans tail.2.any), fun x e => ⟨fun a ha => ?_, fun y hy => ?_⟩⟩
  · rw [tail.1 x e]; simpa using ha
  · have := tail.1 x e ▸ List.mem_map_of_mem (f := Firm.Stock.attempt) hy
    exact tail.2.committed (got _ (List.mem_filter.1 this).1 (by simpa using (List.mem_filter.1 this).2))
theorem listed (fine : X.Fine C C' ε) {l : Listing p} (hl : #l.signers = p.T) {f : (p.Party → X.R.K × X.R.K) → X.Work (Ending p)} (hf : ∀ m, Calmly (f m).run) {y}
    (h : Path (Done C Q) (round l.signers (.list l) >>= f).run K y K') :
    Grows Q (fun _ => False) (· = l) K K' ∧ ((∀ x, y ≠ .error x) → l ∈ complete C K'.called) := by
  have lists {a M M'} (d : Done (X := X) C Q (.inr (.round l.signers (.list l))) M a M') : Grows Q (fun _ => False) (· = l) M M' :=
    d.1.mono (by rintro _ ⟨_, _, _, e, -⟩; cases e) (by rintro _ ⟨_, e⟩; cases e; rfl)
  rcases path_run_bind.1 h with ⟨x, h₁, z⟩ | ⟨m, M₁, h₁, h₃⟩
  · obtain ⟨a, d, -⟩ := round_done h₁
    exact ⟨lists d, fun n => (n x z).elim⟩
  obtain ⟨a, d, all⟩ := round_done h₁
  have s₃ := (still_of (hf m) h₃).2
  have got (j) (hj : j ∈ l.signers \ C) := d.2 j hj (all m rfl j (mem_sdiff.1 hj).1)
  obtain ⟨j, hj⟩ := honest_in fine hl.ge
  exact ⟨(lists d).trans s₃.any, fun _ => ⟨(got j hj).1, fun i hi => s₃.called i (got i hi).2⟩⟩
/-- One list commits nothing, and is complete if it ends with no event. -/
theorem served (fine : X.Fine C C' ε) {k e} {l : Listing p} {plan r} (hl : #l.signers = p.T) (h : Path (Done C Q) (Firm.serve (X := X) k e l plan) K r K') :
    Grows Q (fun _ => False) (· = l) K K' ∧ ((∀ x m, r ≠ .event x m) → l ∈ complete C K'.called) := by
  rw [Firm.serve] at h
  obtain ⟨y, M, h₁, h₂⟩ := path_bind.1 h
  obtain ⟨_, M', h₃, z, z'⟩ := path_bind.1 h₂
  have s := (still_of (calm_order _ (by trivial)) h₃).2
  have g := listed fine hl (fun m => work_ite (fun _ => calm_rounds _ _ _ _ _ _) fun _ => work_seq (calm_dispute _) fun _ => work_pure _) h₁
  rw [z']
  refine ⟨g.1.trans s.any, fun n => ?_⟩
  have := g.2 fun x u => n x none (by rw [z, u])
  exact ⟨this.1, fun j hj => s.called j (this.2 j hj)⟩

variable (C Q) in
/-- What holds between two steps of the coordinator. -/
structure Inv (n : ℕ) (B : Books p) (K : Book p) : Prop where
  given : ∀ y ∈ B.given, y.attempt ∈ K.committed
  dropped : ∃ D : Finset Name, #D ≤ n * failed B ∧ ∀ a ∈ K.committed, a ∈ B.given.map (·.attempt) ∨ a ∈ D
  cap : K.committed.encard ≤ K.tries ∧ K.tries ≤ Q
  called : ∀ j (l : Listing p), l.base ∈ K.called j → l ∈ B.lists.map (·.1)
  complete : ∀ y ∈ B.lists, (∀ e m, y.2.2 ≠ .event e m) → y.1 ∈ complete C K.called
variable {n n₁ : ℕ} {B B' : Books p}
theorem complete_grows {c t} (g : Grows Q c t K K') {l} (h : l ∈ complete C K.called) : l ∈ complete C K'.called := ⟨h.1, fun j hj => g.called j (h.2 j hj)⟩
theorem Inv.batch (fine : X.Fine C C' ε) (i : Inv C Q n B K) {A : Mat} {b size r} (sz : size ≤ (X.attempts b).length) (few : (X.attempts b).length ≤ size + n)
    (h : Path (Done C Q) (prepare (X := X) A b size).run K r K') : Inv C Q n (B.afterBatch X b r) K' := by
  obtain ⟨D, hD, g, res⟩ := prepared fine sz h
  obtain ⟨D₀, h₀, d₀⟩ := i.dropped
  have called (j) (l : Listing p) (e : l.base ∈ K'.called j) := i.called j l ((g.lists j l e).resolve_right id)
  cases r with
  | error e =>
    refine ⟨fun y hy => g.committed (i.given y hy), ⟨D₀ ∪ D, ?_, fun a ha => ?_⟩, g.cap i.cap, called, fun y hy z => complete_grows g (i.complete y hy z)⟩
    · have : failed (B.afterBatch X b (.error e)) = failed B + 1 := List.countP_cons_of_pos rfl
      rw [this, mul_add, mul_one]; exact (card_union_le _ _).trans (by omega)
    · exact (g.attempts a ha).elim (fun e => (d₀ a e).imp_right (mem_union_left _)) fun e => .inr (mem_union_right _ e)
  | ok x =>
    have giv : (B.afterBatch X b (.ok x)).given = x ++ B.given := rfl
    refine ⟨fun y hy => (List.mem_append.1 (giv ▸ hy)).elim ((res x rfl).2 y) fun e => g.committed (i.given y e), ⟨D₀, ?_, fun a ha => ?_⟩, g.cap i.cap, called,
      fun y hy z => complete_grows g (i.complete y hy z)⟩
    · have : failed (B.afterBatch X b (.ok x)) = failed B := by simp [failed, Books.afterBatch]
      rwa [this]
    · rw [giv, List.map_append, List.mem_append]
      exact (g.attempts a ha).elim (fun e => (d₀ a e).imp_left .inr) fun e => .inl (.inl ((res x rfl).1 a e))
theorem Inv.list (fine : X.Fine C C' ε) (i : Inv C Q n B K) {k e} {l : Listing p} {plan r} (hl : #l.signers = p.T)
    (h : Path (Done C Q) (Firm.serve (X := X) k e l plan) K r K') : Inv C Q n (B.afterList l r) K' := by
  obtain ⟨g, done⟩ := served fine hl h
  have e₁ : (B.afterList l r).batches = B.batches := by cases r <;> rfl
  have e₂ : (B.afterList l r).lists = (l, B.sum, r) :: B.lists := by cases r <;> rfl
  obtain ⟨D₀, h₀, d₀⟩ := i.dropped
  refine ⟨?_, ⟨D₀, by rwa [failed, e₁], fun a ha => ?_⟩, g.cap i.cap, fun j l' e => ?_, fun y hy z => ?_⟩
  · rw [Books.given, e₁]; exact fun y hy => g.committed (i.given y hy)
  · rw [Books.given, e₁]; exact d₀ a ((g.attempts a ha).resolve_right id)
  · rw [e₂, List.map_cons, List.mem_cons]; exact ((g.lists j l' e).imp_left (i.called j l')).symm
  · rcases List.mem_cons.1 (e₂ ▸ hy) with rfl | hy
    exacts [done z, complete_grows g (i.complete y hy z)]
theorem Inv.session (fine : X.Fine C C' ε) {next : Books p → Turn p} (sized : X.Sized next n n₁) {k m} (i : Inv C Q n B K)
    (h : Path (Done C Q) (session (X := X) k Q next m B) K B' K') : Inv C Q n B' K' := by
  induction m generalizing B K with
  | zero => obtain ⟨rfl, rfl⟩ := h; exact i
  | succ m ih =>
    rw [Firm.session] at h
    by_cases ad : B.Admits X Q (next B)
    · rw [if_pos ad] at h
      cases nx : next B with
      | batch b size =>
        simp only [nx, path_bind, path_map] at h ad
        obtain ⟨_, w, ⟨r, h1, rfl⟩, h2⟩ := h
        exact ih (i.batch fine ad.2.2.1 (sized.1 B b size nx) h1) h2
      | list l plan =>
        simp only [nx, path_bind, path_map] at h ad
        obtain ⟨_, w, ⟨r, h1, rfl⟩, h2⟩ := h
        exact ih (i.list fine ad.2.1 h1) h2
      | rest => rw [nx] at ad; exact ad.elim
    · rw [if_neg ad] at h
      exact ih i h
/-- A path seen through a map on states. -/
theorem path_through {Y σ τ : Type} {R : Y → Type} {step : (x : Y) → σ → R x → σ → Prop} {step' : (x : Y) → τ → R x → τ → Prop} (f : σ → τ)
    (h : ∀ x s r t, step x s r t → step' x (f s) r (f t)) {c : Prog Y R α} {s a t} (e : Path step c s a t) : Path step' c (f s) a (f t) := by
  induction c generalizing s with
  | ret _ => obtain ⟨rfl, rfl⟩ := e; exact ⟨rfl, rfl⟩
  | draw l k ih => obtain ⟨b, hb, e⟩ := e; exact ⟨b, hb, ih b e⟩
  | ask x k ih => obtain ⟨r, u, h₁, e⟩ := e; exact ⟨r, f u, h _ _ _ _ h₁, ih r e⟩

theorem _root_.RobustTables.Rate.ledgers : Rate.Ledgers := by
  intro p X C C' Z Q ε H ν key next n β n₁ fine sized r hr
  obtain ⟨⟨a, s⟩, h, h'⟩ := any_bind (any_aside (any_aside (any_aside (any_fixed hr))))
  obtain ⟨m, -, rfl, -⟩ := any_bind h'
  have moves : Path (Effect Q) (together C Z Q next n) ({}, {}, {}) a s :=
    (any_serve (h := host C C' Q key) h).mono fun x s r t e => walks_any (walks_host C C' Q key x s) e
  have orders := path_through (step' := Done C Q) (fun w => bk w.2) (fun _ _ _ _ e => done_of e) (path_serve.1 moves)
  obtain ⟨k, M, h₁, h₂⟩ := path_bind.1 orders
  have s₁ := (still_of (calm_order _ (by trivial)) h₁).2
  have first : Inv C Q β {} M := ⟨nofun, ⟨∅, Nat.zero_le _, fun a ha => ((s₁.attempts a ha).elim id id).elim⟩, s₁.cap ⟨by simp, Nat.zero_le _⟩,
    fun j l e => ((s₁.lists j l e).elim id id).elim, nofun⟩
  have i : Inv C Q β a.1 (bk s) := by
    cases k with
    | none => obtain ⟨e, e'⟩ := h₂; rw [e, e']; exact first
    | some k => exact first.session fine sized h₂
  refine ⟨i.given, i.dropped, ?_, fun l hl => ?_, i.complete⟩
  · exact ENat.toNat_le_of_le_natCast (i.cap.1.trans (by exact_mod_cast i.cap.2))
  · obtain ⟨j, hj⟩ := honest_in fine hl.1.2.1.ge
    exact i.called j l (hl.2 j hj)

end RobustTables.Rate.Ledgers
