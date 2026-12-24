import KeyMoves.Bytes.Proof.Prims
import KeyMoves.Bytes.Proof.InvUp
import KeyMoves.Bytes.Proof.AccidentDesk
import KeyMoves.Proof.Noting

/-! # Rules for the translator on one table -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {α β A : Type}
/-- The state `s'` shows more keys than `s` and is equal to it else. -/
def Over (s s' : State (On T)) : Prop := s' = { s with logs.shown := s'.logs.shown } ∧ s.logs.shown ⊆ s'.logs.shown
theorem Over.refl (s : State (On T)) : Over s s := ⟨rfl, List.Subset.refl _⟩
theorem Over.trans {s s' s'' : State (On T)} (h : Over s s') (h' : Over s' s'') : Over s s'' := ⟨by rw [h'.1, h.1], List.Subset.trans h.2 h'.2⟩
theorem Over.knows {s s' : State (On T)} (h : Over s s') {D k} (e : s.Knows D k) : s'.Knows D k := knows_mono h.2 e
namespace Case
variable (X : Case F) (C : Picks (On T)) (i : Bool)
def reply (p : Tr F α) (y : Desk F × Held T) : α × Desk F × Held T := solve X.ω (p.serve (inner X.G (hostT X.G C i)) y)
structure At (b : Book F) (y : Desk F × Held T) (tr : List (State (On T))) : Prop where
  pub : X.Pub b y.1 y.2.1.1
  trace : ∀ k, Agree y.2.1.1.births (if i then 0 else y.2.2) k → Trace X.G.D (X.G.picks C) k (y.2.1.1 :: tr)
structure Later (y y' : Desk F × Held T) : Prop where
  le : y.1.book ≤ y'.1.book
  shows : Over y.2.1.1 y'.2.1.1
  named : y'.2.1.2 = y.2.1.2
  keys : y'.2.2 = y.2.2
/-- From each desk after `e` and each state over `s` the program reads terms of `b` only, makes acts that only show keys, and meets `Q`. -/
def Says (b : Book F) (s : State (On T)) (e : Desk F) (p : Tr F α) (Q : α → Desk F → Prop) : Prop :=
  ∀ y tr, X.At C i b y tr → Over s y.2.1.1 → e.book ≤ y.1.book → X.Notes (X.reply C i p y).2.1 → ∃ tr', X.At C i b (X.reply C i p y).2 tr' ∧
    y.2.1.1 :: tr <:+ (X.reply C i p y).2.2.1.1 :: tr' ∧ Later y (X.reply C i p y).2 ∧ Q (X.reply C i p y).1 (X.reply C i p y).2.1
/-- What a look-up gives. -/
structure Noted (b b₀ : Book F) (l l' : List ℕ) (g : List (KeyMoves.Key (On T) × ℕ)) : Prop where
  kept : X.Kept b b₀ l
  sums : ∀ s ∈ l', X.Stays b (·.sum X.G s) (b₀.sum X.G s)
  guess : g ⊆ X.guess
  le : b₀ ≤ b
  sec : ∀ k, ¬ b₀.Has (.sec k)
/-- The terms of a test are named. -/
def Ready (b : Book F) : Need T → Prop
  | .sig K j w => (K.line j).isSome → b.Has (.hash w)
  | .tag k w => b.Has (.hash w) ∧ b.Has (.mac k (X.G.H w))
/-- What a test that passes on bytes gives in the table game. -/
def Proved (s : State (On T)) : Need T → Prop
  | .sig K j w => s.Signed X.G.D K j w
  | .tag k w => s.Tagged X.G.D k w ∨ X.Stale w

variable {X C i} {b : Book F} {s : State (On T)} {e : Desk F} {p : Tr F α} {Q Q₁ : α → Desk F → Prop} {Q' : β → Desk F → Prop} {σ : Term T}
theorem reply_bind (p : Tr F α) (f : α → Tr F β) (y) : X.reply C i (p >>= f) y = X.reply C i (f (X.reply C i p y).1) (X.reply C i p y).2 := by
  unfold reply; rw [serve_seq, solve_bind]
theorem solve_via {p : KeyMoves.Tab (On T) α} {a} (h : tabVal X.t p = some a) : solve X.ω (p.via (readPos (F := F))) = a := by
  induction p with
  | ret b => exact Option.some.inj h
  | draw l k ih => cases h
  | ask z k ih => exact ih _ h
theorem plain_midT (D k x z) : Plain (midT C i D k x z) := .ite _ (plain_idealStep ..) ((plain_step ..).map _)
theorem reply_call (c : Beg T) (y) : X.reply C i (call (R := Beg.Ans F) c) y = solve X.ω (inner X.G (hostT X.G C i) c y) := by unfold reply; rw [serve_call]
theorem reply_read (n : ∀ k, σ ≠ .sec k) (y) : X.reply C i (Tr.read σ) y = (X.raw σ, y.1.keep σ (X.raw σ), y.2) := by
  rw [Tr.read, reply_call, inner_read, if_neg (by simpa using n)]; rfl
/-- The result of an act. -/
theorem reply_act (x : Act (On T)) (e : Desk F) (z : Held T) : X.reply C i (Tr.act x) (e, z) =
    match val X.t (midT (X.G.picks C) i X.G.D (x.handed z.2) x z.1) with
    | none => ((none, z.1.1.veil), e, z)
    | some r => ((some (r.1, r.2.1.logs), r.2.1.veil), e, r.2, x.handed z.2) := by
  rw [Tr.act, reply_call, inner_act, solve_map, solve_via (a := (val X.t (midT (X.G.picks C) i X.G.D (x.handed z.2) x z.1)).elim ((none, z.1.1.veil), z)
    fun r => ((some (r.1, r.2.1.logs), r.2.1.veil), r.2, x.handed z.2))]
  · cases val X.t _ <;> rfl
  · rw [hostT, showing, tabVal_map, keyed_eq, tabVal_map, tabVal_host _ _ (plain_midT ..)]
    cases val X.t _ <;> rfl
theorem reply_notes (p : Tr F α) (y) (h : X.Notes (X.reply C i p y).2.1) : X.Notes y.1 := by
  induction p generalizing y with
  | ret a => exact h
  | draw l k ih => exact ih _ y h
  | ask c k ih =>
    rw [reply, solve_serve_ask] at h
    have a := ih _ _ h; have l := inner_later (G := X.G) (h := hostT X.G C i) (ω := X.ω) c y
    exact ⟨fun _ m => a.1 (l.log true m), fun _ m => a.2.1 (l.log false m), fun _ m => a.2.2 (l.guess m)⟩
theorem Open.over {s' : State (On T)} (h : X.Open s σ) (o : Over s s') : X.Open s' σ := by
  cases σ
  case key => exact o.knows h
  case nonce => rw [o.1]; exact h
  case mac => exact h.imp o.knows (.imp_left (by rw [o.1]; exact id))
  all_goals trivial
theorem Pub.has {s} (h : X.Pub b e s) (m : e.book.Has σ) : b.Has σ := by
  obtain ⟨r, c⟩ := Option.isSome_iff_exists.1 m; exact Option.isSome_iff_exists.2 ⟨r, h.le σ r c⟩
theorem Pub.book {s} (h : X.Pub b e s) : e.book ≤ b := ⟨h.le, by simp [h.bare]⟩
theorem Pub.over {s' : State (On T)} (h : X.Pub b e s) (o : Over s s') : X.Pub b e s' := { h with «open» := fun σ m => (h.open σ m).over o }
theorem Pub.up {b'} (h : X.Pub b e s) (le : b ≤ b') : X.Pub b' e s := { h with le := fun σ r m => le.1 σ r (h.le σ r m) }
theorem find_has {d} (h : b.find X.G d = some σ) : b.Has σ := by
  unfold Book.find at h
  split at h <;> cases h
  obtain ⟨r, g, -⟩ := ‹∃ σ, b.Shows X.G σ d›.choose_spec
  exact Option.isSome_iff_exists.2 ⟨r, g⟩
namespace Says
theorem pure {a : α} (h : ∀ e', e.book ≤ e'.book → Q a e') : X.Says C i b s e (pure a) Q :=
  fun _ tr a _ l _ => ⟨tr, a, List.suffix_rfl, ⟨le_rfl, .refl _, rfl, rfl⟩, h _ l⟩
theorem bind {f : α → Tr F β} (h : X.Says C i b s e p Q) (k : ∀ a e', e.book ≤ e'.book → Q a e' → X.Says C i b s e' (f a) Q') :
    X.Says C i b s e (p >>= f) Q' := fun y tr a o l n => by
  rw [reply_bind] at n ⊢
  obtain ⟨tr₁, a₁, s₁, l₁, q⟩ := h y tr a o l (reply_notes _ _ n)
  obtain ⟨tr₂, a₂, s₂, l₂, q'⟩ := k _ _ (l.trans l₁.le) q _ tr₁ a₁ (o.trans l₁.shows) le_rfl n
  exact ⟨tr₂, a₂, s₁.trans s₂, ⟨l₁.le.trans l₂.le, l₁.shows.trans l₂.shows, l₂.named.trans l₁.named, l₂.keys.trans l₁.keys⟩, q'⟩
theorem mono (h : X.Says C i b s e p Q) (k : ∀ a e', e.book ≤ e'.book → Q a e' → Q₁ a e') : X.Says C i b s e p Q₁ := fun y tr a o l n =>
  let ⟨tr', a', s', l', q⟩ := h y tr a o l n; ⟨tr', a', s', l', k _ _ (l.trans l'.le) q⟩
theorem map (h : X.Says C i b s e p Q) {j : α → β} (k : ∀ a e', e.book ≤ e'.book → Q a e' → Q' (j a) e') : X.Says C i b s e (j <$> p) Q' := by
  rw [← bind_pure_comp]; exact fun y tr a o l n => by
    rw [reply_bind] at n ⊢
    obtain ⟨tr', a', s', l', q⟩ := h y tr a o l n
    exact ⟨tr', a', s', l', k _ _ (l.trans l'.le) q⟩
/-- The state at hand, with what the desk has read. -/
theorem now (h : ∀ s' e', Over s s' → e.book ≤ e'.book → X.Pub b e' s' → X.Says C i b s' e' p Q) : X.Says C i b s e p Q :=
  fun y tr a o l n => h _ _ o l a.pub y tr a (.refl _) le_rfl n
theorem mapM {l : List A} {f : A → Tr F α} {j : A → α} {Q : A → Book F → Prop} (up : ∀ x, Up (Q x))
    (h : ∀ e', e.book ≤ e'.book → ∀ x ∈ l, X.Says C i b s e' (f x) fun a e'' => a = j x ∧ Q x e''.book) :
    X.Says C i b s e (l.mapM f) fun a e' => a = l.map j ∧ ∀ x ∈ l, Q x e'.book := by
  induction l generalizing e with
  | nil => exact .pure fun _ _ => ⟨rfl, nofun⟩
  | cons x l ih =>
    rw [List.mapM_cons]
    refine (h e le_rfl x (by simp)).bind fun a e₁ l₁ q => ?_
    refine (ih fun e' l' y m => h e' (l₁.trans l') y (by simp [m])).bind fun a' e₂ l₂ q' => .pure fun e₃ l₃ => ⟨by simp [q.1, q'.1], fun y m => ?_⟩
    exact (List.mem_cons.1 m).elim (fun c => c ▸ up x _ _ (l₂.trans l₃) q.2) fun m => up y _ _ l₃ (q'.2 y m)
variable (f : X.Fine b)
include f
theorem read (h : b.Has σ) (o : X.Open s σ) (n : ∀ k, σ ≠ .sec k) : X.Says C i b s e (Tr.read σ) fun r e' => r = X.raw σ ∧ e'.book.Has σ := fun y tr a o' _ _ => by
  have keep : y.1.keep σ (X.raw σ) = { y.1 with book.got := update y.1.book.got σ (some (X.raw σ)) } := by
    have := f.shape σ h; cases σ <;> first | rfl | exact this.elim
  rw [reply_read n, keep]
  refine ⟨tr, ⟨⟨fun τ r m => ?_, a.pub.bare, fun τ m => ?_, fun k m => ?_⟩, a.trace⟩, List.suffix_rfl, ⟨⟨fun τ r m => ?_, List.Subset.refl _⟩, .refl _, rfl, rfl⟩,
    rfl, has_update.2 (.inl rfl)⟩
  · by_cases c : τ = σ
    · subst c; rw [f.toFit.got_eq h]; simpa using m
    · exact a.pub.le τ r (by simpa [c] using m)
  · exact (has_update.1 m).elim (fun c => c ▸ o.over o') (a.pub.open τ)
  · exact (has_update.1 m).elim (fun c => n k c.symm) (a.pub.sec k)
  · by_cases c : τ = σ
    · subst c; simp [f.got _ _ (a.pub.le _ _ m)]
    · simpa [c] using m
theorem get (h : b.Has σ) (o : X.Open s σ) (n : ∀ k, σ ≠ .sec k) : X.Says C i b s e (Tr.get X.G σ) fun a e' => a = X.str σ ∧ e'.book.Has σ := (read f h o n).map fun _ _ _ q => ⟨by rw [q.1]; rfl, q.2⟩
theorem note {l l' g} : X.Says C i b s e (Tr.note l l' g) fun b₀ e' => b₀ = e'.book ∧ X.Noted b b₀ l l' g := fun y tr a _ _ n => by
  have fit : ∀ σ r, y.1.book.got σ = some r → r = X.raw σ := fun σ r m => f.got σ r (a.pub.le σ r m)
  refine ⟨tr, ⟨⟨a.pub.le, a.pub.bare, a.pub.open, a.pub.sec⟩, a.trace⟩, List.suffix_rfl, ⟨le_rfl, .refl _, rfl, rfl⟩, rfl, fun s m => ?_, fun s m => ?_,
    fun _ m => n.2.2 (List.mem_append_right _ m), a.pub.book, a.pub.sec⟩
  · show X.Stays b _ (y.1.book.find X.G s)
    rcases c : y.1.book.find X.G s with _ | σ
    · exact stays_miss (n.1 (List.mem_append_right _ (List.mem_filter.2 ⟨m, by simpa using c⟩)))
    · unfold Book.find at c
      split at c <;> cases c
      obtain ⟨r, g, v⟩ := ‹∃ σ, y.1.book.Shows X.G σ s›.choose_spec
      exact stays_found (a.pub.has (Option.isSome_iff_exists.2 ⟨r, g⟩)) f.toFit (fit _ _ g ▸ v)
  · show X.Stays b _ (y.1.book.sum X.G s)
    rcases c : y.1.book.sum X.G s with _ | k
    · exact stays_lost (n.2.1 (List.mem_append_right _ (List.mem_filter.2 ⟨m, by simpa using c⟩)))
    · unfold Book.sum at c
      split at c <;> cases c
      have := ‹∃ z : KeyMoves.Key (On T) × KeyMoves.Key (On T), y.1.book.Sums X.G z.1 z.2 s›.choose_spec
      exact fun b' le f' => f'.sum_iff.2 ⟨_, _, rfl, f'.sums_iff.1 (this.up (a.pub.book.trans le))⟩
theorem bitsOf {k k'} (h : X.Key b k k') (o : s.Knows X.G.D k') : X.Says C i b s e (Tr.bitsOf X.G k') fun a _ => a = Bytes.bits k ∧ True := by
  have e := h.bits f
  rcases (h b le_rfl f ▸ f.key_simple : Simple k') with m | ⟨s, rfl⟩
  · have : Tr.bitsOf X.G k' = Tr.get X.G (.key k') := by cases k' <;> first | rfl | exact m.elim
    rw [this]; exact (get f (h.has f m) o nofun).mono fun _ _ _ q => ⟨by rw [q.1, e, Fine.bits_made m], trivial⟩
  · exact .pure fun _ _ => ⟨e.symm, trivial⟩
theorem digest {w} (h : b.Has (.hash w)) : X.Says C i b s e (Tr.digest X.G (X.G.H w)) fun a _ => a = X.str (.hash w) ∧ True := by
  rw [Tr.digest, Scene.word_H]; exact (get f h trivial nofun).mono fun _ _ _ q => ⟨q.1, trivial⟩
theorem macs {l} (h : ∀ y ∈ l, b.Has (.mac y.1 y.2) ∧ X.Open s (.mac y.1 y.2)) :
    X.Says C i b s e (Tr.macs X.G l) fun a _ => a = l.map fun y => X.str (.mac y.1 y.2) := (mapM (Q := fun _ _ => True) (fun _ => Up.true) fun _ _ y m =>
  (get f (h y m).1 (h y m).2 nofun).mono fun _ _ _ q => ⟨q.1, trivial⟩).mono fun _ _ _ q => q.1
theorem signs {l signed} (h : ∀ y ∈ l, ∃ w, y.2 = X.G.H w ∧ b.Has (.hash w)) : X.Says C i b s e (Tr.signs X.G l signed) fun a _ => a = X.signs l signed := by
  induction l generalizing e signed with
  | nil => exact .pure fun _ _ => rfl
  | cons y l ih =>
    obtain ⟨w, c, m⟩ := h y (by simp)
    obtain ⟨p, n⟩ := y
    subst c
    refine (digest f m).bind fun d e₁ _ q => .bind (Q := fun r _ => r = X.raw (.sig signed.length p d)) (fun y tr a _ _ _ => ?_) fun r e₂ _ q' =>
      (ih fun y m => h y (by simp [m])).bind fun z _ _ q'' => .pure fun _ _ => by simp only [Case.signs, dig_H, q'', q', q.1]
    rw [reply_read fun _ h => by cases h]; exact ⟨tr, a, List.suffix_rfl, ⟨le_rfl, .refl _, rfl, rfl⟩, rfl⟩
/-- The key of a tag on an answer. -/
theorem macKey {k} (h : X.G.IsSlot k ∨ ∀ b₀, e.book ≤ b₀ → b₀ ≤ b → b₀.base X.G k = some (X.secret k)) :
    X.Says C i b s e (Tr.macKey X.G k) fun a _ => a = if X.G.IsSlot k then k else .own (X.secret k) := by
  unfold Tr.macKey
  split
  · exact .pure fun _ _ => rfl
  · exact (note f).map fun b₀ e' le q => by rw [h.resolve_left ‹_› b₀ (q.1 ▸ le) q.2.le]; rfl
theorem passes {v : View T} {ev n} (view : v.state = s.veil) (h : X.Ready b n) (sigs : ∀ y ∈ v.signed, ∃ n, (y.1, n) ∈ s.logs.sigs ∧ X.Name b y.2 n) :
    X.Says C i b s e (Tr.passes X.G v ev n) fun a e' => a = decide (X.Pass v.signed ev n) ∧ (X.Pass v.signed ev n → ∀ s', X.Pub b e' s' → Over s s' → X.Proved s' n) := by
  rcases n with ⟨k, w⟩ | ⟨K, j, w⟩
  · have last (e : Desk F) : X.Says C i b s e (Tr.note [ev (X.str (.hash w))] >>= fun b₀ => Pure.pure (decide (b₀.find X.G (ev (X.str (.hash w))) = some (.mac k (X.G.H w)))))
        fun a e' => a = decide (X.Pass v.signed ev (.tag k w)) ∧ (X.Pass v.signed ev (.tag k w) → ∀ s', X.Pub b e' s' → Over s s' → X.Proved s' (.tag k w)) := by
      refine (note f).bind fun b₀ e₁ _ q => .pure fun e₂ le => ?_
      have same : b₀.find X.G (ev (X.str (.hash w))) = some (.mac k (X.G.H w)) ↔ X.Pass v.signed ev (.tag k w) := by
        rw [← q.2.kept _ (List.mem_singleton_self _) b le_rfl f, f.find_iff]
        exact ⟨fun c => (str_of_shown c.2).symm, fun c => ⟨h.2, congrArg some (Eq.symm c)⟩⟩
      refine ⟨by simp only [same], fun p s' pub _ => ?_⟩
      rcases pub.open _ ((q.1 ▸ find_has (same.2 p)).up le) with c | c | ⟨w', c, st⟩
      exacts [.inl (.inl c), .inl (.inr c), .inr (X.G.H_inj c ▸ st)]
    refine (get f h.1 trivial nofun).bind fun d e₁ _ q => ?_
    obtain ⟨rfl, -⟩ := q
    dsimp only
    split
    · next kn => exact (read f h.2 (.inl (by rw [view] at kn; exact kn)) nofun).bind fun _ e₂ _ _ => last e₂
    · exact last e₁
  · rcases c : K.line j with _ | x <;> simp only [Tr.passes, c, Option.elim]
    · exact .pure fun _ _ => by simp [Pass, c]
    refine (get f (h (by simp [c])) trivial nofun).bind fun d e₁ _ q => .pure fun _ _ => ⟨by simp [Pass, c, q.1], fun ⟨y, m, p⟩ s' _ o => ⟨y, m, ?_⟩⟩
    by_cases lt : y.2 < F.n
    · simp only [Scene.strict, Bool.and_eq_true, decide_eq_true_eq] at p
      obtain ⟨n, a, e⟩ := sigs _ (p.2 _ lt (by simp [Scene.vkBack, lt]))
      cases e.unique (stays_name (h (by simp [c])) f.toFit) f
      exact .inr (by rw [o.1]; exact a)
    · exact .inl (by simpa using lt)
end Says
end Case

end KeyMoves.Bytes
