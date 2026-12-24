import RobustTables.Proof.Luck.BeforeStay
import RobustTables.Proof.Luck.Flat
import RobustTables.Proof.Sound.Paths

/-! # The making and naming of the items of a batch -/
noncomputable section
namespace RobustTables.Luck.Early
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical
open Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {Z : X.Cheats} {α : Type}

/-- The ends of a run under a host are the ends of its paths. -/
theorem mem_path {Y σ : Type} {R : Y → Type} {h : (x : Y) → σ → PMF (R x × σ)} {c : Prog Y R α} {s : σ} {r : α × σ} :
    r ∈ (lawWith h c s).support ↔ Path (fun x s a t => (a, t) ∈ (h x s).support) c s r.1 r.2 := by
  induction c generalizing s with
  | ret a => obtain ⟨a', s'⟩ := r; exact mem_lawWith_pure.trans Prod.ext_iff
  | draw l k ih => exact (PMF.mem_support_bind_iff _ _ _).trans (by simp only [ih, Path])
  | ask x k ih =>
    refine (PMF.mem_support_bind_iff _ _ _).trans ?_
    simp only [ih, Path]
    exact ⟨fun ⟨a, h1, h2⟩ => ⟨a.1, a.2, h1, h2⟩, fun ⟨a, u, h1, h2⟩ => ⟨(a, u), h1, h2⟩⟩
variable (C C' Q key) in
/-- A move under some functions. -/
def Mv (x : Bytes ⊕ X.Move) (s : X.State) (r : Two (fun _ => Out) Firm.Move.Reply x) (t : X.State) : Prop := ∃ g, Moves C C' Q key g x s r t
theorem path_of_mem {ν : (z : Cell X) → PMF z.Val} {P : Cell X → Prop} {g : X.Fixed} {A : X.Player α} {u : X.State × Tabs X} {r}
    (h : r ∈ (lawWith (onMove C C' Q key (mixed ν P g)) A u).support) : Path (Mv C C' Q key) A u.1 r.1 r.2.1 := by
  rw [mem_path] at h
  obtain ⟨a, w⟩ := r
  induction A generalizing u with
  | ret b => obtain ⟨e, e'⟩ := h; exact ⟨e, congrArg Prod.fst e'⟩
  | draw l k ih => obtain ⟨b, hb, h⟩ := h; exact ⟨b, hb, ih b h⟩
  | ask x k ih => obtain ⟨b, v, hb, h⟩ := h; exact ⟨b, v.1, ⟨_, moves_of_mem C C' Q key hb (Grown.refl _)⟩, ih b h⟩
/-- An order is a path of moves. -/
theorem order_path {ν : (z : Cell X) → PMF z.Val} {P : Cell X → Prop} {g : X.Fixed} {x : Bytes ⊕ X.Order} {σ σ' : St Z} {a}
    (h : (a, σ') ∈ (onOrder C C' Q key Z (mixed ν P g) x σ).support) : Path (Mv C C' Q key) (network C Z x σ.1) σ.2.1 (a, σ'.1) σ'.2.1 := by
  obtain ⟨y, hy, e⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  exact path_of_mem hy

/-- The mark of a move that names points. -/
def naming? : Bytes ⊕ X.Move → Bool | .inr (.name ..) => true | _ => false
theorem note_late (F : X.Front) (x : X.Step) : (F.note ∅ (.late x)).names = F.names := by
  cases x with
  | call x _ => cases x <;> rfl
  | _ => rfl
theorem names_stay {x s r t} (h : Mv C C' Q key (X := X) x s r t) (n : naming? x = false) : t.1.names = s.1.names := by
  obtain ⟨g, h⟩ := h
  obtain ⟨F, W, V⟩ := s
  rcases x with z | x
  · simp only [Moves, Firm.host, mem_fixed_map, Prod.mk.injEq] at h; obtain ⟨_, -, -, rfl⟩ := h; rfl
  cases x with
  | name => simp [naming?] at n
  | late x =>
    have gen : (r, t) ∈ (fixed g ((fun r => (r.1, F.note ∅ (.late x), r.2)) <$> lift (V := Ahead.Val) (step C C' Q key x (W, V)))).support → t.1.names = F.names := by
      intro h; simp only [mem_fixed_map, Prod.mk.injEq] at h; obtain ⟨_, -, -, rfl⟩ := h; exact note_late F x
    cases x with
    | call x named =>
      cases x with
      | hold => simp only [Moves, Firm.host, Firm.move, mem_fixed_pure, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
      | _ => exact gen h
    | _ => exact gen h
  | ask | keys => simp only [Moves, Firm.host, Firm.move, mem_fixed_map, Prod.mk.injEq] at h; obtain ⟨_, -, -, rfl⟩ := h; rfl
  | judge => simp only [Moves, Firm.host, Firm.move, mem_fixed_map, Prod.mk.injEq] at h; obtain ⟨_, -, -, rfl⟩ := h; rfl
  | shown => simp only [Moves, Firm.host, Firm.move, mem_fixed_pure, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl
  | spoil | ready | pass | dismiss =>
    simp only [Moves, Firm.host, Firm.move, mem_fixed_pure, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    simp only [Front.note]; first | rfl | (split <;> rfl)
  | lock | hold | audit | sums | single | commit =>
    simp only [Moves, Firm.host, Firm.move] at h
    split at h
    · simp only [mem_fixed_map, mem_fixed_bind, mem_fixed_pure, Prod.mk.injEq] at h
      first
        | (obtain ⟨_, -, -, rfl⟩ := h; rfl)
        | (obtain ⟨_, -, _, -, -, rfl⟩ := h; rfl)
        | (obtain ⟨_, -, h⟩ := h; split at h <;> obtain ⟨-, rfl⟩ := Prod.mk.inj h <;> rfl)
    · simp only [mem_fixed_pure, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; rfl

/-- Code that names no points. -/
def Plain (A : X.Player α) : Prop := Prog.Calls naming? A 0
theorem plain_play {x : X.Move} (h : naming? (.inr x) = false) : Plain (play x) := Prog.Calls.call_zero h 0
theorem Plain.bind {β : Type} {A : X.Player α} {f : α → X.Player β} (h : Plain A) (h' : ∀ a, Plain (f a)) : Plain (A >>= f) := Prog.Calls.bind h h'
theorem Plain.map {β : Type} {A : X.Player α} {f : α → β} (h : Plain A) : Plain (f <$> A) := Prog.Calls.map h
theorem plain_ite {c : Prop} {i : Decidable c} {A B : X.Player α} (h : Plain A) (h' : Plain B) : Plain (@ite _ c i A B) := by split <;> assumption
theorem plain_tell (w : X.Word) (N : X.Net Z.σ) : Plain (tell Z w N) := by
  refine Prog.Calls.map (Prog.Calls.serve (o := fun _ => false) (k := 0) (m := 0) (fun x T => ?_) (Prog.Calls.none _ 0) _)
  rcases x with z | x
  · exact Prog.Calls.map (Prog.Calls.call_zero rfl _)
  cases x with
  | late z =>
    cases z with
    | tag | weights => exact Prog.Calls.map (plain_ite (plain_play rfl) (Prog.Calls.pure _ _))
    | _ => exact Prog.Calls.map (plain_play rfl)
  | keys => exact Prog.Calls.map (plain_ite (plain_play rfl) (Prog.Calls.pure _ _))
  | _ => exact Prog.Calls.map (plain_play rfl)
section
variable {ε : ℝ} (hk : Sound.Keeps) (fine : X.Fine C C' ε)
include hk fine
theorem mv_keeps {x s r t} (h : Mv C C' Q key (X := X) x s r t) (i : Sane C key s) : Sane C key t ∧ Later s t :=
  let ⟨g, h⟩ := h; (hk p X C C' Q ε key g fine).2 x s r t h i
theorem plain_path {A : X.Player α} (n : Plain A) {s a t} (h : Path (Mv C C' Q key) A s a t) (i : Sane C key s) (k : s.2.1.desk.book.key ≠ none) :
    Sane C key t ∧ t.2.1.desk.book.key ≠ none ∧ t.1.names = s.1.names ∧ s.2.1.desk.book.made ⊆ t.2.1.desk.book.made := by
  induction A generalizing s with
  | ret b => obtain ⟨-, rfl⟩ := h; exact ⟨i, k, rfl, subset_rfl⟩
  | draw l f ih => obtain ⟨b, -, h⟩ := h; exact ih b (n b) h i k
  | ask x f ih =>
    obtain ⟨b, u, hb, h⟩ := h
    have e : naming? x = false := by have := n.1; cases e : naming? x <;> simp_all
    have m := mv_keeps hk fine hb i
    obtain ⟨k₀, hk₀⟩ := Option.ne_none_iff_exists'.1 k
    have := ih b (by simpa [Plain, e] using n.2 b) h m.1 (by simp [m.2.key _ hk₀])
    exact ⟨this.1, this.2.1, this.2.2.1.trans (names_stay hb e), m.2.made.trans this.2.2.2⟩
end
/-- The item that a call makes. -/
def makes : Call p → Option Item | .nonce a _ => some (.attempt a) | .kit κ _ => some (.kit κ) | .coin n => some (.coin n) | _ => none
theorem made_of_mv {x : Call p} {named y s r t} (h : Mv C C' Q key (X := X) (.inr (.late (.call x named))) s r t) (m : makes x = some y)
    (k : s.2.1.desk.book.key ≠ none) : y ∈ t.2.1.desk.book.made := by
  obtain ⟨g, h⟩ := h
  obtain ⟨F, W, V⟩ := s
  obtain ⟨k₀, hk₀⟩ := Option.ne_none_iff_exists'.1 k
  have gen : ∀ {a B V'} {st}, Path st (Book.step C C' Q x W.desk.book) V (a, B) V' → y ∈ B.made := by
    intro a B V' st h
    simp only [Book.step, show W.desk.book.key = some k₀ from hk₀] at h
    cases x <;> simp only [makes, reduceCtorEq, Option.some.injEq] at m
    all_goals
      subst m
      simp only [Book.act, path_ite, path_pure, path_map, Prod.mk.injEq] at h
      rcases h with ⟨c, ⟨-, rfl⟩, -⟩ | ⟨-, _, -, -, rfl⟩
      · exact c
      · exact Set.mem_insert _ _
  cases x <;> simp only [makes, reduceCtorEq] at m
  all_goals
    simp only [Moves, Firm.host, Firm.move, mem_fixed_map, fixed_lift, step, Desk.Admits, Allows, and_self, if_true, mem_fixed_bind, booked,
      mem_fixed_serve, Core.note, Desk.note, mem_fixed_pure, Prod.mk.injEq] at h
    obtain ⟨_, ⟨⟨⟨a, B⟩, V'⟩, h, rfl⟩, -, rfl⟩ := h
    exact gen h
theorem name_mv {y m n s r t} (h : Mv C C' Q key (X := X) (.inr (.name (some y) m n)) s r t) (e : s.1.names (some y) = none)
    (d : y ∈ s.2.1.desk.book.made) : t.1.names = update s.1.names (some y) (some m) := by
  obtain ⟨g, h⟩ := h
  simp only [Moves, Firm.host, Firm.move, mem_fixed_pure, Prod.mk.injEq] at h
  obtain ⟨-, rfl⟩ := h
  have c : s.1.names (some y) = none ∧ ∀ z ∈ some y, z ∈ s.2.1.desk.book.made := ⟨e, fun z hz => by cases hz; exact d⟩
  simp only [Front.note, if_pos c]

theorem plain_aloud (x : Call p) (N : X.Net Z.σ) : Plain (aloud Z x N) :=
  (plain_play rfl).bind fun _ => (plain_tell _ _).bind fun _ => Prog.Calls.pure _ _
section
variable {ε : ℝ} (hk : Sound.Keeps) (fine : X.Fine C C' ε)
include hk fine
theorem aloud_made {x : Call p} {y N s a t} (h : Path (Mv C C' Q key) (aloud Z x N) s a t) (m : makes x = some y) (i : Sane C key s)
    (k : s.2.1.desk.book.key ≠ none) : y ∈ t.2.1.desk.book.made := by
  simp only [aloud, signers, play, path_bind, path_call, path_pure] at h
  obtain ⟨r, u, h1, _, _, h2, -, rfl⟩ := h
  have m1 := mv_keeps hk fine h1 i
  obtain ⟨k₀, hk₀⟩ := Option.ne_none_iff_exists'.1 k
  exact (plain_path hk fine (plain_tell _ _) h2 m1.1 (by simp [m1.2.key _ hk₀])).2.2.2 (made_of_mv h1 m k)
theorem making_path {y N s a t} (h : Path (Mv C C' Q key) (making Z y N) s a t) (i : Sane C key s) (k : s.2.1.desk.book.key ≠ none) :
    Sane C key t ∧ t.2.1.desk.book.key ≠ none ∧ t.1.names = s.1.names ∧ y ∈ t.2.1.desk.book.made := by
  have n : Plain (making Z y N) := by
    cases y
    exacts [(plain_tell _ _).bind fun _ => (plain_aloud _ _).map, (plain_tell _ _).bind fun _ => (plain_aloud _ _).map, (plain_aloud _ _).map]
  have e := plain_path hk fine n h i k
  refine ⟨e.1, e.2.1, e.2.2.1, ?_⟩
  cases y with
  | coin n => simp only [making, path_map] at h; obtain ⟨_, h, -⟩ := h; exact aloud_made hk fine h rfl i k
  | _ =>
    simp only [making, path_bind, path_map] at h
    obtain ⟨_, u, h1, _, h2, -⟩ := h
    have e1 := plain_path hk fine (plain_tell _ _) h1 i k
    exact aloud_made hk fine h2 rfl e1.1 e1.2.1
theorem naming_path {y N s a t} (h : Path (Mv C C' Q key) (naming Z (some y) N) s a t) (i : Sane C key s) (k : s.2.1.desk.book.key ≠ none)
    (e : s.1.names (some y) = none) (d : y ∈ s.2.1.desk.book.made) :
    Sane C key t ∧ t.2.1.desk.book.key ≠ none ∧ ∃ m, a.1 = m.slot ∧ t.1.names = update s.1.names (some y) (some m) := by
  simp only [naming, play, path_bind, path_call, path_pure] at h
  obtain ⟨⟨m, N'⟩, u, h1, _, _, h2, rfl, rfl⟩ := h
  have e1 := plain_path hk fine (plain_tell _ _) h1 i k
  have m2 := mv_keeps hk fine h2 e1.1
  obtain ⟨k₀, hk₀⟩ := Option.ne_none_iff_exists'.1 e1.2.1
  exact ⟨m2.1, by simp [m2.2.key _ hk₀], m.1, rfl, by rw [name_mv h2 (by rw [e1.2.2.1]; exact e) (e1.2.2.2 d), e1.2.2.1]⟩
/-- After the making of items that were not named, each attempt is named, and its slot is the named one. -/
theorem make_path {l : List Item} (nd : l.Nodup) {w₀ : (Name → X.R.Slot) × X.Net Z.σ} {s w t}
    (h : Path (Mv C C' Q key) (l.foldlM (fun (s : (Name → X.R.Slot) × X.Net Z.σ) y => do
      let (t, N) ← naming Z (some y) (← making Z y s.2); pure (fun a => if y = .attempt a then t else s.1 a, N)) w₀) s w t)
    (i : Sane C key s) (k : s.2.1.desk.book.key ≠ none) (e : ∀ y ∈ l, s.1.names (some y) = none) :
    (∀ y ∉ l, t.1.names (some y) = s.1.names (some y)) ∧
      ∀ a, (.attempt a ∉ l → w.1 a = w₀.1 a) ∧ (.attempt a ∈ l → ∃ m, t.1.names (some (.attempt a)) = some m ∧ w.1 a = m.slot) := by
  induction l generalizing w₀ s with
  | nil => obtain ⟨rfl, rfl⟩ := h; exact ⟨fun _ _ => rfl, fun a => ⟨fun _ => rfl, fun h => by cases h⟩⟩
  | cons y l ih =>
    simp only [List.foldlM_cons, path_bind, path_pure] at h
    obtain ⟨_, u₂, ⟨N₁, u₁, h1, ⟨sl, N₂⟩, _, h2, rfl, rfl⟩, h3⟩ := h
    obtain ⟨ny, nd⟩ := List.nodup_cons.1 nd
    have e1 := making_path hk fine h1 i k
    obtain ⟨i2, k2, m, rfl, e2⟩ := naming_path hk fine h2 e1.1 e1.2.1 (by rw [e1.2.2.1]; exact e y (List.mem_cons_self ..)) e1.2.2.2
    have off (y' : Item) (ne : y' ≠ y) : u₂.1.names (some y') = s.1.names (some y') := by
      rw [e2, update_of_ne (by simpa using ne), e1.2.2.1]
    obtain ⟨f1, f2⟩ := ih nd h3 i2 k2 fun y' hy' => by
      rw [off y' fun c => ny (c ▸ hy')]; exact e y' (List.mem_cons_of_mem _ hy')
    refine ⟨fun y' hy' => ?_, fun a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
    · rw [List.mem_cons, not_or] at hy'; rw [f1 y' hy'.2, off y' hy'.1]
    · rw [List.mem_cons, not_or] at ha; rw [(f2 a).1 ha.2]; exact if_neg fun c => ha.1 c.symm
    · rcases List.mem_cons.1 ha with rfl | ha
      · exact ⟨m, by rw [f1 _ ny, e2, update_self], by rw [(f2 a).1 ny]; exact if_pos rfl⟩
      · exact (f2 a).2 ha
end

end RobustTables.Luck.Early
