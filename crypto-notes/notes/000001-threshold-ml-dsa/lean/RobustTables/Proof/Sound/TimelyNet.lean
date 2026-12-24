import RobustTables.Proof.Sound.TimelyOffice
import RobustTables.Proof.Sound.Stays

/-! # Progress: the network makes its calls in time -/
noncomputable section
namespace RobustTables.Sound.Timing
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {α : Type} {ε : ℝ}

/-- The coin and the items of the list lie in `M`. -/
def In (M : Set Item) (l : Listing p) : Prop := ∀ y ∈ .coin l.coin :: l.items, y ∈ M
/-- The move reads tags or weights of lists in `M` alone. -/
def Late (M : Set Item) : Bytes ⊕ X.Move → Prop
  | .inr (.late (.ask (.tag v ..))) => In M v.list | .inr (.late (.ask (.weights d))) | .inr (.late (.judge _ (.row d ..))) => In M d.view.list | _ => True
variable (C key) in
/-- All items of `M` are named. -/
def Named' (M : Set Item) (s : X.State) : Prop := Sane C key s ∧ ∀ y ∈ M, s.1.names none ≠ none ∧ s.1.names (some y) ≠ none
variable (C C' Q key g) in
abbrev Timed (A : X.Player α) (s : X.State) : Prop := Safe (Moves C C' Q key g) (fun x s => s.1.InTime x) A s

theorem names_stay {s t : X.State} (h : Later s t) {y} (n : s.1.names y ≠ none) : t.1.names y ≠ none := by
  obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 n
  rw [h.names y m e]; exact Option.some_ne_none _
theorem Named'.later {M} {s t : X.State} (i : Named' C key M s) (h : Sane C key t ∧ Later s t) : Named' C key M t :=
  ⟨h.1, fun y hy => ⟨names_stay h.2 (i.2 y hy).1, names_stay h.2 (i.2 y hy).2⟩⟩
theorem Named'.set {M} {s : X.State} (i : Named' C key M s) {l : Listing p} (h : In M l) : s.1.Set l :=
  ⟨(i.2 _ (h _ List.mem_cons_self)).1, fun y hy => (i.2 y (h y hy)).2⟩
theorem Named'.inTime {M} {s : X.State} (i : Named' C key M s) {x} (h : Late M x) : s.1.InTime x := by
  unfold Front.InTime
  split
  · exact i.set h
  · exact i.set h
  · exact i.set h
  · trivial
section
variable (k : Keeps) (fine : X.Fine C C' ε)
include k fine
theorem Named'.move {M} (x s r t) (h : Moves C C' Q key g x s r t) (i : Named' C key M s) : Named' C key M t := i.later ((k p X C C' Q ε key g fine).2 x s r t h i.1)
theorem Named'.plays {M} {A : X.Player α} {s a t} (i : Named' C key M s) (h : Plays C C' Q key g A s a t) : Named' C key M t := i.later (Sane.plays k fine h i.1)
theorem timed_of {M} {A : X.Player α} {s} (h : Calm (Late M) A) (i : Named' C key M s) : Timed C C' Q key g A s :=
  Only.safe (G := Late M) (Named'.move k fine) (fun _ _ i h => i.inTime h) h i
end

theorem c_play {M} {x : X.Move} (h : Late M (.inr x)) : Calm (Late M) (play x) := calm_call h
theorem c_signers {M} (x : Call p) : Calm (Late (X := X) M) (signers x) := calm_call trivial
theorem c_peep (M : Set Item) (x : Bytes ⊕ X.Peep) (T) : Calm (Late M) (peep M x T) := by
  rcases x with z | x
  · exact calm_map (calm_call trivial)
  · cases x with
    | late z => cases z with
      | tag v i j k => refine calm_map ?_; split; exacts [c_play ‹_›, trivial]
      | weights d => refine calm_map ?_; split; exacts [c_play ‹_›, trivial]
      | _ => exact calm_map (by exact c_play trivial)
    | plus => exact calm_map (c_signers _)
    | keys a => exact calm_map (only_ite (by exact c_play trivial) trivial)
    | _ => exact ⟨trivial, fun _ => trivial⟩
theorem c_judged {M} (j) {c : X.Fore ⊕ X.Aft} (h : ∀ d mine ψ, c = .inr (.row d mine ψ) → In M d.view.list) : Calm (Late M) (judged j c) := by
  rcases c with y | _ | ⟨d, mine, ψ⟩
  exacts [c_play trivial, c_play trivial, c_play (h d mine ψ rfl)]
theorem c_round {M} (j) {S} (r : X.Round) (h : On (In M) (.inr (.round S r))) : Calm (Late M) (r.honest j) := by
  cases r with
  | lock b => exact c_play trivial
  | opens b K =>
    exact only_bind (by exact c_play trivial) fun _ => only_bind (calm_mapM _ fun _ => only_bind (by exact c_play trivial) fun _ => calm_map (by exact c_play trivial))
      fun _ => only_bind (calm_mapM _ fun _ => calm_map (by exact c_play trivial)) fun _ => trivial
  | sums K s => exact calm_map (calm_mapM _ fun _ => calm_map (by exact c_play trivial))
  | single a => exact c_play trivial
  | list l => exact calm_map (c_signers _)
  | step => exact calm_map (c_signers _)
  | dispute => exact calm_map (by exact c_play trivial)
  | sign => exact only_bind (c_judged j fun _ _ _ e => by cases e; exact h) fun _ => only_bind (by exact c_play trivial) fun _ => trivial
  | lanes => exact c_play trivial
  | places => exact c_play trivial
theorem c_notice {M} (j) (x : X.Notice) : Calm (Late M) (x.honest j) := by
  cases x with
  | ready b => exact only_bind (by exact c_play trivial) fun _ => calm_forM _ fun y => by cases y <;> first | exact calm_pure | exact c_play trivial
  | take => exact calm_map (c_signers _)
  | «show» => exact calm_map (by exact c_play trivial)
  | close => exact calm_map (c_signers _)

theorem tell_fixed {step} {w : X.Word} {N : X.Net Z.σ} {s t : X.State} {r} (h : Path step (tell Z w N) s r t) : r.2.fixed = N.fixed := by
  obtain ⟨a, -, rfl⟩ := path_map.1 h; rfl
theorem aloud_fixed {step} {x : Call p} {N : X.Net Z.σ} {s t : X.State} {r} (h : Path step (aloud Z x N) s r t) : r.2.fixed = N.fixed := by
  simp only [aloud, path_bind, path_pure] at h
  obtain ⟨_, _, -, _, _, h, rfl, -⟩ := h
  exact tell_fixed h
theorem making_fixed {step} {y : Item} {N N' : X.Net Z.σ} {s t : X.State} (h : Path step (making Z y N) s N' t) : N'.fixed = N.fixed := by
  cases y with
  | coin n => obtain ⟨a, h', rfl⟩ := path_map.1 h; exact aloud_fixed h'
  | _ =>
    obtain ⟨⟨c, N₁⟩, _, h₁, h⟩ := path_bind.1 h
    obtain ⟨a, h', rfl⟩ := path_map.1 h
    exact (aloud_fixed h').trans (tell_fixed h₁)
theorem naming_fixed {step} {y} {N : X.Net Z.σ} {s t : X.State} {r} (h : Path step (naming Z y N) s r t) : r.2.fixed = N.fixed ∪ {x | y = some x} := by
  obtain ⟨⟨m, N₁⟩, _, h₁, h⟩ := path_bind.1 h
  obtain ⟨_, _, -, rfl, -⟩ := path_bind.1 h
  exact congrArg (· ∪ _) (tell_fixed h₁)

/-- After the call that makes an item, the item is made. -/
theorem signers_made {x : Call p} {y : Item} (hx : (∃ a c, x = .nonce a c ∧ y = .attempt a) ∨ (∃ a c, x = .kit a c ∧ y = .kit a) ∨ ∃ n, x = .coin n ∧ y = .coin n)
    {s t : X.State} {r} (key' : s.2.1.desk.book.key ≠ none) (h : Plays C C' Q key g (signers x) s r t) : y ∈ t.2.1.desk.book.made := by
  obtain ⟨F, W, V⟩ := s
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 key'
  rcases hx with ⟨a, c, rfl, rfl⟩ | ⟨a, c, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
  all_goals
    obtain ⟨-, h⟩ := (plays_late (by simp) (by simp)).1 h
    obtain ⟨b, B, V', h, e⟩ := (mem_step_call (by exact ⟨trivial, trivial⟩)).1 h
    have e' : t.2.1.desk.book = B := congrArg (·.2.1.desk.book) e
    rw [e']
    simp only [Book.step, show W.desk.book.key = some k from hk, Book.act, path_ite, path_pure, path_map, Prod.mk.injEq] at h
    rcases h with ⟨m, ⟨-, rfl⟩, -⟩ | ⟨-, _, -, -, rfl⟩
    exacts [m, Set.mem_insert _ _]
theorem name_sets {y : Option Item} {m n} {s t : X.State} {r} (made : ∀ z ∈ y, z ∈ s.2.1.desk.book.made) (h : Plays C C' Q key g (play (.name y m n)) s r t) :
    t.1.names y ≠ none := by
  have e := plays_play.1 h
  simp only [Firm.move, mem_fixed_pure, Prod.mk.injEq] at e
  rw [e.2]
  simp only [Front.note]
  split
  · simp
  · rename_i c; exact fun e => c ⟨e, made⟩

section
variable (k : Keeps) (fine : X.Fine C C' ε)
include k fine
theorem timed_tell (w : X.Word) {N : X.Net Z.σ} {s} (i : Named' C key N.fixed s) : Timed C C' Q key g (tell Z w N) s :=
  safe_map (safe_serve_any (Named'.move k fine) (fun y w _ i => timed_of k fine (c_peep _ y w) i) _ _ i)
theorem timed_aloud (x : Call p) {N : X.Net Z.σ} {s} (i : Named' C key N.fixed s) : Timed C C' Q key g (aloud Z x N) s :=
  safe_bind (timed_of k fine (c_signers x) i) fun _ _ h => safe_bind (timed_tell k fine _ (i.plays k fine h)) fun _ _ _ => safe_pure
theorem timed_naming (y) {N : X.Net Z.σ} {s} (i : Named' C key N.fixed s) : Timed C C' Q key g (naming Z y N) s :=
  safe_bind (timed_tell k fine _ i) fun _ _ h => safe_bind (timed_of k fine (by exact c_play trivial) (i.plays k fine h)) fun _ _ _ => safe_pure
theorem timed_making (y) {N : X.Net Z.σ} {s} (i : Named' C key N.fixed s) : Timed C C' Q key g (making Z y N) s := by
  cases y with
  | coin n => exact safe_map (timed_aloud k fine _ i)
  | _ => exact safe_bind (timed_tell k fine _ i) fun ⟨_, _⟩ _ h => safe_map (timed_aloud k fine _ (by rw [tell_fixed h]; exact i.plays k fine h))
theorem key_stays {s t : X.State} (h : Later s t) (n : s.2.1.desk.book.key ≠ none) : t.2.1.desk.book.key ≠ none := by
  obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 n
  rw [h.key m e]; exact Option.some_ne_none _
theorem aloud_made {x : Call p} {y : Item} (hx : (∃ a c, x = .nonce a c ∧ y = .attempt a) ∨ (∃ a c, x = .kit a c ∧ y = .kit a) ∨ ∃ n, x = .coin n ∧ y = .coin n)
    {N : X.Net Z.σ} {s t : X.State} {r} (i : Sane C key s) (key' : s.2.1.desk.book.key ≠ none) (h : Plays C C' Q key g (aloud Z x N) s r t) :
    y ∈ t.2.1.desk.book.made := by
  obtain ⟨_, _, h₁, h⟩ := path_bind.1 h
  obtain ⟨_, _, h₂, -, rfl⟩ := path_bind.1 h
  exact (Sane.plays k fine h₂ (Sane.plays k fine h₁ i).1).2.made (signers_made hx key' h₁)
theorem making_made {y : Item} {N N' : X.Net Z.σ} {s t : X.State} (i : Sane C key s) (key' : s.2.1.desk.book.key ≠ none)
    (h : Plays C C' Q key g (making Z y N) s N' t) : y ∈ t.2.1.desk.book.made := by
  cases y with
  | coin n => obtain ⟨a, h, -⟩ := path_map.1 h; exact aloud_made k fine (.inr (.inr ⟨_, rfl, rfl⟩)) i key' h
  | attempt a =>
    obtain ⟨⟨c, N₁⟩, _, h₁, h⟩ := path_bind.1 h
    obtain ⟨a, h, -⟩ := path_map.1 h
    have e := Sane.plays k fine h₁ i
    exact aloud_made k fine (.inl ⟨_, _, rfl, rfl⟩) e.1 (key_stays k fine e.2 key') h
  | kit a =>
    obtain ⟨⟨c, N₁⟩, _, h₁, h⟩ := path_bind.1 h
    obtain ⟨a, h, -⟩ := path_map.1 h
    have e := Sane.plays k fine h₁ i
    exact aloud_made k fine (.inr (.inl ⟨_, _, rfl, rfl⟩)) e.1 (key_stays k fine e.2 key') h
theorem naming_names {y} {N : X.Net Z.σ} {s t : X.State} {r} (i : Sane C key s) (made : ∀ z ∈ y, z ∈ s.2.1.desk.book.made)
    (h : Plays C C' Q key g (naming Z y N) s r t) : t.1.names y ≠ none := by
  obtain ⟨⟨m, N₁⟩, _, h₁, h⟩ := path_bind.1 h
  obtain ⟨_, _, h₂, -, rfl⟩ := path_bind.1 h
  exact name_sets (fun z hz => (Sane.plays k fine h₁ i).2.made (made z hz)) h₂
theorem timed_make (l : List Item) (w : (Name → X.R.Slot) × X.Net Z.σ) {s} (i : Named' C key w.2.fixed s) (key' : s.2.1.desk.book.key ≠ none)
    (n : s.1.names none ≠ none) : Timed C C' Q key g (l.foldlM (fun (s : (Name → X.R.Slot) × X.Net Z.σ) y => do
      let (t, N) ← naming Z (some y) (← making Z y s.2); pure (fun a => if y = .attempt a then t else s.1 a, N)) w) s := by
  induction l generalizing w s with
  | nil => exact safe_pure
  | cons y l ih =>
    rw [List.foldlM_cons]
    refine safe_bind (safe_bind (timed_making k fine y i) fun N u h => safe_bind (timed_naming k fine _ (by rw [making_fixed h]; exact i.plays k fine h))
      fun _ _ _ => safe_pure) fun w' u h => ?_
    have e := Sane.plays k fine h i.1
    refine ih w' ⟨e.1, fun z hz => ⟨names_stay e.2 n, ?_⟩⟩ (key_stays k fine e.2 key') (names_stay e.2 n)
    obtain ⟨N₁, u₁, h₁, h⟩ := path_bind.1 h
    obtain ⟨⟨t, N₂⟩, u₂, h₂, rfl, rfl⟩ := path_bind.1 h
    rw [show N₂.fixed = _ from naming_fixed h₂, making_fixed h₁] at hz
    rcases hz with hz | hz
    · exact names_stay e.2 (i.2 z hz).2
    · cases Option.some.inj hz
      exact naming_names k fine (Sane.plays k fine h₁ i.1).1 (fun z hz => by cases hz; exact making_made k fine i.1 key' h₁) h₂
theorem timed_key {N : X.Net Z.σ} {s} (i : Named' C key N.fixed s) : Timed C C' Q key g (network C Z (.inr .key) N) s :=
  safe_bind (timed_aloud k fine _ i) fun ⟨_, _⟩ _ h => safe_bind (timed_naming k fine _ (by rw [aloud_fixed h]; exact i.plays k fine h)) fun _ _ _ => safe_pure
/-- An order on lists whose items are made is carried out in time. -/
theorem timed_network (z : Bytes ⊕ X.Order) {N : X.Net Z.σ} {s} (i : Named' C key N.fixed s) (key' : s.2.1.desk.book.key ≠ none)
    (n : s.1.names none ≠ none) (o : On (In N.fixed) z) : Timed C C' Q key g (network C Z z N) s := by
  rcases z with z | x
  · exact timed_of k fine (calm_map (calm_call trivial)) i
  cases x with
  | key => exact timed_key k fine i
  | plus => exact timed_of k fine (calm_map (c_signers _)) i
  | late z => refine timed_of k fine (calm_map (c_play ?_)) i; cases z <;> first | exact o | trivial
  | make b => exact timed_make k fine _ (_, N) i key' n
  | settle b K =>
    refine safe_bind (timed_tell k fine _ i) fun ⟨_, _⟩ _ h => timed_of k fine ?_ (i.plays k fine h)
    exact only_ite (only_bind (by exact c_play trivial) fun _ => trivial) trivial
  | round S r =>
    exact safe_bind (timed_of k fine (calm_each fun j => only_ite (c_round j r o) trivial) i) fun _ _ h =>
      safe_bind (timed_tell k fine _ (i.plays k fine h)) fun _ _ _ => safe_pure
  | notice S x => exact safe_bind (timed_of k fine (calm_forM _ fun j => c_notice j x) i) fun _ _ h => timed_tell k fine _ (i.plays k fine h)
  | account S c =>
    refine safe_bind (timed_of k fine (calm_each fun j => only_ite (calm_map (c_judged j (o j))) trivial) i) fun _ _ h₀ =>
      safe_bind (timed_tell k fine _ (i.plays k fine h₀)) fun ⟨w, _⟩ _ h =>
        timed_of k fine (calm_map (calm_each fun j => only_ite ?_ trivial)) ((i.plays k fine h₀).plays k fine h)
    cases w j with
    | none => trivial
    | some b => exact only_ite (calm_map (c_judged j (o j))) trivial
  | pair => exact safe_bind (timed_of k fine (by exact c_play trivial) i) fun _ _ h => safe_bind (timed_tell k fine _ (i.plays k fine h)) fun _ _ _ => safe_pure
  | _ => exact timed_of k fine (calm_map (by exact c_play trivial)) i
end

end RobustTables.Sound.Timing
