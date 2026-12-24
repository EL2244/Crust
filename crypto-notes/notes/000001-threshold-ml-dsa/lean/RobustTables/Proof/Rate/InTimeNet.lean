import RobustTables.Proof.Rate.InTimeMade
import RobustTables.Proof.Rate.InTimeOffice
import RobustTables.Proof.Rate.PlanSigns
import RobustTables.Proof.Sound.TimelyNet

/-! # The network reads the keys of an attempt after its points are named -/
noncomputable section
namespace RobustTables.Rate.InTime
open Common Common.KeyOnly MoulinTables MoulinTables.Wire Finset Function Classical Firm
open RobustTables.Sound (Keeps)
open RobustTables.Sound.Timing hiding Only c_play c_signers c_peep c_judged c_round c_notice
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {α : Type} {ε : ℝ} {M : Set Item} {c : Name → Prop}

/-- The move reads keys of attempts in `M` alone, and makes attempts in `c` alone. -/
def Fair (M : Set Item) (c : Name → Prop) : Bytes ⊕ X.Move → Prop
  | .inr (.keys a) => .attempt a ∈ M | .inr (.judge _ z) => .attempt (about z) ∈ M | x => Mints c x
variable (C C' Q key g) in
abbrev Timed (c : Name → Prop) (A : X.Player α) (s : X.State) : Prop := Safe (Moves C C' Q key g) (fun x s => KeysLate s.1 x ∧ Mints c x) A s
theorem fair_late {s : X.State} (i : Named' C key M s) {x} (h : Fair M c x) : KeysLate s.1 x ∧ Mints c x := by
  rcases x with z | x
  · exact ⟨trivial, trivial⟩
  cases x with
  | keys a => exact ⟨(i.2 _ h).2, trivial⟩
  | judge j z => cases z <;> exact ⟨(i.2 _ h).2, trivial⟩
  | _ => exact ⟨trivial, h⟩
theorem timed_of (k : Keeps) (fine : X.Fine C C' ε) {A : X.Player α} {s} (h : Calm (Fair M c) A) (i : Named' C key M s) : Timed C C' Q key g c A s :=
  Sound.Timing.Only.safe (G := Fair M c) (Named'.move k fine) (fun _ _ i h => fair_late i h) h i

theorem c_play {x : X.Move} (h : Fair M c (.inr x)) : Calm (Fair M c) (play x) := calm_call h
theorem c_signers (x : Call p) (h : ∀ a k, x = .nonce a k → c a := by nofun) : Calm (Fair (X := X) M c) (signers x) :=
  calm_call (by cases x <;> first | trivial | exact h _ _ rfl)
theorem c_peep (M : Set Item) (x : Bytes ⊕ X.Peep) (T) : Calm (Fair M c) (peep M x T) := by
  rcases x with z | x
  · exact calm_map (calm_call trivial)
  · cases x with
    | late z => cases z with
      | tag | weights => exact calm_map (only_ite (by exact c_play trivial) trivial)
      | _ => exact calm_map (by exact c_play trivial)
    | plus => exact calm_map (c_signers _)
    | keys a => refine calm_map ?_; split; exacts [c_play ‹_›, trivial]
    | _ => exact ⟨trivial, fun _ => trivial⟩
theorem c_judged (j) {y : X.Fore ⊕ X.Aft} (h : ∀ z, y = .inl z → .attempt (about z) ∈ M) : Calm (Fair M c) (judged j y) := by
  rcases y with z | z
  exacts [c_play (h z rfl), c_play trivial]
theorem c_round (j) (r : X.Round) : Calm (Fair M c) (r.honest j) := by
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
  | sign => exact only_bind (c_judged j nofun) fun _ => only_bind (by exact c_play trivial) fun _ => trivial
  | lanes => exact c_play trivial
  | places => exact c_play trivial
theorem c_notice (j) (x : X.Notice) : Calm (Fair M c) (x.honest j) := by
  cases x with
  | ready b => exact only_bind (by exact c_play trivial) fun _ => calm_forM _ fun y => by cases y <;> first | exact calm_pure | exact c_play trivial
  | take => exact calm_map (c_signers _)
  | «show» => exact calm_map (by exact c_play trivial)
  | close => exact calm_map (c_signers _)

variable (k : Keeps) (fine : X.Fine C C' ε)
include k fine
theorem timed_tell (w : X.Word) {N : X.Net Z.σ} {s} (i : Named' C key N.fixed s) : Timed C C' Q key g c (tell Z w N) s :=
  safe_map (safe_serve_any (Named'.move k fine) (fun y w _ i => timed_of k fine (c_peep _ y w) i) _ _ i)
theorem timed_aloud (x : Call p) (hx : ∀ a k, x = .nonce a k → c a) {N : X.Net Z.σ} {s} (i : Named' C key N.fixed s) : Timed C C' Q key g c (aloud Z x N) s :=
  safe_bind (timed_of k fine (c_signers x hx) i) fun _ _ h => safe_bind (timed_tell k fine _ (i.plays k fine h)) fun _ _ _ => safe_pure
theorem timed_naming (y) {N : X.Net Z.σ} {s} (i : Named' C key N.fixed s) : Timed C C' Q key g c (naming Z y N) s :=
  safe_bind (timed_tell k fine _ i) fun _ _ h => safe_bind (timed_of k fine (by exact c_play trivial) (i.plays k fine h)) fun _ _ _ => safe_pure
theorem timed_making (y) (hy : ∀ a, y = .attempt a → c a) {N : X.Net Z.σ} {s} (i : Named' C key N.fixed s) : Timed C C' Q key g c (making Z y N) s := by
  cases y with
  | coin n => exact safe_map (timed_aloud k fine _ nofun i)
  | kit κ => exact safe_bind (timed_tell k fine _ i) fun ⟨_, _⟩ _ h => safe_map (timed_aloud k fine _ nofun (by rw [tell_fixed h]; exact i.plays k fine h))
  | attempt a =>
    exact safe_bind (timed_tell k fine _ i) fun ⟨_, _⟩ _ h =>
      safe_map (timed_aloud k fine _ (fun _ _ e => by cases e; exact hy a rfl) (by rw [tell_fixed h]; exact i.plays k fine h))
theorem timed_make (l : List Item) (hl : ∀ a, .attempt a ∈ l → c a) (w : (Name → X.R.Slot) × X.Net Z.σ) {s} (i : Named' C key w.2.fixed s)
    (key' : s.2.1.desk.book.key ≠ none) (n : s.1.names none ≠ none) : Timed C C' Q key g c (l.foldlM (fun (s : (Name → X.R.Slot) × X.Net Z.σ) y => do
      let (t, N) ← naming Z (some y) (← making Z y s.2); pure (fun a => if y = .attempt a then t else s.1 a, N)) w) s := by
  induction l generalizing w s with
  | nil => exact safe_pure
  | cons y l ih =>
    rw [List.foldlM_cons]
    refine safe_bind (safe_bind (timed_making k fine y (fun a e => hl a (e ▸ List.mem_cons_self)) i) fun N u h =>
      safe_bind (timed_naming k fine _ (by rw [making_fixed h]; exact i.plays k fine h)) fun _ _ _ => safe_pure) fun w' u h => ?_
    have e := Sane.plays k fine h i.1
    refine ih (fun a ha => hl a (List.mem_cons_of_mem _ ha)) w' ⟨e.1, fun z hz => ⟨names_stay e.2 n, ?_⟩⟩ (key_stays k fine e.2 key') (names_stay e.2 n)
    obtain ⟨N₁, u₁, h₁, h⟩ := path_bind.1 h
    obtain ⟨⟨t, N₂⟩, u₂, h₂, rfl, rfl⟩ := path_bind.1 h
    rw [show N₂.fixed = _ from naming_fixed h₂, making_fixed h₁] at hz
    rcases hz with hz | hz
    · exact names_stay e.2 (i.2 z hz).2
    · cases Option.some.inj hz
      exact naming_names k fine (Sane.plays k fine h₁ i.1).1 (fun z hz => by cases hz; exact making_made k fine i.1 key' h₁) h₂
theorem timed_key {N : X.Net Z.σ} {s} (i : Named' C key N.fixed s) : Timed C C' Q key g c (network C Z (.inr .key) N) s :=
  safe_bind (timed_aloud k fine _ nofun i) fun ⟨_, _⟩ _ h => safe_bind (timed_naming k fine _ (by rw [aloud_fixed h]; exact i.plays k fine h)) fun _ _ _ => safe_pure
/-- An order on attempts that are made is carried out in time. -/
theorem timed_network (z : Bytes ⊕ X.Order) {N : X.Net Z.σ} {s} (i : Named' C key N.fixed s) (key' : s.2.1.desk.book.key ≠ none)
    (n : s.1.names none ≠ none) (o : Ord N.fixed c z) : Timed C C' Q key g c (network C Z z N) s := by
  rcases z with z | x
  · exact timed_of k fine (calm_map (calm_call trivial)) i
  cases x with
  | key => exact timed_key k fine i
  | plus => exact timed_of k fine (calm_map (c_signers _)) i
  | make b => exact timed_make k fine _ o (_, N) i key' n
  | settle b K =>
    refine safe_bind (timed_tell k fine _ i) fun ⟨_, _⟩ _ h => timed_of k fine ?_ (i.plays k fine h)
    exact only_ite (only_bind (by exact c_play trivial) fun _ => trivial) trivial
  | round S r =>
    exact safe_bind (timed_of k fine (calm_each fun j => only_ite (c_round j r) trivial) i) fun _ _ h =>
      safe_bind (timed_tell k fine _ (i.plays k fine h)) fun _ _ _ => safe_pure
  | notice S x => exact safe_bind (timed_of k fine (calm_forM _ fun j => c_notice j x) i) fun _ _ h => timed_tell k fine _ (i.plays k fine h)
  | account S y =>
    refine safe_bind (timed_of k fine (calm_each fun j => only_ite (calm_map (c_judged j (o j))) trivial) i) fun _ _ h₀ =>
      safe_bind (timed_tell k fine _ (i.plays k fine h₀)) fun ⟨w, _⟩ _ h =>
        timed_of k fine (calm_map (calm_each fun j => only_ite ?_ trivial)) ((i.plays k fine h₀).plays k fine h)
    cases w j with
    | none => trivial
    | some b => exact only_ite (calm_map (c_judged j (o j))) trivial
  | pair => exact safe_bind (timed_of k fine (by exact c_play trivial) i) fun _ _ h => safe_bind (timed_tell k fine _ (i.plays k fine h)) fun _ _ _ => safe_pure
  | _ => exact timed_of k fine (calm_map (by exact c_play trivial)) i
omit k fine in
/-- Code whose moves make attempts in `c` alone makes no others. -/
theorem Timed.makes {A : X.Player α} {s a t} (h : Timed C C' Q key g c A s) (e : Plays C C' Q key g A s a t) : Makes c (Ledgers.bk s) (Ledgers.bk t) := by
  induction A generalizing s with
  | ret _ => obtain ⟨-, rfl⟩ := e; exact .refl _
  | draw l f ih => obtain ⟨b, hb, e⟩ := e; exact ih b (h b hb) e
  | ask x f ih =>
    obtain ⟨r, u, h₁, e⟩ := e
    exact (Ledgers.walks_any (makes_host C C' Q key x h.1.2 s) (Ledgers.any_fixed h₁)).trans (ih r (h.2 r u h₁) e)

end RobustTables.Rate.InTime
