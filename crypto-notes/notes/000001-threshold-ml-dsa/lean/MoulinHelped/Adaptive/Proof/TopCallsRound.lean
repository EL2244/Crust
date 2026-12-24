import MoulinHelped.Adaptive.Proof.TopCallsState
/-! # The calls of a round of four, with a reserve for each round that may still close -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Calls
open Classical Shared.Games Moulin.Proof Common
open Common.Hop.Pass (spends_up)
variable {G : Setup} {Q ν α β : Type} {R : Q → Type} {c : Q → Bool}

/-- From all notes the program makes at most n calls, and its result meets P with the count that is left. -/
def Holds (c : Q → Bool) (p : StateT ν (Prog Q R) α) (n : ℕ) (P : α → ℕ → Prop) : Prop := ∀ N, Law.Spends c (p.run N) n fun y r => P y.1 r
theorem holds_pure {a : α} {n : ℕ} {P : α → ℕ → Prop} (h : P a n) : Holds c (pure a : StateT ν (Prog Q R) α) n P := fun _ => h
theorem Holds.bind {p : StateT ν (Prog Q R) α} {f : α → StateT ν (Prog Q R) β} {n : ℕ} {P : β → ℕ → Prop}
    (h : Holds c p n fun a r => Holds c (f a) r P) : Holds c (p >>= f) n P := fun N => Law.spends_bind.2 ((h N).imp fun y _ e => e y.2)
theorem Holds.map {p : StateT ν (Prog Q R) α} {f : α → β} {n : ℕ} {P : β → ℕ → Prop} (h : Holds c p n fun a r => P (f a) r) :
    Holds c (f <$> p) n P := fun N => Law.spends_bind.2 (h N)
theorem Holds.bind₂ {σ : Type} {p : StateT σ (StateT ν (Prog Q R)) α} {f : α → StateT σ (StateT ν (Prog Q R)) β} {l : σ} {n : ℕ}
    {P : β × σ → ℕ → Prop} (h : Holds c (p l) n fun y r => Holds c (f y.1 y.2) r P) : Holds c ((p >>= f) l) n P := Holds.bind h
theorem Holds.map₂ {σ : Type} {p : StateT σ (StateT ν (Prog Q R)) α} {f : α → β} {l : σ} {n : ℕ}
    {P : β × σ → ℕ → Prop} (h : Holds c (p l) n fun y r => P (f y.1, y.2) r) : Holds c ((f <$> p) l) n P :=
  fun N => Law.spends_bind.2 (h N)
theorem Holds.up {p : StateT ν (Prog Q R) α} {n n' : ℕ} {P P' : α → ℕ → Prop} (h : Holds c p n P) (l : n ≤ n')
    (i : ∀ a m m', P a m → m ≤ m' → P' a m') : Holds c p n' P' := fun N => spends_up (h N) l fun y m m' e u => i y.1 m m' e (by omega)
theorem Pays.holds {p : StateT ν (Prog Q R) α} {k n : ℕ} {P : α → Prop} {P' : α → ℕ → Prop} (h : Pays c p k P) (l : k ≤ n)
    (i : ∀ a m, P a → n - k ≤ m → P' a m) : Holds c p n P' := fun N => spends_up (h N) l fun y m m' e u => i y.1 m' e (by omega)

/-- A signer outside D has no mark on d. -/
def Open (D : Finset (Party G)) (K : List (Party G × Transcript G)) (d : Transcript G) : Prop := ∃ i ∈ d.task.signers \ D, (i, d) ∉ K
/-- The number of such transcripts in a list. -/
def owed (D : Finset (Party G)) (K : List (Party G × Transcript G)) (l : List (Transcript G)) : ℕ := l.countP fun d => decide (Open D K d)
/-- The places of the marks. -/
def keys (s : State G) : List (Party G × Transcript G) := s.fast.marks.map (·.1)
variable {D : Finset (Party G)} {K K' : List (Party G × Transcript G)}
theorem owed_mono (h : ∀ y ∈ K, y ∈ K') (l : List (Transcript G)) : owed D K' l ≤ owed D K l :=
  List.countP_mono_left fun _ _ e => decide_eq_true (let ⟨i, hi, u⟩ := of_decide_eq_true e; ⟨i, hi, fun v => u (h _ v)⟩)
theorem owed_more (h : ∀ y ∈ K, y ∈ K') {l l' : List (Transcript G)} {d : Transcript G} (e : l' = l ∨ l' = l ++ [d]) :
    owed D K' l' ≤ owed D K l + 1 ∧ (¬ Open D K' d → owed D K' l' ≤ owed D K l) := by
  have := owed_mono (D := D) h l
  rcases e with rfl | rfl
  · exact ⟨by omega, fun _ => this⟩
  · unfold owed at *
    rw [List.countP_append, List.countP_singleton]
    exact ⟨by split <;> omega, fun u => by rw [if_neg (by simpa using u)]; omega⟩

structure RoundCounts (ρ : Rounds G (StateT ν (Prog Q R))) (c : Q → Bool) (D : Finset (Party G)) (L : ℕ) : Prop where
  fresh : ∀ a, Pays c (ρ.fresh a) 0 fun _ => True
  pad : ∀ K π a f x s, Calm K s → (Pays c (ρ.pad π a f x s) 0 fun y => Calm K y.2) ∨
    Pays c (ρ.pad π a f x s) L fun y => Calm K y.2 ∧ ¬ Open D (keys y.2) a.transcript
/-- The state is calm, and m calls cover the reserve. -/
def Covered (D : Finset (Party G)) (K : List (Party G × Transcript G)) (L : ℕ) (s : State G) (l : List (Transcript G × Table G)) (m : ℕ) : Prop :=
  Calm K s ∧ L * owed D (keys s) (l.map (·.1)) ≤ m
theorem covered_same {L m : ℕ} {s : State G} {l : List (Transcript G × Table G)} (hs : Calm K s) (h : L * owed D K (l.map (·.1)) ≤ m) :
    Covered D K L s l m := ⟨hs, (Nat.mul_le_mul_left L (owed_mono hs.marks _)).trans h⟩

variable [Bad] {η : Hooks G (StateT ν (Prog Q R))} {ρ : Rounds G (StateT ν (Prog Q R))} {a b L : ℕ} (hη : Counts η c a b) (hρ : RoundCounts ρ c D L)
include hρ
omit [Bad] in
theorem holds_pad (r : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) (l : List (Transcript G × Table G)) (hs : Calm K s) :
    Holds c ((ρ.hooks η).pad r f x s l) (L + L * owed D K (l.map (·.1))) fun y m => Covered D K L y.1.2 y.2 m := by
  have first : Pays c ((l.lookup r.transcript).elim ((fun π => (π, l ++ [(r.transcript, π)])) <$> ρ.fresh r) fun π => pure (π, l)) 0
      fun y => y.2.map (·.1) = l.map (·.1) ∨ y.2.map (·.1) = l.map (·.1) ++ [r.transcript] := by
    cases l.lookup r.transcript with
    | none => exact Pays.map ((hρ.fresh r).up le_rfl fun _ _ => .inr (by simp))
    | some π => exact pays_pure (.inl rfl)
  refine Holds.bind (first.holds (Nat.zero_le _) fun y m hy hm => ?_)
  have free {s' : State G} (h : Calm K s') {m' : ℕ} (u : m ≤ m') : Covered D K L s' y.2 m' :=
    ⟨h, (Nat.mul_le_mul_left L (owed_more h.marks hy).1).trans (by rw [Nat.mul_add]; omega)⟩
  dsimp only
  split
  · refine Holds.map ?_
    rcases hρ.pad K y.1 r f x s hs with h | h
    · exact h.holds (Nat.zero_le _) fun v m' hv u => free hv u
    · exact h.holds (by omega) fun v m' hv u => ⟨hv.1, (Nat.mul_le_mul_left L ((owed_more hv.1.marks hy).2 hv.2)).trans (by omega)⟩
  · exact holds_pure (free hs le_rfl)
include hη
theorem holds_three (i : ℕ) (x : Vals) (p : PostCommit G Unit) (l : List (Transcript G × Table G)) : ∀ (s : State G) (n : ℕ), Calm K s →
    Fine p n (fun _ _ => True) → Holds c (State.fastSettle (ρ.hooks η) i x p s l) (a * n + L + L * owed D K (l.map (·.1)))
      fun y m => Covered D K L y.1.2 y.2 m := by
  induction p with
  | done _ => intro s n hs _; exact holds_pure (covered_same hs (Nat.le_add_left ..))
  | fail => intro s n hs _; exact holds_pure (covered_same hs (Nat.le_add_left ..))
  | send f k _ =>
    intro s n hs hp
    simp only [State.fastSettle]
    cases hr : s.runs[i]? with
    | none => exact holds_pure (covered_same hs (Nat.le_add_left ..))
    | some r =>
      refine Holds.map₂ ((holds_pad hρ r f x s l hs).up (by omega) fun y m m' h u => ?_)
      exact
        ⟨h.1.sent (r := { r with log := (f, { sum := y.1.1 }) :: r.log }) (hs.runs r (List.mem_iff_getElem?.2 ⟨i, hr⟩)) hp.2, h.2.trans u⟩
  | ask z k ih =>
    intro s n hs hp
    simp only [State.fastSettle]
    cases hr : s.runs[i]? with
    | none => exact holds_pure (covered_same hs (Nat.le_add_left ..))
    | some r =>
      have e : a * (n - z.cost) + a * z.cost = a * n := by rw [← Nat.mul_add, Nat.sub_add_cancel hp.1]
      refine Holds.bind₂ (Holds.map ((hη.lift _ _ _ (calls_serve s r z) (leaves_serve s r z)).holds (by omega) fun y m hy hm => ?_))
      refine (ih y.1 y.2 (n - z.cost) (hs.served hy) (hp.2 y.1)).up (by omega) fun _ _ _ h u => ⟨h.1, h.2.trans u⟩
theorem holds_reply (i : ℕ) (r : Broadcast G) (x : Vals) (s : State G) (l : List (Transcript G × Table G)) (hs : Calm K s) :
    Holds c (State.answer (ρ.hooks η) (.fastNext i r x) s l) (a * 1024 + L + L * owed D K (l.map (·.1)))
      fun y m => Covered D K L y.1.2 y.2 m := by
  simp only [State.answer]
  cases hr : s.runs[i]? with
  | none => exact holds_pure (covered_same hs (Nat.le_add_left ..))
  | some run =>
    cases hk : s.fast.waits.lookup i with
    | none => exact holds_pure (covered_same hs (Nat.le_add_left ..))
    | some k =>
      obtain ⟨y, hy, rfl⟩ := Fast.Top.mem_of_lookup hk
      refine holds_three hη hρ _ x _ l _ 1024 ?_ (hs.waits y hy r 0)
      exact ⟨calm_set hs.runs i _ (hs.runs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)), fun z hz => hs.waits z (List.mem_of_mem_filter hz), hs.marks⟩
theorem holds_open (i : ℕ) (ts : List ℕ) (msg : Bytes) (x : Vals) (s : State G) (l : List (Transcript G × Table G)) (hs : Calm K s) :
    Holds c (State.openFour (ρ.hooks η) i ts msg x s l) (a * 1024 + L + L * owed D K (l.map (·.1)))
      fun y m => Covered D K L y.1.2 y.2 m := by
  simp only [State.openFour]
  cases hr : s.runs[i]? with
  | none => exact holds_pure (covered_same hs (Nat.le_add_left ..))
  | some run =>
    dsimp only
    have hrun := hs.runs run (List.mem_iff_getElem?.2 ⟨i, hr⟩)
    cases hk : run.result with
    | none => exact holds_pure (covered_same hs (Nat.le_add_left ..))
    | some o =>
      cases o with
      | none => exact holds_pure (covered_same hs (Nat.le_add_left ..))
      | some pool =>
        dsimp only
        split_ifs
        · refine Holds.map₂ (holds_three hη hρ _ x _ l _ 1024 ?_ (calm_short ..))
          exact ⟨calm_append (calm_set hs.runs i _ (by exact hrun)) _ rfl, hs.waits, hs.marks⟩
        · exact holds_pure (covered_same hs (Nat.le_add_left ..))
end MoulinHelped.Adaptive.Calls
