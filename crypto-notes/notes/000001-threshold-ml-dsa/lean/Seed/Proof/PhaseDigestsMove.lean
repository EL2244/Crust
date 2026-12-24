import Seed.Proof.PhaseDigestsHost
/-! # What a move posts, and what the member then holds -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
  {kem : Kem Sd Cn EK DK Ct K} {x : Secrets F Bs Sd Cn EK f} {c : Code w.toCore Hs} {z : Oracles w.toCore} {e : Hashes w.toCore Hs}
  {h h' : In w.toCore Hs → Hs} {L L' : Finset (In w.toCore Hs)} {J J' : Finset Hs} {j : F} {m : Member F w.τ}

section Machine
variable {τ : Types} {q : Plan F τ} {m : Member F τ} {y : Inbox F τ}
theorem under_eq {v s i a} (e : (under y v).1 s i = some a) : y.1 s i = some (v, a) := by
  obtain ⟨b, e0, rfl⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨e1, e2⟩ := Option.filter_eq_some_iff.1 e0
  rw [e1, ← of_decide_eq_true e2]
theorem note_seen {v t s i a} (e : (note q m y v t).seen s i = some a) :
    m.seen s i = some a ∨ ∃ b, y.1 s i = some (a.1, a.2, b) := by
  simp only [note] at e
  by_cases c : s = t
  · subst c
    rw [Function.update_self] at e
    cases e' : m.seen s i with
    | some b => rw [e'] at e; exact .inl e
    | none =>
      rw [e'] at e
      obtain ⟨-, e1⟩ := Option.ite_none_right_eq_some.1 (show (if _ then _ else none) = some a from e)
      obtain ⟨b, e2, rfl⟩ := Option.map_eq_some_iff.1 e1
      exact .inr ⟨_, under_eq e2⟩
  · rw [Function.update_of_ne c] at e; exact .inl e
/-- m' is m with more posts of y noted, and with joins if it had none. -/
structure Noted (m : Member F τ) (y : Inbox F τ) (m' : Member F τ) : Prop where
  rest : m' = { m with seen := m'.seen, twice := m'.twice, joins := m'.joins }
  joins : m.joins ≠ none → m'.joins = m.joins
  seen : ∀ s i a, m'.seen s i = some a → m.seen s i = some a ∨ ∃ b, y.1 s i = some (a.1, a.2, b)
theorem Noted.refl : Noted m y m := ⟨rfl, fun _ => rfl, fun _ _ _ => .inl⟩
theorem Noted.note {m'} (h : Noted m y m') (v s) : Noted m y (note q m' y v s) :=
  ⟨by rw [h.rest]; rfl, h.joins, fun s i a e => (note_seen e).elim (h.seen s i a) .inr⟩
theorem Noted.late {m'} (h : Noted m y m') (v s) : Noted m y (late q m' y v s) := by
  unfold Phase.late
  split_ifs
  · exact h.note v s
  · exact h
theorem noted_catchUp : Noted m y (catchUp q m y) := by
  unfold catchUp
  have h := ((Noted.refl (m := m) (y := y)).late (q := q) (.name (nameOf q m)) .join).note (q := q)
    (.name (nameOf q m)) .decide
  dsimp only
  generalize note q (late q m y (.name (nameOf q m)) .join) y (.name (nameOf q m)) .decide = n at h
  split_ifs
  · exact h
  · generalize joinsIn q n (under y (.name (nameOf q n))).1 = J'
    have k : Noted m y { n with joins := n.joins <|> some J' } := ⟨by rw [h.rest], fun a => by
      obtain ⟨J, e⟩ := Option.ne_none_iff_exists'.1 a
      dsimp only
      rw [h.joins a, e]; rfl, h.seen⟩
    exact (((k.late _ _).late _ _).late _ _).note _ _
theorem noted_noted : Noted m y (noted q m y) ∧ (noted q m y).joins = m.joins := by
  unfold noted
  split
  · split_ifs
    · exact ⟨⟨rfl, fun _ => rfl, fun s i a e => note_seen e⟩, rfl⟩
    · exact ⟨.refl, rfl⟩
  · exact ⟨.refl, rfl⟩
theorem receive_post {H e} {x : Step → F → Option (Got F τ)} {i r} (h : receive q H e m x i = some r) :
    i ∈ active q m ∧ ∃ a, x .deal i = some (.deal r.1, a) := by
  unfold receive at h
  obtain ⟨hi, h⟩ := Option.ite_none_left_eq_some.1 h
  refine ⟨not_not.1 hi, ?_⟩
  split at h
  · split_ifs at h <;> cases h <;> exact ⟨_, ‹_›⟩
  · cases h
end Machine

/-- The first posts of a delivery are read back. -/
def Fed (h : In w.toCore Hs → Hs) (c : Code w.toCore Hs) (L : Finset (In w.toCore Hs)) (J : Finset Hs) (y : Inbox F w.τ) : Prop :=
  ∀ s i a, y.1 s i = some a → i ∈ w.base.committee ∧ OkC h c L J a.1 ∧ OkB h c L J a.2.1
variable {q : Plan F w.τ} {y : Inbox F w.τ}
theorem Holds.noted {m'} (b : Holds h c q L J m) (hy : Fed h c L J y) (n : Noted m y m')
    (hj : m'.joins = m.joins ∨ m.last = some .reveal) : Holds h c q L J m' := by
  have seen : ∀ s i a, m'.seen s i = some a → OkC h c L J a.1 ∧ OkB h c L J a.2 := fun s i a e =>
    (n.seen s i a e).elim (b.seen s i a) fun ⟨_, e⟩ => (hy _ _ _ e).2
  by_cases e : m'.joins = m.joins
  · rw [n.rest, e]
    exact { b with seen := seen }
  have l := hj.resolve_left e
  obtain ⟨b1, b2⟩ := b.bare (by_contra fun a => e (n.joins a))
  have b3 : m.went = false := by simpa [l] using b.went
  rw [n.rest]
  exact ⟨by simp [l], fun _ => ⟨b1, b2⟩, by simp [l], by simp [l], b.went, fun i d a => by simp [b1] at a, seen,
    by simp [b2], by simp [b3]⟩

theorem Holds.noted' (b : Holds h c q L J m) (hy : Fed h c L J y) : Holds h c q L J (Phase.noted q m y) :=
  b.noted hy noted_noted.1 (.inl noted_noted.2)

/-- What a post holds, before its inputs are noted. y is the delivery that it answers. -/
structure Ready (h : In w.toCore Hs → Hs) (c : Code w.toCore Hs) (L : Finset (In w.toCore Hs)) (y : Step → F → Option (Got F w.τ))
    (o : Post F w.τ) : Prop where
  ctx : match o.1 with
    | .counted a => Neat h c L a | .go a => Neat h c L a.1 ∧ inCounted h c a.1 ∈ L | _ => True
  body : match o.2.1 with
    | .deal d => d.1 = o.2.2.1 ∧ ∀ j ∉ w.base.committee, d.1 j = none
    | .state t => ∃ r, o.1 = .run r ∧ .run r ∈ L ∧
        ∀ i, ∀ a ∈ t i, ∃ d b, a.2 = (r, i, d) ∧ y .deal i = some (.deal d, b)
    | .spread t | .spreadKeys (some t) => t = o.2.2.2 ∧ ∀ j ∉ w.base.committee, t j = none
    | .gather (some t) => Neat h c L t.1.1 ∧ inCounted h c t.1.1 ∈ L ∧
        ∀ j, ∀ u ∈ t.1.2 j, ∃ b, y .spread j = some (.spread u, b)
    | .decide (some t) => Neat h c L t.1 ∧ inCounted h c t.1 ∈ L
    | _ => True

theorem slices_out {A : Finset F} (hA : A ⊆ w.base.committee) {t} : ∀ j ∉ w.base.committee,
    slices (τ := w.τ) A t j = none := fun _ hj => if_neg fun a => hj (hA a)
variable {H : Tables F w.τ} {v : Env F w.τ} {u : Step → F → Option (Got F w.τ)} {n : Member F w.τ} {s b ps sl}
theorem Holds.neat' (a : Holds h c (gO kem x z).plan L J m) (r : .run (runOf (gO kem x z).plan m) ∈ L) :
    Neat h c L (countedOf (gO kem x z).plan m) := ⟨r, fun i t e => by
  obtain ⟨d, e', rfl⟩ := Option.map_eq_some_iff.1 e
  exact ⟨(a.held i d e').1, r, (a.held i d e').2⟩⟩
theorem ready_move (a : Holds h c (gO kem x z).plan L J m) (mv : Move (gO kem x z).plan H v m u n s b ps sl) :
    Ready h c L u (context (gO kem x z).plan n s, b, ps, sl) := by
  have sub : active (gO kem x z).plan m ⊆ w.base.committee := sdiff_subset
  cases mv with
  | deal n l _ _ e => exact ⟨trivial, rfl, fun j hj => if_neg fun t => hj (by subst e; exact sub (erase_subset _ _ t))⟩
  | state l =>
    refine ⟨trivial, _, rfl, (a.dealt (.inl l)).2.2, fun i t e => ?_⟩
    obtain ⟨r, e1, e⟩ := Option.bind_eq_some_iff.1 e
    obtain ⟨-, e2⟩ := Option.ite_none_right_eq_some.1 e
    cases e2
    exact ⟨_, _, rfl, (receive_post e1).2.choose_spec⟩
  | spread l => exact ⟨a.neat' (a.dealt (.inr l)).2.2, rfl, slices_out sub⟩
  | gather l =>
    have k := a.neat (a.spread (.inl l))
    refine ⟨k.1, ?_⟩
    dsimp only
    split_ifs
    · refine ⟨k.1, k.2, fun j t e => ?_⟩
      obtain ⟨-, e⟩ := Option.ite_none_right_eq_some.1 e
      split at e
      · cases e; exact ⟨_, ‹_›⟩
      · cases e
    · trivial
  | go W l => exact ⟨trivial, a.neat (a.spread (.inr l))⟩
  | digits t g _ _ _ _ e => exact ⟨a.neat (e ▸ rfl), trivial⟩
  | spreadKeys W g _ _ _ e =>
    refine ⟨a.neat (e ▸ rfl), ?_⟩
    unfold keyList
    cases v.tails
    · trivial
    · exact ⟨rfl, slices_out sub⟩
  | gatherKeys l => exact ⟨a.neat (a.go (a.went.2 (.inr (.inl l)))).1, trivial⟩
  | _ => exact ⟨trivial, trivial⟩
theorem holds_move (a : Holds h c (gO kem x z).plan L J m) (mv : Move (gO kem x z).plan H v m u n s b ps sl)
    (hc : Made h c L (context (gO kem x z).plan n s)) (hd : s = .state → ∀ i d t, u .deal i = some (.deal d, t) →
      i ∈ w.base.committee → BackP h c L d.1 ∧ inId h c (runOf (gO kem x z).plan m, i, d) ∈ L) :
    Holds h c (gO kem x z).plan L J { n with last := some s } := by
  have nw : ∀ {t}, m.last = some t → t.noted → m.went = false := fun {t} l e => by
    have := a.went
    rw [l] at this
    cases t <;> first | simpa using this | cases e
  cases mv with
  | join l => exact { a with
      early := fun _ => a.early (.inl l), dealt := by simp, spread := by simp, went := by simpa [l] using a.went }
  | voidJoin l | voidState l | voidGather l => exact { a with
      early := by simp, dealt := by simp, spread := by simp, went := by simp [nw l rfl] }
  | deal n l _ _ e =>
    subst e
    obtain ⟨b1, b2⟩ := a.bare (a.early (.inr l))
    exact ⟨by simp, nofun, fun _ => ⟨rfl, b2, hc⟩, by simp, by simp [nw l rfl], fun i d e => by simp [b1] at e, a.seen,
      by simp [b2], by simp [nw l rfl]⟩
  | state l =>
    obtain ⟨b1, b2, b3⟩ := a.dealt (.inl l)
    refine ⟨by simp, fun e => ?_, fun _ => ⟨b1, b2, b3⟩, by simp, by simp [received, nw l rfl], fun i d e => ?_, a.seen,
      by simp [received, b2], by simp [received, nw l rfl]⟩
    · rw [show m.joins = none from e] at b1; cases b1
    · obtain ⟨r, e', rfl⟩ := Option.map_eq_some_iff.1 e
      obtain ⟨k1, t, k2⟩ := receive_post e'
      exact ⟨(mem_sdiff.1 k1).1, hd rfl i _ t k2 (mem_sdiff.1 k1).1⟩
  | spread l =>
    refine ⟨by simp, fun e => ?_, by simp, fun _ => rfl, by simp [nw l rfl], a.held, a.seen, fun _ => hc,
      by simp [nw l rfl]⟩
    have := (a.dealt (.inr l)).1
    rw [show m.joins = none from e] at this; cases this
  | gather l => exact { a with
      early := by simp, dealt := by simp, spread := fun _ => a.spread (.inl l), went := by simp [nw l rfl] }
  | go W l => exact { a with
      early := by simp, dealt := by simp, spread := by simp, went := by simp [nw l rfl], go := by simp [nw l rfl] }
  | reveal t l e => exact { a with early := by simp, dealt := by simp, spread := by simp, went := by simp [nw l e] }
  | digits t g _ _ _ _ e => exact { a with
      early := by simp, dealt := by simp, spread := by simp, went := by simp, go := fun _ => ⟨e ▸ rfl, hc.2.2⟩ }
  | spreadKeys W g _ l | gatherKeys l | «show» W _ _ l => exact { a with
      early := by simp, dealt := by simp, spread := by simp, went := by simpa [l] using a.went }
end Seed.Phase.Real
