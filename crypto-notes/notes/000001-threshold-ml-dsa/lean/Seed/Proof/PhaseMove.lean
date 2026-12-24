import Seed.Statement.PhaseMember
/-! # The moves of a member of the keys phase, case by case -/
noncomputable section
namespace Seed.Phase
open Classical Finset
variable {F : Type} [Field F] {τ : Types} (q : Plan F τ) (H : Tables F τ) (e : Env F τ) (m : Member F τ)
  (x : Step → F → Option (Got F τ))

def headsIn (j : F) : Option (F → τ.SliceD) :=
  if j ∈ active q m then match x .spread j with | some (.spread y, _) => some y | _ => none else none
def resultsIn (j : F) : Option (Slice F τ) :=
  if j ∈ active q m then match x .gather j with | some (.gather (some (_, y)), _) => y | _ => none else none
def digitsIn (j : F) : Option (τ.Dg → F) :=
  if j ∈ active q m then match x .digits j with | some (.digits y, _) => some y | _ => none else none
def keySlicesIn (j : F) : Option (Slice F τ) := if j ∈ active q m then match x .spreadKeys j with
  | some (.spreadKeys (some y), _, c) => c.filter fun z => q.slice (some z) = y e.me | _ => none else none
def keyResultsIn (j : F) : Option (Slice F τ) :=
  if j ∈ active q m then match x .gatherKeys j with | some (.gatherKeys y, _) => y | _ => none else none
def myKey : τ.EK := (keyPair q H (nameOf q m) e.me (seedOf q e m)).1
/-- All active parties said good on the posts that the member holds, and it has its points. -/
def AllSaid : Prop := ∀ i ∈ active q m, (m.shares i).isSome ∧ ∃ d ∈ m.held i, ∀ j ∈ active q m,
  ∃ y a, x .state j = some (.state y, a) ∧ y i = some (true, q.id (runOf q m) i d)
def AllCame : Prop := ∀ j ∈ active q m, ∃ y a c, x .spread j = some (.spread y, a, c) ∧ Came q (y e.me) a c
def trim (W : F → Slice F τ) (s : Slot τ) : F := if (q.square s).isSome then listOf W s else 0
def keyList (y : Slot τ → F) (w : τ.Dg → F) (a : τ.V → F) : F → Option (Slice F τ) :=
  (e.tails.map fun t => slices (active q m) (q.lin y w (a, t) + q.const y w)).getD fun _ => none
def received : Member F τ :=
  { m with held := fun i => (receive q H e m x i).map (·.1), shares := fun i => (receive q H e m x i).bind (·.2.1) }
def statement (i : F) : Option (Bool × τ.Id) := (receive q H e m x i).bind fun r =>
  if r.2.2 then some (r.2.1.isSome, q.id (runOf q m) i r.1) else none

/-- The member with the posts of its last step noted. -/
def noted (x : Inbox F τ) : Member F τ := match m.last with
  | some s => if s.noted then note q m x (context q m s) s else m
  | none => m
/-- Late squares: those that the member has, or that the results give. -/
def Squared (s : Slot τ → F) : Prop :=
  m.squares = some s ∨ m.squares = none ∧ ∃ W, q.decCol none (resultsIn q m x) = some W ∧ s = trim q W

/-- From the member m, with the delivery noted: its state before the post, the step and the post's body, parts and
slices. -/
inductive Move : Member F τ → Step → Body F τ → (F → Option (Part F τ)) → (F → Option (Slice F τ)) → Prop
  | join : m.last = none → m.batch.val ≤ τ.f → #m.out ≤ τ.f → e.me ∈ active q m →
      Move m .join (.join (myKey q H e m)) (fun _ => none) fun _ => none
  | voidJoin : m.last = some .join → (∃ j ∈ active q m, joinsIn q m x j = none) →
      (q.timely ∨ ¬ Lacking q e m x .join) → Move m .decide (.decide none) (fun _ => none) fun _ => none
  | deal n : m.last = some .join → (∀ j ∈ active q m, joinsIn q m x j ≠ none) →
      joinsIn q m x e.me = some (myKey q H e m) → n = { m with joins := some (joinsIn q m x) } →
      Move n .deal (.deal (dealing q H (frameOf q n) e.me (seedOf q e m)))
        (parts q H (frameOf q n) e.me (seedOf q e m)) fun _ => none
  | state : m.last = some .deal → Move (received q H e m x) .state (.state (statement q H e m x))
      (fun _ => none) fun _ => none
  | spread : m.last = some .state → AllSaid q m x →
      Move { m with values := some (valuesOf q (active q m) m.shares) } .spread
        (.spread fun j => q.slice (slices (active q m) (maskedOf q (active q m) m.shares) j)) (fun _ => none)
        (slices (active q m) (maskedOf q (active q m) m.shares))
  | voidState : m.last = some .state → ¬ AllSaid q m x → Move m .decide (.decide none) (fun _ => none) fun _ => none
  | gather : m.last = some .spread → Move m .gather (.gather (if AllCame q e m x then
      some (q.read (countedOf q m) (headsIn q m x), result (active q m) fun j => (x .spread j).bind (·.2.2)) else none))
      (fun _ => none) fun _ => none
  | go W : m.last = some .gather → q.decCol none (resultsIn q m x) = some W →
      Move { m with squares := some (trim q W) } .decide
        (.decide (some (q.go (countedOf q m) (trim q W)))) (fun _ => none) fun _ => none
  | voidGather : m.last = some .gather → q.decCol none (resultsIn q m x) = none →
      Move m .decide (.decide none) (fun _ => none) fun _ => none
  | reveal t : m.last = some t → t.noted → (t = .decide ∨ ¬ q.timely) → q.T ≤ votes q m x none →
      Move m .reveal (.reveal (seedOf q e m)) (fun _ => none) fun _ => none
  | digits t a s : m.last = some t → t.noted → (t = .decide ∨ ¬ q.timely) → m.values = some a → Squared q m x s →
      q.T ≤ votes q m x (some (q.go (countedOf q m) s)) →
      Move { m with squares := some s, went := true } .digits (.digits fun l => a (q.digit l)) (fun _ => none)
        fun _ => none
  | spreadKeys W a s : m.last = some .digits → q.decDigits (digitsIn q m x) = some W → m.values = some a →
      m.squares = some s → Move { m with digits := some (W 0) } .spreadKeys
        (.spreadKeys (e.tails.map fun _ j => q.slice (keyList q e m s (W 0) a j))) (fun _ => none) (keyList q e m s (W
            0) a)
  | gatherKeys : m.last = some .spreadKeys → Move m .gatherKeys
      (.gatherKeys ((q.decCol m.squares (keySlicesIn q e m x)).map (· 0))) (fun _ => none) fun _ => none
  | «show» W s w : m.last = some .gatherKeys → q.decCol m.squares (keyResultsIn q m x) = some W → m.squares = some s →
      m.digits = some w → Move { m with opened := some (listOf W) } .show (.show (q.root s w (listOf W)))
        (fun _ => none) fun _ => none

/-- What a replay finds, and the state after it. -/
def verdictOf (x : Inbox F τ) : Found F := replay q H (catchUp q m x) (seedsIn q m (view q m x).1)
  {j ∈ active q m | ∃ a ∈ (view q m x).1 .reveal j, ∃ b ∈ (view q m x).2 .reveal j, a.1 ≠ b}
def next (y : Found F) : Member F τ :=
  { batch := m.batch + 1, out := m.out ∪ y.1 ∪ if q.timely then y.2.1 else ∅, found := some (y.1, y.2.1) }
/-- The states in which a member waits. -/
def Waits (x : Inbox F τ) (m' : Member F τ) : Prop :=
  (m.last = some .reveal ∧ ¬ q.timely ∧ m' = catchUp q m x) ∨ ∃ t, m.last = some t ∧ t.noted ∧ (m' = noted q m x ∨
    ∃ s, m.values.isSome ∧ Squared q m (view q m x).1 s ∧ m' = { noted q m x with squares := some s })

variable {q H e m x}
theorem follow_cases {m' : Member F τ} {o t} (hl : m.last = some t) (ht : t.noted) (hq : t = .decide ∨ ¬ q.timely)
    (h : follow q e m x = some (m', o)) : (o = none ∧ (m' = m ∨ ∃ s, m.values.isSome ∧ Squared q m x s ∧
      m' = { m with squares := some s })) ∨ ∃ n s b ps sl, Move q H e m x n s b ps sl ∧
        m' = { n with last := some s } ∧ o = some (context q n s, b, ps, sl) := by
  unfold follow at h
  split_ifs at h with d1
  · cases h
    exact .inr ⟨_, _, _, _, _, .reveal t hl ht hq d1, rfl, rfl⟩
  split at h
  · rename_i a y ha hy
    have sq : Squared q m x y := by
      cases hs : m.squares with
      | some s => rw [hs] at hy; cases hy; exact .inl hs
      | none =>
        rw [hs] at hy
        obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 (show decoded q m x = some y from hy)
        exact .inr ⟨hs, W, hW, rfl⟩
    split_ifs at h with d2
    · cases h
      exact .inr ⟨_, _, _, _, _, .digits t a y hl ht hq ha sq d2, rfl, rfl⟩
    · cases h
      exact .inl ⟨rfl, .inr ⟨y, by rw [ha]; rfl, sq, rfl⟩⟩
  · cases h
    exact .inl ⟨rfl, .inl rfl⟩
theorem round_cases {x : Inbox F τ} {m' : Member F τ} {o : Option (Post F τ)} (h : round q H e m x = some (m', o)) :
    (m.last = some .reveal ∧ m' = next q m (verdictOf q H m x) ∧ o = none ∧
      (q.timely ∨ (verdictOf q H m x).2.2 ⊆ (verdictOf q H m x).1)) ∨ (o = none ∧ Waits q m x m') ∨
      ∃ n s b ps sl, Move q H e (noted q m x) (view q m x).1 n s b ps sl ∧ m' = { n with last := some s } ∧
        o = some (context q n s, b, ps, sl) := by
  unfold round at h
  split at h
  · rename_i hl
    unfold join at h
    obtain ⟨⟨h1, h2, h3⟩, h⟩ := Option.ite_none_right_eq_some.1 h
    cases h
    have : noted q m x = m := by simp only [noted, hl]
    exact .inr (.inr ⟨_, _, _, _, _, this.symm ▸ .join hl h1 h2 h3, rfl, rfl⟩)
  rename_i s hl
  have en : (if s.noted then note q m x (context q m s) s else m) = noted q m x := by simp only [noted, hl]
  have ln : (noted q m x).last = some s := by rw [← en]; split_ifs <;> exact hl
  have fo : ∀ {t}, s = t → t.noted → (t = .decide ∨ ¬ q.timely) → follow q e (noted q m x) (view q m x).1 = some (m', o) →
      (o = none ∧ Waits q m x m') ∨ ∃ n s b ps sl, Move q H e (noted q m x) (view q m x).1 n s b ps sl ∧
        m' = { n with last := some s } ∧ o = some (context q n s, b, ps, sl) := by
    rintro _ rfl ht hq h
    refine (follow_cases ln ht hq h).imp_left fun ⟨a, b⟩ => ⟨a, .inr ⟨s, hl, ht, b.imp_right ?_⟩⟩
    rw [← en, if_pos ht]
    exact id
  dsimp only at h
  rw [en] at h
  split_ifs at h with c1
  · exact .inr (fo rfl (by have := c1.2.1; cases s <;> first | rfl | cases this) (.inr c1.1) h)
  cases s <;> dsimp only at h
  · unfold deal at h
    split_ifs at h with d1 d2
    · cases h
      exact .inr (.inr ⟨_, _, _, _, _, .voidJoin ln d1 (by
        by_contra c; exact c1 ⟨(not_or.1 c).1, rfl, not_not.1 (not_or.1 c).2⟩), rfl, rfl⟩)
    · cases h
      exact .inr (.inl ⟨rfl, .inr ⟨_, hl, rfl, .inl rfl⟩⟩)
    · cases h
      exact .inr (.inr ⟨_, _, _, _, _, .deal _ ln (fun j hj a => d1 ⟨j, hj, a⟩) (not_not.1 d2) rfl, rfl, rfl⟩)
  · cases h
    exact .inr (.inr ⟨_, _, _, _, _, .state ln, rfl, rfl⟩)
  · unfold spread at h
    split_ifs at h with d1
    · cases h
      exact .inr (.inr ⟨_, _, _, _, _, .spread ln d1, rfl, rfl⟩)
    · cases h
      exact .inr (.inr ⟨_, _, _, _, _, .voidState ln d1, rfl, rfl⟩)
  · cases h
    refine .inr (.inr ⟨_, _, _, _, _, .gather ln, rfl, ?_⟩)
    refine congrArg (fun b => some (context q (noted q m x) .gather, Body.gather b, fun _ => none, fun _ => none)) ?_
    by_cases c : AllCame q e (noted q m x) (view q m x).1
    · rw [if_pos c, if_pos (by exact c)]; rfl
    · rw [if_neg c, if_neg (by exact c)]
  · unfold decide at h
    split at h
    · rename_i y hy
      obtain ⟨W, hW, rfl⟩ := Option.map_eq_some_iff.1 hy
      cases h
      exact .inr (.inr ⟨_, _, _, _, _, .go W ln hW, rfl, rfl⟩)
    · rename_i hy
      split_ifs at h with d
      · exact .inr (fo rfl rfl (.inr d.1) h)
      · cases h
        exact .inr (.inr ⟨_, _, _, _, _, .voidGather ln (Option.map_eq_none_iff.1 hy), rfl, rfl⟩)
  · exact .inr (fo rfl rfl (.inl rfl) h)
  · have : noted q m x = m := by simp only [noted, hl]; rfl
    rw [this] at h
    unfold blame at h
    dsimp only at h
    by_cases d : ¬ q.timely ∧ ¬ (verdictOf q H m x).2.2 ⊆ (verdictOf q H m x).1
    · rw [if_pos (by exact d)] at h
      cases h
      exact .inr (.inl ⟨rfl, .inl ⟨hl, d.1, rfl⟩⟩)
    · rw [if_neg (by exact d)] at h
      cases h
      exact .inl ⟨hl, rfl, rfl, by by_contra c; exact d (not_or.1 c)⟩
  · unfold spreadKeys at h
    obtain ⟨W, hW, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact .inr (.inr ⟨_, _, _, _, _, .spreadKeys W a y ln hW ha hy, rfl, rfl⟩)
  · unfold gatherKeys at h
    dsimp only at h
    split_ifs at h
    cases h
    exact .inr (.inr ⟨_, _, _, _, _, .gatherKeys ln, rfl, rfl⟩)
  · unfold «show» at h
    obtain ⟨W, hW, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨w, hw, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact .inr (.inr ⟨_, _, _, _, _, .show W y w ln hW hy hw, rfl, rfl⟩)
  · cases h
end Seed.Phase
