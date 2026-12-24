import LateApproval.Proof.Hide.Run

/-! # What the rules keep of the lists and the log -/
noncomputable section
namespace LateApproval.Hide
open Common Common.KeyOnly Finset Function Classical MoulinTables MoulinTables.Chain
variable {F : Form} {p : Profile} {s s' : Seen F p} {L : Log} {Q : ℕ}

/-- The attempt `a` stands at position `i` of the complete list on the coin `n`, which has the entry `e`. -/
def Stands (s : Seen F p) (a n : Name) (e : Entry p) (i : ℕ) : Prop := s.lists n = some e ∧ ∃ x, e.list.positions[i]? = some x ∧ x.attempt = a
/-- A verdict on the attempt has shown. -/
def Tested (s : Seen F p) (a : Name) : Prop := ∃ n e i, Stands s a n e i ∧ i < e.asked
/-- The attempt has passed. -/
def Won (s : Seen F p) (a : Name) : Prop := ∃ n e i, Stands s a n e i ∧ e.passed = some i
/-- Lists stay, with their verdicts. -/
def Grows (s s' : Seen F p) : Prop := ∀ n e, s.lists n = some e →
  ∃ e', s'.lists n = some e' ∧ e'.list = e.list ∧ e.asked ≤ e'.asked ∧ ∀ j, e.passed = some j → e'.passed = some j
theorem Grows.stands (h : Grows s s') {a n e i} (y : Stands s a n e i) :
    ∃ e', Stands s' a n e' i ∧ e'.list = e.list ∧ e.asked ≤ e'.asked ∧ ∀ j, e.passed = some j → e'.passed = some j := by
  obtain ⟨e', a, b, c⟩ := h n e y.1
  exact ⟨e', ⟨a, b ▸ y.2⟩, b, c⟩
theorem Grows.tested (h : Grows s s') {a} : Tested s a → Tested s' a := fun ⟨n, _, i, y, l⟩ =>
  let ⟨e', a, _, b, _⟩ := h.stands y; ⟨n, e', i, a, l.trans_le b⟩
theorem Grows.won (h : Grows s s') {a} : Won s a → Won s' a := fun ⟨n, _, i, y, l⟩ =>
  let ⟨e', a, _, _, b⟩ := h.stands y; ⟨n, e', i, a, b i l⟩
theorem lists_verdict {a κ c D e} (w : s.At a κ e e.asked) (z o) : (s.note (.verdict a κ c D) z o).lists =
    update s.lists e.list.coin (some { e with asked := e.asked + 1, passed := z.map fun _ => e.asked }) := by
  funext n
  simp only [Seen.note, Seen.after, w.1, Option.map_some, Option.some.injEq, update_apply, eq_comm (a := n)]
  split_ifs with y
  · rw [← y, w.2.1]; rfl
  · rfl
theorem grows {x : Use F p} (hx : s.Rules Q x) (r : x.Reply) (o : Drawn) : Grows s (s.note x r o) := by
  intro n e y
  cases x with
  | complete l => exact ⟨e, (update_of_ne (fun z => by simp [z, hx.2.1] at y) ..).trans y, rfl, le_rfl, fun _ => id⟩
  | verdict a κ c D =>
    obtain ⟨-, e₀, w, np, -⟩ := hx
    rw [lists_verdict w, update_apply]
    split_ifs with z
    · obtain rfl : e = e₀ := Option.some.inj (y.symm.trans (z ▸ w.2.1))
      exact ⟨_, rfl, rfl, Nat.le_succ _, by simp [np]⟩
    · exact ⟨e, y, rfl, le_rfl, fun _ => id⟩
  | _ => exact ⟨e, y, rfl, le_rfl, fun _ => id⟩

/-- What the rules keep, beside `Sound`. -/
structure Tidy (s : Seen F p) (L : Log) : Prop where
  sound : Sound s
  twice : ∀ a n e i n' e' i', Stands s a n e i → Stands s a n' e' i' → n ≠ n' → (∃ j < i, e.passed = some j) ∨ ∃ j < i', e'.passed = some j
  points : ∀ y ∈ L.points, ∃ n e i, Stands s y.1 n e i ∧ e.list.msg = y.2.1
  home : ∀ κ n i e, s.home κ = some (n, i) → s.lists n = some e → L.home κ = e.list.msg
  released : ∀ n e, s.lists n = some e → e.passed ≠ none → e.list.msg ∈ L.released
theorem Tidy.start : Tidy ({} : Seen F p) {} := ⟨⟨nofun, nofun, nofun⟩, fun _ _ _ _ _ _ _ y => (nomatch y.1), nofun, nofun, nofun⟩
theorem Tidy.note (h : Tidy s L) (flag : F.Cover → Bool) {x : Use F p} (hx : s.Rules Q x) (r : x.Reply) (w : Writes) (o : Drawn)
    (ho : ∀ l, x = .complete l → o.length = l.positions.length ∧ ∀ y ∈ w, y.1 = l.msg) : Tidy (s.note x r o) (L.note flag x (r, w)) := by
  have sound := h.sound.note hx r o fun l e => (ho l e).1
  have old (y) (m : y ∈ L.points) : ∃ n e i, Stands (s.note x r o) y.1 n e i ∧ e.list.msg = y.2.1 := by
    obtain ⟨n, e, i, a, b⟩ := h.points y m
    obtain ⟨e', a, c, -⟩ := (grows hx r o).stands a
    exact ⟨n, e', i, a, c ▸ b⟩
  cases x with
  | complete l =>
    obtain ⟨-, fresh, -, nd, all⟩ := hx
    have back {n e} (y : (s.note (.complete l) r o).lists n = some e) :
        n = l.coin ∧ e.list = l ∧ e.passed = none ∨ s.lists n = some e := by
      simp only [Seen.note, Seen.after, update_apply] at y
      split_ifs at y with z
      · obtain rfl := Option.some.inj y; exact .inl ⟨z, rfl, rfl⟩
      · exact .inr y
    refine ⟨sound, ?_, fun y m => ?_, fun κ n i e a b => ?_, fun n e a b => ?_⟩
    · rintro a n e i n' e' i' ⟨u, x, v, rfl⟩ ⟨u', x', v', t⟩ ne
      rcases back u with ⟨rfl, b, -⟩ | u <;> rcases back u' with ⟨rfl, b', -⟩ | u'
      · exact absurd rfl ne
      · exact .inr ((all x (b ▸ List.mem_of_getElem? v)).2.2.2 n' e' i' x' u' v' (.inl t))
      · exact .inl ((all x' (b' ▸ List.mem_of_getElem? v')).2.2.2 n e i x u v (.inl t.symm))
      · exact h.twice _ n e i n' e' i' ⟨u, x, v, rfl⟩ ⟨u', x', v', t⟩ ne
    · rcases List.mem_append.1 m with m | m
      · exact old y m
      · obtain ⟨i, m⟩ := List.mem_iff_getElem?.1 m
        obtain ⟨x, z, a, b, rfl⟩ := List.getElem?_zipWith_eq_some.1 m
        exact ⟨l.coin, _, i, ⟨update_self .., x, a, rfl⟩, ((ho l rfl).2 z (List.mem_of_getElem? b)).symm⟩
    · simp only [Seen.note, Seen.after] at a
      show (if κ ∈ l.positions.map (·.kit) then l.msg else L.home κ) = _
      cases t : (l.positions.map (·.kit)).idxOf? κ with
      | some j =>
        rw [t] at a
        obtain ⟨rfl, -⟩ : l.coin = n ∧ j = i := by simpa using a
        rw [if_pos (by by_contra z; simp [List.idxOf?_eq_none_iff.2 z] at t)]
        rcases back b with ⟨-, b, -⟩ | b
        · rw [b]
        · simp [fresh] at b
      | none =>
        rw [t] at a
        rw [if_neg (List.idxOf?_eq_none_iff.1 t)]
        rcases back b with ⟨rfl, -⟩ | b
        · obtain ⟨_, _, y, -⟩ := h.sound.home κ _ i a
          simp [fresh] at y
        · exact h.home κ n i e a b
    · rcases back a with ⟨-, -, a⟩ | a
      exacts [absurd a b, h.released n e a b]
  | verdict a κ c D =>
    obtain ⟨-, e₀, at₀, np, -⟩ := hx
    have back {n e} (y : (s.note (.verdict a κ c D) r o).lists n = some e) : ∃ e', s.lists n = some e' ∧ e'.list = e.list ∧
        (∀ j, e'.passed = some j → e.passed = some j) ∧ (e' = e ∨ e' = e₀ ∧ (r = none → e.passed = none)) := by
      rw [lists_verdict at₀, update_apply] at y
      split_ifs at y with z
      · obtain rfl := Option.some.inj y
        exact ⟨e₀, z ▸ at₀.2.1, rfl, by simp [np], .inr ⟨rfl, by rintro rfl; rfl⟩⟩
      · exact ⟨e, y, rfl, fun _ => id, .inl rfl⟩
    have same : (L.note flag (.verdict a κ c D) (r, w)).points = L.points ∧ (L.note flag (.verdict a κ c D) (r, w)).home = L.home ∧
        ∀ m, m ∈ L.released ∨ r ≠ none ∧ m = L.home κ → m ∈ (L.note flag (.verdict a κ c D) (r, w)).released := by
      simp only [Log.note]
      split_ifs with z
      · exact ⟨rfl, rfl, fun m y => y.resolve_right fun y => y.1 z⟩
      · exact ⟨rfl, rfl, fun m y => y.elim .inr fun y => .inl y.2⟩
    refine ⟨sound, ?_, fun y m => old y (same.1 ▸ m), fun κ' n i e a b => ?_, fun n e a b => ?_⟩
    · rintro b n e i n' e' i' ⟨u, v⟩ ⟨u', v'⟩ ne
      obtain ⟨d, u, l, t, -⟩ := back u
      obtain ⟨d', u', l', t', -⟩ := back u'
      exact (h.twice b n d i n' d' i' ⟨u, l ▸ v⟩ ⟨u', l' ▸ v'⟩ ne).imp (fun ⟨j, y, z⟩ => ⟨j, y, t j z⟩) fun ⟨j, y, z⟩ => ⟨j, y, t' j z⟩
    · obtain ⟨d, u, l, -⟩ := back b
      rw [same.2.1, ← l]
      exact h.home κ' n i d a u
    · obtain ⟨d, u, l, -, rfl | ⟨rfl, t⟩⟩ := back a
      · exact same.2.2 _ (.inl (h.released n _ u b))
      · exact same.2.2 _ (.inr ⟨fun z => b (t z), l ▸ (h.home κ _ _ _ at₀.1 at₀.2.1).symm⟩)
  | _ => exact ⟨sound, h.twice, h.points, h.home, h.released⟩

/-- An attempt at a place of a list with no pass has not passed, and was tested at most at this place. -/
theorem Tidy.only (h : Tidy s L) {a n e i n' e' i'} (u : Stands s a n e i) (np : e.passed = none) (u' : Stands s a n' e' i') :
    e' = e ∧ i' = i ∨ ∃ j < i', e'.passed = some j := by
  by_cases z : n = n'
  · subst z
    obtain rfl : e' = e := Option.some.inj (u'.1.symm.trans u.1)
    obtain ⟨x, a, b⟩ := u.2
    obtain ⟨x', a', b'⟩ := u'.2
    exact .inl ⟨rfl, same_place (h.sound.entry n _ u.1).2.2.2.1 a' a (b'.trans b.symm)⟩
  · exact .inr ((h.twice a n e i n' e' i' u u' z).resolve_left (by simp [np]))
theorem stands_at {a κ e i} (w : s.At a κ e i) : Stands s a e.list.coin e i := ⟨w.2.1, let ⟨x, a, b, _⟩ := w.2.2; ⟨x, a, b⟩⟩
theorem Tidy.made (h : Tidy s L) {a n e i} (u : Stands s a n e i) : s.covers a ≠ none := by
  obtain ⟨y, x, m, rfl⟩ := u
  exact h.sound.covered _ ((h.sound.entry n e y).2.2.2.2.1 x (List.mem_of_getElem? m)).1
/-- Each attempt is tested once. -/
theorem Tidy.untested (h : Tidy s L) {a κ c D} (hx : s.Rules Q (.verdict a κ c D)) : s.covers a ≠ none ∧ ¬ Tested s a := by
  obtain ⟨-, e, w, np, -⟩ := hx
  refine ⟨h.made (stands_at w), fun ⟨n', e', i', u', l⟩ => ?_⟩
  rcases h.only (stands_at w) np u' with ⟨rfl, rfl⟩ | ⟨j, y, z⟩
  · exact l.false
  · have := (h.sound.entry n' e' u'.1).2.2.2.2.2.1 j z; omega
theorem tested_verdict {a κ c D} (hx : s.Rules Q (.verdict a κ c D)) (z) :
    Tested (s.note (.verdict a κ c D) z) a ∧ (z ≠ none → Won (s.note (.verdict a κ c D) z) a) := by
  obtain ⟨-, e, w, np, -⟩ := hx
  have u : Stands (s.note (.verdict a κ c D) z) a e.list.coin { e with asked := e.asked + 1, passed := z.map fun _ => e.asked } e.asked :=
    ⟨by rw [lists_verdict w, update_self], (stands_at w).2⟩
  exact ⟨⟨_, _, _, u, Nat.lt_succ_self _⟩, fun y => ⟨_, _, _, u, by cases z; exacts [absurd rfl y, rfl]⟩⟩
/-- A point on a message that is not released belongs to an attempt that has not passed. -/
theorem Tidy.unwon (h : Tidy s L) {y} (m : y ∈ L.points) (free : y.2.1 ∉ L.released) : s.covers y.1 ≠ none ∧ ¬ Won s y.1 := by
  obtain ⟨n, e, i, u, t⟩ := h.points y m
  have np : e.passed = none := by by_contra z; exact free (t ▸ h.released n e u.1 z)
  refine ⟨h.made u, fun ⟨n', e', i', u', l⟩ => ?_⟩
  rcases h.only u np u' with ⟨rfl, rfl⟩ | ⟨j, y, z⟩
  · simp [np] at l
  · obtain rfl : i' = j := Option.some.inj (l.symm.trans z)
    exact y.false

end LateApproval.Hide
