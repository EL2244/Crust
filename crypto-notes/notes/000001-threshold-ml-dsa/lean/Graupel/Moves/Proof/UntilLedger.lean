import Graupel.Moves.Proof.StorePlan
/-! # Across resharing under adaptive corruption: a ledger with no rare event and no clash -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common
variable {L : Line} {CT : Type} {l l' : List (Mark L CT)} {e e' : Mark L CT} {h h' : Label L CT} {k k' : Key} {x x' y y' : PrfIn CT}

/-- The mark is a rare event or a clash. -/
def Off (l : List (Mark L CT)) (e : Mark L CT) : Prop := Lucky l e ∨ Clash l e
theorem Off.guess (g : Guess l e) : Off l e := (Classical.em _).elim .inr fun c => .inl (.inl ⟨g, c⟩)
theorem Off.names (a : e.Claims h k x) (n : h' ≠ h) (m : e' ∈ l) (b : e'.Claims h' k x) : Off l e :=
  (Classical.em _).elim .inr fun c => .inl (by unfold Lucky; (iterate 5 right); exact .inl ⟨c, h, h', k, x, a, n, e', m, b⟩)
/-- No mark so far is a rare event or a clash. -/
def Calm (l : List (Mark L CT)) : Prop := ¬ Ever l Off
theorem ever_cons {P} : Ever (e :: l) P ↔ P l e ∨ Ever l P := by
  refine ⟨fun ⟨a, t, s, p⟩ => ?_, fun o => o.elim (fun p => ⟨e, l, List.suffix_refl _, p⟩) fun ⟨a, t, s, p⟩ => ⟨a, t, s.trans (List.suffix_cons _ _), p⟩⟩
  rcases List.suffix_cons_iff.1 s with s | s
  · obtain ⟨rfl, rfl⟩ := List.cons.inj s; exact .inl p
  · exact .inr ⟨a, t, s, p⟩
theorem ever_nil {P} : ¬ Ever ([] : List (Mark L CT)) P := fun ⟨_, _, s, _⟩ => by simp at s
theorem Calm.head (c : Calm (e :: l)) : ¬ Off l e := fun o => c (ever_cons.2 (.inl o))
theorem Calm.tail (c : Calm (e :: l)) : Calm l := fun o => c (ever_cons.2 (.inr o))
theorem Calm.suffix (c : Calm l) (s : l' <:+ l) : Calm l' := fun ⟨a, t, s', p⟩ => c ⟨a, t, s'.trans s, p⟩
/-- A mark of a calm ledger is no rare event and no clash beside the marks before it. -/
theorem Calm.one (c : Calm l) (m : e ∈ l) : ∃ t, (∀ a ∈ t, a ∈ l) ∧ ¬ Off t e := by
  induction l with
  | nil => simp at m
  | cons a l ih =>
    rcases List.mem_cons.1 m with rfl | m
    · exact ⟨l, fun _ => List.mem_cons_of_mem _, c.head⟩
    · obtain ⟨t, i, o⟩ := ih c.tail m; exact ⟨t, fun b j => List.mem_cons_of_mem _ (i b j), o⟩
/-- Two marks of a calm ledger, each of which is a rare event or a clash after the other, are one. -/
theorem Calm.two (c : Calm l) (m : e ∈ l) (m' : e' ∈ l) (o : ∀ t, e' ∈ t → Off t e) (o' : ∀ t, e ∈ t → Off t e') : e = e' := by
  induction l with
  | nil => simp at m
  | cons a l ih =>
    rcases List.mem_cons.1 m with u | m <;> rcases List.mem_cons.1 m' with u' | m'
    · rw [u, u']
    · exact absurd (u ▸ o l m') c.head
    · exact absurd (u' ▸ o' l m) c.head
    · exact ih c.tail m m'
/-- The first mark that is a rare event or a clash. -/
theorem first_off (o : ¬ Calm l) : Ever l fun t e => Calm t ∧ Off t e := by
  induction l with
  | nil => exact absurd ever_nil o
  | cons a l ih =>
    by_cases c : Calm l
    · exact ever_cons.2 (.inl ⟨c, (ever_cons.1 (not_not.1 o)).resolve_right c⟩)
    · exact ever_cons.2 (.inr (ih c))
theorem Calm.lucky (c : Calm l) : ¬ Ever l Lucky := fun ⟨b, t, s, p⟩ => c ⟨b, t, s, .inl p⟩
theorem Calm.clash (c : Calm l) : ¬ Ever l Clash := fun ⟨b, t, s, p⟩ => c ⟨b, t, s, .inr p⟩

/-! ## Reads under hidden keys -/
theorem Mark.Claims.unique (a : e.Claims h k x) (b : e.Claims h' k' x') : h = h' ∧ k = k' ∧ x = x' := by
  unfold Mark.Claims at a b
  split at a
  · obtain ⟨rfl, rfl, rfl⟩ := a; exact b
  · obtain ⟨rfl, rfl, rfl⟩ := a; obtain ⟨rfl, rfl, rfl⟩ := b; exact ⟨rfl, rfl, rfl⟩
  · exact a.elim
/-- The input was read under the key with this name while it was hidden. -/
def Claimed (l : List (Mark L CT)) (h : Label L CT) (k : Key) (x : PrfIn CT) : Prop := ∃ e ∈ l, e.Claims h k x
/-- An input that stands for itself. -/
def Single : PrfIn CT → Prop | .base (.coins ..) | .draw .. | .capsule .. => False | _ => True
theorem Single.eq (s : Single x) (t : tagOf y = tagOf x) : y = x := by
  rcases x with ⟨_ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> first | exact s.elim |
    (rcases y with ⟨_ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ <;> first | exact t | cases t)
theorem Twofold.single (t : Twofold x) : Single x := by cases x <;> first | exact t.elim | trivial
theorem not_twofold (n : ¬ Twofold x) (t : tagOf y = tagOf x) : ¬ Twofold y := fun z => n (z.single.eq t.symm ▸ z)
namespace Calm
variable (c : Calm l)
include c
/-- A name has one key. -/
theorem one_key (a : Claimed l h k x) (b : Claimed l h k' x') : k = k' := by
  obtain ⟨e, m, a⟩ := a; obtain ⟨e', m', b⟩ := b
  by_contra n
  obtain rfl := c.two m m' (fun t i => .inr <| .inr ⟨h, k, x, .inl a, .inr (.inr (.inl ⟨k', Ne.symm n, x', e', i, .inl b⟩))⟩)
    fun t i => .inr <| .inr ⟨h, k', x', .inl b, .inr (.inr (.inl ⟨k, n, x, e, i, .inl a⟩))⟩
  exact n (a.unique b).2.1
/-- An input that one key alone may read has one name, with all inputs that go with it. -/
theorem one_name (a : Claimed l h k x) (b : Claimed l h' k' x') (t : tagOf x' = tagOf x) (w : ¬ Twofold x) : h = h' := by
  obtain ⟨e, m, a⟩ := a; obtain ⟨e', m', b⟩ := b
  by_contra n
  obtain rfl := c.two m m' (fun _ i => .inr <| .inr ⟨h, k, x, .inl a, .inl ⟨w, h', Ne.symm n, k', x', t, e', i, .inl b⟩⟩)
    fun _ i => .inr <| .inr ⟨h', k', x', .inl b, .inl ⟨not_twofold w t, h, n, k, x, t.symm, e, i, .inl a⟩⟩
  exact n (a.unique b).1
/-- A key has one name on the inputs that go together. -/
theorem one_owner (a : Claimed l h k x) (b : Claimed l h' k x') (t : tagOf x' = tagOf x) : h = h' := by
  by_cases w : Twofold x
  · obtain rfl := w.single.eq t
    obtain ⟨e, m, a⟩ := a; obtain ⟨e', m', b⟩ := b
    by_contra n
    obtain rfl := c.two m m' (fun _ i => .names a (Ne.symm n) i b) fun _ i => .names b n i a
    exact n (a.unique b).1
  · exact c.one_name a b t w
/-- The stream of a pair in a run is read under one name and on one input. -/
theorem one_stream {rid lo hi pad lo' hi' pad'} (a : Claimed l h k (.point rid lo hi pad)) (b : Claimed l h' k' (.point rid lo' hi' pad'))
    (u : lo'.party = lo.party) (v : hi'.party = hi.party) : (h', PrfIn.point (CT := CT) rid lo' hi' pad') = (h, .point rid lo hi pad) := by
  obtain ⟨e, m, a⟩ := a; obtain ⟨e', m', b⟩ := b
  by_contra n
  obtain rfl := c.two m m'
    (fun _ i => .inr <| .inr ⟨h, k, _, .inl a, .inr (.inr (.inr (.inl ⟨rid, lo, hi, pad, rfl, a, h', k', lo', hi', pad', u, v, n, e', i, b⟩)))⟩)
    fun _ i => .inr <| .inr ⟨h', k', _, .inl b, .inr (.inr (.inr (.inl ⟨rid, lo', hi', pad', rfl, b, h, k, lo, hi, pad, u.symm, v.symm, Ne.symm n, e, i, a⟩)))⟩
  exact n (by rw [(a.unique b).1, (a.unique b).2.2])
/-- A machine keeps one share. -/
theorem one_kept {s a b a' b'} (m : .kept s k a b ∈ l) (m' : .kept s k' a' b' ∈ l) : Mark.kept s k a b = (.kept s k' a' b' : Mark L CT) :=
  c.two m m' (fun _ i => .inr <| .inr ⟨.hk s, k, _, .inl ⟨rfl, rfl, rfl⟩, by (iterate 5 right); exact .inl ⟨s, a, b, k', a', b', rfl, i⟩⟩)
    fun _ i => .inr <| .inr ⟨.hk s, k', _, .inl ⟨rfl, rfl, rfl⟩, by (iterate 5 right); exact .inl ⟨s, a', b', k, a, b, rfl, i⟩⟩
theorem kept {s a b} (m : Claimed l (.hk s) k (.coinKey a b)) : .kept s k a b ∈ l := by
  obtain ⟨e, m, z⟩ := m
  unfold Mark.Claims at z
  split at z
  · obtain ⟨rfl, rfl, rfl⟩ := z
    obtain ⟨t, i, o⟩ := c.one m
    by_contra n
    exact o (.inr <| .inr ⟨_, _, _, .inl ⟨rfl, rfl, rfl⟩, by (iterate 6 right); exact .inl ⟨s, a, b, rfl, fun j => n (i _ j)⟩⟩)
  · obtain ⟨⟨⟩, rfl, ⟨⟩⟩ := z; exact m
  · exact z.elim
/-- The run of a key or of a stream has its mark. -/
theorem joined {rid} (m : Claimed l h k x)
    (r : (∃ s, h = .coin s (some rid)) ∨ (∃ c i j, h = .pair c (some rid) i j) ∨ ∃ lo hi pad, x = .point rid lo hi pad) :
    .joined rid ∈ l := by
  obtain ⟨e, m, z⟩ := m
  obtain ⟨t, i, o⟩ := c.one m
  by_contra n
  exact o (.inr <| .inr ⟨h, k, x, .inl z, by (iterate 7 right); exact ⟨rid, r, fun j => n (i _ j)⟩⟩)
end Calm

/-! ## Where an input is read -/
/-- The key was read under this name, while it was hidden, on an input that goes with x. -/
def Owns (l : List (Mark L CT)) (k : Key) (x : PrfIn CT) (h : Label L CT) : Prop := ∃ y, tagOf y = tagOf x ∧ Claimed l h k y
/-- The value lies under a name, or in the public table. -/
def Goes (l : List (Mark L CT)) (k : Key) (x : PrfIn CT) : Option (Label L CT) → Prop
  | some h => Owns l k x h
  | none => .event (.asked k x) ∈ l ∧ ∀ h, ¬ Owns l k x h
theorem Goes.unique {r r'} (c : Calm l) (a : Goes l k x r) (b : Goes l k x r') : r = r' := by
  rcases r with _ | h <;> rcases r' with _ | h'
  · rfl
  · exact absurd b (a.2 _)
  · exact absurd a (b.2 _)
  · obtain ⟨y, t, a⟩ := a; obtain ⟨y', t', b⟩ := b; rw [c.one_owner a b (t'.trans t.symm)]
theorem Goes.cons {r} (a : Goes l k x r) (c : Calm (e :: l)) : Goes (e :: l) k x r := by
  rcases r with _ | h
  · refine ⟨List.mem_cons_of_mem _ a.1, fun h ⟨y, t, e', m, z⟩ => ?_⟩
    rcases List.mem_cons.1 m with rfl | m
    · exact c.head (.guess (.inr ⟨h, k, y, x, z, t.symm, a.1⟩))
    · exact a.2 h ⟨y, t, e', m, z⟩
  · obtain ⟨y, t, e', m, z⟩ := a; exact ⟨y, t, e', List.mem_cons_of_mem _ m, z⟩
theorem Goes.append {r} (a : Goes l k x r) (c : Calm (l' ++ l)) : Goes (l' ++ l) k x r := by
  induction l' with
  | nil => exact a
  | cons e n ih => exact (ih c.tail).cons c
end Graupel.Reshare.Moves
