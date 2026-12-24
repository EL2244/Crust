import Graupel.Adaptive.Whole.Proof.Memory
/-! # What the rules' memory keeps -/
noncomputable section
namespace Graupel.Falls
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof

/-! ## The record on pads -/
namespace Book
variable {X M : Type} {name : X → M} {set : X → Finset Party} (b : Book X) (x : X) (j : Party)
@[simp] theorem touch_marked : (b.touch name set x).marked = b.marked := by unfold touch; split_ifs <;> rfl
@[simp] theorem touch_sent : (b.touch name set x).sent = b.sent := by unfold touch; split_ifs <;> rfl
theorem touch_seen (y) : y ∈ (b.touch name set x).seen ↔ y = x ∨ y ∈ b.seen := by
  unfold touch; split_ifs with h
  exacts [⟨.inr, fun e => e.elim (· ▸ h) id⟩, List.mem_cons]
theorem touch_out (y) : (b.touch name set x).out y = if y = x ∧ x ∉ b.seen then b.marked ∩ set x else b.out y := by
  unfold touch; by_cases h : x ∈ b.seen <;> by_cases e : y = x <;> simp [h, e]
theorem touch_bad : (b.touch name set x).bad ↔ b.bad ∨ x ∉ b.seen ∧ ∃ y ∈ b.seen, name y = name x := by
  unfold touch; split_ifs with h <;> simp [h]
theorem touch_of_mem {b : Book X} {x} (h : x ∈ b.seen) : b.touch name set x = b := if_pos h
@[simp] theorem send_marked : (b.send name set x j).marked = b.marked := touch_marked ..
theorem send_seen (y) : y ∈ (b.send name set x j).seen ↔ y = x ∨ y ∈ b.seen := touch_seen ..
theorem send_out : (b.send name set x j).out = (b.touch name set x).out := rfl
theorem send_sent (y) : (b.send name set x j).sent y = if y = x then insert j (b.sent x) else b.sent y := by
  simp only [send, touch_sent, update_apply]
theorem send_bad {b : Book X} {x j} (h : ¬ (b.send name set x j).bad) : ¬ (b.touch name set x).bad ∧ j ∈ set x ∧ j ∉ b.marked ∧
    j ∉ b.sent x ∧ b.marked ∩ set x ⊆ (b.touch name set x).out x := by simpa [send, not_or] using h
@[simp] theorem all_marked : (b.all name set x).marked = b.marked := touch_marked ..
theorem all_seen (y) : y ∈ (b.all name set x).seen ↔ y = x ∨ y ∈ b.seen := touch_seen ..
theorem all_out : (b.all name set x).out = (b.touch name set x).out := rfl
theorem all_sent (y) : (b.all name set x).sent y = if y = x then (b.touch name set x).honest set x else b.sent y := by
  simp only [all, touch_sent, update_apply]
theorem all_bad {b : Book X} {x} (h : ¬ (b.all name set x).bad) : ¬ (b.touch name set x).bad := by
  simp only [all, Bool.or_eq_true, not_or] at h; exact h.1
theorem drop_out (y) : (b.drop set x j).out y = if y = x then insert j (b.out x) else b.out y := by simp only [drop, update_apply]
/-- Reads of single pads change the flag alone. -/
theorem edges (f : Party → M × Party × Party) : ∀ (l : List Party) (b : Book X), ∃ v : Bool, (b.bad → v) ∧
    l.foldl (fun b k => b.edge name set (f k).1 (f k).2.1 (f k).2.2) b = { b with bad := v }
  | [], b => ⟨b.bad, id, rfl⟩
  | k :: l, b => let ⟨v, h, e⟩ := edges f l (b.edge name set (f k).1 (f k).2.1 (f k).2.2)
    ⟨v, fun q => h (by simp [edge, q]), e⟩
/-- The record grows. -/
structure Grows (b b' : Book X) : Prop where
  (marked : b.marked ⊆ b'.marked) (seen : b.seen ⊆ b'.seen) (sent : ∀ x ∈ b.seen, b.sent x ⊆ b'.sent x)
  (out : ∀ x ∈ b.seen, b.out x ⊆ b'.out x) (bad : b.bad → b'.bad)
theorem Grows.refl : Grows b b := ⟨Subset.rfl, List.Subset.refl _, fun _ _ => Subset.rfl, fun _ _ => Subset.rfl, id⟩
theorem Grows.trans {b b' b'' : Book X} (h : Grows b b') (h' : Grows b' b'') : Grows b b'' :=
  ⟨h.1.trans h'.1, List.Subset.trans h.2 h'.2, fun x m => (h.3 x m).trans (h'.3 x (h.2 m)), fun x m => (h.4 x m).trans (h'.4 x (h.2 m)), h'.5 ∘ h.5⟩
theorem grows_touch : Grows b (b.touch name set x) :=
  ⟨by simp, fun y m => (touch_seen ..).2 (.inr m), by simp, fun y m => by
    rw [touch_out, if_neg fun c => c.2 (c.1 ▸ m)], fun h => (touch_bad ..).2 (.inl h)⟩
theorem grows_send : Grows b (b.send name set x j) := (grows_touch b x).trans
  ⟨Subset.rfl, List.Subset.refl _, fun y _ => by
    rw [send_sent, touch_sent]; split_ifs with e; exacts [e ▸ subset_insert .., Subset.rfl], fun _ _ => Subset.rfl,
    fun h => by simp [send, h]⟩
theorem grows_all (h : x ∉ b.seen) : Grows b (b.all name set x) :=
  ⟨by simp, fun y m => (all_seen ..).2 (.inr m), fun y m => by rw [all_sent, if_neg fun c : y = x => h (c ▸ m)],
    (grows_touch b x).out, fun q => by simp [all, (grows_touch (name := name) (set := set) b x).bad q]⟩
theorem grows_drop : Grows b (b.drop set x j) :=
  ⟨Subset.rfl, List.Subset.refl _, fun _ _ => Subset.rfl, fun y _ => by
    rw [drop_out]; split_ifs with e; exacts [e ▸ subset_insert .., Subset.rfl], fun h => by simp [drop, h]⟩
end Book

namespace Wide
variable {E : Evaluator} {P : Setting E}
namespace Memory
variable (m : Memory E)
theorem put_tries (j B a y k B' a') : (m.put j B a y).tries k B' a' = if k = j ∧ B' = B ∧ a' = a then y else m.tries k B' a' := by
  simp only [put]
  by_cases h : k = j <;> by_cases h' : B' = B <;> by_cases h'' : a' = a <;> simp [h, h', h'']
theorem many_tries (j B I f k B' a) : (m.many j B I f).tries k B' a =
    if k = j ∧ B' = B ∧ a ∈ I then f (m.tries k B' a) else m.tries k B' a := by
  simp only [many]
  by_cases h : k = j <;> by_cases h' : B' = B <;> by_cases h'' : a ∈ I <;> simp [h, h', h'']
theorem setSlot_slot (j s y k s') : (m.setSlot j s y).slot k s' = if k = j ∧ s' = s then some y else m.slot k s' := by
  simp only [setSlot]
  by_cases h : k = j <;> by_cases h' : s' = s <;> simp [h, h']
theorem reads_eq (j B a) : ∃ v : Bool, (m.book.bad → v) ∧ m.reads P j B a = { m.book with bad := v } :=
  Book.edges (fun k => ((Masked.w, (⟨Fixed.rid P B, a, 0⟩ : Context)), min j k, max j k)) ..
variable {m}
theorem at'_eq {j B a u} : m.at' j B a = some u ↔ ∃ s y f h, m.bound j B = some s ∧ m.slot j s = some y ∧
    (m.tries j B a).fixed = some f ∧ handle (some a.position) (y.no + a / 7) = some h ∧ u = (⟨j, s, B, a, f.1⟩, h, f.2) := by
  simp only [at', Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  exact ⟨fun ⟨s, a, y, b, f, c, h, d, e⟩ => ⟨s, y, f, h, a, b, c, d, e.symm⟩, fun ⟨s, y, f, h, a, b, c, d, e⟩ => ⟨s, a, y, b, f, c, h, d, e.symm⟩⟩
theorem live_eq {j B a y} : m.live j B a = some y ↔ ∃ u w o p, m.at' j B a = some u ∧ (m.tries j B a).asked = some w ∧
    (m.tries j B a).steered = some (o, some p) ∧ y = ⟨u.1, w.1, o, p⟩ := by
  simp only [live, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq]
  exact ⟨fun ⟨u, a, w, b, ⟨o, _⟩, c, p, d, e⟩ => ⟨u, w, o, p, a, b, d ▸ c, e.symm⟩, fun ⟨u, w, o, p, a, b, c, e⟩ => ⟨u, a, w, b, _, c, p, rfl, e.symm⟩⟩
end Memory
/-- A record of an attempt keeps what it holds. -/
structure Try.Grows (y y' : Try E) : Prop where
  (fixed : ∀ v ∈ y.fixed, v ∈ y'.fixed) (asked : ∀ v ∈ y.asked, v ∈ y'.asked) (sent : y.sent → y'.sent)
  (steered : ∀ v ∈ y.steered, v ∈ y'.steered) (told : y.told → y'.told) (closed : ∀ v ∈ y.closed, v ∈ y'.closed)
theorem Try.Grows.refl (y : Try E) : y.Grows y := ⟨fun _ => id, fun _ => id, id, fun _ => id, id, fun _ => id⟩
/-- The memory keeps what it holds. -/
structure Grows (m m' : Memory E) : Prop where
  slot : ∀ j s, ∀ y ∈ m.slot j s, ∃ y' ∈ m'.slot j s, y'.t = y.t ∧ y'.no = y.no ∧ y'.c = y.c ∧ (∀ L ∈ y.L, L ∈ y'.L) ∧ ∀ B ∈ y.B, B ∈ y'.B
  (bound : ∀ j B, ∀ s ∈ m.bound j B, s ∈ m'.bound j B) (tries : ∀ j B a, (m.tries j B a).Grows (m'.tries j B a))
  (settled : ∀ B a, ∀ H ∈ m.settled B a, H ∈ m'.settled B a) (opened : ∀ h, m.opened h → m'.opened h)
  (book : m.book.Grows m'.book) (tasks : m.tasks ⊆ m'.tasks) (listed : m.listed ⊆ m'.listed) (mus : m.mus ⊆ m'.mus)
  (freed : m.freed ⊆ m'.freed) (bad : m.bad → m'.bad) (next : m.next ≤ m'.next)
namespace Grows
variable {m m' : Memory E} (g : Grows m m')
include g
theorem at' {j B a u} (h : m.at' j B a = some u) : m'.at' j B a = some u := by
  obtain ⟨s, y, f, k, e1, e2, e3, e4, rfl⟩ := Memory.at'_eq.1 h
  obtain ⟨y', e, -, n, -⟩ := g.slot _ _ y e2
  exact Memory.at'_eq.2 ⟨s, y', f, k, g.bound _ _ s e1, e, (g.tries ..).fixed f e3, n ▸ e4, rfl⟩
theorem live {j B a y} (h : m.live j B a = some y) : m'.live j B a = some y := by
  obtain ⟨u, w, o, p, e1, e2, e3, rfl⟩ := Memory.live_eq.1 h
  exact Memory.live_eq.2 ⟨u, w, o, p, g.at' e1, (g.tries ..).asked w e2, (g.tries ..).steered _ e3, rfl⟩
theorem input {j B a k x} (h : m.input P j B a k = some x) : m'.input P j B a k = some x := by
  cases k <;> simp only [Memory.input, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.map_eq_some_iff] at h ⊢
  · exact h
  · exact h.imp fun y h => ⟨g.live h.1, h.2⟩
  all_goals exact h.imp fun y h => ⟨g.live h.1, h.2.imp fun v h => ⟨(g.tries ..).closed v h.1, h.2⟩⟩
end Grows
theorem Grows.refl (m : Memory E) : Grows m m :=
  ⟨fun _ _ y h => ⟨y, h, rfl, rfl, rfl, fun _ => id, fun _ => id⟩, fun _ _ _ => id, fun _ _ _ => .refl _, fun _ _ _ => id, fun _ => id,
    .refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, id, le_rfl⟩
theorem grows_put {m : Memory E} {j B a y} (h : (m.tries j B a).Grows y) (k B' a') :
    (m.tries k B' a').Grows ((m.put j B a y).tries k B' a') := by
  rw [Memory.put_tries]; split_ifs with e
  · obtain ⟨rfl, rfl, rfl⟩ := e; exact h
  · exact .refl _
theorem grows_slot {m : Memory E} {j s y y'} (e : m.slot j s = some y) (h : y'.t = y.t ∧ y'.no = y.no ∧ y'.c = y.c ∧
    (∀ L ∈ y.L, L ∈ y'.L) ∧ ∀ B ∈ y.B, B ∈ y'.B) (k s') : ∀ z ∈ m.slot k s', ∃ z' ∈ (m.setSlot j s y').slot k s',
    z'.t = z.t ∧ z'.no = z.no ∧ z'.c = z.c ∧ (∀ L ∈ z.L, L ∈ z'.L) ∧ ∀ B ∈ z.B, B ∈ z'.B := fun z hz => by
  rw [Memory.setSlot_slot]; split_ifs with c
  · obtain ⟨rfl, rfl⟩ := c; obtain rfl : y = z := Option.some.inj (e.symm.trans hz); exact ⟨y', rfl, h⟩
  · exact (Grows.refl m).slot _ _ z hz
theorem opened_up {f : Handle → Bool} {h h'} (o : f h') : update f h true h' := by rw [update_apply]; split_ifs; exacts [rfl, o]
/-- A step keeps what the memory holds. The premise says that an input on w is in use only once w is fixed. -/
theorem Step.grows {m m' : Memory E} (s : Step P m m') (fresh : ∀ B a, .w B a ∈ m.book.seen → (m.settled B a).isSome) : Grows m m' := by
  have r := Grows.refl m
  cases s with
  | same => exact r
  | edge n i k => exact { r with book := { r.book with bad := fun h => by simp [Book.edge, h] } }
  | coin c _ _ e =>
    refine { r with slot := fun k s' z hz => ?_, tasks := List.subset_cons_self .., bad := fun h => by simp [h], next := by dsimp only; omega }
    refine ⟨z, ?_, rfl, rfl, rfl, fun _ => id, fun _ => id⟩
    show (m.setSlot ..).slot k s' = _
    rw [Memory.setSlot_slot, if_neg]; exacts [hz, fun ⟨a, b⟩ => by subst a b; simp [e] at hz]
  | reveal o e _ _ l =>
    exact { r with slot := grows_slot e ⟨rfl, rfl, rfl, by simp [l], fun _ => id⟩, opened := fun _ => opened_up, listed := List.subset_cons_self .. }
  | toss coin blocks e => exact { r with slot := grows_slot e ⟨rfl, rfl, rfl, fun _ => id, by simp⟩ }
  | @bind j s B _ _ _ n =>
    refine { r with bound := fun k B' s' h => ?_ }
    by_cases c : k = j ∧ B' = B
    · obtain ⟨rfl, rfl⟩ := c; exact absurd rfl (n _ (Option.isSome_of_mem h))
    · by_cases c' : k = j
      · subst c'; simpa [update_of_ne fun e => c ⟨rfl, e⟩] using h
      · simpa [update_of_ne c'] using h
  | fix c _ _ _ _ _ n => exact { r with tries := grows_put { Try.Grows.refl _ with fixed := by simp [n] } }
  | ask msg μ _ _ n =>
    refine { r with tries := fun k B a => ?_ }
    rw [Memory.many_tries]; split_ifs with e
    · obtain ⟨rfl, rfl, e⟩ := e; exact { Try.Grows.refl _ with asked := by simp [(n a e).1] }
    · exact .refl _
  | @settle W a _ n =>
    refine { r with settled := fun B a' H h => ?_, book := Book.grows_all _ _ fun c => by simpa [n] using fresh _ _ c, mus := List.subset_cons_self .. }
    by_cases c : B = W.toFixed
    · subst c
      by_cases c' : a' = a
      · subst c'; simp [n] at h
      · simpa [update_of_ne c'] using h
    · simpa [update_of_ne c] using h
  | bare => exact { r with opened := fun _ => opened_up }
  | @«unseal» j B a =>
    refine { r with opened := fun _ => opened_up, book := ?_ }
    dsimp only; split_ifs
    · exact r.book
    · obtain ⟨v, h, e⟩ := m.reads_eq (P := P) j B a; rw [e]; exact { r.book with bad := h }
  | emit =>
    refine { r with tries := fun k B a => ?_ }
    rw [Memory.many_tries]; split_ifs
    exacts [{ Try.Grows.refl _ with sent := fun _ => rfl }, .refl _]
  | fetch => exact { r with }
  | steer _ o p _ _ _ _ n => exact { r with tries := grows_put { Try.Grows.refl _ with steered := by simp [n] } }
  | tell => exact { r with tries := grows_put { Try.Grows.refl _ with told := fun _ => rfl }, book := Book.grows_send .. }
  | close f _ _ _ _ n l =>
    exact { r with
      tries := grows_put { Try.Grows.refl _ with closed := by simp [n] }, book := (Book.grows_send ..).trans (Book.grows_send ..), freed := l }
  | mark => exact { r with book := { r.book with marked := subset_insert .. } }
  | sync f _ _ _ _ l => exact { r with book := Book.grows_drop .., freed := l }
  | finish => exact { r with }
end Wide
end Graupel.Falls
