import Graupel.Adaptive.Whole.Proof.MemoryGrows
import Graupel.Moves.Proof.Memory
/-! # Across resharing: what the rules' memory keeps -/
noncomputable section
namespace Graupel.Reshare.Moves.Wide
export Graupel.Falls.Wide (opened_up)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Falls Graupel.Proof
variable {E : Evaluator} {L : Line} {P : Setting E}

namespace Memory
variable (m : Memory E L)
@[simp] theorem booked_self (c f) : m.booked c f c = f (m.book c) := update_self ..
theorem booked_of_ne {c r} (h : r ≠ c) (f) : m.booked c f r = m.book r := update_of_ne h ..
theorem booked_apply (c f r) : m.booked c f r = if r = c then f (m.book c) else m.book r := update_apply ..
/-- A property of the records holds after one record has changed. -/
theorem booked_all {c f} {p : L.Place → Book (Input E L) → Prop} (new : p c (f (m.book c))) (old : ∀ r ≠ c, p r (m.book r)) (r) :
    p r (m.booked c f r) := by
  by_cases e : r = c
  · rw [e, booked_self]; exact new
  · rw [booked_of_ne _ e]; exact old r e
theorem booked_marked {c f} (h : (f (m.book c)).marked = (m.book c).marked) (r) : (m.booked c f r).marked = (m.book r).marked :=
  m.booked_all (p := fun r b => b.marked = (m.book r).marked) h (fun _ _ => rfl) r
theorem booked_grows {c f} (h : (m.book c).Grows (f (m.book c))) (r) : (m.book r).Grows (m.booked c f r) :=
  m.booked_all (p := fun r b => (m.book r).Grows b) h (fun _ _ => .refl _) r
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
theorem reads_eq (j B a) : ∃ v : Bool, ((m.book B.t.c).bad → v) ∧ m.reads P j B a = m.booked B.t.c fun b => { b with bad := v } := by
  obtain ⟨v, h, e⟩ := Book.edges (name := Input.name P) (set := Input.set)
    (fun k => ((Masked.w, (⟨Fixed.rid P B, a, 0⟩ : Context)), min j k, max j k)) (B.t.signers.erase j).sort (m.book B.t.c)
  exact ⟨v, h, congrArg (update m.book B.t.c) e⟩
theorem reads_marked (j B a r) : (m.reads P j B a r).marked = (m.book r).marked := by
  obtain ⟨v, -, e⟩ := m.reads_eq (P := P) j B a; rw [e]; exact m.booked_marked rfl r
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
structure Try.Grows (y y' : Try E L) : Prop where
  (fixed : ∀ v ∈ y.fixed, v ∈ y'.fixed) (asked : ∀ v ∈ y.asked, v ∈ y'.asked) (sent : y.sent → y'.sent)
  (steered : ∀ v ∈ y.steered, v ∈ y'.steered) (told : y.told → y'.told) (closed : ∀ v ∈ y.closed, v ∈ y'.closed)
theorem Try.Grows.refl (y : Try E L) : y.Grows y := ⟨fun _ => id, fun _ => id, id, fun _ => id, id, fun _ => id⟩
/-- The memory keeps what it holds. -/
structure Grows (m m' : Memory E L) : Prop where
  slot : ∀ j s, ∀ y ∈ m.slot j s, ∃ y' ∈ m'.slot j s, y'.t = y.t ∧ y'.no = y.no ∧ y'.c = y.c ∧ (∀ l ∈ y.l, l ∈ y'.l) ∧ ∀ B ∈ y.B, B ∈ y'.B
  (bound : ∀ j B, ∀ s ∈ m.bound j B, s ∈ m'.bound j B) (tries : ∀ j B a, (m.tries j B a).Grows (m'.tries j B a))
  (settled : ∀ B a, ∀ H ∈ m.settled B a, H ∈ m'.settled B a) (opened : ∀ h, m.opened h → m'.opened h)
  (book : ∀ c, (m.book c).Grows (m'.book c)) (tasks : m.tasks ⊆ m'.tasks) (listed : m.listed ⊆ m'.listed) (mus : m.mus ⊆ m'.mus)
  (freed : m.freed ⊆ m'.freed) (bad : m.bad → m'.bad) (next : m.next ≤ m'.next) (held : ∀ i, ∀ v ∈ m.held i, v ∈ m'.held i)
namespace Grows
variable {m m' : Memory E L} (g : Grows m m')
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
theorem Grows.refl (m : Memory E L) : Grows m m :=
  ⟨fun _ _ y h => ⟨y, h, rfl, rfl, rfl, fun _ => id, fun _ => id⟩, fun _ _ _ => id, fun _ _ _ => .refl _, fun _ _ _ => id, fun _ => id,
    fun _ => .refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, List.Subset.refl _, id, le_rfl, fun _ _ => id⟩
theorem grows_put {m : Memory E L} {j B a y} (h : (m.tries j B a).Grows y) (k B' a') :
    (m.tries k B' a').Grows ((m.put j B a y).tries k B' a') := by
  rw [Memory.put_tries]; split_ifs with e
  · obtain ⟨rfl, rfl, rfl⟩ := e; exact h
  · exact .refl _
theorem grows_slot {m : Memory E L} {j s y y'} (e : m.slot j s = some y) (h : y'.t = y.t ∧ y'.no = y.no ∧ y'.c = y.c ∧
    (∀ l ∈ y.l, l ∈ y'.l) ∧ ∀ B ∈ y.B, B ∈ y'.B) (k s') : ∀ z ∈ m.slot k s', ∃ z' ∈ (m.setSlot j s y').slot k s',
    z'.t = z.t ∧ z'.no = z.no ∧ z'.c = z.c ∧ (∀ l ∈ z.l, l ∈ z'.l) ∧ ∀ B ∈ z.B, B ∈ z'.B := fun z hz => by
  rw [Memory.setSlot_slot]; split_ifs with c
  · obtain ⟨rfl, rfl⟩ := c; obtain rfl : y = z := Option.some.inj (e.symm.trans hz); exact ⟨y', rfl, h⟩
  · exact (Grows.refl m).slot _ _ z hz
/-- A step keeps what the memory holds. The premise says that an input on w is in use only once w is fixed. -/
theorem Step.grows {m m' : Memory E L} (s : Step P m m') (fresh : ∀ c B a, .w B a ∈ (m.book c).seen → (m.settled B a).isSome) :
    Grows m m' := by
  have r := Grows.refl m
  cases s with
  | same => exact r
  | edge c n i k => exact { r with book := (by dsimp only; refine m.booked_grows ?_; exact { r.book c with bad := fun h => by simp [Book.edge, h] }) }
  | give c n i k =>
    refine { r with book := ?_, bad := fun h => by simp [h] }
    dsimp only; refine m.booked_grows ?_; exact { r.book c with bad := fun h => by simp [Book.edge, h] }
  | look => exact { r with bad := fun h => by simp [h] }
  | hold f h => exact { r with held := h }
  | coin c _ _ e =>
    refine { r with slot := fun k s' z hz => ?_, tasks := List.subset_cons_self .., bad := fun h => by simp [h], next := by dsimp only; omega }
    refine ⟨z, ?_, rfl, rfl, rfl, fun _ => id, fun _ => id⟩
    show (m.setSlot ..).slot k s' = _
    rw [Memory.setSlot_slot, if_neg]; exacts [hz, fun ⟨a, b⟩ => by subst a b; simp [e] at hz]
  | reveal o e _ _ l =>
    exact { r with slot := grows_slot e ⟨rfl, rfl, rfl, by simp [l], fun _ => id⟩, opened := fun _ => opened_up, listed := List.subset_cons_self .. }
  | toss coin blocks e => exact { r with slot := grows_slot e ⟨rfl, rfl, rfl, fun _ => id, by simp⟩ }
  | @bind j s B _ _ _ n =>
    refine { r with bound := fun k B' s' h => ?_, bad := fun h => by simp [h] }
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
    refine { r with
      settled := fun B a' H h => ?_, book := (by dsimp only; refine m.booked_grows ?_; exact Book.grows_all _ _ fun c => by simpa [n] using fresh _ _ _ c)
      mus := List.subset_cons_self .. }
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
    · obtain ⟨v, h, e⟩ := m.reads_eq (P := P) j B a; rw [e]; exact m.booked_grows { r.book _ with bad := h }
  | emit =>
    refine { r with tries := fun k B a => ?_ }
    rw [Memory.many_tries]; split_ifs
    exacts [{ Try.Grows.refl _ with sent := fun _ => rfl }, .refl _]
  | fetch => exact { r with }
  | steer _ o p _ _ _ _ n => exact { r with tries := grows_put { Try.Grows.refl _ with steered := by simp [n] } }
  | tell =>
    exact { r with tries := grows_put { Try.Grows.refl _ with told := fun _ => rfl }, book := (by dsimp only; refine m.booked_grows ?_; exact Book.grows_send ..) }
  | close f _ _ _ _ n l =>
    exact { r with
      tries := grows_put { Try.Grows.refl _ with closed := by simp [n] }
      book := (by dsimp only; refine m.booked_grows ?_; exact (Book.grows_send ..).trans (Book.grows_send ..)), freed := l }
  | mark => exact { r with book := (by dsimp only; refine m.booked_grows ?_; exact { r.book _ with marked := subset_insert .. }) }
  | sync f _ _ _ _ l => exact { r with book := (by dsimp only; refine m.booked_grows ?_; exact Book.grows_drop ..), freed := l }
  | finish => exact { r with }
end Graupel.Reshare.Moves.Wide
