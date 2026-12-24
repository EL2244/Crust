import Coordinator.CAns
/-! The shape of the states of the coordinator in a dispute. -/
namespace Threshold.Moulin.Out.C
open E2E hiding Head PartySlot
open MM hiding upd
open E2E.RO Fields Spec Classical DisputeCoord
variable {o : Ops} {c : Case} {D : DisputeCoord} {l : Nat} {a : Bytes}

theorem of_dec {p : Prop} {_ : Decidable p} (h : decide p = true) : p := of_decide_eq_true h
theorem upd_at {α : Type} (g : Nat → α) (a : Nat) (b : α) : upd g a b a = b := if_pos rfl
theorem upd_off {α : Type} (g : Nat → α) {a x : Nat} (b : α) (h : x ≠ a) : upd g a b x = g x := if_neg h
theorem upd_on {g : Nat → Bool} {a x : Nat} (h : upd g a false x = true) : x ≠ a ∧ g x = true := by
  by_cases e : x = a
  · rw [e, upd_at] at h; cases h
  · exact ⟨e, by rwa [upd_off _ _ e] at h⟩
theorem upd_or {g : Nat → Bool} {a x : Nat} : upd g a true x = true ↔ x = a ∨ g x = true := by
  by_cases e : x = a
  · rw [e, upd_at]; exact iff_of_true rfl (.inl rfl)
  · rw [upd_off _ _ e]; exact ⟨.inr, fun z => z.resolve_left e⟩
/-- The notes b and the digest dg of the claim or row a. -/
def Made (o : Ops) (c : Case) (a b : Bytes) (dg : Y) : Prop := let g := c.N - 1
  (∃ st, c.st = some st ∧ a.length = 32 * g ∧ b = a ∧ dg = pubH o (.claim st)) ∨
  c.st = none ∧ a.length = 96 * g ∧ b = a.drop (64 * g) ∧ dg = pubH o (.rowd c.name (pl c.i) (tab g fun v => cut a (64 * v) 64))
def Yes (c : Case) (l : Nat) (a : Bytes) : Prop := a.head? = some 1 ∧ a.length = if aim c l = l then 1 else 33
def Bad (c : Case) (D : DisputeCoord) (l : Nat) (a : Bytes) : Prop :=
  if D.step = 1 then a.length ≠ (if c.st = none then 96 else 32) * (c.N - 1) else if D.step = 2 then a ≠ [0] ∧ ¬ Yes c l a else a.length ≠ 64
def Fits (o : Ops) (k : Bytes) (st : Claim) : Prop := Printed o k st ∧ Agrees o k st
theorem take_cases {P : DisputeCoord → Prop} (shut : D.opn l = false → P D) (k : D.opn l = true → ∀ B, B = { D with opn := upd D.opn l false } →
    ((a = [] ∨ D.step ≠ 1 ∧ D.step ≠ 2 ∧ ∀ st, c.st = some st → ¬ Fits o a st) → P B) ∧
    (a ≠ [] → Bad c D l a → P { B with named := upd D.named l true }) ∧
    (D.step = 1 → a ≠ [] → ∀ b dg, Made o c a b dg → P { B with notes := some b, dg := dg }) ∧
    (D.step = 2 → a = [0] → P { B with said := upd D.said l 1 }) ∧
    (D.step = 2 → Yes c l a → P { B with said := upd D.said l 2, pass := if aim c l = l then D.pass else upd D.pass l a.tail }) ∧
    (D.step ≠ 1 → D.step ≠ 2 → ∀ st, c.st = some st → Fits o a st → P { B with named := upd D.named c.i true, key := a })) : P (D.take o c l a) := by
  unfold DisputeCoord.take
  dsimp only
  split
  · next h => exact shut (Bool.eq_false_iff.2 h)
  next h =>
  obtain ⟨k0, k1, k2, k3, k4, k5⟩ := k (Classical.not_not.1 h) _ rfl
  split
  · next e => exact k0 (.inl e)
  next ne =>
  split
  · next s =>
    split
    · next st e =>
      split
      · next n => exact k2 s ne _ _ (.inl ⟨st, e, n, rfl, rfl⟩)
      · next n => exact k1 ne (by rw [Bad, if_pos s, if_neg (by rw [e]; nofun)]; exact n)
    · next e =>
      split
      · next n => exact k2 s ne _ _ (.inr ⟨e, n, rfl, rfl⟩)
      · next n => exact k1 ne (by rw [Bad, if_pos s, if_pos e]; exact n)
  next s1 =>
  by_cases s : D.step = 2
  · rw [if_pos s]
    by_cases z : a = [0]
    · rw [if_pos z]; exact k3 s z
    by_cases y : Yes c l a
    · rw [if_neg z, if_pos (by exact y)]; exact k4 s y
    · rw [if_neg z, if_neg (by exact y)]; exact k1 ne (by rw [Bad, if_neg s1, if_pos s]; exact ⟨z, y⟩)
  rw [if_neg s]
  split
  · next n => exact k1 ne (by rw [Bad, if_neg s1, if_neg s]; exact n)
  split
  · next y => exact y.elim fun st y => k5 s1 s st y.1 y.2
  · next y => exact k0 (.inr ⟨s1, s, fun st e f => y ⟨st, e, f⟩⟩)
theorem two_three {n : Nat} (a : n ≤ 4) (b : n ≠ 0) (c : n ≠ 1) (d : n ≠ 4) : n = 2 ∨ n = 3 := by omega
theorem next_cases {P : DisputeCoord → Prop} {late : Bool} (h4 : D.step ≤ 4) (k0 : D.step = 0 → P (ask D 1 (· = c.i))) (wait : D.step = 4 ∨ D.step ≠ 0 ∧ late = false → P D)
    (k : (late = true ∨ ∀ l, l < c.N → D.opn l = false) → ∀ B, B = ask D 4 (fun _ => False) → let j := aim c c.i
      (D.step = 1 → D.notes ≠ none → P (ask D 2 fun l => l < c.N ∧ l ≠ c.i)) ∧
      (D.step = 2 → count c D 1 ≤ c.f → c.st ≠ none → D.opn j = false → P (ask D 3 (· = j))) ∧
      (D.step = 2 → c.f < count c D 1 → P { B with named := upd D.named c.i true }) ∧
      (D.step = 1 ∧ D.notes = none ∨ (D.step = 2 ∧ count c D 1 ≤ c.f ∨ D.step = 3) ∧ (c.st = none ∨ D.named c.i ∨ D.named j) → P B) ∧
      (D.step = 2 ∧ count c D 1 ≤ c.f ∧ D.opn j = true ∨ D.step = 3 → c.st ≠ none → D.named c.i = false →
        P { B with late := fun l => decide (l = j ∨ l = c.i ∧ D.said j ≠ 2 ∧ count c D 2 < 2 * c.f) })) : P (D.next c late) := by
  unfold DisputeCoord.next
  dsimp only
  split
  · next e => exact k0 e
  next s0 =>
  split
  · next e => exact wait (e.imp_right fun z => ⟨s0, Bool.eq_false_iff.2 z.1⟩)
  next e =>
  have s4 : D.step ≠ 4 := fun z => e (.inl z)
  obtain ⟨k1, k2, k3, k4, k5⟩ := k (Classical.or_iff_not_imp_left.2 fun z l a => Bool.eq_false_iff.2 fun b => e (.inr ⟨z, l, a, b⟩)) _ rfl
  split
  · next s =>
    split
    · next n => exact k4 (.inl ⟨s, n⟩)
    · next n => exact k1 s n
  next s1 =>
  split
  · next z => exact k3 z.1 z.2
  next z =>
  split
  · next y => exact k2 y.1 (Nat.le_of_not_lt fun b => z ⟨y.1, b⟩) y.2.1 (Bool.eq_false_iff.2 y.2.2)
  next y =>
  split
  · next u => exact k4 (.inr ⟨(two_three h4 s0 s1 s4).imp_left fun s => ⟨s, Nat.le_of_not_lt fun b => z ⟨s, b⟩⟩, u⟩)
  next u =>
  exact k5 ((two_three h4 s0 s1 s4).imp_left fun s => ⟨s, Nat.le_of_not_lt fun b => z ⟨s, b⟩,
    Classical.byContradiction fun v => y ⟨s, fun n => u (.inl n), v⟩⟩) (fun n => u (.inl n)) (Bool.eq_false_iff.2 fun n => u (.inr (.inl n)))

structure Form (o : Ops) (c : Case) (D : DisputeCoord) : Prop where
  calls : ∀ l, D.opn l = true → (D.step = 1 ∧ l = c.i ∧ D.notes = none) ∨ (D.step = 2 ∧ l < c.N ∧ l ≠ c.i) ∨ (D.step = 3 ∧ l = aim c c.i)
  early : (D.step ≤ 1 → ∀ l, D.said l = 0) ∧ (D.step = 0 → D.notes = none) ∧ (D.step ≠ 4 → ∀ l, D.late l = false) ∧ D.step ≤ 4
  notes : (D.step = 2 ∨ D.step = 3 → D.notes ≠ none) ∧ ∀ b, D.notes = some b → b.length = 32 * (c.N - 1) ∧ ∀ st, c.st = some st → D.dg = pubH o (.claim st)
  pass : ∀ l, (D.pass l).length = 32
  said : D.said c.i = 0
  few : D.step = 3 → count c D 1 ≤ c.f ∧ c.st ≠ none
  fin : D.step = 4 → D.notes ≠ none → D.named c.i = true ∨ count c D 1 ≤ c.f ∧ (c.st ≠ none → D.named (aim c c.i) = true ∨ D.late (aim c c.i) = true)
theorem Form.init : Form o c {} :=
  ⟨nofun, ⟨fun _ _ => rfl, fun _ => rfl, fun _ _ => rfl, by decide⟩, ⟨nofun, nofun⟩, fun _ => List.length_replicate, rfl, nofun, nofun⟩
theorem Form.take (h : Form o c D) : Form o c (D.take o c l a) := by
  refine take_cases (fun _ => h) fun op B eB => ?_
  have s4 : D.step ≠ 4 := by have := h.calls l op; omega
  have cl : ∀ u, upd D.opn l false u = true → _ := fun u z => h.calls u (upd_on z).2
  have two : D.step = 2 → ∀ v, upd D.said l v c.i = 0 := fun s v => by
    rw [upd_off _ _ (by have := h.calls l op; omega)]; exact h.said
  subst eB
  refine ⟨fun _ => ⟨cl, h.early, h.notes, h.pass, h.said, h.few, (absurd · s4)⟩, fun _ _ => ⟨cl, h.early, h.notes, h.pass, h.said, h.few, (absurd · s4)⟩,
    fun s _ b dg m => ⟨fun u z => ?_, ⟨h.early.1, fun z => absurd (s.symm.trans z) (by decide), h.early.2.2⟩, ⟨fun _ => nofun, fun _ e => ?_⟩, h.pass,
      h.said, h.few, (absurd · s4)⟩,
    fun s _ => ⟨cl, ⟨fun z => absurd (s ▸ z) (by decide), h.early.2⟩, h.notes, h.pass, two s _, fun z => absurd (s.symm.trans z) (by decide), (absurd · s4)⟩,
    fun s y => ⟨cl, ⟨fun z => absurd (s ▸ z) (by decide), h.early.2⟩, h.notes, fun u => ?_, two s _, fun z => absurd (s.symm.trans z) (by decide),
      (absurd · s4)⟩,
    fun _ _ _ _ _ => ⟨cl, h.early, h.notes, h.pass, h.said, h.few, (absurd · s4)⟩⟩
  · have := cl u z; have := h.calls l op; have := (upd_on z).1; omega
  · cases e
    rcases m with ⟨st, e, n, rfl, rfl⟩ | ⟨e, n, rfl, rfl⟩
    · exact ⟨n, fun _ z => by cases e.symm.trans z; rfl⟩
    · exact ⟨by rw [List.length_drop, n]; omega, fun _ z => nomatch e.symm.trans z⟩
  · dsimp only
    split
    · exact h.pass u
    next n =>
    by_cases e : u = l
    · rw [e, upd_at, List.length_tail, y.2, if_neg n]
    · rw [upd_off _ _ e]; exact h.pass u
theorem Form.next (h : Form o c D) (late : Bool) : Form o c (D.next c late) := by
  have nl : ∀ {n}, n ≠ 4 → D.step = n → ∀ l, D.late l = false := fun z e => h.early.2.2.1 (e ▸ z)
  refine next_cases h.early.2.2.2 (fun s => ⟨fun _ z => .inl ⟨rfl, of_dec z, h.early.2.1 s⟩,
    ⟨fun _ => h.early.1 (by omega), nofun, fun _ => nl (by decide) s, Nat.le_of_ble_eq_true rfl⟩, ⟨nofun, h.notes.2⟩, h.pass, h.said, nofun, nofun⟩)
    (fun _ => h) fun _ B eB => ?_
  have e4 : ∀ Z : DisputeCoord, Z.step = 4 → (Z.step ≤ 1 → ∀ l, Z.said l = 0) ∧ (Z.step = 0 → Z.notes = none) ∧ (Z.step ≠ 4 → ∀ l, Z.late l = false) ∧ Z.step ≤ 4 :=
    fun Z e => ⟨by omega, by omega, (absurd e ·), by omega⟩
  subst eB
  exact ⟨fun s n => ⟨fun _ z => .inr (.inl ⟨rfl, of_dec z⟩), ⟨fun z => absurd z (Nat.not_le.2 (Nat.lt_succ_self 1)), nofun,
      fun _ => nl (by decide) s, Nat.le_of_ble_eq_true rfl⟩, ⟨fun _ => n, h.notes.2⟩, h.pass, h.said, nofun, nofun⟩,
    fun s f n _ => ⟨fun _ z => .inr (.inr ⟨rfl, of_dec z⟩), ⟨fun z => absurd z (Nat.not_le.2 (Nat.le_succ 2)), nofun,
      fun _ => nl (by decide) s, Nat.le_of_ble_eq_true rfl⟩, ⟨fun _ => h.notes.1 (.inl s), h.notes.2⟩, h.pass, h.said, fun _ => ⟨f, n⟩, nofun⟩,
    fun _ _ => ⟨fun _ z => (of_dec z).elim, e4 _ rfl, ⟨nofun, h.notes.2⟩, h.pass, h.said, nofun, fun _ _ => .inl (upd_at ..)⟩,
    fun z => ⟨fun _ z => (of_dec z).elim, e4 _ rfl, ⟨nofun, h.notes.2⟩, h.pass, h.said, nofun, fun _ m =>
      z.elim (absurd ·.2 m) fun z => Classical.or_iff_not_imp_left.2 fun v =>
        ⟨z.1.elim (·.2) fun s => (h.few s).1, fun n => .inl ((z.2.resolve_left n).resolve_left v)⟩⟩,
    fun z _ _ => ⟨fun _ z => (of_dec z).elim, e4 _ rfl, ⟨nofun, h.notes.2⟩, h.pass, h.said, nofun, fun _ _ =>
      .inr ⟨z.elim (·.2.1) fun s => (h.few s).1, fun _ => .inr (decide_eq_true (.inl rfl))⟩⟩⟩
theorem take_shut (h : D.opn l = false) : D.take o c l a = D := by unfold DisputeCoord.take; exact if_pos (Bool.eq_false_iff.1 h)
theorem take_keeps (h : Form o c D) : let Z := D.take o c l a; (∀ u, D.named u = true → Z.named u = true) ∧ (D.notes ≠ none → Z.notes = D.notes ∧ Z.dg = D.dg) ∧
    (D.step ≠ 2 → Z.pass = D.pass) ∧ Z.late = D.late ∧ Z.out = D.out ∧ Z.step = D.step ∧ ∀ u, Z.opn u = upd D.opn l false u := by
  refine take_cases (P := fun Z => (∀ u, D.named u = true → Z.named u = true) ∧ (D.notes ≠ none → Z.notes = D.notes ∧ Z.dg = D.dg) ∧
    (D.step ≠ 2 → Z.pass = D.pass) ∧ Z.late = D.late ∧ Z.out = D.out ∧ Z.step = D.step ∧ ∀ u, Z.opn u = upd D.opn l false u)
    (fun z => ⟨fun _ => id, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, rfl, rfl, rfl, fun u => ?_⟩) fun op B eB => ?_
  · by_cases e : u = l
    · rw [e, upd_at, z]
    · rw [upd_off _ _ e]
  subst eB
  exact ⟨fun _ => ⟨fun _ => id, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, rfl, rfl, rfl, fun _ => rfl⟩,
    fun _ _ => ⟨fun _ z => upd_or.2 (.inr z), fun _ => ⟨rfl, rfl⟩, fun _ => rfl, rfl, rfl, rfl, fun _ => rfl⟩,
    fun s _ _ _ _ => ⟨fun _ => id, fun n => ((h.calls l op).elim (n ·.2.2) fun z => by omega).elim, fun _ => rfl, rfl, rfl, rfl, fun _ => rfl⟩,
    fun _ _ => ⟨fun _ => id, fun _ => ⟨rfl, rfl⟩, fun _ => rfl, rfl, rfl, rfl, fun _ => rfl⟩,
    fun s _ => ⟨fun _ => id, fun _ => ⟨rfl, rfl⟩, (absurd s ·), rfl, rfl, rfl, fun _ => rfl⟩,
    fun _ _ _ _ _ => ⟨fun _ z => upd_or.2 (.inr z), fun _ => ⟨rfl, rfl⟩, fun _ => rfl, rfl, rfl, rfl, fun _ => rfl⟩⟩
theorem next_keeps (h : Form o c D) (late : Bool) : let Z := D.next c late; Z.notes = D.notes ∧ Z.dg = D.dg ∧
    (Z = D ∧ (D.step = 4 ∨ late = false) ∨ D.step < Z.step ∧ Z.out = Z.opn ∧ ∀ u, Z.opn u = true → D.opn u = false) := by
  refine next_cases (P := fun Z => Z.notes = D.notes ∧ Z.dg = D.dg ∧
    (Z = D ∧ (D.step = 4 ∨ late = false) ∨ D.step < Z.step ∧ Z.out = Z.opn ∧ ∀ u, Z.opn u = true → D.opn u = false)) h.early.2.2.2
    (fun s => ⟨rfl, rfl, .inr ⟨s ▸ Nat.zero_lt_one, rfl, fun u _ => Bool.eq_false_iff.2 fun z => by have := h.calls u z; omega⟩⟩)
    (fun z => ⟨rfl, rfl, .inl ⟨rfl, z.imp_right (·.2)⟩⟩) fun _ B eB => ?_
  subst eB
  have lt : ∀ {n}, D.step = n → n < 4 → D.step < 4 := fun e z => e ▸ z
  exact ⟨fun s n => ⟨rfl, rfl, .inr ⟨s ▸ Nat.lt_succ_self 1, rfl, fun u _ => Bool.eq_false_iff.2 fun z => (h.calls u z).elim (n ·.2.2) fun z => by omega⟩⟩,
    fun s _ _ z => ⟨rfl, rfl, .inr ⟨s ▸ Nat.lt_succ_self 2, rfl, fun u e => of_dec e ▸ z⟩⟩,
    fun s _ => ⟨rfl, rfl, .inr ⟨lt s (by decide), rfl, fun _ z => (of_dec z).elim⟩⟩,
    fun z => ⟨rfl, rfl, .inr ⟨z.elim (lt ·.1 (by decide)) fun z => z.1.elim (lt ·.1 (by decide)) (lt · (by decide)), rfl, fun _ z => (of_dec z).elim⟩⟩,
    fun z _ _ => ⟨rfl, rfl, .inr ⟨z.elim (lt ·.1 (by decide)) (lt · (by decide)), rfl, fun _ z => (of_dec z).elim⟩⟩⟩
end Threshold.Moulin.Out.C
