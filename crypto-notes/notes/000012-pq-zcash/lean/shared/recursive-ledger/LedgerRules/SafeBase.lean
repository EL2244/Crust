/-! Calls, the bad event, the finder and its locality. -/
namespace LedgerRules.Safe
variable {W : Type}

/-- a hash input: tag and words -/
abbrev Call (W : Type) := Nat × List W

/-- what the finder outputs: two inputs with one output (tags may differ), or a preimage of z -/
inductive Bad (W : Type) where
  | coll (a b : Call W) | pre (a : Call W)
  deriving Repr

def Bad.Valid (H : Nat → List W → W) (z : W) : Bad W → Prop
  | .coll a b => a ≠ b ∧ H a.1 a.2 = H b.1 b.2
  | .pre a => H a.1 a.2 = z

/-- no collision and no preimage of z among the calls D -/
structure NC (H : Nat → List W → W) (z : W) (D : List (Call W)) : Prop where
  inj : ∀ a ∈ D, ∀ b ∈ D, H a.1 a.2 = H b.1 b.2 → a = b
  nz : ∀ a ∈ D, H a.1 a.2 ≠ z

variable {H : Nat → List W → W} {z : W} {D D' : List (Call W)}
theorem NC.mono (h : NC H z D) (s : D' ⊆ D) : NC H z D' :=
  ⟨fun a ha b hb => h.inj a (s ha) b (s hb), fun a ha => h.nz a (s ha)⟩
theorem NC.args (h : NC H z D) {t t' xs ys} (a : (t, xs) ∈ D) (b : (t', ys) ∈ D) (e : H t xs = H t' ys) :
    t = t' ∧ xs = ys := by have := h.inj _ a _ b e; cases this; exact ⟨rfl, rfl⟩
theorem NC.ne (h : NC H z D) {t xs} (a : (t, xs) ∈ D) : H t xs ≠ z := h.nz _ a

/-- the finder: hash every call, compare (quadratic as written; a sort makes it n log n) -/
def find [DecidableEq W] (H : Nat → List W → W) (z : W) (D : List (Call W)) : Option (Bad W) :=
  D.findSome? fun a => if H a.1 a.2 = z then some (.pre a) else
    (D.find? fun b => decide (a ≠ b ∧ H a.1 a.2 = H b.1 b.2)).map (.coll a)

variable [DecidableEq W]
theorem find_valid {b} (h : find H z D = some b) : b.Valid H z := by
  obtain ⟨a, _, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · cases h; assumption
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h
    simpa [Bad.Valid] using List.find?_some hc

theorem find_none : find H z D = none ↔ NC H z D := by
  simp only [find, List.findSome?_eq_none_iff]
  constructor
  · intro h
    refine ⟨fun a ha b hb e => ?_, fun a ha e => ?_⟩
    · have := h a ha
      split at this
      · cases this
      · have := List.find?_eq_none.1 (Option.map_eq_none_iff.1 this) b hb
        exact Classical.byContradiction fun n => this (by simp [n, e])
    · have := h a ha; simp [e] at this
  · intro h a ha
    simp only [h.nz a ha, ite_false]; rw [Option.map_eq_none_iff, List.find?_eq_none]
    intro b hb; simp only [decide_eq_true_eq, not_and]
    exact fun n e => n (h.inj a ha b hb e)

/-- Locality. If the clear calls B and the calls of all units are not clean, B and at most two units are not. -/
theorem local2 {U : Type} (B : List (Call W)) (us : List U) (f : U → List (Call W))
    (h : ¬ NC H z (B ++ us.flatMap f)) :
    ∃ J : List U, J ⊆ us ∧ J.length ≤ 2 ∧ ∃ b, find H z (B ++ J.flatMap f) = some b ∧ b.Valid H z := by
  have one : ∀ a ∈ B ++ us.flatMap f, ∃ J : List U, J ⊆ us ∧ J.length ≤ 1 ∧ a ∈ B ++ J.flatMap f := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · exact ⟨[], by simp, by simp, by simp [ha]⟩
    · obtain ⟨u, hu, ha⟩ := List.mem_flatMap.1 ha
      exact ⟨[u], by simpa using hu, by simp, by simp [ha]⟩
  have fin : ∀ J : List U, ¬ NC H z (B ++ J.flatMap f) → ∃ b, find H z (B ++ J.flatMap f) = some b ∧ b.Valid H z := by
    intro J n
    cases e : find H z (B ++ J.flatMap f) with
    | none => exact (n (find_none.1 e)).elim
    | some b => exact ⟨b, rfl, find_valid e⟩
  refine Classical.byContradiction fun n => h ⟨fun a ha b hb e => ?_, fun a ha e => ?_⟩
  · obtain ⟨J, s, l, m⟩ := one a ha
    obtain ⟨J', s', l', m'⟩ := one b hb
    refine Classical.byContradiction fun ne => n ⟨J ++ J', List.append_subset.2 ⟨s, s'⟩, by simp; omega, fin _ fun c => ne ?_⟩
    refine c.inj a ?_ b ?_ e <;> simp only [List.flatMap_append, List.mem_append] at * <;> grind
  · obtain ⟨J, s, l, m⟩ := one a ha
    exact n ⟨J, s, by omega, fin _ fun c => c.nz a m e⟩

/-- The form of every end theorem: P holds, or the finder succeeds on the clear calls and at most two units. -/
def OrBad {U : Type} (H : Nat → List W → W) (z : W) (B : List (Call W)) (us : List U) (f : U → List (Call W))
    (P : Prop) : Prop :=
  P ∨ ∃ J : List U, J ⊆ us ∧ J.length ≤ 2 ∧ ∃ b, find H z (B ++ J.flatMap f) = some b ∧ b.Valid H z
theorem orBad {U : Type} {B : List (Call W)} {us : List U} {f : U → List (Call W)} {P : Prop}
    (h : NC H z (B ++ us.flatMap f) → P) : OrBad H z B us f P :=
  (Classical.em _).imp h (local2 B us f)
theorem OrBad.imp {U : Type} {B : List (Call W)} {us : List U} {f : U → List (Call W)} {P Q : Prop}
    (h : OrBad H z B us f P) (g : P → Q) : OrBad H z B us f Q := Or.imp_left g h
theorem OrBad.of_nc {U : Type} {B : List (Call W)} {us : List U} {f : U → List (Call W)} {P : Prop}
    (h : OrBad H z B us f P) (n : NC H z (B ++ us.flatMap f)) : P :=
  h.resolve_right fun ⟨J, s, _, _, e, _⟩ => by
    rw [find_none.2 (n.mono fun a m => (List.mem_append.1 m).elim (List.mem_append_left _) fun m =>
      let ⟨u, p, q⟩ := List.mem_flatMap.1 m; List.mem_append_right _ (List.mem_flatMap.2 ⟨u, s p, q⟩))] at e
    cases e
theorem OrBad.mono {U : Type} {B B' : List (Call W)} {us : List U} {f : U → List (Call W)} {P : Prop}
    (h : OrBad H z B us f P) (s : B ⊆ B') : OrBad H z B' us f P :=
  orBad fun n => h.of_nc (n.mono fun _ m => (List.mem_append.1 m).elim (fun m => List.mem_append_left _ (s m)) (List.mem_append_right _))
theorem find_mem {b} (h : find H z D = some b) : match b with | .coll a c => a ∈ D ∧ c ∈ D | .pre a => a ∈ D := by
  obtain ⟨a, m, h⟩ := List.exists_of_findSome?_eq_some h
  split at h
  · cases h; exact m
  · obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨m, List.mem_of_find?_eq_some hc⟩
/-- a break of the function G on encoded inputs -/
def Bad.Enc {β : Type} (G : β → W) (enc : Call W → β) (z : W) : Bad W → Prop
  | .coll a b => enc a ≠ enc b ∧ G (enc a) = G (enc b)
  | .pre a => G (enc a) = z
def OrBreak {U β : Type} (G : β → W) (enc : Call W → β) (H : Nat → List W → W) (z : W) (B : List (Call W)) (us : List U)
    (f : U → List (Call W)) (P : Prop) : Prop :=
  P ∨ ∃ J : List U, J ⊆ us ∧ J.length ≤ 2 ∧ ∃ b, find H z (B ++ J.flatMap f) = some b ∧ b.Enc G enc z
/-- if the listed calls lie where H is G after an injective encoding, the finder breaks G on distinct inputs -/
theorem OrBad.enc {U β : Type} {G : β → W} {enc : Call W → β} {B : List (Call W)} {us : List U} {f : U → List (Call W)} {P : Prop}
    (h : OrBad H z B us f P) (dom : Call W → Prop) (e : ∀ a, dom a → H a.1 a.2 = G (enc a))
    (i : ∀ a b, dom a → dom b → enc a = enc b → a = b) (hB : ∀ a ∈ B, dom a) (hf : ∀ u ∈ us, ∀ a ∈ f u, dom a) :
    OrBreak G enc H z B us f P := h.imp_right fun ⟨J, s, l, b, q, v⟩ => by
  have d : ∀ a ∈ B ++ J.flatMap f, dom a := fun a m => (List.mem_append.1 m).elim (hB a) fun m =>
    let ⟨u, p, r⟩ := List.mem_flatMap.1 m; hf u (s p) a r
  have m := find_mem q
  refine ⟨J, s, l, b, q, ?_⟩
  cases b with
  | coll a c => exact ⟨fun x => v.1 (i a c (d a m.1) (d c m.2) x), e a (d a m.1) ▸ e c (d c m.2) ▸ v.2⟩
  | pre a => exact (e a (d a m)).symm.trans v
/-- the same as a program: a proof of P, or the break as data -/
def OrBad.run {U : Type} {B : List (Call W)} {us : List U} {f : U → List (Call W)} {P : Prop}
    (h : OrBad H z B us f P) : P ⊕' {b : Bad W // b.Valid H z} :=
  match e : find H z (B ++ us.flatMap f) with
  | none => .inl (h.of_nc (find_none.1 e))
  | some b => .inr ⟨b, find_valid e⟩
end LedgerRules.Safe
