import KeyMoves.Bytes.Proof.Rel
import KeyMoves.Bytes.Proof.ParseStays

/-! # The relations stay in later books, and tables by names -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T} {X : Case F} {b b' : Book F} {α β : Type} {p j d n : ℕ}
namespace Case
theorem Name.iff {d' n'} (h : X.Name b d n) (h' : X.Name b d' n') (f : X.Fine b) : d = d' ↔ n = n' := Stays.iff (φ := fun b => b.name X.G) h h' f f.name_inj
theorem rel_mono {R R' : α → β → Prop} {x y} (h : Option.Rel R x y) (i : ∀ a c, R a c → R' a c) : Option.Rel R' x y := by
  cases h with
  | some h => exact .some (i _ _ h)
  | none => exact .none
namespace Maps
variable {R R' : ℕ → α → β → Prop} {g : ℕ → Option α} {g' : ℕ → Option β}
theorem up (h : X.Maps b R g g') (le : b ≤ b') (f : X.Fine b') (i : ∀ n x y, R n x y → R' n x y) : X.Maps b' R' g g' := by
  refine ⟨fun d n e => ?_, fun d s => (h.left d s).imp fun _ a => a.up le, fun n s => (h.right n s).imp fun _ a => a.up le⟩
  by_cases s : (g d).isSome
  · obtain ⟨m, a⟩ := h.left d s
    cases (a.up le).unique e f
    exact rel_mono (h.rel d _ a) (i _)
  by_cases s' : (g' n).isSome
  · obtain ⟨c, a⟩ := h.right n s'
    cases (Name.iff (a.up le) e f).2 rfl
    exact rel_mono (h.rel _ n a) (i _)
  rw [Option.not_isSome_iff_eq_none.1 s, Option.not_isSome_iff_eq_none.1 s']; exact .none
theorem none : X.Maps b R (fun _ => none) fun _ => none := ⟨fun _ _ _ => .none, nofun, nofun⟩
theorem update (h : X.Maps b R g g') (f : X.Fine b) (e : X.Name b d n) {x y} (r : Option.Rel (R n) x y) : X.Maps b R (update g d x) (update g' n y) := by
  refine ⟨fun c m a => ?_, fun c s => ?_, fun m s => ?_⟩
  · by_cases q : c = d
    · subst q; cases a.unique e f; simpa using r
    · rw [update_of_ne q, update_of_ne fun t => q ((Name.iff a e f).2 t)]; exact h.rel c m a
  · by_cases q : c = d
    exacts [⟨n, q ▸ e⟩, h.left c (by rwa [update_of_ne q] at s)]
  · by_cases q : m = n
    exacts [⟨d, q ▸ e⟩, h.right m (by rwa [update_of_ne q] at s)]
theorem filter (h : X.Maps b R g g') {P : α → Bool} {P' : β → Bool} (e : ∀ n x y, R n x y → P x = P' y) :
    X.Maps b R (fun d => (g d).filter P) fun n => (g' n).filter P' := by
  refine ⟨fun d n a => ?_, fun d s => h.left d ?_, fun n s => h.right n ?_⟩
  · have := h.rel d n a
    generalize g d = x, g' n = y at this
    cases this with
    | none => exact .none
    | some r => simp only [Option.filter_some, e _ _ _ r]; split; exacts [.some r, .none]
  · revert s; cases g d <;> simp
  · revert s; cases g' n <;> simp
end Maps
theorem lookup_rel {R : α → β → Prop} {l : List (ℕ × α)} {l' : List (ℕ × β)} (h : List.Forall₂ (fun y y' => X.Name b y.1 y'.1 ∧ R y.2 y'.2) l l') (f : X.Fine b)
    (e : X.Name b d n) : Option.Rel R (l.lookup d) (l'.lookup n) := by
  induction h with
  | nil => exact .none
  | @cons y y' l l' a _ ih =>
    obtain ⟨c, x⟩ := y; obtain ⟨m, x'⟩ := y'
    by_cases q : d = c
    · have q' := (Name.iff e a.1 f).1 q
      subst q q'; simpa using Option.Rel.some a.2
    · have q' : ¬ n = m := fun t => q ((Name.iff e a.1 f).2 t)
      simpa [List.lookup_cons, beq_eq_false_iff_ne.2 q, beq_eq_false_iff_ne.2 q'] using ih
theorem Nodes.up {y g g'} (h : X.Nodes b y j g g') (le : b ≤ b' := by order) : X.Nodes b' y j g g' := fun W m a => (h W m a).up le
theorem Run.up {r r'} (h : X.Run b p r r') (le : b ≤ b' := by order) : X.Run b' p r r' :=
  ⟨h.all.up le, fun K kind I a c => (h.node K kind I a c).up le, h.out⟩
theorem Setup.up {s s'} (h : X.Setup b j s s') (le : b ≤ b' := by order) : X.Setup b' j s s' :=
  ⟨h.K, h.kind, h.L, h.admitted, h.rid.up le, fun l m => (h.pair l m).up le, h.node.up le⟩
theorem Stored.up {s s'} (h : X.Stored b s s') (le : b ≤ b' := by order) : X.Stored b' s s' := ⟨h.1, rel_mono h.2 fun _ _ a => ⟨a.1, a.2.up le⟩⟩
theorem Work.up {s s'} (h : X.Work b s s') (le : b ≤ b' := by order) : X.Work b' s s' := ⟨h.1.up le, h.2.1.up le, h.2.2⟩
theorem Load.up {s s'} (h : X.Load b s s') (le : b ≤ b' := by order) : X.Load b' s s' := ⟨h.1.up le, h.2.1, rel_mono h.2.2 fun _ _ a => ⟨a.1.up le, a.2⟩⟩
theorem Asked.up {s s'} (h : X.Asked b p s s') (le : b ≤ b' := by order) : X.Asked b' p s s' := ⟨h.1, h.2.1.up le, h.2.2⟩
theorem Seeds.up {g g'} (h : X.Seeds b n g g') (le : b ≤ b' := by order) : X.Seeds b' n g g' := fun K kind L c list e W m => (h K kind L c list e W m).up le
theorem Local.up {s s'} (h : X.Local b p s s') (f : X.Fine b') (le : b ≤ b' := by order) : X.Local b' p s s' where
  seat := h.seat
  gen := rel_mono h.gen fun _ _ a => a.up le
  gone := h.gone
  count := h.count
  view := h.view
  kept := h.kept
  runs n := rel_mono (h.runs n) fun _ _ a => a.up le
  firsts := h.firsts.up le f fun _ _ _ => id
  rows := h.rows.imp fun _ _ a => ⟨a.1.up le, a.2.up le⟩
  setups := h.setups.up le f fun _ _ _ a => a.up le
  works := h.works.up le f fun _ _ _ a => a.up le
  salt := rel_mono h.salt fun _ _ a => ⟨a.1.up le, a.2.1.up le, a.2.2.up le⟩
  loads := h.loads.up le f fun _ _ _ a => a.up le
  asked n := rel_mono (h.asked n) fun _ _ a => a.up le
  claims := h.claims.imp fun _ _ a => ⟨a.1, a.2.1, a.2.2.1.up le, a.2.2.2⟩
  cells j := (h.cells j).up le f fun _ _ _ a => ⟨a.1, rel_mono a.2 fun _ _ c => c.up le⟩
  caps K j m e := (h.caps K j m e).up le
theorem Rel.up {s s'} (h : X.Rel b s s') (f : X.Fine b') (le : b ≤ b' := by order) : X.Rel b' s s' where
  place p := (h.place p).up f le
  bound := h.bound.imp fun _ _ a => ⟨a.1.up le, a.2⟩
  births g := rel_mono (h.births g) fun _ _ a => a.up le
  gens σ := rel_mono (h.gens σ) fun _ _ a => a.up le
  chain := h.chain
  accepted j := (h.accepted j).up le f fun _ _ _ a => a.up le
  lost := h.lost
  triggers := h.triggers
theorem Named.up {s s'} (h : X.Named b s s') (f : X.Fine b') (le : b ≤ b' := by order) : X.Named b' s s' :=
  ⟨h.points.up le f fun _ _ _ => id, h.seeds.up le f fun _ _ _ a => a.up le, h.pieces.up le f fun _ _ _ => id⟩
/-- A change at one place, and at one run. -/
theorem Rel.put {s s' x x'} (h : X.Rel b s s') (e : X.Local b p x x') : X.Rel b (s.put p x) (s'.put p x') :=
  { h with
    place := fun q => by
      by_cases c : q = p
      · subst c; simpa only [State.put, update_self] using e
      · simpa only [State.put, update_of_ne c] using h.place q }
theorem Rel.putRun {s s' r r'} (h : X.Rel b s s') (e : Option.Rel (X.Run b p) r r') : X.Rel b (s.putRun p n r) (s'.putRun p n r') :=
  h.put { h.place p with
    runs := fun m => by
      by_cases c : m = n
      · subst c; simpa only [update_self] using e
      · simpa only [update_of_ne c] using (h.place p).runs m }
/-- The relation reads no log. -/
theorem Rel.logs {s s'} (h : X.Rel b s s') (l) : X.Rel b s { s' with logs := l } := { h with }
end Case

end KeyMoves.Bytes
