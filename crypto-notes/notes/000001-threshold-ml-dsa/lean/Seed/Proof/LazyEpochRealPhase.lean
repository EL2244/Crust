import Seed.Proof.LazyPhase
/-! # A round of a member of the keys phase reads few cells, also when its digests are cells -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Lz.ER.Dg
open Classical Common Function Finset Seed.Phase Seed.Lz.Ph
variable {D F β : Type} [Field F] [Fintype F] {τ : Types} {cells : Cells D}

/-- The digests and the KEM of a plan. -/
structure Dig (F : Type) (τ : Types) where
  run : τ.Name → (F → Option τ.EK) → τ.Run
  part : Option (Part F τ) → τ.PartD
  id : τ.Run → F → Dealing F τ → τ.Id
  junk : τ.Run → F → τ.Junk → τ.Id
  junky : τ.SliceD → Prop
  counted : τ.Run → (F → Option τ.Id) → τ.Counted
  slice : Option (Slice F τ) → τ.SliceD
  read : τ.Counted → (F → Option (F → τ.SliceD)) → τ.Read
  go : τ.Counted → (Slot τ → F) → τ.Go
  kem : Kems τ
abbrev withD (q : Plan F τ) (δ : Dig F τ) : Plan F τ := { q with
  run := δ.run, part := δ.part, id := δ.id, junk := δ.junk, junky := δ.junky, counted := δ.counted, slice := δ.slice
  read := δ.read, go := δ.go, kem := δ.kem }
/-- Digests that cost two reads. -/
structure Hashed (cells : Cells D) (δ : D → Dig F τ) : Prop where
  run : ∀ n J, Knows cells 2 fun d => (δ d).run n J
  part : ∀ y, Knows cells 2 fun d => (δ d).part y
  id : ∀ r i a, Knows cells 2 fun d => (δ d).id r i a
  junk : ∀ r i u, Knows cells 2 fun d => (δ d).junk r i u
  junky : ∀ y, Knows cells 2 fun d => (δ d).junky y
  counted : ∀ r y, Knows cells 2 fun d => (δ d).counted r y
  slice : ∀ y, Knows cells 2 fun d => (δ d).slice y
  read : ∀ c y, Knows cells 2 fun d => (δ d).read c y
  go : ∀ c y, Knows cells 2 fun d => (δ d).go c y
/-- The plan with one name for all runs. -/
abbrev named (q : Plan F τ) (r : τ.Run) : Plan F τ := { q with run := fun _ _ => r }
theorem sq : 1 ≤ wide F ∧ wide F ≤ wide F * wide F := ⟨one_le, Nat.le_mul_self _⟩
theorem ite_both {c c' : Prop} {i : Decidable c} {i' : Decidable c'} {a a' b b' : β} (h : c ↔ c') (ha : a = a')
    (hb : b = b') : @ite _ c i a b = @ite _ c' i' a' b' := by
  obtain rfl := propext h
  rw [ha, hb, Subsingleton.elim i i']
theorem k_some {α : Type} {n : ℕ} (o : Option α) {g : D → α → β} (h : ∀ a, Knows cells n (g · a)) :
    Knows cells n fun d => o.map (g d) := by
  cases o with
  | none => exact knows_const none
  | some a => exact (h a).map some

variable {δ : D → Dig F τ} (hd : Hashed cells δ) (q : Plan F τ) (m : Member F τ)
include hd
theorem k_runOf : Knows cells 2 fun d => runOf (withD q (δ d)) m := hd.run _ _
theorem k_countedOf : Knows cells (6 * wide F) fun d => countedOf (withD q (δ d)) m :=
  ((k_runOf hd q m).bind (f := fun r d => (δ d).counted r fun i => (m.held i).map ((δ d).id r i)) fun r =>
    (allF fun i => k_some (m.held i) fun a => hd.id r i a).bind (f := fun y d => (δ d).counted r y)
      fun y => hd.counted r y).mono (by have := sq (F := F); omega)
theorem k_go (y) : Knows cells (8 * wide F) fun d => (δ d).go (countedOf (withD q (δ d)) m) y :=
  ((k_countedOf hd q m).bind (f := fun c d => (δ d).go c y) fun c => hd.go c y).mono (by have := sq (F := F); omega)
theorem k_contexts : Knows cells (16 * wide F) fun d => context (withD q (δ d)) m :=
  (((k_runOf hd q m).pair ((k_countedOf hd q m).pair (k_go hd q m (m.squares.getD 0)))).of_fixes fun d d' e => by
    simp only [Prod.mk.injEq] at e
    funext s
    cases s <;> first
      | rfl | exact congrArg Ctx.run e.1 | exact congrArg Ctx.counted e.2.1 | exact congrArg Ctx.go e.2.2
    ).mono (by have := sq (F := F); omega)
theorem k_recorded : Knows cells (6 * wide F) fun d => recorded (withD q (δ d)) m :=
  ((k_runOf hd q m).bind (f := fun r d => (δ d).counted r fun i => if i ∈ active q m then match m.seen .deal i with
      | some (_, .deal a) => some ((δ d).id r i a) | some (_, .malformed _ u) => some ((δ d).junk r i u)
      | _ => none else none) fun r =>
    (allF (c := 2) fun i => knows_ite _ (by
      split
      exacts [(hd.id r i _).map some, (hd.junk r i _).map some, knows_const none]) (knows_const none)).bind
      (f := fun y d => (δ d).counted r y) fun y => hd.counted r y).mono (by have := sq (F := F); omega)
theorem k_catchUp (x : Inbox F τ) : Knows cells (8 * wide F) fun d => catchUp (withD q (δ d)) m x := by
  let m₁ := note q (late q m x (.name (nameOf q m)) .join) x (.name (nameOf q m)) .decide
  let J := joinsIn q m₁ (under x (.name (nameOf q m₁))).1
  let m₂ : Member F τ := { m₁ with joins := m₁.joins <|> some J }
  let m₃ (r : τ.Run) := late q (late q m₂ x (.run r) .deal) x (.run r) .state
  exact knows_ite (m₁.joins = none ∧ (q.timely ∨ ∃ j ∈ active q m₁, J j = none)) (knows_const m₁)
    (((k_runOf hd q m₂).bind (f := fun r d => note q (late q (m₃ r) x (.counted (recorded (withD q (δ d)) (m₃ r)))
      .spread) x (.counted (recorded (withD q (δ d)) (m₃ r))) .gather) fun r => (k_recorded hd q (m₃ r)).map fun c =>
        note q (late q (m₃ r) x (.counted c) .spread) x (.counted c) .gather).mono (by have := sq (F := F); omega))
theorem k_came (y a c) : Knows cells 4 fun d => Came (withD q (δ d)) y a c :=
  ((hd.slice c).pair (hd.junky y)).map fun u => u.1 = y ∨ (c = none ∧ a.isSome ∧ u.2)

variable (e : Env F τ) (x : Step → F → Option (Got F τ))
theorem k_lacking (s : Step) : Knows cells (4 * wide F) fun d => Lacking (withD q (δ d)) e m x s := by
  refine (allF (c := 4) (g := fun d j => match x s j with
    | none => True | some (.deal a, y, _) => (δ d).part y ≠ a.1 e.me
    | some (.spread y, a, c) => ¬ Came (withD q (δ d)) (y e.me) a c
    | some (.malformed t _, a, _) => (t = .deal ∨ t = .spread) ∧ a = none | _ => False) fun j => ?_).map
      fun E => ∃ j ∈ active q m, E j
  split
  exacts [knows_const _, ((hd.part _).map (· ≠ _)).mono (by omega), (k_came hd q _ _ _).map Not, knows_const _,
    knows_const _]
theorem k_spread : Knows cells (12 * wide F) fun d => spread (withD q (δ d)) m x := by
  let sl := slices (active q m) (maskedOf q (active q m) m.shares)
  refine ((((k_runOf hd q m).bind (f := fun r d i => (m.held i).map ((δ d).id r i)) fun r =>
    allF fun i => k_some (m.held i) fun a => hd.id r i a).pair ((allF fun j => hd.slice (sl j)).pair
      (k_countedOf hd q m))).of_fixes fun d d' h => ?_).mono (by have := sq (F := F); omega)
  simp only [Prod.mk.injEq] at h
  refine ite_both (forall₂_congr fun i _ => and_congr_right fun _ => exists_congr fun a => and_congr_right fun ha => ?_)
    ?_ rfl
  · have := congrFun h.1 i
    rw [Option.mem_def.1 ha] at this
    have : (withD q (δ d)).id (runOf (withD q (δ d)) m) i a = (withD q (δ d')).id (runOf (withD q (δ d')) m) i a :=
      Option.some.inj this
    rw [this]
    rfl
  · exact congrArg₂ (fun c y =>
      (some ({ m with values := some (valuesOf q (active q m) m.shares), last := some .spread },
      some (.counted c, .spread y, fun _ => none, sl)) : Out F τ)) h.2.2 h.2.1
theorem k_gather : Knows cells (18 * wide F) fun d => gather (withD q (δ d)) e m x := by
  let heads j : Option (F → τ.SliceD) :=
    if j ∈ active q m then match x .spread j with | some (.spread y, _) => some y | _ => none else none
  have h : Knows cells (4 * wide F) fun d j =>
      ∃ y a c, x .spread j = some (.spread y, a, c) ∧ Came (withD q (δ d)) (y e.me) a c := allF fun j => by
    by_cases hj : ∃ y a c, x .spread j = some (.spread y, a, c)
    · obtain ⟨y, a, c, hj⟩ := hj
      refine (k_came hd q (y e.me) a c).of_fixes fun d d' u => propext ?_
      simp only [hj, Option.some.injEq, Prod.mk.injEq, Body.spread.injEq]
      exact ⟨fun ⟨_, _, _, ⟨rfl, rfl, rfl⟩, b⟩ => ⟨_, _, _, ⟨rfl, rfl, rfl⟩, u ▸ b⟩,
        fun ⟨_, _, _, ⟨rfl, rfl, rfl⟩, b⟩ => ⟨_, _, _, ⟨rfl, rfl, rfl⟩, u ▸ b⟩⟩
    · exact (knows_const ()).of_fixes fun _ _ _ => propext
        ⟨fun ⟨y, a, c, b, _⟩ => absurd ⟨y, a, c, b⟩ hj, fun ⟨y, a, c, b, _⟩ => absurd ⟨y, a, c, b⟩ hj⟩
  refine ((h.pair ((k_countedOf hd q m).bind (f := fun c d => (c, (δ d).read c heads)) fun c =>
    (hd.read c heads).map (c, ·))).of_fixes fun d d' u => ?_).mono (by have := sq (F := F); omega)
  simp only [Prod.mk.injEq] at u
  exact congrArg₂ (fun c y => (some ({ m with last := some .gather }, some (.counted c, .gather y, fun _ => none,
    fun _ => none)) : Out F τ)) u.2.1 (ite_both (forall₂_congr fun j _ => (congrFun u.1 j).to_iff)
      (congrArg (fun r => some (r, _)) u.2.2) rfl)
theorem k_follow : Knows cells (8 * wide F) fun d => follow (withD q (δ d)) e m x := by
  unfold follow
  refine knows_ite (q.T ≤ votes q m x none) (knows_const (reveal q e m)) ?_
  have : ∀ d, decoded (withD q (δ d)) m x = decoded q m x := fun _ => rfl
  simp only [this]
  rcases m.values with _ | a
  · exact knows_const (pause m)
  rcases m.squares <|> decoded q m x with _ | y
  · exact knows_const (pause m)
  exact (k_go hd q m y).map fun g => if q.T ≤ votes q m x (some g) then (some ({ m with
    values := some a, squares := some y, went := true, last := some .digits },
      some (.go g, .digits fun l => a (q.digit l), fun _ => none, fun _ => none)) : Out F τ)
    else pause { m with values := some a, squares := some y }
theorem k_decide : Knows cells (8 * wide F) fun d => decide (withD q (δ d)) e m x := by
  unfold Phase.decide
  have : ∀ d, decoded (withD q (δ d)) m x = decoded q m x := fun _ => rfl
  simp only [this]
  rcases decoded q m x with _ | y
  · exact knows_ite (¬ q.timely ∧ ∃ j ∈ active q m, x .gather j = none) (k_follow hd q m e x) (knows_const (void q m))
  · exact (k_go hd q m y).map fun g => post q { m with squares := some y } .decide (.decide (some g))
theorem k_spreadKeys : Knows cells (10 * wide F) fun d => spreadKeys (withD q (δ d)) e m x := by
  unfold spreadKeys
  change Knows cells _ fun d => (q.decDigits fun j => if j ∈ active q m then _ else none).bind _
  generalize q.decDigits _ = o
  rcases o with _ | W
  · exact knows_const none
  rcases hv : m.values with _ | a
  · exact knows_const none
  rcases hs : m.squares with _ | y
  · exact knows_const none
  let sl := (e.tails.map fun t => slices (active q m) (q.lin y (W 0) (a, t) + q.const y (W 0))).getD fun _ => none
  exact (((allF fun j => hd.slice (sl j)).pair (k_go hd q m y)).map fun u => (some ({ m with
    values := some a, squares := some y, digits := some (W 0), last := some .spreadKeys },
      some (.go u.2, .spreadKeys (e.tails.map fun _ => u.1), fun _ => none, sl)) : Out F τ)).mono (by omega)
theorem k_gatherKeys : Knows cells (10 * wide F) fun d => gatherKeys (withD q (δ d)) e m x := by
  have h : Knows cells (2 * wide F) fun d j => if j ∈ active q m then match x .spreadKeys j with
      | some (.spreadKeys (some y), _, c) => c.filter fun z => (δ d).slice (some z) = y e.me | _ => none
      else none := allF fun j => knows_ite _ (by
    split
    · rename_i y _ c _
      cases c with
      | none => exact knows_const none
      | some z => exact (hd.slice (some z)).map fun u => (some z).filter fun _ => u = y e.me
    · exact knows_const none) (knows_const none)
  exact Knows.mono (a := 2 * wide F + 8 * wide F) ((h.pair (k_go hd q m (m.squares.getD 0))).map fun u =>
    if ¬ q.timely ∧ q.decCol m.squares u.1 = none then none else (some ({ m with last := some .gatherKeys },
      some (.go u.2, .gatherKeys ((q.decCol m.squares u.1).map fun W : F → Slice F τ => W 0), fun _ => none,
        fun _ => none)) : Out F τ))
    (by omega)
end Seed.Lz.ER.Dg
