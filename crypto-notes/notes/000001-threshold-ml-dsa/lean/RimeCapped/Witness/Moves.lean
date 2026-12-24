import RimeCapped.Statement.Bound
/-! # The party takes, shows and counts what the game says

The runs of this folder start from empty books and follow one or two sessions. These claims hold on each state. -/
noncomputable section
namespace RimeCapped.Witness.Moves
open Classical Common Row

/-- Deal shows the image of the piece, and the key adds the vector that the adversary names. Commit runs whatever sessions exist, and Sign shows the flags. -/
def Shows : Prop := ∀ (ρ : Row) (D : Draws ρ) i a x (s : State ρ),
  (∀ rest, s.key = none → Leaves (fun y => y.1 = some (image a.2 (whole x)) ∧ y.2.key = some (image a.2 (whole x) + rest)) (answer D i a x (.deal rest) s)) ∧ ∀ gid ∈ s.gid,
  Prod.fst <$> answer D i a x .commit s = Option.map Prod.fst <$> (commit D i a.2 gid).run ∧
  ∀ h u sds, s.sessions[h]? = some (.revealed u) →
    Prod.fst <$> answer D i a x (.sign h sds) s = Option.map (fun r j => (r j).isSome) <$> (sign D a.2 gid x u sds).run
/-- Open is taken up to the cap on attempts if the ledger holds, Reveal on each message, also one that was approved before, and Respond
below the cap on responses on each open slot. A response leaves its session open for other slots. -/
def Takes : Prop := ∀ (ρ : Row) (D : Draws ρ) i a x (s : State ρ) h,
  (∀ u list S, s.sessions[h]? = some (.committed u) → s.gid.isSome → list i = (u.cm, u.cm') → s.books.att + ρ.K ≤ ρ.Qa → s.books.Holds ρ.ns →
    Leaves (·.1 = some u.sd) (answer D i a x (.open h list S) s)) ∧
  (∀ u msg live, s.sessions[h]? = some (.refined u) → s.key.isSome → (∀ j, (live j).isSome → (u.kept j).isSome) →
    Leaves (·.1 = some u.sd') (answer D i a x (.reveal h msg live) s)) ∧
  ∀ first ready j, s.sessions[h]? = some (.flagged first ready) → ∀ r ∈ ready j, s.books.res < ρ.Q → first + j % ρ.ns ∈ s.books.slots →
    Leaves (fun y => y.1 = some (r.y.1 + scale r.c (whole x).1) ∧ y.2.sessions = s.sessions) (answer D i a x (.respond h j) s)
/-- A call of a hash counts as no move, and a move as no call. -/
def Apart : Prop := ∀ (ρ : Row) (D : Draws ρ) y o, Counted D (fun _ => .ask (.hash y) fun _ => .ret o) 1 0 ∧
  Counted D (fun _ => .ask .commit fun _ => .ret o) 0 1

theorem maps {Z α β γ : Type} {V : Z → Type} (p : Prog Z V α) (f : α → Prog Z V β) (g : β → γ) (h : α → γ) (e : ∀ a, g <$> f a = pure (h a)) :
    g <$> (p >>= f) = h <$> p := by
  induction p with
  | ret a => exact e a
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem shows : Shows := fun ρ D i a x s => by
  refine ⟨fun rest h => ?_, fun gid g => ⟨?_, fun h u sds e => ?_⟩⟩
  · simp only [answer, h]
    exact show _ ∧ _ by simp
  · simp only [answer, Option.mem_def.1 g, Option.elim]
    exact maps _ _ _ _ fun _ => congrArg Prog.ret (by simp)
  · simp only [answer, State.take, List.getD_eq_getElem?_getD, e, Option.getD_some, Option.mem_def.1 g]
    show Prod.fst <$> _ <$> (OptionT.run (sign D a.2 gid x u sds) >>= _) = _
    generalize OptionT.run (sign D a.2 gid x u sds) = p
    induction p with
    | ret y => cases y <;> exact congrArg Prog.ret (by simp)
    | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
    | ask x k ih => exact congrArg (Prog.ask x) (funext ih)
theorem takes : Takes := fun ρ D i a x s h => by
  refine ⟨fun u list S e g l c b => ?_, fun u msg live e k l => ?_, fun first ready j e r hr c o => ?_⟩ <;>
    simp only [answer, State.take, List.getD_eq_getElem?_getD, e, Option.getD_some]
  · obtain ⟨g, eg⟩ := Option.isSome_iff_exists.1 g
    simp only [eg, «open», test]
    rw [if_pos ⟨l, c, b⟩]
    exact fun _ => rfl
  · obtain ⟨t, et⟩ := Option.isSome_iff_exists.1 k
    simp only [et, reveal, test]
    rw [if_pos l]
    exact fun _ _ => rfl
  · have may : s.books.MayAnswer (first + j % ρ.ns) := by simp [Books.MayAnswer, c, o]
    simp only [Option.mem_def.1 hr, test, if_pos may]
    exact ⟨rfl, rfl⟩
theorem apart : Apart := fun ρ D y o => by simp [Counted, Law.Calls, Move.isOracle]
end RimeCapped.Witness.Moves
