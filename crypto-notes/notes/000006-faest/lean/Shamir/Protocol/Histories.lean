import Shamir.Protocol.Defs
import Rep3.Protocol.Histories
/-! What the simulator and the box read from a history, and that it does not change as the history grows. -/
namespace Faest.Shamir.Hist
open Rep3 (Program Output)
variable {n : Nat} {E : Setting n} {p h : List (Action n)} {i : Fin n}

theorem joined_mono (s : p <+: h) (j : (joined p i).isSome) : joined h i = joined p i := by
  obtain ⟨t, rfl⟩ := s
  exact List.findSome?_append.trans (Option.or_of_isSome j)

theorem queue_mono (s : p <+: h) (c i) : queue p c i <+: queue h c i := s.filterMap _

theorem sub (s : p <+: h) : Sub (sentOf p) (sentOf h) := fun c i => by
  obtain ⟨t, e⟩ := queue_mono s c i
  simp only [sentOf, ← e, List.drop_append]; exact List.prefix_append ..

theorem head_mono {a b : List Msg} (s : a <+: b) (n : a ≠ []) : b ≠ [] ∧ b.headD [] = a.headD [] := by
  obtain ⟨t, rfl⟩ := s
  cases a <;> simp_all

theorem allJoined_iff {c : Members n} : allJoined c h = true ↔ ∀ i, c i = false → (joined h i).isSome := by
  simp only [allJoined, List.all_eq_true, List.mem_finRange, true_imp_iff, Bool.or_eq_true]
  exact forall_congr' fun i => by cases c i <;> simp

theorem joined_of_all {c : Members n} (s : p <+: h) (a : allJoined c p = true) (n : c i = false) : joined h i = joined p i :=
  joined_mono s (allJoined_iff.1 a i n)

theorem allJoined_mono {c : Members n} (s : p <+: h) (a : allJoined c p = true) : allJoined c h = true :=
  allJoined_iff.2 fun i n => joined_of_all s a n ▸ allJoined_iff.1 a i n

theorem ident_mono {c : Members n} (s : p <+: h) (a : allJoined c p = true) : identOf c h = identOf c p := by
  unfold identOf
  congr 2; funext i
  cases e : c i
  · simp only [joined_of_all s a e]
  · rfl

theorem queue_hide (h : List (Action n)) : queue (h.map Action.hide) = queue h := by
  funext c j; rw [queue, List.filterMap_map]; congr 1; funext a; cases a <;> rfl

theorem sent_hide (h : List (Action n)) : sentOf (h.map Action.hide) = sentOf h := by unfold sentOf; rw [queue_hide]

theorem streams_hide (ids σ) : streamsAfter E ids σ (h.map Action.hide) = streamsAfter E ids σ h := by unfold streamsAfter; rw [queue_hide]

theorem name_hide (h : List (Action n)) (i) : (joined (h.map Action.hide) i).map (·.1) = (joined h i).map (·.1) := by
  unfold joined
  induction h with
  | nil => rfl
  | cons a h ih =>
    cases a with
    | join j => by_cases e : j = i <;> simp only [List.map_cons, List.findSome?_cons, Action.hide, e, ite_true, ite_false, ih, Option.map_some]
    | _ => exact ih

theorem ident_hide (c : Members n) (h : List (Action n)) : identOf c (h.map Action.hide) = identOf c h := by
  simp only [identOf, name_hide]

/-- The corrupt members have sent their strings. -/
def Strings (E : Setting n) (h : List (Action n)) : Prop := ∀ c i, E.corrupt c = true → E.corrupt i = false → queue h c i ≠ []

theorem Strings.mono (r : Strings E p) (s : p <+: h) : Strings E h := fun c i a b => (head_mono (queue_mono s c i) (r c i a b)).1

theorem streams_mono (r : Strings E p) (s : p <+: h) (ids σ) : streamsAfter E ids σ h = streamsAfter E ids σ p := by
  funext i t
  unfold streamsAfter
  congr 2; funext j
  split
  · rename_i k
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at k
    exact (head_mono (queue_mono s j i) (r j i k.1 k.2)).2
  · rfl

theorem supplied_mono {G : Committee n} {inputs c} {a b : Sent n} (s : Sub a b) (x : supplied G inputs c a = true) :
    supplied G inputs c b = true := by
  simp only [supplied, List.all_eq_true, List.mem_finRange, true_imp_iff, Bool.or_eq_true] at x ⊢
  refine fun j i => (x j i).imp id fun k => ?_
  obtain ⟨t, e⟩ := s j i
  rw [← e]
  revert k; cases a j i <;> simp

theorem first_of_mono {β : Type} (f : List (Action n) → Option β) (m : ∀ p b, p <+: h → f p = some b → f h = some b) :
    ((List.range (h.length + 1)).findSome? fun n => f (h.take n)) = f h := by
  cases e : List.findSome? _ (List.range (h.length + 1)) with
  | none => simpa using (List.findSome?_eq_none_iff.1 e h.length (by simp)).symm
  | some b =>
    obtain ⟨n, _, e⟩ := List.exists_of_findSome?_eq_some e
    exact (m _ _ (List.take_prefix ..) e).symm

variable (G : Committee n) (P : Program) (choice : Bits → Choice n) (σ : Streams n)

open Classical in
theorem supply_eq : (simulator G P.inputs choice E σ).supply h =
    if Strings E h ∧ supplied G P.inputs E.corrupt (sentOf h) = true then
      some (extract G P.inputs (choice (identOf E.corrupt h)).settings.first E.corrupt (streamsAfter E G.ids σ h) (sentOf h))
    else none := by
  have : (((List.finRange n).all fun c => (List.finRange n).all fun i => !(E.corrupt c && !E.corrupt i) || !(queue h c i).isEmpty) = true) ↔
      Strings E h := by
    simp only [List.all_eq_true, List.mem_finRange, true_imp_iff, Strings]
    refine forall_congr' fun c => forall_congr' fun i => ?_
    cases E.corrupt c <;> cases E.corrupt i <;> simp
  simp only [simulator, Bool.and_eq_true, this]

theorem supply_hide : (simulator G P.inputs choice E σ).supply (h.map Action.hide) = (simulator G P.inputs choice E σ).supply h := by
  simp only [simulator, queue_hide, streams_hide, sent_hide, ident_hide]

/-- The inputs of the box, if the simulator supplies x. -/
def inputsOf (corrupt : Members n) (h : List (Action n)) (x : Input) : (a : Rep3.Party) → BitVec (P.inputs a) :=
  G.roles.inputs P fun i => if corrupt i then x else inputOf h i

theorem inputsOf_mono {c} (s : p <+: h) (a : allJoined c p = true) : inputsOf G P c h = inputsOf G P c p := by
  funext x; unfold inputsOf inputOf; congr 1; funext i
  cases e : c i
  · simp only [joined_of_all s a e]
  · rfl

theorem boxOutput_eq (coins) (s : p <+: h) (a : allJoined E.corrupt p = true)
    (mono : ∀ q x, q <+: h → allJoined E.corrupt q = true → (simulator G P.inputs choice E σ).supply q = some x → (simulator G P.inputs choice E σ).supply h = some x) :
    boxOutput E.corrupt G.roles P coins (simulator G P.inputs choice E σ) h =
    ((simulator G P.inputs choice E σ).supply h).map fun x => P.run (inputsOf G P E.corrupt p x) coins := by
  have ah := allJoined_mono s a
  simp only [boxOutput, supply_hide]
  rw [← inputsOf_mono G P s a]
  refine (first_of_mono (fun p => if allJoined E.corrupt p then
    ((simulator G P.inputs choice E σ).supply p).map fun x => P.run (inputsOf G P E.corrupt p x) coins else none) fun q b s e => ?_).trans (ite_eq_left ah)
  obtain ⟨a, e⟩ := Option.ite_none_right_eq_some.1 e
  obtain ⟨x, ex, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [ite_eq_left ah, mono q x s a ex, inputsOf_mono G P s a]; rfl

/-! ## The ideal world -/

def Silent (v : View n Output) : Prop := ∀ i out, v.status i ≠ .output out

theorem withOutput_silent {v : View n Output} (s : Silent v) (R o) : withOutput R o v = v := by
  refine congrArg (View.mk v.messages) (funext fun i => ?_)
  split
  · exact absurd ‹_› (s i _)
  · rfl

/-- The simulator's completed run. -/
def fullOf (E : Setting n) (h : List (Action n)) (out : Option Output) : Full G :=
  ⟨E.corrupt, (choice (identOf E.corrupt h)).path P.inputs (out.getD ⟨[], fun _ => []⟩).opened, streamsAfter E G.ids σ h, fun _ _ => [],
    sentOf h, out.getD ⟨[], fun _ => []⟩⟩

theorem pair_eq (out) : (simulator G P.inputs choice E σ).pair (h.map Action.hide) out = (fullOf G P choice σ E h out).clash := by
  simp only [simulator, fullOf, ident_hide, streams_hide, sent_hide]

theorem ideal_eq (setup : SetupStep) {coins out v} (eo : boxOutput E.corrupt G.roles P coins (simulator G P.inputs choice E σ) h = out)
    (ev : play E G.ids (fullOf G P choice σ E h (out.map (G.roles.only E.corrupt))).body h = v)
    {o} (ho : out = some o ∨ Silent v) : ideal E.corrupt G.roles P coins (simulator G P.inputs choice E σ) h = withOutput G.roles o v := by
  have e : (simulator G P.inputs choice E σ).view (h.map Action.hide) (out.map (G.roles.only E.corrupt)) =
      ⟨v.messages, fun i => match v.status i with | .waiting => .waiting | .stopped => .stopped | .output _ => .output ()⟩ := by
    simp only [simulator, ident_hide, streams_hide, sent_hide, (setup n E G.ids h).hide]
    subst ev; rfl
  simp only [ideal, eo, e, withOutput]
  congr 1; funext i
  cases x : v.status i with
  | output a => rw [ho.resolve_right fun s => s i a x]
  | _ => rfl

theorem idle (setup : SetupStep) (k : ¬ Ready E h) (π σ' coins) :
    E.real π G.ids σ' h = ideal E.corrupt G.roles P coins (simulator G P.inputs choice E σ) h := by
  have k := (setup n E G.ids h).idle k
  have s : Silent (play E G.ids (fun _ => .stop) h) := (k _ fun _ => .stop).2
  rw [ideal_eq G P choice σ setup rfl (k _ _).1 (o := ⟨[], fun _ => []⟩) (.inr s), withOutput_silent s, (setup n E G.ids h).real]
  exact (k _ _).1

end Faest.Shamir.Hist
