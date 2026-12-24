import Rep3.Protocol.Strings
/-! What the simulator and the box read from a history, and that it does not change as the history grows. -/
namespace Faest.Rep3.Three.Hist
variable {E : Setting} {p h : List Action} {i : Party}

theorem joined_mono (s : p <+: h) (j : (joined p i).isSome) : joined h i = joined p i := by
  obtain ⟨t, rfl⟩ := s
  exact List.findSome?_append.trans (Option.or_of_isSome j)

theorem queue_mono (s : p <+: h) (i) : queue p i <+: queue h i := s.filterMap _

theorem sub (s : p <+: h) : Sub (sentOf p) (sentOf h) := fun i => by
  obtain ⟨t, e⟩ := queue_mono s i
  simp only [sentOf, ← e, List.drop_append]; exact List.prefix_append ..

theorem head_mono {a b : List Bits} (s : a <+: b) (n : a ≠ []) : b ≠ [] ∧ b.getD 0 [] = a.getD 0 [] := by
  obtain ⟨t, rfl⟩ := s
  cases a <;> simp_all

theorem allJoined_iff {c} : allJoined c h = true ↔ ∀ i, c ≠ some i → (joined h i).isSome := decide_eq_true_iff

theorem joined_of_all {c} (s : p <+: h) (a : allJoined c p = true) (n : c ≠ some i) : joined h i = joined p i :=
  joined_mono s (allJoined_iff.1 a i n)

theorem allJoined_mono {c} (s : p <+: h) (a : allJoined c p = true) : allJoined c h = true :=
  allJoined_iff.2 fun i n => joined_of_all s a n ▸ allJoined_iff.1 a i n

theorem hidden_honest (E : Setting) : E.corrupt ≠ some E.hidden := by unfold Setting.hidden; cases E.corrupt <;> simp

theorem queue_hide (h : List Action) : queue (h.map Action.hide) = queue h := by
  funext j; rw [queue, List.filterMap_map]; congr 1; funext a; cases a <;> rfl

theorem streams_hide (σ) : streamsAfter E σ (h.map Action.hide) = streamsAfter E σ h := by unfold streamsAfter; rw [queue_hide]

theorem ident_hide (h : List Action) (i) : identOf (h.map Action.hide) i = identOf h i := by
  unfold identOf joined
  induction h with
  | nil => rfl
  | cons a h ih =>
    cases a with
    | join j => by_cases e : j = i <;> simp only [List.map_cons, List.findSome?_cons, Action.hide, e, ite_true, ite_false, ih, Option.getD_some]
    | _ => exact ih

theorem streams_mono (s : p <+: h) (σ j) (a : E.corrupt = some j → queue p (j + 2) ≠ []) (b : E.corrupt = some (j + 2) → queue p j ≠ []) :
    streamsAfter E σ h j = streamsAfter E σ p j := by
  have k (i t) (x : Seed) (a : E.corrupt = some i → queue p t ≠ []) : (if E.corrupt = some i then ofBits 256 ((queue h t).getD 0 []) else x) =
      if E.corrupt = some i then ofBits 256 ((queue p t).getD 0 []) else x := by
    split
    · rw [(head_mono (queue_mono s t) (a ‹_›)).2]
    · rfl
  simp only [streamsAfter, k _ _ _ a, k _ _ _ b]

theorem streams_ready (r : Ready E p) (s : p <+: h) (σ) : streamsAfter E σ h = streamsAfter E σ p := funext fun j =>
  streams_mono s σ j (fun e => (r.2 _ (by simp [e])).2 (by simp [e])) fun e => (r.2 _ (by simp [e])).2 (by simp [e])

theorem extract_mono {P c} {a b : Sent} (s : Sub a b) (x : Supplied P c a) (σ) :
    Supplied P c b ∧ extract (P.inputs c) σ (b (c + 2)) = extract (P.inputs c) σ (a (c + 2)) := by
  rcases x with x | x
  · exact ⟨.inl x, by rw [x]; rfl⟩
  · exact ⟨.inr (head_mono (s _) x).1, by rw [extract, (head_mono (s _) x).2]; rfl⟩

theorem first_of_mono {β : Type} (f : List Action → Option β) (m : ∀ p b, p <+: h → f p = some b → f h = some b) :
    ((List.range (h.length + 1)).findSome? fun n => f (h.take n)) = f h := by
  cases e : List.findSome? _ (List.range (h.length + 1)) with
  | none => simpa using (List.findSome?_eq_none_iff.1 e h.length (by simp)).symm
  | some b =>
    obtain ⟨n, _, e⟩ := List.exists_of_findSome?_eq_some e
    exact (m _ _ (List.take_prefix ..) e).symm

variable (P : Program) (choice : Bits → Choice) (σ : Stream)

open Classical in
theorem supply_eq {c} (e : E.corrupt = some c) : (simulator P.inputs choice E σ).supply h =
    if queue h (c + 1) ≠ [] ∧ Supplied P c (sentOf h) then some (extract (P.inputs c) (streamsAfter E σ h (c + 1)) (sentOf h (c + 2)))
    else none := by
  simp only [simulator, e, Option.elim, Supplied, sentOf]; congr

theorem supply_hide : (simulator P.inputs choice E σ).supply (h.map Action.hide) = (simulator P.inputs choice E σ).supply h := by
  simp only [simulator, queue_hide, streams_hide]

theorem supply_mono (s : p <+: h) {x} (e : (simulator P.inputs choice E σ).supply p = some x) :
    (simulator P.inputs choice E σ).supply h = some x := by
  cases hc : E.corrupt with
  | none => simpa only [simulator, hc, Option.elim] using e
  | some c =>
    rw [supply_eq P choice σ hc] at e ⊢
    split at e
    · rename_i k
      have := extract_mono (sub s) k.2
      rwa [ite_eq_left ⟨(head_mono (queue_mono s _) k.1).1, (this σ).1⟩, (this _).2, streams_mono s σ _ (by simp [hc]) fun _ => k.1]
    · cases e

/-- The inputs of the box, if the simulator supplies `x`. -/
def inputsOf (corrupt : Option Party) (h : List Action) (x : Bits) (i : Party) : BitVec (P.inputs i) :=
  ofBits _ (if corrupt = some i then x else inputOf h i)

theorem inputsOf_mono {c} (s : p <+: h) (a : allJoined c p = true) : inputsOf P c h = inputsOf P c p := by
  funext x i; unfold inputsOf inputOf; split
  · rfl
  · rw [joined_of_all s a ‹_›]

theorem boxOutput_eq (coins) (s : p <+: h) (a : allJoined E.corrupt p = true) : boxOutput E.corrupt P coins (simulator P.inputs choice E σ) h =
    ((simulator P.inputs choice E σ).supply h).map fun x => P.run (inputsOf P E.corrupt p x) coins := by
  have ah := allJoined_mono s a
  simp only [boxOutput, supply_hide]
  rw [← inputsOf_mono P s a]
  refine (first_of_mono (fun p => if allJoined E.corrupt p then
    ((simulator P.inputs choice E σ).supply p).map fun x => P.run (inputsOf P E.corrupt p x) coins else none) fun q b s e => ?_).trans (ite_eq_left ah)
  obtain ⟨a, e⟩ := Option.ite_none_right_eq_some.1 e
  obtain ⟨x, ex, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [ite_eq_left ah, supply_mono P choice σ s ex, inputsOf_mono P s a]; rfl

/-! ## The ideal world -/

def Silent (v : View Result) : Prop := ∀ i out, v.status i ≠ .output out

theorem withOutput_silent {v} (s : Silent v) (o) : withOutput o v = v := by
  refine congrArg (View.mk v.messages) (funext fun i => ?_)
  split
  · exact absurd ‹_› (s i _)
  · rfl

def bodyOf (E : Setting) (C : Choice) (streams : Party → Stream) (sent : Sent) (out : Result) (i : Party) : Proc Result :=
  scripted E.corrupt i (E.corrupt.elim (honestLine (C.path P.inputs out.1) streams) fun c => (C.full P.inputs c streams (fun _ => []) sent out).line i)
    (C.path P.inputs out.1) 0

theorem ideal_eq (setup : SetupStep) {coins out v} (eo : boxOutput E.corrupt P coins (simulator P.inputs choice E σ) h = out)
    (ev : play E (bodyOf P E (choice (identOf h E.hidden)) (streamsAfter E σ h) (sentOf h) ((out.map (·.leak E.corrupt)).getD ([], []))) h = v)
    {o} (ho : out = some o ∨ Silent v) : ideal E.corrupt P coins (simulator P.inputs choice E σ) h = withOutput o v := by
  have e : (simulator P.inputs choice E σ).view (h.map Action.hide) (out.map (·.leak E.corrupt)) =
      ⟨v.messages, fun i => match v.status i with | .waiting => .waiting | .stopped => .stopped | .output _ => .output ()⟩ := by
    have := ident_hide h E.hidden
    rw [identOf] at this
    simp only [simulator, queue_hide, streams_hide, (setup E h).hide, this]
    subst ev; rfl
  simp only [ideal, eo, e, withOutput]
  congr 1; funext i
  cases x : v.status i with
  | output a => rw [ho.resolve_right fun s => s i a x]
  | _ => rfl

theorem idle (setup : SetupStep) (n : ¬ Ready E h) (π σ' coins) :
    E.real π σ' h = ideal E.corrupt P coins (simulator P.inputs choice E σ) h := by
  have k := (setup E h).idle n
  have s : Silent (play E (fun _ => .stop) h) := (k _ fun _ => .stop).2
  rw [ideal_eq P choice σ setup rfl (k _ _).1 (o := ⟨[], fun _ => []⟩) (.inr s), withOutput_silent s, (setup E h).real]
  exact (k _ _).1

end Faest.Rep3.Three.Hist
