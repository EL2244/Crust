import MoulinHelped.Adaptive.OnBytes.Statement
/-! # The parts that are new for helped Moulin

These claims hold by unfolding definitions. They show that the vault of the protocol reads none of the fields kept for the reduction, that the dry run
agrees with the step, and, on lists simpler than those of the game, how a fall states the pads of four rounds and of the deposit. No claim here runs a batch, a deposit or a phase. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Adaptive.OnBytes.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common

/-- With ideal unset, the fall reads neither the links nor the earlier falls, and no call of the vault on a link reads three of the fields that the
link keeps for the reduction. The fourth, the list of peers with changed keys, is not covered. -/
def FieldsUnread : Prop := ∀ G : Setup,
  (∀ (h : Party G) P F F' L L' R R', Vault.answer false (.fall h P F L R) = Vault.answer false (.fall h P F' L' R')) ∧
  ∀ (l : Link G) a b c, let l' : Link G := { l with past := a, fallen := b, rid := c }
    (∀ r p, Vault.answer false (.step l' r p) = Vault.answer false (.step l r p)) ∧
    (∀ e ts msg, Vault.answer false (.fastSign l' e ts msg) = Vault.answer false (.fastSign l e ts msg)) ∧
    Vault.answer false (.owed l') = Vault.answer false (.owed l) ∧ Vault.answer false (.abort l') = Vault.answer false (.abort l) ∧
    ∀ m, Vault.answer false (.audit l' m) = Vault.answer false (.audit l m)
/-- Whether a step of four rounds sends does not depend on its pad, the dry run is the program that tells this, and reading a pad leaves the safe as it
is. That the dry run makes no draw is not claimed here. -/
def DryRunAgrees : Prop := ∀ G : Setup,
  (∀ (_ : Bad) (c : ℕ) (x : Vals) (p : PostCommit G Unit) (s : State G),
    (fun r => (r.1 matches .sent _ : Bool)) <$> State.fastSettle bared c x p s = (fun r => (r.1 matches .sent _ : Bool)) <$> State.fastSettle bared c 0 p s) ∧
  (∀ (c : ℕ) (y : List ℕ × Bytes ⊕ Broadcast G) (x : Vals) (z : Stand G),
    (fun r => (r.1 matches .sent _ : Bool)) <$> fastStep c y x z = (·.1) <$> StepCall.answer (.sends c y) z) ∧
  ∀ (k : Kit G) (s : Safe G) n y h, (·.2) <$> s.answer k true (.onlinePad n y h) =
    (fun _ => s) <$> Safe.prfAt (s.pairs.getD n []) "pad" (y ++ [le 8 (modulus h)])
/-- The first shift that a fall states for the deposit's pad is applied, once, whatever follows it. A pad with no draw is not moved, and a round for which
the fallen parties show no pad states nothing. That both ends of a pair state the same shift is not claimed here. The
first two clauses take a shift at the head of the list, where the lists of the reduction begin with other entries. -/
def ShiftOnce : Prop := ∀ G : Setup,
  (∀ (s : HiddenStore G) (n c m i : ℕ) (y : List Bytes) (h : Bool) (u v : Drawn) (rest : List Pad), s.pairs.getD n (.inr []) = .inl c →
    let x : Place := (1, c, label "pad", encode (y ++ [le 8 (modulus h)])); s.fixed.lookup x = some (.draws m u, i) →
    (s.shifted ((n, y, h, v, true) :: rest) ++ s.fixed).lookup x = some (.draws m fun j => (u j + v j) % m, 0)) ∧
  (∀ (s : HiddenStore G) (n c : ℕ) (y : List Bytes) (h add : Bool) (v : Drawn), s.pairs.getD n (.inr []) = .inl c →
    s.fixed.lookup ((1, c, label "pad", encode (y ++ [le 8 (modulus h)])) : Place) = none → s.shifted [(n, y, h, v, add)] = []) ∧
  ∀ (l : Link G) F (P : List (Party G × Held G)), (∀ y ∈ P, y.2.pads.lookup ⟨l.task, l.past⟩ = none) → l.roundFixes F P = []
/-- The steps send nothing on a start at the cap on parts in runs, a count over all parties. The wire then refuses the move (by reading). -/
def StartRefused : Prop := ∀ (G : Setup) (z : Stand G) (j : Party G) (t : Task G), G.maxRuns ≤ z.w.runs.length →
  (fun r => (r.1 matches .sent _ : Bool)) <$> StepCall.answer (.move (.start j t)) z = pure false

theorem fieldsUnread : FieldsUnread := fun _ => ⟨fun _ _ _ _ _ _ _ _ => by simp [Vault.answer], fun l a b c => by
  intro l'
  have p : l'.pads false = l.pads false := by simp [l', Link.pads]
  have w : l'.repad false = l.repad false := by simp [l', Link.repad, Link.signed]
  have q (e y) : l'.round false e y = l.round false e y := by simp only [Link.round, p]; rfl
  refine ⟨fun r p => ?_, fun e ts msg => ?_, w, rfl, fun _ => rfl⟩
  · simp only [Vault.answer, q]; rfl
  · simp only [Vault.answer, q]⟩
theorem settle_sends {G : Setup} (_ : Bad) (c : ℕ) (x : Vals) (p : PostCommit G Unit) : ∀ s : State G,
    (fun r => (r.1 matches .sent _ : Bool)) <$> State.fastSettle bared c x p s = (fun r => (r.1 matches .sent _ : Bool)) <$> State.fastSettle bared c 0 p s := by
  induction p with
  | ask z k ih =>
    intro s; unfold State.fastSettle
    cases s.runs[c]? with
    | none => rfl
    | some a => simp only [Option.elim]; rw [_root_.map_bind, _root_.map_bind]; exact bind_congr fun y => ih _ _
  | send f k ih =>
    intro s; unfold State.fastSettle
    cases s.runs[c]? with
    | none => rfl
    | some a => simp [bared, State.bare]
  | _ => intro s; rfl
theorem dryRunAgrees : DryRunAgrees := fun G => by
  refine ⟨settle_sends, fun c y x z => ?_, fun k s n y h => by simp [Safe.answer, Safe.drawn]⟩
  have d := settle_sends (G := G) (Bad.of z.fallen)
  cases y with
  | inl y =>
    simp only [StepCall.answer, fastStep, Sum.elim_inl, Functor.map_map, State.openFour]
    split
    · split
      · split_ifs
        · simp only [Functor.map_map]; exact d _ _ _ _
        · simp
      · simp
    · simp
  | inr r =>
    simp only [StepCall.answer, fastStep, Sum.elim_inr, Functor.map_map, State.answer]
    split
    · exact d _ _ _ _
    · simp
theorem shiftOnce : ShiftOnce := fun G => by
  refine ⟨fun s n c m i y h u v rest a => ?_, fun s n c y h add v a b => ?_, fun l F P h => ?_⟩
  · intro x b
    simp only [x] at b ⊢
    simp only [HiddenStore.shifted, List.filter_cons, if_true, List.filterMap_cons, a, Sum.getLeft?_inl, Option.bind_some, b]
    simp
  · cases add
    · simp [HiddenStore.shifted]
    · simp only [HiddenStore.shifted, List.filter_cons, if_true, List.filter_nil, List.filterMap_cons, a, Sum.getLeft?_inl, Option.bind_some, b, List.filterMap_nil]
  · have e (a b : Party G) : ((P.lookup a).bind fun y => (y.pads.lookup ⟨l.task, l.past⟩).map (· b)) = none := by
      cases q : P.lookup a with
      | none => rfl
      | some y =>
        obtain ⟨l₁, l₂, e, -⟩ := List.lookup_eq_some_iff.1 q
        have z := h (a, y) (by simp [e])
        simp only at z
        simp [z]
    simp [Link.roundFixes, e]
theorem startRefused : StartRefused := fun G z j t h => by
  have n : ¬ z.w.runs.length < G.maxRuns := by omega
  simp [StepCall.answer, Stand.answer, Stand.move, begin, n, mode, StateT.run, bind, StateT.bind, pure, StateT.pure]
  rfl
end MoulinHelped.Adaptive.OnBytes.Witness
