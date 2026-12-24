import GyreHelped.Engine.Proof.Carry.Step.Host
/-! # The moves of processes

A process of the planted run moves alike on both tables by the link. A process of another run reads the table only at its run's
places, where the tables agree (`Table.Agree.procStep_eq`), and the planting does not touch it while the game can still end in the
cell: if its run counts at the planted place, the game cannot end in the cell; and while its run does not count, it sends no sealed
list without making it count, and it accepts none, since no honest helper has made an entry of one. -/
noncomputable section
namespace GyreHelped.Engine
open Classical Finset Function Common Polynomial

variable {p : Setup} {L : Layer.LockField} {κ : ℕ} {Q : Type} {R : Q → Type}

/-! ## A process reads its run's places -/

theorem Table.Agree.procStep_eq {r : Run p} {ω ω' : Table p L} (h : Table.Agree r ω ω') (expandA : Rho → Mat) (sl : Key.Slots L)
    (plant : Plant p L) (mv : Move p L) {n : PId} {s : State p L} (hn : s.procRun n = some r) :
    procStep (Q := Q) (R := R) expandA sl plant ω mv n s = procStep expandA sl plant ω' mv n s := by
  cases n with
  | inl n =>
    obtain ⟨x, hx, hr⟩ := Option.map_eq_some_iff.1 hn
    have e : ∀ nm, Proc.streams ω { x with dealNamed := x.dealNamed ++ [nm] } =
        Proc.streams ω' { x with dealNamed := x.dealNamed ++ [nm] } := fun nm => h.streams_proc_eq _ hr
    unfold procStep
    simp only [hx]
    split
    · simp only [e, h.held_eq x hr, h.signAt_eq expandA x hr]
    · rfl
  | inr n =>
    obtain ⟨x, hx, hr⟩ := Option.map_eq_some_iff.1 hn
    cases hp : x.party with
    | inl j =>
      have e1 : keyLast sl ω mv = fun c y => if y = x then keyLast sl ω' mv c y else keyLast sl ω mv c y := by
        funext c y
        split_ifs with hy
        · subst hy
          unfold keyLast Proc.toHolders
          rw [h.maskStreams_eq y hr]
        · rfl
      have e2 : keySent sl ω x j = keySent sl ω' x j := by
        funext k nm cnt
        unfold keySent
        dsimp only
        rw [h.formsSent_eq sl { x with dealNamed := x.dealNamed ++ [nm] } hr,
          h.streams_proc_eq { x with dealNamed := x.dealNamed ++ [nm] } hr]
      rw [procStep_key expandA sl plant ω mv hx hp, procStep_key expandA sl plant ω' mv hx hp, e1, e2,
        h.keyAt_eq expandA sl x hr, h.held_eq x hr]
      simp only [if_true]
    | inr i =>
      have e : ∀ nm, formsSent sl ω { x with dealNamed := nm } = formsSent sl ω' { x with dealNamed := nm } :=
        fun nm => h.formsSent_eq sl _ hr
      unfold procStep
      simp only [hx]
      split
      · rename_i j hj; cases hp.symm.trans hj
      · simp only [e]

/-! ## What a helper sends of a sealed list -/

section Own
variable {α : Type} (r : Run p) (own own' : List (Input 1) → List Fq → List Fq) (j : Fin p.M) (cv : ℕ → ℕ → Fq)
  (sent : ℕ → (Role p → ℕ → Fq) → Deal.Count → List (List Fq)) (c : Plan 1 Fq α) (mv : Move p L) (x : Proc p 1) (said : Log p)
/-- Whatever a helper sends of a sealed list, its step makes the same calls. -/
theorem stepPlan_own_twin : TwinD (fun _ _ => True) (stepPlan (Q := Q) (R := R) (keyMarks r own) j cv sent c mv x said)
    (stepPlan (Q := Q) (R := R) (keyMarks r own') j cv sent c mv x said) := by
  unfold stepPlan
  split
  · exact .ret trivial
  · split
    case h_9 => exact .ask fun _ => .ret trivial
    all_goals exact .ret trivial
/-- A helper that sends no sealed list, with no entry of a sealed list of its run in the log, steps alike whatever it would send
of one: it accepts none, since an honest helper's entry is missing. -/
theorem stepPlan_own_eq (hs : x.halted = false → ¬ ∃ m v k, mv = .send m ∧ c = .sealed v k)
    (hno : ∀ a V v, (a, Said.sealed r V v) ∉ said) (hj : j ∉ p.Ch) :
    stepPlan (Q := Q) (R := R) (keyMarks r own) j cv sent c mv x said = stepPlan (keyMarks r own') j cv sent c mv x said := by
  have no : ∀ Ls : Fin p.M → List Fq, ¬ ∀ a, a ∉ p.Ch → (a, Said.sealed r x.view (Ls a)) ∈ said :=
    fun Ls h => hno _ _ _ (h j hj)
  unfold stepPlan
  split
  · rfl
  rename_i hh
  split
  case h_10 => exact absurd ⟨_, _, _, rfl, rfl⟩ (hs (by simpa using hh))
  case h_11 => simp only [keyMarks, no, and_false, if_false]
  all_goals rfl
end Own

/-! ## The twin -/

section Twin
variable {H : Bytes → Out} {expandA : Rho → Mat} {sl : Key.Slots L} {ω₁ : Table p L} {s π : State p L}
/-- The planting leaves a process of a run other than the planted one alone, while the game can still end in the cell. -/
theorem procStep_unplanted (hr : Reached H expandA sl ω₁ s) {gp : ℕ}
    (pk : (Rho × Mat) × Vec 6 Fq) (ω ω' : Table p L) (mv : Move p L) {n : PId} {r : Run p} (hn : s.procRun n = some r)
    (hg : π.born[gp]? ≠ some r) :
    TwinD (fun y y' => Later H expandA sl ω₁ y.2 π → y = y')
      (procStep (Q := Q) (R := R) expandA sl (fun _ _ _ _ v => v) ω mv n s) (procStep expandA sl (planting gp pk ω') ω mv n s) := by
  cases n with
  | inl n => exact (TwinD.refl' _).mono fun _ _ h _ => h
  | inr n =>
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hn
    cases hp : x.party with
    | inr i =>
      have e : procStep (Q := Q) (R := R) expandA sl (planting gp pk ω') ω mv (.inr n) s =
          procStep expandA sl (fun _ _ _ _ v => v) ω mv (.inr n) s := by
        unfold procStep
        simp only [hx, hp]
      rw [e]
      exact (TwinD.refl' _).mono fun _ _ h _ => h
    | inl j =>
      have hj : j ∉ p.Ch := by have := (hr.core.key x (List.mem_of_getElem? hx)).honest; rw [hp] at this; exact this
      rw [procStep_key expandA sl _ ω mv hx hp, procStep_key expandA sl _ ω mv hx hp]
      obtain ⟨b, l, e, hb, hl, hs⟩ := keyPre_spec mv (x.keyAt expandA sl ω x.view) x j s
      generalize keyPre sl mv (x.keyAt expandA sl ω x.view) x j s = s₀ at e ⊢
      by_cases hP : s₀.Planted gp x.run
      swap
      · have e' : (fun V v => planting gp pk ω' s₀ x.run V j v) = fun _ v => v := by
          funext V v; unfold planting; rw [if_neg hP]
        rw [e']
        exact (TwinD.refl' _).mono fun _ _ h _ => h
      by_cases hm : x.run ∈ s₀.born
      · refine (stepPlan_own_twin _ _ _ _ _ _ _ _ _ _).map fun a a' _ hl => absurd ?_ hg
        unfold State.Planted at hP
        rw [if_pos hm] at hP
        obtain ⟨u, hu⟩ := hl.extends.born
        rw [← hu]
        exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 hP).1).trans hP
      · subst e
        rw [stepPlan_own_eq x.run _ (fun V v => planting gp pk ω' _ x.run V j v) j _ _ _ mv x _ (fun hh h => hm (hs hh h))
          (fun a V v h => ?_) hj]
        · exact (TwinD.refl' _).mono fun _ _ h _ => h
        rcases List.mem_append.1 h with h | h
        · obtain ⟨i, h⟩ := hl _ h; cases h
        · exact hm (hb.subset (hr.bornInv.sealed a _ V v h))

/-- A move of a process, on linked tables: the game's host on the two tables are twins with equal results while the game can still
end in the cell. -/
theorem procStep_twin {n gp : ℕ} {x : Draws p L n} (hL : Linked H expandA sl gp n π ω₁ x) (hr : Reached H expandA sl ω₁ s)
    (mv : Move p L) (m : PId)
    (hpl : ∀ r, π.born[gp]? = some r → s.procRun m = some r →
      TwinD (fun y y' => Later H expandA sl ω₁ y.2 π → y = y')
        (procStep (Q := Empty) (R := fun _ => Unit) expandA sl (fun _ _ _ _ v => v) ω₁ mv m s)
        (procStep expandA sl (planting gp (x.pk expandA) x.1) x.1 mv m s)) :
    TwinD (fun y y' => Later H expandA sl ω₁ y.2 π → y = y')
      (procStep (Q := Empty) (R := fun _ => Unit) expandA sl (fun _ _ _ _ v => v) ω₁ mv m s)
      (procStep expandA sl (planting gp (x.pk expandA) x.1) x.1 mv m s) := by
  cases hm : s.procRun m with
  | none =>
    cases m with
    | inl m =>
      have hx : s.batches[m]? = none := Option.map_eq_none_iff.1 hm
      unfold procStep
      simp only [hx]
      exact .ret fun _ => rfl
    | inr m =>
      have hx : s.keys[m]? = none := Option.map_eq_none_iff.1 hm
      unfold procStep
      simp only [hx]
      exact .ret fun _ => rfl
  | some r =>
    by_cases hg : π.born[gp]? = some r
    · exact hpl r hg hm
    · rw [(hL.agree r hg).procStep_eq expandA sl _ mv hm]
      exact procStep_unplanted hr _ _ _ mv hm hg
end Twin

/-- **Moves of processes** are steps of the link. -/
theorem stepProc : StepProc := by
  intro p L sl H expandA gp n π ω₁ x _ hL mv hq s w hr hl hb
  have planted : ∀ (mv : Move p L) (m : PId), mv.proc = some m → ∀ r, π.born[gp]? = some r → s.procRun m = some r →
      TwinD (fun y y' => Later H expandA sl ω₁ y.2 π → y = y') (answer (Q := Empty) (R := fun _ => Unit) H expandA sl ω₁ mv s)
        (answerWith H expandA sl (planting gp (x.pk expandA) x.1) x.1 mv s) := fun mv m h0 r h1 h3 =>
    (hL.procs r s mv m h1 hr hl h0 h3).mono fun _ _ h hl' => by first | exact h hl' | exact h
  have via := fun (sh : Label p → ℕ → Fin p.M → Fin p.N → Layer.Share L p.N) (mv : Move p L) (m : PId) =>
    procStep_via (Q := Empty) (R := fun _ => Unit) expandA sl (fun _ _ _ _ v => v) (fun
      | .inl e => e.elim
      | .inr z => shiftReply sh z <$> call (R := Two (fun _ : Empty => Unit) Oracle.Reply) (.inr z)) (fun _ => id_map _) ω₁ mv m s
  have frame : ∀ (mv : Move p L) (m : PId), Leaves (fun y => Frame s y.2)
      (procStep (Q := Empty) (R := fun _ => Unit) expandA sl (fun _ _ _ _ v => v) ω₁ mv m s) := fun mv m =>
    leaves_mono (procStep_frame expandA sl _ ω₁ mv m s hr.bornInv) fun _ h => h.1
  cases mv with
  | coin _ | oracle _ | start _ _ _ | keygen _ _ | join _ _ | handoff _ _ _ | nonce _ | accept _ _ _ | receive _ _ _
  | round1 _ _ _ | round2 _ _ _ | round3 _ _ _ _ => cases hq
  | deal m nm =>
    exact twin_of_host hr hb (by simp) (fun sh => via sh (.deal m nm) m) (fun _ _ => rfl) (frame (.deal m nm) m)
      (procStep_twin hL hr (.deal m nm) m (planted (.deal m nm) m rfl))
  | take m nm got =>
    exact twin_of_host hr hb (by simp) (fun sh => via sh (.take m nm got) m) (fun _ _ => rfl) (frame (.take m nm got) m)
      (procStep_twin hL hr (.take m nm got) m (planted (.take m nm got) m rfl))
  | send m =>
    exact twin_of_host hr hb (by simp) (fun sh => via sh (.send m) m) (fun _ _ => rfl) (frame (.send m) m)
      (procStep_twin hL hr (.send m) m (planted (.send m) m rfl))
  | shown m o =>
    exact twin_of_host hr hb (by simp) (fun sh => via sh (.shown m o) m) (fun _ _ => rfl) (frame (.shown m o) m)
      (procStep_twin hL hr (.shown m o) m (planted (.shown m o) m rfl))
  | echo m =>
    exact twin_of_host hr hb (by simp) (fun sh => via sh (.echo m) m) (fun _ _ => rfl) (frame (.echo m) m)
      (procStep_twin hL hr (.echo m) m (planted (.echo m) m rfl))
  | pass m =>
    exact twin_of_host hr hb (by simp) (fun sh => via sh (.pass m) m) (fun _ _ => rfl) (frame (.pass m) m)
      (procStep_twin hL hr (.pass m) m (planted (.pass m) m rfl))
  | lists m Ls =>
    exact twin_of_host hr hb (by simp) (fun sh => via sh (.lists m Ls) m) (fun _ _ => rfl) (frame (.lists m Ls) m)
      (procStep_twin hL hr (.lists m Ls) m (planted (.lists m Ls) m rfl))
  | sealed m Ls =>
    exact twin_of_host hr hb (by simp) (fun sh => via sh (.sealed m Ls) m) (fun _ _ => rfl) (frame (.sealed m Ls) m)
      (procStep_twin hL hr (.sealed m Ls) m (planted (.sealed m Ls) m rfl))
  | toss m =>
    exact twin_of_host hr hb (by simp) (fun sh => via sh (.toss m) m) (fun _ _ => rfl) (frame (.toss m) m)
      (procStep_twin hL hr (.toss m) m (planted (.toss m) m rfl))
end GyreHelped.Engine
