import Common.Threshold.Statement.VotesForge
import Common.Threshold.Proof.List
import Common.Tools.Calls
/-! # The steps of the votes as programs on the oracles, under any model -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} (code : Ballot N → Bytes) (π : Policy N Γ)

/-- One step of machine `i`, as a program on the oracles alone. -/
def act (i : Fin N) (run : ℕ) (x : Command (VoteTypes N Γ) ⊕ Option (Vote N Γ)) (d : Desk N Γ) :
    Prog Q R ((Option ((Fin N × ℕ) × Vote N Γ) × List (Note (VoteTypes N Γ))) × Desk N Γ) := match x with
  | .inl (.sign r) => if i ∈ r.signers ∧ Sound r then
      (fun s => ((s.map fun s => (r.aux, i, ballotOf r, s), [.release ()]), d)) <$> Γ.sign d.sk (code (ballotOf r))
    else pure ((none, []), d)
  | .inl (.coordinate r) =>
    let d' := { d with request := update d.request run (some r) }
    pure ((none, d'.notes π run false), d')
  | .inl _ => pure ((none, []), d)
  | .inr (some v) => (fun ok : Prop => let d' := if ok then d.take run v else d; ((none, d'.notes π run false), d')) <$>
      Γ.verify (d.pub v.1) (code v.2.1) v.2.2
  | .inr none => pure ((none, d.notes π run true), d)

theorem step_act (bad : Fin N → Prop) (i : Fin N) (run : ℕ) (x) (d : Desk N Γ) :
    ((votes code π).step i run x () d).serve ((votes code π).link bad i) () = (·, ()) <$> act code π i run x d := by
  rcases x with t | v
  · cases t with
    | sign r =>
      by_cases h : i ∈ r.signers ∧ Sound r
      · simp only [act, if_pos h]; rw [serve_onOracles, Pg.map_map]; rfl
      · simp only [act, if_neg h]; rfl
    | _ => rfl
  · cases v with
    | none => rfl
    | some v => simp only [act]; rw [serve_onOracles, Pg.map_map]; rfl

variable {code π} (M : Model (votes code π))
/-- The step may run. -/
abbrev Runs (c : Config (votes code π)) (i : Fin N) (run : ℕ) (x : Command (VoteTypes N Γ) ⊕ Option (Vote N Γ)) : Prop :=
  ¬ c.log.Corrupt i ∧ M.allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
/-- The configuration after a step with the result `y`. -/
def after (c : Config (votes code π)) (i : Fin N) (run : ℕ) (x : Command (VoteTypes N Γ) ⊕ Option (Vote N Γ))
    (y : (Option ((Fin N × ℕ) × Vote N Γ) × List (Note (VoteTypes N Γ))) × Desk N Γ) : Config (votes code π) :=
  ⟨c.log.add (.step i run x y.1.1 y.1.2), fun k => if k = i then y.2 else c.state k, ()⟩
theorem answer_act {c : Config (votes code π)} {i : Fin N} {run : ℕ} {x} (h : Runs M c i run x) :
    M.answer (.step i run x) c = sample (PMF.pure ()) >>= fun _ =>
      (fun y => (some y.1, after c i run x y)) <$> act code π i run x (c.state i) := by
  rw [Model.answer_step _ _ _ _ _ h]
  refine congrArg (fun k => sample (PMF.pure ()) >>= k) (funext fun u => ?_)
  cases u
  obtain ⟨log, st, ⟨⟩⟩ := c
  rw [step_act, Pg.bind_map, Pg.map_eq]
  refine congrArg (fun k => act code π i run x (st i) >>= k) (funext fun y => ?_)
  show Prog.ret _ = Prog.ret _
  congr 2
  unfold after
  congr 1
  funext k
  simp only [update_apply]
  congr

/-- A move keeps the public keys and only adds events. -/
theorem answer_adds (x : Move (votes code π)) (c : Config (votes code π)) :
    Leaves (fun y => y.2.log.pub = c.log.pub ∧ c.log.events ⊆ y.2.log.events) (M.answer x c) := by
  cases x with
  | oracle o => exact leaves_map _ _ (leaves_all _ fun _ => ⟨rfl, fun _ h => h⟩)
  | corrupt i =>
    simp only [Model.answer]
    split_ifs
    · exact ⟨rfl, List.subset_cons_self _ _⟩
    · exact ⟨rfl, fun _ h => h⟩
  | ideal _ y => exact y.elim
  | step i run x =>
    by_cases h : Runs M c i run x
    · rw [answer_act M h]
      exact fun _ => leaves_map _ _ (leaves_all _ fun _ => ⟨rfl, List.subset_cons_self _ _⟩)
    · rw [Model.answer_step_no _ _ _ _ _ h]; exact ⟨rfl, fun _ h => h⟩

/-- What a step does to the requests that its machine coordinates, and when it notes more than a release. -/
theorem act_notes (i : Fin N) (run : ℕ) (x) (d : Desk N Γ) :
    Leaves (fun y => (∀ k r, y.2.request k = some r → d.request k = some r ∨ (k = run ∧ x = .inl (.coordinate r))) ∧
      ∀ n ∈ y.1.2, n = .release () ∨ ∃ r, y.2.request run = some r) (act code π i run x d) := by
  have notes : ∀ (d' : Desk N Γ) t, ∀ n ∈ d'.notes π run t, n = .release () ∨ ∃ r, d'.request run = some r := by
    intro d' t n hn
    unfold Desk.notes at hn
    split at hn
    · rename_i r hr; exact .inr ⟨r, hr⟩
    · simp at hn
  rcases x with t | v
  · cases t with
    | sign r =>
      simp only [act]
      split_ifs
      · exact leaves_map _ _ (leaves_all _ fun _ => ⟨fun _ _ h => .inl h, fun n hn => .inl (List.mem_singleton.1 hn)⟩)
      · exact ⟨fun _ _ h => .inl h, nofun⟩
    | coordinate r =>
      refine ⟨fun k r' h => ?_, notes _ _⟩
      by_cases e : k = run
      · subst e
        simp only [update_self, Option.some.injEq] at h
        exact .inr ⟨rfl, h ▸ rfl⟩
      · simp only [update_of_ne e] at h; exact .inl h
    | _ => exact ⟨fun _ _ h => .inl h, nofun⟩
  · cases v with
    | none => exact ⟨fun _ _ h => .inl h, notes _ _⟩
    | some v =>
      refine leaves_map _ _ (leaves_all _ fun ok => ⟨fun k r h => .inl ?_, notes _ _⟩)
      by_cases e : ok
      · simpa only [if_pos e, Desk.take] using h
      · simpa only [if_neg e] using h

/-- Each run starts once, and a run that notes a key coordinates a request. -/
def KeyInv (c : Config (votes code π)) : Prop :=
  (∀ i run r, (c.state i).request run = some r → c.log.Started i run (.coordinate r)) ∧
  (∀ i run t t', c.log.Started i run t → c.log.Started i run t' → t = t') ∧
  ∀ i run k, c.log.Noted i run (.key k) → ∃ r, c.log.Started i run (.coordinate r)
theorem answer_keyInv (x : Move (votes code π)) (c : Config (votes code π)) (I : KeyInv c) :
    Leaves (fun y => KeyInv y.2) (M.answer x c) := by
  cases x with
  | oracle o => exact leaves_map _ _ (leaves_all _ fun _ => I)
  | corrupt i =>
    simp only [Model.answer]
    split_ifs
    · show KeyInv _
      simpa [KeyInv, Log.Started, Log.Noted, Log.add] using I
    · exact I
  | ideal _ y => exact y.elim
  | step i run x =>
    by_cases h : Runs M c i run x
    · rw [answer_act M h]
      refine fun _ => leaves_map _ _ (leaves_mono _ (act_notes i run x (c.state i)) fun y hy => ?_)
      have old : ∀ {k n t}, c.log.Started k n t → (after c i run x y).log.Started k n t :=
        fun ⟨o, n, e⟩ => ⟨o, n, List.mem_cons_of_mem _ e⟩
      have req : ∀ k n r, ((after c i run x y).state k).request n = some r →
          (after c i run x y).log.Started k n (.coordinate r) := by
        intro k n r hr
        simp only [after] at hr
        split_ifs at hr with e
        · subst e
          rcases hy.1 n r hr with a | ⟨rfl, rfl⟩
          · exact old (I.1 _ _ _ a)
          · exact ⟨_, _, List.mem_cons_self⟩
        · exact old (I.1 _ _ _ hr)
      refine ⟨req, fun k n t t' ⟨o1, n1, h1⟩ ⟨o2, n2, h2⟩ => ?_, fun k n key ⟨x', o', n', h4, h5⟩ => ?_⟩
      · rcases List.mem_cons.mp h1 with e1 | e1 <;> rcases List.mem_cons.mp h2 with e2 | e2
        · cases e1; cases e2; rfl
        · cases e1; exact absurd ⟨o2, n2, e2⟩ (h.2.2 rfl t')
        · cases e2; exact absurd ⟨o1, n1, e1⟩ (h.2.2 rfl t)
        · exact I.2.1 k n t t' ⟨o1, n1, e1⟩ ⟨o2, n2, e2⟩
      · rcases List.mem_cons.mp h4 with e | e
        · cases e
          rcases hy.2 _ h5 with a | ⟨r, a⟩
          · cases a
          · exact ⟨r, req _ _ r (by simpa only [after, if_true] using a)⟩
        · obtain ⟨r, a⟩ := I.2.2 k n key ⟨x', o', n', e, h5⟩
          exact ⟨r, old a⟩
    · rw [Model.answer_step_no _ _ _ _ _ h]; exact I

/-- A move of the game makes one oracle call if it is one, and at most `c` if it is a step. -/
theorem answer_calls {c : ℕ} (hc : Costs Γ c) (x : Move (votes code π)) (g : Config (votes code π)) :
    (M.answer x g).Calls (fun _ => true) ((Move.isOracle x).toNat + c * (Move.isStep x).toNat) := by
  cases x with
  | oracle o => exact (Prog.Calls.call_one _).map.mono (by simp [Move.isOracle])
  | corrupt i => exact Prog.Calls.pure _ _
  | ideal _ y => exact y.elim
  | step i run x =>
    by_cases h : Runs M g i run x
    · rw [answer_act M h]
      refine Prog.Calls.sample_bind fun _ => Prog.Calls.map (Prog.Calls.mono (a := c) ?_ (by simp [Move.isStep]))
      rcases x with t | v
      · cases t with
        | sign r => exact Prog.Calls.ite (hc.2.1 _ _).map (Prog.Calls.pure _ _)
        | _ => exact Prog.Calls.pure _ _
      · cases v with
        | none => exact Prog.Calls.pure _ _
        | some v => exact (hc.2.2 _ _ _).map
    · rw [Model.answer_step_no _ _ _ _ _ h]; exact Prog.Calls.pure _ _

theorem beside_left {α : Type} {p : Prog Q R α} {m : ℕ} (h : p.Calls (fun _ => true) m) :
    (beside (Γ := Γ) p).Calls Sum.isLeft m := by
  simpa [beside] using Prog.Calls.via (k := 1) (o' := Sum.isLeft)
    (g := fun x => call (R := Two R fun _ : Bytes => Option Γ.Sig) (.inl x)) (fun x => Prog.Calls.call_one _) h
theorem beside_right {α : Type} (p : Prog Q R α) (m : ℕ) : (beside (Γ := Γ) p).Calls Sum.isRight m :=
  (Prog.Calls.via (k := 0) (o' := Sum.isRight) (g := fun x => call (R := Two R fun _ : Bytes => Option Γ.Sig) (.inl x))
    (fun _ => Prog.Calls.call_zero rfl _) (Prog.Calls.none p 0)).mono (Nat.zero_le _)

/-- The reduction answers a move as the game does, or by one call of the signing oracle on a command to sign. -/
theorem answerAt_cases (j : Fin N) (x : Move (votes code π)) (g : Config (votes code π)) :
    (answerAt M j x g = beside (M.answer x g) ∧
      ∀ run r, x = .step j run (.inl (.sign r)) → j ∈ r.signers → Sound r → ¬ Runs M g j run (.inl (.sign r))) ∨
    ∃ run r, j ∈ r.signers ∧ Sound r ∧ Runs M g j run (.inl (.sign r)) ∧ ∃ e : x = .step j run (.inl (.sign r)),
      e ▸ answerAt M j x g = (fun s => (some (s.map fun s => (r.aux, j, ballotOf r, s), [.release ()]),
          { g with log := g.log.add (.step j run (.inl (.sign r)) (s.map fun s => (r.aux, j, ballotOf r, s)) [.release ()]) })) <$>
        call (R := Two R fun _ : Bytes => Option Γ.Sig) (.inr (code (ballotOf r))) := by
  cases x with
  | step i run x =>
    rcases x with t | v
    · cases t with
      | sign r =>
        by_cases h : i = j ∧ i ∈ r.signers ∧ Sound r ∧ ¬ g.log.Corrupt i ∧ M.allows g.log i run (.inl (.sign r)) ∧
            ∀ t, ¬ g.log.Started i run t
        · obtain ⟨rfl, h1, h2, h3, h4, h5⟩ := h
          refine .inr ⟨run, r, h1, h2, ⟨h3, h4, fun _ => h5⟩, rfl, ?_⟩
          show answerAt M i _ g = _
          rw [answerAt, if_pos ⟨rfl, h1, h2, h3, h4, h5⟩]
          rfl
        · refine .inl ⟨by rw [answerAt, if_neg h], fun run' r' e a b c => ?_⟩
          cases e
          exact h ⟨rfl, a, b, c.1, c.2.1, c.2.2 rfl⟩
      | _ => exact .inl ⟨rfl, nofun⟩
    · exact .inl ⟨rfl, nofun⟩
  | _ => exact .inl ⟨rfl, nofun⟩

theorem votes_to_euf_cost : VotesToEufCost := by
  intro Q R N Γ _ code π M C A j q s h c hc hA pk
  constructor
  · refine Prog.Calls.bind_le (beside_right _ 0) (b := q) (fun ks => ?_) (by omega)
    refine Prog.Calls.bind_le (a := 1 * q) (b := 0) (Prog.Calls.serve (fun x g => ?_) (hA _).1 _)
      (fun _ => Prog.Calls.pure _ _) (by omega)
    rcases answerAt_cases M j x g with ⟨e, -⟩ | ⟨run, r, -, -, -, rfl, e⟩
    · rw [e]; exact beside_right _ _
    · rw [show answerAt M j _ g = _ from e]; exact (Prog.Calls.call_one _).map
  · refine Prog.Calls.bind_le (beside_left (Prog.Calls.each fun _ => hc.1)) (b := h + c * s) (fun ks => ?_)
      (by rw [Nat.mul_add, Nat.mul_comm N c]; omega)
    have := fun x₀ g₀ => Prog.Calls.serve_sum (o' := Sum.isLeft) (univ : Finset Bool)
      (fun b x => if b then Move.isOracle x else Move.isStep x) (fun b => if b then 1 else c) (h := answerAt M j)
      (fun x g => by
        rcases answerAt_cases M j x g with ⟨e, -⟩ | ⟨run, r, -, -, -, rfl, e⟩
        · rw [e]; simpa using beside_left (answer_calls M hc x g)
        · rw [show answerAt M j _ g = _ from e]; exact (Prog.Calls.call_zero rfl _).map)
      (p := A x₀) (m := fun b => if b then h else s) (fun b _ => by cases b; exacts [(hA x₀).2.1, (hA x₀).2.2]) g₀
    refine Prog.Calls.bind_le (a := h + c * s) (b := 0) ?_ (fun _ => Prog.Calls.pure _ _) (by omega)
    simpa using this _ _
end Common.Threshold.Witness
