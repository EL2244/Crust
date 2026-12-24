import Common.Threshold.Statement.Lists
import Common.Threshold.Proof.Serve
import Common.Threshold.Proof.Control
/-! # Proof that the list meets the highest level -/
noncomputable section
namespace Common.Threshold.Witness
open Classical Finset Function Common

variable {Q : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R}

section Answer
variable {τ : Types} {O : Type} {RO : O → Type} {S : Scheme τ O RO} (M : Model S)
theorem Model.answer_step (g : Config S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In)
    (h : ¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t)) :
    M.answer (.step i run x) g = (sample S.coins >>= fun c0 => (S.step i run x c0 (g.state i)).serve (S.link g.log.Corrupt i) g.shared >>=
      fun r => pure (some r.1.1, ⟨g.log.add (.step i run x r.1.1.1 r.1.1.2), update g.state i r.1.2, r.2⟩)) := by
  rw [Model.answer, if_pos h]
theorem Model.answer_step_no (g : Config S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In)
    (h : ¬ (¬ g.log.Corrupt i ∧ M.allows g.log i run x ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t))) :
    M.answer (.step i run x) g = pure (none, g) := by
  rw [Model.answer, if_neg h]
theorem Model.answer_corrupt_static (f : Committee τ → ℕ) (g : Config S) (i : τ.Id) :
    (Model.static (S := S) f).answer (.corrupt i) g = pure (none, g) := by
  simp [Model.answer, Model.static]
end Answer

section Sim
variable (code : Statement N → Bytes) (j : Fin N) (pk : Γ.PK) (sk : Γ.SK)

/-- An event of the reduction's game, read as one of the real game. -/
def cvE : Event (listAt (Γ := Γ) code j pk) → Event (list (Γ := Γ) code)
  | .step i run x o n => .step i run x o n
  | .corrupt i => .corrupt i
def cvL (l : Log (listAt (Γ := Γ) code j pk)) : Log (list (Γ := Γ) code) := ⟨l.pub, l.events.map (cvE code j pk)⟩
/-- The real configuration that a configuration of the reduction and the signing oracle's log stand for: party `j` holds
the challenge's secret key. -/
def φ (s : Config (listAt (Γ := Γ) code j pk) × List (Bytes × Option Γ.Sig)) : Config (list (Γ := Γ) code) :=
  ⟨cvL code j pk s.1.log, update s.1.state j (some sk), ()⟩

theorem cvL_corrupt (l : Log (listAt (Γ := Γ) code j pk)) (i : Fin N) : (cvL code j pk l).Corrupt i ↔ l.Corrupt i := by
  simp only [cvL, Log.Corrupt, List.mem_map]
  constructor
  · rintro ⟨e, he, h⟩; cases e with
    | step => simp [cvE] at h
    | corrupt i' => simp [cvE] at h; subst h; exact he
  · intro h; exact ⟨_, h, rfl⟩
theorem cvL_started (l : Log (listAt (Γ := Γ) code j pk)) (i : Fin N) (run : ℕ) (t : Command (ListTypes N Γ)) :
    (cvL code j pk l).Started i run t ↔ l.Started i run t := by
  simp only [cvL, Log.Started, List.mem_map]
  constructor
  · rintro ⟨o, n, e, he, h⟩; cases e with
    | step i' r' x' o' n' => simp [cvE] at h; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h; exact ⟨_, _, he⟩
    | corrupt => simp [cvE] at h
  · rintro ⟨o, n, h⟩; exact ⟨o, n, _, h, rfl⟩

/-- Calls of the hash oracles pass the signing oracle unchanged. -/
theorem up_serve {α : Type} (p : Prog Q R α) (L : List (Bytes × Option Γ.Sig)) :
    (p.via fun x => call (R := Two R fun _ : Bytes => Option Γ.Sig) (Sum.inl x)).serve (Γ.oracle sk) L = (fun a => (a, L)) <$> p := by
  induction p with
  | ret a => rfl
  | draw p f ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x f ih =>
    show (call (R := Two R fun _ : Bytes => Option Γ.Sig) (Sum.inl x) >>= fun r => (f r).via _).serve (Γ.oracle sk) L = _
    rw [Pg.serve_bind]
    show ((fun r => (r, L)) <$> call x >>= fun r => ((f r.1).via _).serve (Γ.oracle sk) r.2) = _
    rw [Pg.bind_map]
    exact congrArg (Prog.ask x) (funext fun r => ih r)

/-- What the signing oracle's log gains at a step of party `i` on `x` that gives the signature `y`. -/
def extend (i : Fin N) (x : Command (ListTypes N Γ) ⊕ (ListTypes N Γ).Sig) (y : Option Γ.Sig) (L : List (Bytes × Option Γ.Sig)) :
    List (Bytes × Option Γ.Sig) :=
  if i = j then (match x with
    | .inl (.sign r) => (statementFor i r).elim L fun st => (code st, y) :: L
    | _ => L) else L
/-- A step in the reduction, served by the signing oracle, is the real step of the party that holds the challenge key. -/
theorem step_sim (bad bad' : Fin N → Prop) (i : Fin N) (run : ℕ) (x : Command (ListTypes N Γ) ⊕ (ListTypes N Γ).Sig) (st : Option Γ.SK)
    (L : List (Bytes × Option Γ.Sig)) :
    (((listAt (Γ := Γ) code j pk).step i run x () st).serve ((listAt (Γ := Γ) code j pk).link bad i) ()).serve (Γ.oracle sk) L =
      (fun r => ((((r.1.1.1, r.1.1.2), st), ()), extend code j i x r.1.1.1 L)) <$>
        ((list (Γ := Γ) code).step i run x () (if i = j then some sk else st)).serve ((list (Γ := Γ) code).link bad' i) () := by
  rcases x with ((_ | _ | r | _ | _) | _)
  all_goals try (simp only [extend]; split_ifs <;> rfl)
  cases h : statementFor i r with
  | none => simp only [extend]; split_ifs <;> simp [h] <;> rfl
  | some st0 =>
    have e1 : (listAt (Γ := Γ) code j pk).step i run (.inl (.sign r)) () st = (fun s => ((s, [Note.release ()]), st)) <$>
        onOracles (Ask := Empty) (Ans := fun _ => Unit) ((if i = j then call (R := Two R fun _ : Bytes => Option Γ.Sig) (Sum.inr (code st0))
          else st.elim (pure none) fun sk' => (Γ.sign sk' (code st0)).via fun x => call (R := Two R fun _ : Bytes => Option Γ.Sig) (Sum.inl x))) := by
      simp only [h]
    have e2 : (list (Γ := Γ) code).step i run (.inl (.sign r)) () (if i = j then some sk else st) =
        (fun s => ((s, [Note.release ()]), if i = j then some sk else st)) <$>
        onOracles (Ask := Empty) (Ans := fun _ => Unit) ((if i = j then some sk else st).elim (pure none) fun sk' => Γ.sign sk' (code st0)) := by
      simp only [h]
    rw [e1, e2, serve_onOracles, serve_onOracles, Pg.serve_map, Pg.map_map]
    by_cases hij : i = j
    · subst hij
      simp only [if_true, Option.elim, extend, h]
      show (fun r => _) <$> ((fun s => (s, (code st0, s) :: L)) <$> Γ.sign sk (code st0) >>= fun r => Prog.ret (r.1, r.2)) = _
      rw [Pg.bind_map, Pg.map_eq, Pg.map_eq, Pg.bind_assoc]; rfl
    · simp only [hij, if_false, extend]
      cases st with
      | none => rfl
      | some sk' => simp only [Option.elim]; rw [up_serve, Pg.map_map]; rfl

/-- A step of the list leaves the party's state as it was. -/
theorem real_step_keeps (bad : Fin N → Prop) (i : Fin N) (run : ℕ) (x : Command (ListTypes N Γ) ⊕ (ListTypes N Γ).Sig) (st : Option Γ.SK) :
    ((list (Γ := Γ) code).step i run x () st).serve ((list (Γ := Γ) code).link bad i) () =
      (fun r => ((r.1.1, st), ())) <$> ((list (Γ := Γ) code).step i run x () st).serve ((list (Γ := Γ) code).link bad i) () := by
  rcases x with ((_ | _ | r | _ | _) | _)
  all_goals try rfl
  cases h : statementFor i r with
  | none => simp [h]; rfl
  | some st0 =>
    have e2 : (list (Γ := Γ) code).step i run (.inl (.sign r)) () st =
        (fun s => ((s, [Note.release ()]), st)) <$> onOracles (Ask := Empty) (Ans := fun _ => Unit) (st.elim (pure none) fun sk' => Γ.sign sk' (code st0)) := by
      simp only [h]
    rw [e2, serve_onOracles, Pg.map_map]; rfl

/-- What the signing oracle's log gains at a move, read from the move and the game's reply. -/
def track : (x : Move (list (Γ := Γ) code)) → Move.Reply x → List (Bytes × Option Γ.Sig) → List (Bytes × Option Γ.Sig)
  | .step i _ y, some (o, _), L => extend code j i y o L
  | _, _, L => L

/-- A move of the real game at the real configuration is the matching move of the reduction, served by the signing oracle. -/
theorem answer_sim (x : Move (list (Γ := Γ) code)) (s : Config (listAt (Γ := Γ) code j pk) × List (Bytes × Option Γ.Sig)) :
    (fun r => (r.1, (r.2, track code j x r.1 s.2))) <$> (listModel (Γ := Γ) code).answer x (φ code j pk sk s) =
      (fun r => (r.1, (φ code j pk sk r.2, r.2.2))) <$> ((fun r => (r.1.1, (r.1.2, r.2))) <$>
        ((atMove code j pk x).serve (Model.static (S := listAt (Γ := Γ) code j pk) fun c => c.T - 1).answer s.1).serve (Γ.oracle sk) s.2) := by
  obtain ⟨c, L⟩ := s
  cases x with
  | oracle y => rfl
  | corrupt i =>
    rw [listModel, Model.answer_corrupt_static, atMove, Pg.serve_call, Model.answer_corrupt_static, Pg.serve_pure]
    rfl
  | ideal _ y => exact y.elim
  | step i run y =>
    have hc : (¬ (φ code j pk sk (c, L)).log.Corrupt i ∧ (listModel (Γ := Γ) code).allows (φ code j pk sk (c, L)).log i run y ∧
        (y.isLeft → ∀ t, ¬ (φ code j pk sk (c, L)).log.Started i run t)) ↔
        (¬ c.log.Corrupt i ∧ (Model.static (S := listAt (Γ := Γ) code j pk) fun c => c.T - 1).allows c.log i run y ∧
        (y.isLeft → ∀ t, ¬ c.log.Started i run t)) := by
      simp only [φ, cvL_corrupt, cvL_started]; exact Iff.rfl
    by_cases h : ¬ c.log.Corrupt i ∧ (Model.static (S := listAt (Γ := Γ) code j pk) fun c => c.T - 1).allows c.log i run y ∧
        (y.isLeft → ∀ t, ¬ c.log.Started i run t)
    · rw [Model.answer_step _ _ _ _ _ (hc.mpr h), atMove, Pg.serve_call, Model.answer_step _ _ _ _ _ h]
      have hs : (φ code j pk sk (c, L)).state i = if i = j then some sk else c.state i := by
        simp only [φ, update_apply]
      obtain ⟨log, state, ⟨⟩⟩ := c
      rw [hs, Pg.serve_bind, Pg.serve_sample]
      show (Prog.draw (PMF.pure ()) fun c0 => _) = _ <$> _ <$> (Prog.draw (PMF.pure ()) fun b => Prog.ret (b, L) >>= _)
      rw [Pg.map_eq, Pg.map_eq]
      show (Prog.draw (PMF.pure ()) fun c0 => _) = Prog.draw (PMF.pure ()) fun b => _
      congr 1; funext u; cases u
      simp only [Pg.ret_bind]
      rw [Pg.serve_bind, step_sim code j pk sk log.Corrupt (φ code j pk sk (⟨log, state, ()⟩, L)).log.Corrupt i run y (state i) L]
      conv_lhs => rw [real_step_keeps code _ i run y]
      generalize Prog.serve ((list (Γ := Γ) code).link (φ code j pk sk (⟨log, state, ()⟩, L)).log.Corrupt i)
        ((list (Γ := Γ) code).step i run y () (if i = j then some sk else state i)) () = RS
      simp only [Pg.bind_eq, Pg.bind_assoc, Pg.bind_map, Pg.map_eq, Pg.ret_bind, Pg.bind_ret_left, Pg.pure_eq,
        Pg.serve_pure, Function.comp_apply]
      refine congrArg (fun k => RS >>= k) (funext fun r => ?_)
      show Prog.ret (some r.1.1, _, _) = Prog.ret (some r.1.1, φ code j pk sk (_, _), _)
      congr 3
      show Config.mk _ _ _ = Config.mk _ _ _
      congr 1
      funext k
      simp only [φ, update_apply]
      by_cases hk : k = j <;> by_cases hi : k = i <;> simp_all
    · rw [Model.answer_step_no _ _ _ _ _ (fun h' => h (hc.mp h')), atMove, Pg.serve_call, Model.answer_step_no _ _ _ _ _ h,
        Pg.serve_pure]
      rfl

/-- The real game, with the signing oracle's log kept beside it from the moves. -/
def realHost (x : Move (list (Γ := Γ) code)) (t : Config (list (Γ := Γ) code) × List (Bytes × Option Γ.Sig)) :
    Prog Q R (Move.Reply x × (Config (list (Γ := Γ) code) × List (Bytes × Option Γ.Sig))) :=
  (fun r => (r.1, (r.2, track code j x r.1 t.2))) <$> (listModel (Γ := Γ) code).answer x t.1

/-- What the game keeps true. The public keys do not change and the first events stay in the log. Each entry of the
signing oracle's log is a statement on which party `j` started a request and released. No step notes a key, a release is
noted only at the start of a request that names the party as a signer, and each run has at most one start. -/
def Inv (p₀ : Fin N → Γ.PK) (E₀ : List (Event (list (Γ := Γ) code))) (t : Config (list (Γ := Γ) code) × List (Bytes × Option Γ.Sig)) : Prop :=
  t.1.log.pub = p₀ ∧ (∀ e ∈ E₀, e ∈ t.1.log.events) ∧ (∀ p ∈ t.2, ∃ r st run, statementFor j r = some st ∧ p.1 = code st ∧
    t.1.log.Started j run (.sign r) ∧ t.1.log.Noted j run (.release ())) ∧ (∀ i run k, ¬ t.1.log.Noted i run (.key k)) ∧
  (∀ i run x o n y, Event.step i run x o n ∈ t.1.log.events → Note.release y ∈ n → ∃ r, x = .inl (.sign r) ∧ i ∈ r.signers) ∧
  ∀ i run c c', t.1.log.Started i run c → t.1.log.Started i run c' → c = c'

theorem inv_add (p₀ : Fin N → Γ.PK) (E₀ : List (Event (list (Γ := Γ) code))) (t : Config (list (Γ := Γ) code) × List (Bytes × Option Γ.Sig))
    (ht : Inv code j p₀ E₀ t) (i : Fin N) (run : ℕ) (x : Command (ListTypes N Γ) ⊕ (ListTypes N Γ).Sig) (o : Option Γ.Sig)
    (n : List (Note (ListTypes N Γ))) (hn : ∀ k, Note.key k ∉ n)
    (hr : ∀ y, Note.release y ∈ n → ∃ r, x = .inl (.sign r) ∧ i ∈ r.signers)
    (hs : x.isLeft → ∀ c, ¬ t.1.log.Started i run c) (s : Fin N → Option Γ.SK) :
    Inv code j p₀ E₀ (⟨t.1.log.add (.step i run x o n), s, ()⟩, t.2) := by
  refine ⟨ht.1, fun e' he' => List.mem_cons_of_mem _ (ht.2.1 e' he'), fun p hp => ?_, fun i' run' k ⟨x', o', n', h4, h5⟩ => ?_,
    fun i' run' x' o' n' y' he hy => ?_, fun i' run' c c' ⟨o1, n1, h1⟩ ⟨o2, n2, h2⟩ => ?_⟩
  · obtain ⟨r, st, run, h1, h2, ⟨o, n, h3⟩, ⟨x, o', n', h4, h5⟩⟩ := ht.2.2.1 p hp
    exact ⟨r, st, run, h1, h2, ⟨o, n, List.mem_cons_of_mem _ h3⟩, ⟨x, o', n', List.mem_cons_of_mem _ h4, h5⟩⟩
  · rcases List.mem_cons.mp h4 with h | h
    · cases h; exact hn k h5
    · exact ht.2.2.2.1 i' run' k ⟨x', o', n', h, h5⟩
  · rcases List.mem_cons.mp he with h | h
    · cases h; exact hr y' hy
    · exact ht.2.2.2.2.1 i' run' x' o' n' y' h hy
  · rcases List.mem_cons.mp h1 with e1 | e1 <;> rcases List.mem_cons.mp h2 with e2 | e2
    · cases e1; cases e2; rfl
    · cases e1; exact absurd ⟨o2, n2, e2⟩ (hs rfl c')
    · cases e2; exact absurd ⟨o1, n1, e1⟩ (hs rfl c)
    · exact ht.2.2.2.2.2 i' run' c c' ⟨o1, n1, e1⟩ ⟨o2, n2, e2⟩

/-- What a step that signs nothing notes: the signature that the network hands it, if any. -/
def plainNotes : Command (ListTypes N Γ) ⊕ (ListTypes N Γ).Sig → List (Note (ListTypes N Γ))
  | .inr s => [.signature s]
  | _ => []
theorem step_plain (i : Fin N) (run : ℕ) (y : Command (ListTypes N Γ) ⊕ (ListTypes N Γ).Sig) (st : Option Γ.SK)
    (hy : ∀ r, y = .inl (.sign r) → statementFor i r = none) :
    (list (Γ := Γ) code).step i run y () st = pure ((none, plainNotes y), st) := by
  rcases y with ((_ | _ | r | _ | _) | _)
  all_goals try rfl
  show (match statementFor i r with | some st' => _ | none => _) = _
  rw [hy r rfl]
  rfl

theorem inv_host (p₀ : Fin N → Γ.PK) (E₀ : List (Event (list (Γ := Γ) code))) (x : Move (list (Γ := Γ) code))
    (t : Config (list (Γ := Γ) code) × List (Bytes × Option Γ.Sig)) (ht : Inv code j p₀ E₀ t) :
    Leaves (fun r => Inv code j p₀ E₀ r.2) (realHost code j x t) := by
  obtain ⟨⟨log, state, ⟨⟩⟩, G⟩ := t
  unfold realHost
  apply leaves_map
  cases x with
  | oracle y => exact leaves_map _ _ (leaves_all _ fun _ => ht)
  | corrupt i => rw [listModel, Model.answer_corrupt_static]; exact ht
  | ideal _ y => exact y.elim
  | step i run y =>
    by_cases h : ¬ log.Corrupt i ∧ (listModel (Γ := Γ) code).allows log i run y ∧ (y.isLeft → ∀ t, ¬ log.Started i run t)
    · rw [Model.answer_step _ _ _ _ _ h]
      refine leaves_bind _ _ (fun _ => leaves_bind _ _ ?_)
      by_cases hs : ∃ r, y = .inl (.sign r) ∧ statementFor i r ≠ none
      · obtain ⟨r, rfl, hr⟩ := hs
        obtain ⟨st0, hr⟩ := Option.ne_none_iff_exists'.mp hr
        have e2 : (list (Γ := Γ) code).step i run (.inl (.sign r)) () (state i) =
            (fun s => ((s, [Note.release ()]), state i)) <$> onOracles (Ask := Empty) (Ans := fun _ => Unit)
              ((state i).elim (pure none) fun sk' => Γ.sign sk' (code st0)) := by simp only [hr]
        rw [e2, serve_onOracles]
        refine leaves_map _ _ (leaves_all _ fun a => ?_)
        have hi : i ∈ r.signers := by unfold statementFor at hr; split_ifs at hr with h'; exact h'
        have base := inv_add code j p₀ E₀ _ ht i run (.inl (.sign r)) a [Note.release ()] (by simp)
          (fun _ _ => ⟨r, rfl, hi⟩) h.2.2 (update state i (state i))
        by_cases hij : i = j
        · subst hij
          refine ⟨base.1, base.2.1, fun p hp => ?_, base.2.2.2⟩
          simp only [track, extend, if_true, hr, Option.elim, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact ⟨r, st0, run, hr, rfl, ⟨_, _, List.mem_cons_self⟩, ⟨_, _, _, List.mem_cons_self, List.mem_cons_self⟩⟩
          · exact base.2.2.1 p hp
        · show Inv code j p₀ E₀ (_, _)
          simp only [track, extend, if_neg hij]
          exact base
      · push Not at hs
        rw [step_plain code i run y _ hs, Pg.serve_pure]
        show Inv code j p₀ E₀ (_, _)
        have hG : track code j (.step i run y) (some (none, plainNotes y)) G = G := by
          simp only [track, extend]; split_ifs
          · rcases y with ((_ | _ | r | _ | _) | _) <;> simp_all
          · rfl
        rw [hG]
        exact inv_add code j p₀ E₀ _ ht i run y none (plainNotes y) (by cases y <;> simp [plainNotes])
          (by cases y <;> simp [plainNotes]) h.2.2 _
    · rw [Model.answer_step_no _ _ _ _ _ h]; exact ht

/-- The reduction's set-up, as a program that calls only the hash oracles. -/
def setupSim : Prog Q R ((Fin N → Γ.PK) × (Fin N → Option Γ.SK) × Unit) :=
  (fun k => (k.1, k.2, ())) <$> (do
    let ks ← each N fun i => if i = j then pure none else some <$> Γ.keygen
    pure (fun i => ((ks i).map (·.1)).getD pk, fun i => (ks i).map (·.2)))

theorem setup_serve (L : List (Bytes × Option Γ.Sig)) :
    (listAt (Γ := Γ) code j pk).setup.serve (Γ.oracle sk) L = (fun a => (a, L)) <$> setupSim j pk := by
  have e : (listAt (Γ := Γ) code j pk).setup = (setupSim j pk).via fun x => call (R := Two R fun _ : Bytes => Option Γ.Sig) (Sum.inl x) := by
    unfold setupSim
    rw [Pg.via_map, Pg.via_bind, Pg.via_each]
    have hf : (fun i => (if i = j then pure none else some <$> Γ.keygen : Prog Q R (Option (Γ.PK × Γ.SK))).via
        fun x => call (R := Two R fun _ : Bytes => Option Γ.Sig) (Sum.inl x)) =
        fun i => if i = j then pure none else some <$> Γ.keygen.via fun x => call (R := Two R fun _ : Bytes => Option Γ.Sig) (Sum.inl x) := by
      funext i; split_ifs
      · rfl
      · exact Pg.via_map _ _ _
    rw [hf]; rfl
  rw [e, up_serve]

/-- The reduction's game, its adversary's moves answered by the reduction and then by the signing oracle. -/
def simHost (x : Move (list (Γ := Γ) code)) (t : Config (listAt (Γ := Γ) code j pk) × List (Bytes × Option Γ.Sig)) :
    Prog Q R (Move.Reply x × (Config (listAt (Γ := Γ) code j pk) × List (Bytes × Option Γ.Sig))) :=
  (fun r => (r.1.1, (r.1.2, r.2))) <$>
    ((atMove code j pk x).serve (Model.static (S := listAt (Γ := Γ) code j pk) fun c => c.T - 1).answer t.1).serve (Γ.oracle sk) t.2

theorem toEuf_serve [Nonempty Γ.Sig] (C : Finset (Fin N)) (A : Adversary (list (Γ := Γ) code) (Forgery (ListTypes N Γ))) :
    (toEuf code C A j pk).serve (Γ.oracle sk) [] = setupSim j pk >>= fun σ =>
      (A (σ.1, fun i => if i ∈ C then some (σ.2.1 i) else none)).serve (simHost code j pk sk)
        (⟨⟨σ.1, C.toList.map .corrupt⟩, σ.2.1, σ.2.2⟩, []) >>=
      fun r => Prog.ret ((code (r.1.sig.1, r.1.sig.2.1, r.1.msg), (r.1.sig.2.2.2 j).getD (Classical.arbitrary _)), r.2.2) := by
  unfold toEuf Model.play
  rw [Pg.serve_bind, Pg.serve_bind, setup_serve, Pg.bind_map, Pg.bind_assoc]
  refine congrArg (fun k => setupSim j pk >>= k) (funext fun σ => ?_)
  obtain ⟨pub, state, ⟨⟩⟩ := σ
  show ((Adversary.at code j pk A _).serve _ _).serve (Γ.oracle sk) [] >>= _ = _
  rw [Adversary.at, Pg.serve_via, Pg.serve_serve, Pg.bind_map]
  convert rfl using 6
  all_goals first | rfl | (split_ifs <;> rfl)
end Sim
end Common.Threshold.Witness
