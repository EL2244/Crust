import Consensus.Proof.Side
import Consensus.Statement.Group
import Common.Threshold.Main
import Common.Threshold.Witness.Main
/-! A client on one signature under the group key. The joint game is read once as a threshold game and once as a game of
lists, and the two readings have one law. -/
noncomputable section
namespace Consensus
open Common Common.Threshold Classical
open scoped ENNReal

section laws
variable {Q Q' O α β σ : Type} {R : Q → Type} {R' : Q' → Type} {RO : O → Type}

theorem tsum_bind_mul (p : PMF α) (k : α → PMF β) (f : β → ℝ≥0∞) :
    ∑' b, (p.bind k) b * f b = ∑' a, p a * ∑' b, k a b * f b := by
  simp only [PMF.bind_apply, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1; ext a; congr 1; ext b; ring

theorem lawWith_ex (E : Env O RO) (p : Prog O RO α) (s : E.σ) (f : α × E.σ → ℝ≥0∞) :
    ∑' r, lawWith E.answer p s r * f r = ex (p.serve (envHost E) s) f := by
  induction p generalizing s with
  | ret a =>
    simp only [lawWith, serve_ret, ex_ret]
    rw [tsum_eq_single (a, s)]
    · simp
    · intro b hb; simp [PMF.pure_apply, hb]
  | draw p k ih => simp only [lawWith, tsum_bind_mul, ih, serve_draw, ex_draw]
  | ask x k ih => simp only [lawWith, tsum_bind_mul, ih, serve_ask, envHost, sample_eq, draw_bind, ret_bind, ex_draw]

/-- The chance of an event in an environment, as a mean over the closed run. -/
theorem pr_eq (E : Env O RO) (p : Prog O RO Prop) :
    E.Pr p = (∑' s, E.start s * ex (p.serve (envHost E) s) fun r => ind r.1).toReal := by
  unfold Env.Pr Env.law
  congr 1
  rw [PMF.bind_apply]
  refine tsum_congr fun s => ?_
  rw [← lawWith_ex, PMF.map_apply]
  congr 1
  refine tsum_congr fun r => ?_
  by_cases h : r.1
  · simp [ind, h]
  · simp [ind, h]

theorem lift_closed (p : Closed α) : (lift p : Closed α) = p := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact x.elim
theorem serve_lift (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (p : Closed α) (s : σ) :
    (lift p : Prog Q R α).serve h s = (lift p).bind fun a => .ret (a, s) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask x k ih => exact x.elim
theorem leaves_lift {P : α → Prop} {p : Closed α} (hp : Leaves P p) : Leaves P (lift p : Prog Q R α) := by
  induction p with
  | ret a => exact hp
  | draw p k ih => exact fun b => ih b (hp b)
  | ask x k ih => exact x.elim
theorem leaves_served {P : α → Prop} {p : Prog Q R α} (hp : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (fun r => P r.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact hp
  | draw p k ih => exact fun b => ih b (hp b) s
  | ask x k ih => exact leaves_bind (leaves_true _) fun r _ => ih r.1 (hp r.1) r.2
/-- An invariant of three hosts, each served by the next. -/
theorem leaves_serve₃ {Q₂ Q₃ σ' σ'' : Type} {R₂ : Q₂ → Type} {R₃ : Q₃ → Type} {I : σ → σ' → σ'' → Prop}
    {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {g : (x : Q') → σ' → Prog Q₂ R₂ (R' x × σ')}
    {k : (x : Q₂) → σ'' → Prog Q₃ R₃ (R₂ x × σ'')}
    (step : ∀ x s t u, I s t u → Leaves (fun r => I r.1.1.2 r.1.2 r.2) (((h x s).serve g t).serve k u))
    (p : Prog Q R α) (s : σ) (t : σ') (u : σ'') (hs : I s t u) :
    Leaves (fun r => I r.1.1.2 r.1.2 r.2) (((p.serve h s).serve g t).serve k u) := by
  induction p generalizing s t u with
  | ret a => exact hs
  | draw p k ih => exact fun b => ih b s t u hs
  | ask x k ih =>
    rw [serve_ask, serve_bind, serve_bind]
    exact leaves_bind (step x s t u hs) fun r hr => ih r.1.1.1 r.1.1.2 r.1.2 r.2 hr
end laws

variable {τ : Types} {O α : Type} {RO : O → Type} (TS : Scheme τ O RO) (M : Model TS) (G : Setting) (n : ℕ)
  (sg : Signing TS)

/-- The two readings of a joint program have one law. -/
theorem two_readings (E : Env O RO) (p : Both TS α) (F : α → Record (Tag τ) → ℝ≥0∞) (c : Record (Tag τ)) (st : Store)
    (g : Config TS) (s : E.σ) :
    ex (((p.serve (chainInside TS G n) (c, st)).serve M.answer g).serve (envHost E) s) (fun r => F r.1.1.1 r.1.1.2.1) =
      ex (((p.serve (signerInside TS M E) (g, s)).serve (sideAnswer G) c).serve (store (S G) n) st)
        fun r => F r.1.1.1 r.1.2 := by
  induction p generalizing c st g s with
  | ret a => rfl
  | draw p k ih => simp only [serve_draw, ex_draw, ih]
  | ask x k ih =>
    rcases x with m | q
    · simp only [serve_ask, chainInside, signerInside, map_eq, call_eq, ask_bind, ret_bind, serve_bind, serve_lift,
        bind_assoc', lift_closed, ex_bind, ih]
    · simp only [serve_ask, chainInside, signerInside, map_eq, call_eq, ask_bind, ret_bind, serve_bind, serve_lift,
        bind_assoc', lift_closed, ex_bind, ih]

/-! ## What the nodes keep true -/

/-- The runs are those that the log shows, each step at the gate had its test, and each release was at the gate. -/
structure GateInv (late : Bool) (a : Runs τ) (tests : List (Tag τ × Digest × Log)) (w : Common.Threshold.Log TS) : Prop where
  runs : ∀ i run t, w.Started i run t ↔ a i run = some t
  tested : ∀ i run x o ns, .step i run x o ns ∈ w.events → sg.gate x → ∃ t, a i run = some t ∧
    ∀ q d, t = .sign q → sg.names q.msg = some d → ∃ early, ((i, run), d, early) ∈ tests
  gated : late = true → ∀ i run x o ns y, .step i run x o ns ∈ w.events → .release y ∈ ns → sg.gate x

variable {TS sg} in
theorem GateInv.same {late a tests tests' w w'} (h : GateInv TS sg late a tests w) (ht : tests ⊆ tests')
    (he : ∀ i run x o ns, Event.step i run x o ns ∈ w'.events ↔ Event.step i run x o ns ∈ w.events) :
    GateInv TS sg late a tests' w' where
  runs i run t := by rw [← h.runs]; simp only [Log.Started, he]
  tested i run x o ns hx hg := by
    obtain ⟨t, ha, hq⟩ := h.tested i run x o ns ((he ..).1 hx) hg
    exact ⟨t, ha, fun q d e1 e2 => (hq q d e1 e2).imp fun _ hm => ht hm⟩
  gated hl i run x o ns y hx hy := h.gated hl i run x o ns y ((he ..).1 hx) hy

/-- A step is refused, or enters the log under the rules of the game. -/
theorem answer_step (late : Bool) (hg : sg.Gates TS late) (i run x) (g : Config TS) :
    Leaves (fun r => r.1 = none ∧ r.2.log = g.log ∨ ∃ o ns, r.1 = some (o, ns) ∧
      r.2.log = g.log.add (.step i run x o ns) ∧ (x.isLeft → ∀ t, ¬ g.log.Started i run t) ∧
      (late = true → ∀ y, .release y ∈ ns → sg.gate x)) (M.answer (.step i run x) g) := by
  simp only [Model.answer]
  split
  · rename_i ok
    refine leaves_bind (leaves_true _) fun c _ => ?_
    have key : Leaves (fun r => late = true → ∀ y, .release y ∈ r.1.2 → sg.gate x) (TS.step i run x c (g.state i)) := by
      by_cases hx : sg.gate x
      · exact leaves_mono (leaves_true _) fun _ _ _ _ _ => hx
      · cases late with
        | false => exact leaves_mono (leaves_true _) fun _ _ e => by cases e
        | true => exact leaves_mono (hg i run x c _ hx) fun r hr _ y hy => absurd hy (hr y)
    refine leaves_bind (leaves_served key _ _) fun r hr => ?_
    obtain ⟨⟨⟨o, ns⟩, s⟩, z⟩ := r
    exact .inr ⟨o, ns, rfl, rfl, ok.2.2, hr⟩
  · exact .inl ⟨rfl, rfl⟩

/-- A move that is no step adds no step to the log. -/
theorem answer_other (m : Move TS) (hm : ∀ i run x, m ≠ .step i run x) (g : Config TS) :
    Leaves (fun r => ∀ i run x o ns, Event.step i run x o ns ∈ r.2.log.events ↔ Event.step i run x o ns ∈ g.log.events)
      (M.answer m g) := by
  cases m with
  | oracle x => exact leaves_bind (leaves_true _) fun r _ _ _ _ _ _ => Iff.rfl
  | step i run x => exact absurd rfl (hm i run x)
  | corrupt i =>
    simp only [Model.answer]
    split
    · intro i run x o ns; simp [Log.add]
    · exact fun _ _ _ _ _ => Iff.rfl
  | ideal c x =>
    simp only [Model.answer]
    split
    · exact leaves_bind (leaves_true _) fun r _ _ _ _ _ _ => Iff.rfl
    · exact fun _ _ _ _ _ => Iff.rfl

/-- What a test leaves: the game as it was, more tests, and on a pass a record for the digest that the run signs. -/
theorem test_leaves (i run) (t : Option (Command τ)) (c : Record (Tag τ) × Store) (g : Config TS) :
    Leaves (fun r => r.2 = g ∧ c.1.2 ⊆ r.1.2.1.2 ∧ (r.1.1 = true → ∃ t', t = some t' ∧
      ∀ q d, t' = .sign q → sg.names q.msg = some d → ∃ early, ((i, run), d, early) ∈ r.1.2.1.2))
      (((test TS sg i run t).serve (chainInside TS G n) c).serve M.answer g) := by
  obtain ⟨⟨log, tests⟩, st⟩ := c
  rcases t with _ | t
  · exact ⟨rfl, List.Subset.refl _, fun e => by cases e⟩
  cases t with
  | sign r =>
    simp only [test]
    split
    · rename_i d hd
      by_cases hh : Held G log d
      · simp only [call_eq, serve_ask, chainInside, sideAnswer, if_pos hh]
        refine ⟨rfl, List.subset_cons_self _ _, fun _ => ⟨_, rfl, fun q d' e1 e2 => ?_⟩⟩
        cases e1
        rw [hd] at e2; cases e2
        exact ⟨log, List.mem_cons_self⟩
      · simp only [call_eq, serve_ask, chainInside, sideAnswer, if_neg hh]
        exact ⟨rfl, List.Subset.refl _, fun e => by cases e⟩
    · rename_i hd
      refine ⟨rfl, List.Subset.refl _, fun _ => ⟨_, rfl, fun q d' e1 e2 => ?_⟩⟩
      cases e1
      rw [hd] at e2; cases e2
  | _ => exact ⟨rfl, List.Subset.refl _, fun _ => ⟨_, rfl, fun q d e => by cases e⟩⟩

theorem pass_leaves (late : Bool) (m : Move TS) (hm : ∀ i run x, m ≠ .step i run x) (a : Runs τ)
    (c : Record (Tag τ) × Store) (g : Config TS) (h : GateInv TS sg late a c.1.2 g.log)
    (hn : nodes TS sg (.inr m) a = (·, a) <$> call (R := Two Move.Reply Ask.Reply) (.inl m)) :
    Leaves (fun r => GateInv TS sg late r.1.1.2 r.1.2.1.2 r.2.log)
      (((nodes TS sg (.inr m) a).serve (chainInside TS G n) c).serve M.answer g) := by
  rw [hn]
  simp only [map_eq, call_eq, ask_bind, ret_bind, serve_ask, serve_ret, chainInside]
  exact leaves_bind (answer_other TS M m hm g) fun r hr => h.same (List.Subset.refl _) hr

theorem gate_step (late : Bool) (hg : sg.Gates TS late) (x : JCall TS) (a : Runs τ) (c : Record (Tag τ) × Store)
    (g : Config TS) (h : GateInv TS sg late a c.1.2 g.log) :
    Leaves (fun r => GateInv TS sg late r.1.1.2 r.1.2.1.2 r.2.log)
      (((nodes TS sg x a).serve (chainInside TS G n) c).serve M.answer g) := by
  rcases x with k | m
  · obtain ⟨⟨log, tests⟩, st⟩ := c
    simp only [nodes, map_eq, call_eq, ask_bind, ret_bind, serve_ask, serve_ret, chainInside, sideAnswer, serve_bind,
      serve_lift, bind_assoc']
    refine leaves_bind (leaves_lift (P := fun r : (Option Bytes × Record (Tag τ)) × Store => r.1.2.2 = tests)
      (leaves_bind (leaves_true _) fun r _ => (rfl : tests = tests))) fun r hr => ?_
    show GateInv TS sg late a r.1.2.2 g.log
    rw [hr]; exact h
  cases m with
  | step i run x =>
    simp only [nodes, bind_eq, serve_bind]
    generalize ht : (x.elim some fun _ => a i run) = t
    have first : Leaves (fun r => r.2 = g ∧ c.1.2 ⊆ r.1.2.1.2 ∧ (r.1.1 = true → sg.gate x → ∃ t', t = some t' ∧
        ∀ q d, t' = .sign q → sg.names q.msg = some d → ∃ early, ((i, run), d, early) ∈ r.1.2.1.2))
        (((if sg.gate x then test TS sg i run t else pure true).serve (chainInside TS G n) c).serve M.answer g) := by
      split
      · exact leaves_mono (test_leaves TS M G n sg i run t c g) fun r hr => ⟨hr.1, hr.2.1, fun e _ => hr.2.2 e⟩
      · exact ⟨rfl, List.Subset.refl _, fun _ e => absurd e ‹_›⟩
    refine leaves_bind first ?_
    rintro ⟨⟨ok, c'⟩, g'⟩ ⟨rfl, hsub, hok⟩
    have h' : GateInv TS sg late a c'.1.2 g'.log := h.same hsub fun _ _ _ _ _ => Iff.rfl
    cases ok with
    | false => exact h'
    | true =>
      simp only [if_true, call_eq, ask_bind, ret_bind, serve_ask, chainInside, map_eq, pure_eq, serve_ret]
      refine leaves_bind (answer_step TS M sg late hg i run x g') ?_
      rintro ⟨y, g''⟩ (⟨rfl, e⟩ | ⟨o, ns, rfl, e, fresh, rel⟩)
      · show GateInv TS sg late a c'.1.2 g''.log
        simp only at e
        rw [e]; exact h'
      show GateInv TS sg late (fun j k => if j = i ∧ k = run then t else a j k) c'.1.2 g''.log
      simp only at e
      rw [e]
      -- the command of a run that has started stays
      have keep : ∀ j k u, a j k = some u → (if j = i ∧ k = run then t else a j k) = some u := by
        intro j k u hu
        split
        · rename_i e'
          obtain ⟨rfl, rfl⟩ := e'
          cases x with
          | inl t' => exact absurd ((h'.runs _ _ _).2 hu) (fresh rfl u)
          | inr z => rw [← ht]; exact hu
        · exact hu
      refine ⟨fun j k u => ?_, fun j k z o' ns' hz hgz => ?_, fun hl j k z o' ns' y hz hy => ?_⟩
      · simp only [Log.Started, Log.add, List.mem_cons]
        constructor
        · rintro ⟨o', ns', e' | e'⟩
          · cases e'; simp [← ht]
          · exact keep _ _ _ ((h'.runs _ _ _).1 ⟨o', ns', e'⟩)
        · intro hu
          split at hu
          · rename_i e'
            obtain ⟨rfl, rfl⟩ := e'
            cases x with
            | inl t' =>
              rw [← ht] at hu
              cases hu
              exact ⟨o, ns, .inl rfl⟩
            | inr z =>
              rw [← ht] at hu
              obtain ⟨o', ns', e'⟩ := (h'.runs _ _ _).2 hu
              exact ⟨o', ns', .inr e'⟩
          · obtain ⟨o', ns', e'⟩ := (h'.runs _ _ _).2 hu
            exact ⟨o', ns', .inr e'⟩
      · rcases List.mem_cons.1 hz with e' | e'
        · cases e'
          obtain ⟨t', e1, e2⟩ := hok rfl hgz
          exact ⟨t', by simp [e1], e2⟩
        · obtain ⟨u, hu, hq⟩ := h'.tested _ _ _ _ _ e' hgz
          exact ⟨u, keep _ _ _ hu, hq⟩
      · rcases List.mem_cons.1 hz with e' | e'
        · cases e'; exact rel hl y hy
        · exact h'.gated hl _ _ _ _ _ y e' hy
  | _ => refine pass_leaves TS M G n sg late _ ?_ a c g h rfl; intros; simp

/-- Each request in which a party took part, on a message that names a digest, had a test that passed. -/
def AllTested (late : Bool) (tests : List (Tag τ × Digest × Log)) (w : Common.Threshold.Log TS) : Prop :=
  ∀ i run q d, w.Started i run (.sign q) → (late = true → ∃ y, w.Noted i run (.release y)) → sg.names q.msg = some d →
    ∃ early, ((i, run), d, early) ∈ tests

variable {TS sg} in
theorem GateInv.all {late a tests w} (h : GateInv TS sg late a tests w) (hg : sg.Gates TS late) :
    AllTested TS sg late tests w := by
  intro i run q d hs hr hd
  have ⟨x, o, ns, hx, gx⟩ : ∃ x o ns, Event.step i run x o ns ∈ w.events ∧ sg.gate x := by
    cases late with
    | false => obtain ⟨o, ns, e⟩ := hs; exact ⟨_, o, ns, e, hg q⟩
    | true => obtain ⟨y, x, o, ns, e, hy⟩ := hr rfl; exact ⟨x, o, ns, e, h.gated rfl _ _ _ _ _ y e hy⟩
  obtain ⟨t, ha, hq⟩ := h.tested _ _ _ _ _ hx gx
  rw [(h.runs _ _ _).1 hs] at ha
  cases ha
  exact hq q d rfl hd

theorem joint_leaves (late : Bool) (hg : sg.Gates TS late) (C : Finset τ.Id) (J : Joint TS) :
    Leaves (fun r => AllTested TS sg late r.1.2.2 r.2.log) (M.play C (embed TS G n sg J)) := by
  simp only [Model.play, bind_eq]
  refine leaves_bind (leaves_true _) fun r _ => ?_
  obtain ⟨pub, state, shared⟩ := r
  simp only [embed, fronted, map_eq, serve_bind, bind_assoc']
  refine leaves_bind (leaves_serve₃
    (I := fun (a : Runs τ) (c : Record (Tag τ) × Store) (g : Config TS) => GateInv TS sg late a c.1.2 g.log)
    (gate_step TS M G n sg late hg) _ _ _ _ ⟨?_, ?_, ?_⟩) fun r hr =>
      (GateInv.all hr hg : AllTested TS sg late r.1.2.1.2 r.2.log)
  · intro i run t; simp [Log.Started]
  · intro i run x o ns he; simp at he
  · intro _ i run x o ns y he; simp at he

variable {TS} in
theorem trivial_mono {w : Common.Threshold.Log TS} {did did' : τ.Card → Request τ → Prop} {exact : Bool} {h : Holding τ}
    {m : τ.Msg} (hd : ∀ c r, r.msg = m → did c r → did' c r) (level : Fin 5)
    (ht : M.Trivial w did exact h m level) : M.Trivial w did' exact h m level := by
  have enough : ∀ {P P' : τ.Card → Prop}, (∀ c, P c → P' c) → M.Enough w h P → M.Enough w h P' := fun hP e =>
    e.trans (Finset.card_le_card fun c hc => by
      simp only [Finset.mem_filter] at hc ⊢
      exact ⟨hc.1, hc.2.imp_left (hP c)⟩)
  fin_cases level
  · obtain ⟨r, hr, c, hc, e⟩ := ht; exact ⟨r, hr, c, hc, hd c r hr.2 e⟩
  · exact enough (fun c ⟨r, hr, e⟩ => ⟨r, hr, hd c r hr.2 e⟩) ht
  · obtain ⟨r, hr, e⟩ := ht; exact ⟨r, hr, enough (fun c => hd c r hr.2) e⟩
  · obtain ⟨r, hr, e, a, b⟩ := ht
    exact ⟨r, hr, enough (fun c => hd c r hr.2) e, fun c hc h1 h2 => hd c r hr.2 (a c hc h1 h2), b⟩
  · obtain ⟨r, hr, e, a, b⟩ := ht
    exact ⟨r, hr, enough (fun c => hd c r hr.2) e, fun c hc h1 => hd c r hr.2 (a c hc h1), b⟩

/-- How parties are counted: at release or at approval. -/
def took (late : Bool) (w : Common.Threshold.Log TS) : τ.Card → Request τ → Prop :=
  if late then w.Answered else w.Approved

/-- A message that is excused, but not by misled parties alone, had a test that passed while the premises held. -/
theorem tested_of_excused {late : Bool} {level : Fin 5} {tests} {w : Common.Threshold.Log TS} {f : Forgery τ} {h : Header}
    (all : AllTested TS sg late tests w) (hn : sg.names f.msg = some (digest (S G) h))
    (prem : M.New w (Misled TS G sg late tests w) late level f) (old : ¬ M.New w (took TS late w) late level f) :
    Tested G h tests := by
  by_contra no
  refine old fun k hk ht => prem k hk (trivial_mono M ?_ level ht)
  intro c r hm hd
  have ⟨i, hc, run, hs, hr⟩ : ∃ i, TS.card w.pub i = c ∧ ∃ run, w.Started i run (.sign r) ∧
      (late = true → ∃ y, w.Noted i run (.release y)) := by
    cases late with
    | false => obtain ⟨i, hc, run, hs⟩ := hd; exact ⟨i, hc, run, hs, fun e => by cases e⟩
    | true => obtain ⟨y, i, hc, run, hs, hy⟩ := hd; exact ⟨i, hc, run, hs, fun _ => ⟨y, hy⟩⟩
  obtain ⟨early, he⟩ := all i run r _ hs hr (hm ▸ hn)
  exact ⟨i, hc, run, hs, hr, _, early, hm ▸ hn, he, fun cov => no ⟨_, early, he, cov⟩⟩

theorem play_map {α β : Type} (C : Finset τ.Id) (A : Common.Threshold.Adversary TS α) (F : α → β) :
    M.play C (fun x => F <$> A x) = (fun r => (F r.1, r.2)) <$> M.play C A := by
  simp only [Model.play, bind_eq, map_eq, bind_assoc']
  congr 1
  funext r
  obtain ⟨pub, state, shared⟩ := r
  simp only [serve_bind, serve_ret]

/-- An event on the client's header and the chain's record has one chance in both readings. -/
theorem event_eq (E : Env O RO) (C : Finset τ.Id) (J : Joint TS) (F : Header → Record (Tag τ) → ℝ≥0∞) :
    ∑' s, E.start s * ex ((M.play C (embed TS G n sg J)).serve (envHost E) s) (fun r => F r.1.1.1.2 r.1.1.2) =
      ex (sidePlay G n (around TS M sg E C J)) fun r => F r.1.1 r.2 := by
  simp only [sidePlay, sideRun, around, Model.play, embed, bind_eq, map_eq, sample_eq, draw_bind, ret_bind, serve_draw,
    ex_draw, serve_bind, serve_lift, bind_assoc', lift_closed, ex_bind, ex_ret, pure_eq, serve_ret]
  refine tsum_congr fun s => ?_
  congr 2
  funext r
  exact two_readings TS M G n E _ (fun (a : Forgery τ × Header) c => F a.2 c) _ _ _ _

theorem group_client : GroupClient := by
  intro τ O RO TS M E C G n sg J late level hL hg
  let B (h : Header) (c : Record (Tag τ)) : Prop := Tested G h c.2 ∧ Off G c.1 h
  have side := side_client G n _ _ (around TS M sg E C J) hL
  rw [chance_map, ← event_eq TS M G n sg E C J fun h c => ind (B h c)] at side
  refine le_trans ?_ (add_le_add le_rfl side)
  have goal : (if late then M.unanswered level else M.unapproved level) =
      M.forged level fun w => M.New w (took TS late w) late level := by cases late <;> rfl
  unfold Model.adv Model.game
  rw [goal, show groupForger TS G n sg J = fun x => (·.1.1) <$> embed TS G n sg J x from rfl, play_map, pr_eq, pr_eq]
  have fin : ∀ (g : E.σ → ℝ≥0∞), (∀ s, g s ≤ 1) → ∑' s, E.start s * g s ≠ ⊤ := fun g hg =>
    ne_top_of_le_ne_top ENNReal.one_ne_top
      ((ENNReal.tsum_le_tsum fun s => mul_le_of_le_one_right' (hg s)).trans E.start.tsum_coe.le)
  have t1 := fun (p : Prog O RO Prop) => fin (fun s => ex (p.serve (envHost E) s) fun r => ind r.1)
    fun _ => ex_le_const fun _ => ind_le_one _
  have t2 := fin (fun s => ex ((M.play C (embed TS G n sg J)).serve (envHost E) s) fun r => ind (B r.1.1.1.2 r.1.1.2))
    fun _ => ex_le_const fun _ => ind_le_one _
  rw [← ENNReal.toReal_add (t1 _) t2]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t1 _, t2⟩) ?_
  rw [← ENNReal.tsum_add]
  refine ENNReal.tsum_le_tsum fun s => ?_
  rw [← mul_add]
  gcongr
  simp only [bind_eq, map_eq, bind_assoc', ret_bind, serve_bind, ex_bind]
  rw [← ex_add]
  refine ex_le_of_leaves (leaves_served (joint_leaves TS M G n sg late hg C J) _ s) ?_
  rintro ⟨⟨⟨⟨f, h⟩, log, tests⟩, g⟩, s'⟩ all
  simp only [clientWrong, Model.forged, bind_eq, pure_eq, serve_bind, serve_ret, ex_bind, ex_ret]
  rw [← ex_const ((M.valid g.log level f).serve (envHost E) s') (ind (B h (log, tests))), ← ex_add]
  refine ex_mono _ fun ok => ?_
  by_cases hw : ok.1 ∧ sg.names f.msg = some (digest (S G) h) ∧
      M.New g.log (Misled TS G sg late tests g.log) late level f ∧ Off G log h
  swap
  · exact (ind_false hw).le.trans zero_le
  refine (ind_le_one _).trans ?_
  by_cases new : M.New g.log (took TS late g.log) late level f
  · exact le_add_right (ind_true ⟨hw.1, new⟩).ge
  · exact le_add_left (ind_true ⟨tested_of_excused TS M G sg all hw.2.1 hw.2.2.1 new, hw.2.2.2⟩).ge

theorem group_list : GroupList := by
  intro Q R N Γ _ code g C G n sg J level hL hg hc hv
  have hh := Common.Threshold.hierarchy _ _ _ _ (Witness.listModel (Γ := Γ) code) (.fixed g) C (groupForger _ G n sg J)
    ⟨fun _ _ _ _ => pure (), Eq⟩ (fun c B hB => hB.1)
  refine (group_client _ _ _ _ _ _ _ _ _ sg J false level hL hg).trans (add_le_add ?_ le_rfl)
  calc _ ≤ _ := hh.1 level 4 (Fin.le_last level)
    _ ≤ _ := (hh.2.2 4).1
    _ ≤ _ := Witness.list_meets_highest_level Q R N Γ code g C _ hc hv

end Consensus
