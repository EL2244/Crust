import MoulinHelped.Witness.Runs.ReadyAll
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

theorem serve_met (s : State G) (a : OnlineRun G) (x : Ask) :
    ∀ v ∈ (fixed g (s.serve a x)).support, v.2.attemptsSpent = s.attemptsSpent := by
  intro v hv
  cases x with
  | matrix rho =>
    simp only [State.serve, fixed_map, PMF.mem_support_map_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv; rfl
  | weights rid ω =>
    simp only [State.serve, fixed_map, PMF.mem_support_map_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv; rfl
  | spend key A m =>
    simp only [State.serve, fixed_map, PMF.mem_support_map_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv; rfl
  | offsets r A mu wt =>
    simp only [State.serve, fixed_map, PMF.mem_support_map_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv; rfl
  | store key sh =>
    simp only [State.serve, fixed_pure, PMF.mem_support_pure_iff] at hv
    subst hv; rfl
  | report key =>
    simp only [State.serve, fixed_pure, PMF.mem_support_pure_iff] at hv
    subst hv; rfl

theorem settle_met (c : ℕ) : ∀ (p : PostCommit G (Option ReadyBatch)) (s : State G),
    ∀ y ∈ (fixed g (State.settle realHooks c p s)).support, y.2.attemptsSpent = s.attemptsSpent := by
  intro p
  induction p with
  | ask x k ih =>
    intro s y hy
    cases hc : s.runs[c]? with
    | none =>
      simp only [State.settle, hc, Option.elim, fixed_pure, PMF.mem_support_pure_iff] at hy
      subst hy; rfl
    | some a =>
      rw [late_ask g s c a hc, PMF.mem_support_bind_iff] at hy
      obtain ⟨v, hv, hy⟩ := hy
      exact (ih v.1 v.2 y hy).trans (serve_met g s a x v hv)
  | send f k =>
    intro s y hy
    cases hc : s.runs[c]? with
    | none =>
      simp only [State.settle, hc, Option.elim, fixed_pure, PMF.mem_support_pure_iff] at hy
      subst hy; rfl
    | some a =>
      rw [late_fly g s c a hc, PMF.mem_support_pure_iff] at hy
      subst hy; rfl
  | done b =>
    intro s y hy
    rw [late_done, PMF.mem_support_pure_iff] at hy
    subst hy; rfl
  | fail =>
    intro s y hy
    simp only [State.settle, fixed_pure, PMF.mem_support_pure_iff] at hy
    subst hy; rfl

theorem padded_met (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) :
    ∀ r ∈ (fixed g (State.padded a f x s)).support, r.2.attemptsSpent = s.attemptsSpent := by
  intro r hr
  unfold State.padded at hr
  split_ifs at hr
  · rw [fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨v, -, hr⟩ := hr
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr
    subst hr; rfl
  · rw [fixed_pure, PMF.mem_support_pure_iff] at hr
    subst hr; rfl

theorem brief_met (c : ℕ) (x : Vals) : ∀ (p : PostCommit G Unit) (s : State G),
    ∀ y ∈ (fixed g (State.fastSettle realHooks c x p s)).support, y.2.attemptsSpent = s.attemptsSpent := by
  intro p
  induction p with
  | ask q k ih =>
    intro s y hy
    cases hc : s.runs[c]? with
    | none =>
      simp only [State.fastSettle, hc, Option.elim, fixed_pure, PMF.mem_support_pure_iff] at hy
      subst hy; rfl
    | some a =>
      simp only [State.fastSettle, hc, Option.elim] at hy
      rw [fixed_bind, PMF.mem_support_bind_iff] at hy
      obtain ⟨v, hv, hy⟩ := hy
      exact (ih v.1 v.2 y hy).trans (serve_met g s a q v hv)
  | send f k =>
    intro s y hy
    cases hc : s.runs[c]? with
    | none =>
      simp only [State.fastSettle, hc, Option.elim, fixed_pure, PMF.mem_support_pure_iff] at hy
      subst hy; rfl
    | some a =>
      simp only [State.fastSettle, hc, Option.elim] at hy
      rw [fixed_map, PMF.mem_support_map_iff] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      exact padded_met g a f x s v hv
  | done b =>
    intro s y hy
    simp only [State.fastSettle, fixed_pure, PMF.mem_support_pure_iff] at hy
    subst hy; rfl
  | fail =>
    intro s y hy
    simp only [State.fastSettle, fixed_pure, PMF.mem_support_pure_iff] at hy
    subst hy; rfl

theorem enter_met (e : Entry G) (s : State G) :
    ∀ y ∈ (fixed g (State.enter realHooks e s)).support, y.2.attemptsSpent = s.attemptsSpent := by
  intro y hy
  simp only [State.enter] at hy
  split at hy
  all_goals
    rw [fixed_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨v, -, hy⟩ := hy
    exact (settle_met g _ _ _ y hy).trans rfl

def NoWave (x : Move G) : Prop := ∀ c ts m, x ≠ .online (.sign c ts m) ∧ ∀ v, x ≠ .online (.fastSign c ts m v)

theorem answer_met (x : OnlineMove G) (hx : ∀ c ts m, x ≠ .sign c ts m) (hb : ∀ c ts m v, x ≠ .fastSign c ts m v) (s : State G) :
    ∀ y ∈ (fixed g (State.answer realHooks x s)).support, y.2.attemptsSpent = s.attemptsSpent := by
  intro y hy
  cases x with
  | ora o =>
    simp only [State.answer] at hy
    rw [fixed_map, PMF.mem_support_map_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy; rfl
  | look =>
    simp only [State.answer, fixed_pure, PMF.mem_support_pure_iff] at hy
    subst hy; rfl
  | next c r p =>
    simp only [State.answer] at hy
    split at hy
    · split at hy
      · rename_i q _
        cases q with
        | inl w => simp only [Sum.elim_inl, fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; rfl
        | inr k => exact (settle_met g c k _ y hy).trans rfl
      · simp only [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; rfl
    · simp only [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; rfl
  | sign c ts msg => exact absurd rfl (hx c ts msg)
  | fastSign c ts msg v => exact absurd rfl (hb c ts msg v)
  | fastNext c r v =>
    simp only [State.answer] at hy
    rcases h1 : s.runs[c]? with _ | a <;> rcases h2 : s.fast.waits.lookup c with _ | k <;> simp only [h1, h2] at hy
    all_goals first
      | exact (brief_met g c v (k r 0) _ y hy).trans rfl
      | (rw [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; rfl)
  | peek c r =>
    simp only [State.answer] at hy
    split at hy
    · rw [fixed_map, PMF.mem_support_map_iff] at hy; obtain ⟨_, -, rfl⟩ := hy; exact rfl
    · rw [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact rfl

def Keeps {α : Type} (p : Laws (later G g) α) : Prop := ∀ (s : (later G g).σ), ∀ y ∈ (p.run s).support, y.2.1.attemptsSpent = s.1.attemptsSpent

variable {g}

theorem keeps_pure {α : Type} (a : α) : Keeps g (pure a : Laws (later G g) α) := by
  intro s y hy
  rw [StateT.run_pure, pmf_pure_eq, PMF.mem_support_pure_iff] at hy; subst hy; rfl

theorem keeps_bind {α β : Type} {p : Laws (later G g) α} {f : α → Laws (later G g) β} (hp : Keeps g p)
    (hf : ∀ a, Keeps g (f a)) : Keeps g (p >>= f) := by
  intro s y hy
  rw [StateT.run_bind, pmf_bind_eq, PMF.mem_support_bind_iff] at hy
  obtain ⟨v, hv, hy⟩ := hy
  exact (hf v.1 v.2 y hy).trans (hp s v hv)

theorem keeps_map {α β : Type} (f : α → β) {p : Laws (later G g) α} (hp : Keeps g p) : Keeps g (f <$> p) := by
  intro s y hy
  rw [StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hy
  obtain ⟨v, hv, rfl⟩ := hy; exact hp s v hv

theorem keeps_pick {α : Type} (q : PMF α) : Keeps g ((later G g).pick q) := by
  intro s y hy
  simp only [Above.pick, StateT.run, PMF.mem_support_map_iff] at hy
  obtain ⟨_, _, rfl⟩ := hy; rfl

theorem keeps_enter (e : Entry G) : Keeps g ((later G g).enter e) := by
  intro s y hy
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  exact enter_met g e s.1 v hv

theorem keeps_after (a : OnlineMove G) (ha : ∀ c ts m, a ≠ .sign c ts m) (hb : ∀ c ts m v, a ≠ .fastSign c ts m v) :
    Keeps g ((later G g).after a : Laws (later G g) a.Reply) := by
  intro s y hy
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  exact answer_met g a ha hb s.1 v hv

theorem keeps_first (w : World G) (a : PrepRun G) (κ : PrepResult G) : Keeps g ((at' Task.plan g).firstCommit w a κ) := by
  simp only [at', mode']
  split_ifs
  all_goals first | exact keeps_pure _ | exact keeps_pick _ | (exfalso; simp_all)

theorem keeps_pass (w : World G) (a : PrepRun G) (κ : PrepResult G) : Keeps g (w.commit (at' Task.plan g) a κ) := by
  unfold World.commit
  rcases h : a.transcript.sid with _ | I
  · exact keeps_pure _
  · simp only [Option.elim]
    split
    · exact keeps_bind (keeps_pure _) fun w' => keeps_map _ (keeps_enter _)
    · exact keeps_bind (keeps_map _ (keeps_first _ _ _)) fun w' => keeps_map _ (keeps_enter _)

theorem keeps_settle (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) :
    Keeps g (w.settle (at' Task.plan g) c a p) := by
  cases p with
  | send m k => exact keeps_pure _
  | done κ => exact keeps_pass _ _ _
  | fail => exact keeps_pure _
  | ask x k => exact keeps_pure _

theorem keeps_answer (x : Move G) (hx : NoWave x) (w : World G) : Keeps g (answer Task.plan (at' Task.plan g) x w) := by
  cases x with
  | start j t =>
    simp only [answer]
    refine keeps_bind (fun s y hy => ?_) fun b => ?_
    · simp only [at', mode', StateT.run, pmf_pure_eq, PMF.mem_support_pure_iff] at hy
      subst hy; rfl
    · split
      · exact keeps_settle _ _ _ _
      · exact keeps_pure _
  | reply c r p =>
    simp only [answer]
    rcases hc : w.runs[c]? with _ | a
    · exact keeps_pure _
    dsimp only
    rcases ht : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
    · exact keeps_pure _
    dsimp only
    split
    · rename_i k _
      have tail (w₁ : World G) (b : PrepRun G) (f : (ℕ → Pair) → Laws (later G g) (Response G × World G))
          (hf : ∀ v, Keeps g (f v)) : Keeps g (if a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 then
            (at' Task.plan g).dither w₁ b >>= f else pure a.own.2 >>= f) := by
        split
        · exact keeps_bind (keeps_pick _) hf
        · exact keeps_bind (keeps_pure _) hf
      rcases hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · exact keeps_bind (keeps_pure _) fun w₁ => tail _ _ _ fun v => keeps_settle _ _ _ _
      · dsimp only
        split
        · exact keeps_bind (keeps_pure _) fun w₁ => tail _ _ _ fun v => keeps_settle _ _ _ _
        · exact keeps_bind (keeps_map _ (keeps_pick _)) fun w₁ => tail _ _ _ fun v => keeps_settle _ _ _ _
    · exact keeps_pure _
  | abort c =>
    simp only [answer]
    split
    · exact keeps_pure _
    · exact keeps_pure _
  | look => exact keeps_pure _
  | online a => exact keeps_map _ (keeps_after a (fun c ts m h => (hx c ts m).1 (by rw [h])) fun c ts m v h => (hx c ts m).2 v (by rw [h]))

theorem met_step {x : Move G} (hx : NoWave x) {z : Play G} {r : x.Reply} {y : Play G}
    (h : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support) : y.2.1.attemptsSpent = z.2.1.attemptsSpent := by
  obtain ⟨v, hv, hvy⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  have := keeps_answer x hx z.1 z.2 v hv
  have e : y = (v.1.2, v.2) := (congrArg (·.2) hvy).symm
  rw [e]; exact this

theorem met_path {xs : List (Move G)} {z z' : Play G} (h : Path Task.plan g z xs z') (hx : ∀ x ∈ xs, NoWave x) :
    z'.2.1.attemptsSpent = z.2.1.attemptsSpent := by
  induction h with
  | nil => rfl
  | cons x z r y xs z' hstep _ ih =>
    exact (ih fun x' hx' => hx x' (List.mem_cons_of_mem _ hx')).trans (met_step (hx x List.mem_cons_self) hstep)
end MoulinHelped.Witness
