import MoulinHelped.Witness.Runs.ReadyAll
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

theorem serve_reports (s : State G) (a : OnlineRun G) (x : Ask) :
    ∀ v ∈ (fixed g (s.serve a x)).support, ∀ y ∈ s.reports, y ∈ v.2.reports := by
  intro v hv y hy
  cases x with
  | matrix rho =>
    simp only [State.serve, fixed_map, PMF.mem_support_map_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv; exact hy
  | weights rid ω =>
    simp only [State.serve, fixed_map, PMF.mem_support_map_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv; exact hy
  | spend key A m =>
    simp only [State.serve, fixed_map, PMF.mem_support_map_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv; exact hy
  | offsets r A mu wt =>
    simp only [State.serve, fixed_map, PMF.mem_support_map_iff] at hv
    obtain ⟨_, _, rfl⟩ := hv; exact hy
  | store key sh =>
    simp only [State.serve, fixed_pure, PMF.mem_support_pure_iff] at hv
    subst hv; exact hy
  | report key =>
    simp only [State.serve, fixed_pure, PMF.mem_support_pure_iff] at hv
    subst hv; exact List.mem_cons_of_mem _ hy

theorem settle_reports (c : ℕ) : ∀ (p : PostCommit G (Option ReadyBatch)) (s : State G),
    ∀ y ∈ (fixed g (State.settle realHooks c p s)).support, ∀ x ∈ s.reports, x ∈ y.2.reports := by
  intro p
  induction p with
  | ask x k ih =>
    intro s y hy z hz
    cases hc : s.runs[c]? with
    | none =>
      simp only [State.settle, hc, Option.elim, fixed_pure, PMF.mem_support_pure_iff] at hy
      subst hy; exact hz
    | some a =>
      rw [late_ask g s c a hc, PMF.mem_support_bind_iff] at hy
      obtain ⟨v, hv, hy⟩ := hy
      exact ih v.1 v.2 y hy z (serve_reports g s a x v hv z hz)
  | send f k =>
    intro s y hy z hz
    cases hc : s.runs[c]? with
    | none =>
      simp only [State.settle, hc, Option.elim, fixed_pure, PMF.mem_support_pure_iff] at hy
      subst hy; exact hz
    | some a =>
      rw [late_fly g s c a hc, PMF.mem_support_pure_iff] at hy
      subst hy; exact hz
  | done b =>
    intro s y hy z hz
    rw [late_done, PMF.mem_support_pure_iff] at hy
    subst hy; exact hz
  | fail =>
    intro s y hy z hz
    simp only [State.settle, fixed_pure, PMF.mem_support_pure_iff] at hy
    subst hy; exact hz

theorem padded_reports (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) :
    ∀ r ∈ (fixed g (State.padded a f x s)).support, r.2.reports = s.reports := by
  intro r hr
  unfold State.padded at hr
  split_ifs at hr
  · rw [fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨v, -, hr⟩ := hr
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr
    subst hr; rfl
  · rw [fixed_pure, PMF.mem_support_pure_iff] at hr
    subst hr; rfl

theorem brief_reports (c : ℕ) (x : Vals) : ∀ (p : PostCommit G Unit) (s : State G),
    ∀ y ∈ (fixed g (State.fastSettle realHooks c x p s)).support, ∀ z ∈ s.reports, z ∈ y.2.reports := by
  intro p
  induction p with
  | ask q k ih =>
    intro s y hy z hz
    cases hc : s.runs[c]? with
    | none =>
      simp only [State.fastSettle, hc, Option.elim, fixed_pure, PMF.mem_support_pure_iff] at hy
      subst hy; exact hz
    | some a =>
      simp only [State.fastSettle, hc, Option.elim] at hy
      rw [fixed_bind, PMF.mem_support_bind_iff] at hy
      obtain ⟨v, hv, hy⟩ := hy
      exact ih v.1 v.2 y hy z (serve_reports g s a q v hv z hz)
  | send f k =>
    intro s y hy z hz
    cases hc : s.runs[c]? with
    | none =>
      simp only [State.fastSettle, hc, Option.elim, fixed_pure, PMF.mem_support_pure_iff] at hy
      subst hy; exact hz
    | some a =>
      simp only [State.fastSettle, hc, Option.elim] at hy
      rw [fixed_map, PMF.mem_support_map_iff] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      show z ∈ v.2.reports
      rw [padded_reports g a f x s v hv]; exact hz
  | done b =>
    intro s y hy z hz
    simp only [State.fastSettle, fixed_pure, PMF.mem_support_pure_iff] at hy
    subst hy; exact hz
  | fail =>
    intro s y hy z hz
    simp only [State.fastSettle, fixed_pure, PMF.mem_support_pure_iff] at hy
    subst hy; exact hz

theorem enter_reports (e : Entry G) (s : State G) :
    ∀ y ∈ (fixed g (State.enter realHooks e s)).support, ∀ x ∈ s.reports, x ∈ y.2.reports := by
  intro y hy x hx
  simp only [State.enter] at hy
  split at hy
  all_goals
    rw [fixed_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨v, -, hy⟩ := hy
    exact settle_reports g _ _ _ y hy x hx

theorem answer_reports (x : OnlineMove G) (s : State G) :
    ∀ y ∈ (fixed g (State.answer realHooks x s)).support, ∀ z ∈ s.reports, z ∈ y.2.reports := by
  intro y hy z hz
  cases x with
  | ora o =>
    simp only [State.answer] at hy
    rw [fixed_map, PMF.mem_support_map_iff] at hy
    obtain ⟨_, _, rfl⟩ := hy; exact hz
  | look =>
    simp only [State.answer, fixed_pure, PMF.mem_support_pure_iff] at hy
    subst hy; exact hz
  | next c r p =>
    simp only [State.answer] at hy
    split at hy
    · split at hy
      · rename_i q _
        cases q with
        | inl w => simp only [Sum.elim_inl, fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact hz
        | inr k => exact settle_reports g c k _ y hy z hz
      · simp only [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact hz
    · simp only [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact hz
  | sign c ts msg =>
    simp only [State.answer] at hy
    repeat' split at hy
    all_goals first
      | exact settle_reports g _ _ _ y hy z hz
      | (simp only [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact hz)
  | fastSign c ts msg v =>
    simp only [State.answer] at hy
    repeat' split at hy
    all_goals first
      | exact brief_reports g _ _ _ _ y hy z hz
      | (simp only [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact hz)
  | fastNext c r v =>
    simp only [State.answer] at hy
    rcases h1 : s.runs[c]? with _ | a <;> rcases h2 : s.fast.waits.lookup c with _ | k <;> simp only [h1, h2] at hy
    all_goals first
      | exact brief_reports g c v (k r 0) _ y hy z hz
      | (rw [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact hz)
  | peek c r =>
    simp only [State.answer] at hy
    split at hy
    · rw [fixed_map, PMF.mem_support_map_iff] at hy; obtain ⟨_, -, rfl⟩ := hy; exact hz
    · rw [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact hz

def GrowsR {α : Type} (p : Laws (later G g) α) : Prop :=
  ∀ (s : (later G g).σ), ∀ y ∈ (p.run s).support, ∀ x ∈ s.1.reports, x ∈ y.2.1.reports

variable {g}

theorem growsR_pure {α : Type} (a : α) : GrowsR g (pure a : Laws (later G g) α) := by
  intro s y hy x hx
  rw [StateT.run_pure, pmf_pure_eq, PMF.mem_support_pure_iff] at hy; subst hy; exact hx

theorem growsR_bind {α β : Type} {p : Laws (later G g) α} {f : α → Laws (later G g) β} (hp : GrowsR g p)
    (hf : ∀ a, GrowsR g (f a)) : GrowsR g (p >>= f) := by
  intro s y hy x hx
  rw [StateT.run_bind, pmf_bind_eq, PMF.mem_support_bind_iff] at hy
  obtain ⟨v, hv, hy⟩ := hy
  exact hf v.1 v.2 y hy x (hp s v hv x hx)

theorem growsR_map {α β : Type} (f : α → β) {p : Laws (later G g) α} (hp : GrowsR g p) : GrowsR g (f <$> p) := by
  intro s y hy x hx
  rw [StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hy
  obtain ⟨v, hv, rfl⟩ := hy; exact hp s v hv x hx

theorem growsR_pick {α : Type} (q : PMF α) : GrowsR g ((later G g).pick q) := by
  intro s y hy x hx
  simp only [Above.pick, StateT.run, PMF.mem_support_map_iff] at hy
  obtain ⟨_, _, rfl⟩ := hy; exact hx

theorem growsR_enter (e : Entry G) : GrowsR g ((later G g).enter e) := by
  intro s y hy x hx
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  exact enter_reports g e s.1 v hv x hx

theorem growsR_after (a : OnlineMove G) : GrowsR g ((later G g).after a : Laws (later G g) a.Reply) := by
  intro s y hy x hx
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  exact answer_reports g a s.1 v hv x hx

theorem growsR_first (w : World G) (a : PrepRun G) (κ : PrepResult G) : GrowsR g ((at' Task.plan g).firstCommit w a κ) := by
  simp only [at', mode']
  split_ifs
  all_goals first | exact growsR_pure _ | exact growsR_pick _ | (exfalso; simp_all)

theorem growsR_pass (w : World G) (a : PrepRun G) (κ : PrepResult G) : GrowsR g (w.commit (at' Task.plan g) a κ) := by
  unfold World.commit
  rcases h : a.transcript.sid with _ | I
  · exact growsR_pure _
  · simp only [Option.elim]
    split
    · exact growsR_bind (growsR_pure _) fun w' => growsR_map _ (growsR_enter _)
    · exact growsR_bind (growsR_map _ (growsR_first _ _ _)) fun w' => growsR_map _ (growsR_enter _)

theorem growsR_settle (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) :
    GrowsR g (w.settle (at' Task.plan g) c a p) := by
  cases p with
  | send m k => exact growsR_pure _
  | done κ => exact growsR_pass _ _ _
  | fail => exact growsR_pure _
  | ask x k => exact growsR_pure _

theorem growsR_answer (x : Move G) (w : World G) : GrowsR g (answer Task.plan (at' Task.plan g) x w) := by
  cases x with
  | start j t =>
    simp only [answer]
    refine growsR_bind (fun s y hy z hz => ?_) fun b => ?_
    · simp only [at', mode', StateT.run, pmf_pure_eq, PMF.mem_support_pure_iff] at hy
      subst hy; exact hz
    · split
      · exact growsR_settle _ _ _ _
      · exact growsR_pure _
  | reply c r p =>
    simp only [answer]
    rcases hc : w.runs[c]? with _ | a
    · exact growsR_pure _
    dsimp only
    rcases ht : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
    · exact growsR_pure _
    dsimp only
    split
    · rename_i k _
      have tail (w₁ : World G) (b : PrepRun G) (f : (ℕ → Pair) → Laws (later G g) (Response G × World G))
          (hf : ∀ v, GrowsR g (f v)) : GrowsR g (if a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 then
            (at' Task.plan g).dither w₁ b >>= f else pure a.own.2 >>= f) := by
        split
        · exact growsR_bind (growsR_pick _) hf
        · exact growsR_bind (growsR_pure _) hf
      rcases hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · exact growsR_bind (growsR_pure _) fun w₁ => tail _ _ _ fun v => growsR_settle _ _ _ _
      · dsimp only
        split
        · exact growsR_bind (growsR_pure _) fun w₁ => tail _ _ _ fun v => growsR_settle _ _ _ _
        · exact growsR_bind (growsR_map _ (growsR_pick _)) fun w₁ => tail _ _ _ fun v => growsR_settle _ _ _ _
    · exact growsR_pure _
  | abort c =>
    simp only [answer]
    split
    · exact growsR_pure _
    · exact growsR_pure _
  | look => exact growsR_pure _
  | online a => exact growsR_map _ (growsR_after a)

theorem reports_step {x : Move G} {z : Play G} {r : x.Reply} {y : Play G}
    (h : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support) : ∀ u ∈ z.2.1.reports, u ∈ y.2.1.reports := by
  intro u hu
  obtain ⟨v, hv, hvy⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  have := growsR_answer x z.1 z.2 v hv u hu
  have e : y = (v.1.2, v.2) := (congrArg (·.2) hvy).symm
  rw [e]; exact this

theorem reports_path {xs : List (Move G)} {z z' : Play G} (h : Path Task.plan g z xs z') : ∀ u ∈ z.2.1.reports, u ∈ z'.2.1.reports := by
  induction h with
  | nil => exact fun u hu => hu
  | cons x z r y xs z' hx _ ih => exact fun u hu => ih u (reports_step hx u hu)
end MoulinHelped.Witness
