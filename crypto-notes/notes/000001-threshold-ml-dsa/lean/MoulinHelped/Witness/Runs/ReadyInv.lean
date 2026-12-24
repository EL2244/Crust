import Quantum.Proof.BaseServe
import Moulin.Proof.Chain.DitherCoset
import Moulin.Proof.Gauss.Core.OneJoinBase
import Moulin.Proof.Oracle.Lifted.Base
import MoulinHelped.Witness.Runs.LateStep
open Common.Hop MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)
variable {G : Setup} (g : Oracles)

theorem serve_recs (s : State G) (a : OnlineRun G) (x : Ask) :
    ∀ v ∈ (fixed g (s.serve a x)).support, ∀ y ∈ s.stored, y ∈ v.2.stored := by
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
    subst hv; exact List.mem_cons_of_mem _ hy
  | report key =>
    simp only [State.serve, fixed_pure, PMF.mem_support_pure_iff] at hv
    subst hv; exact hy

theorem settle_recs (c : ℕ) : ∀ (p : PostCommit G (Option ReadyBatch)) (s : State G),
    ∀ y ∈ (fixed g (State.settle realHooks c p s)).support, ∀ x ∈ s.stored, x ∈ y.2.stored := by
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
      exact ih v.1 v.2 y hy z (serve_recs g s a x v hv z hz)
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

theorem padded_recs (a : OnlineRun G) (f : Outgoing G OutputShares) (x : Vals) (s : State G) :
    ∀ r ∈ (fixed g (State.padded a f x s)).support, r.2.stored = s.stored := by
  intro r hr
  unfold State.padded at hr
  split_ifs at hr
  · rw [fixed_bind, PMF.mem_support_bind_iff] at hr
    obtain ⟨v, -, hr⟩ := hr
    rw [fixed_pure, PMF.mem_support_pure_iff] at hr
    subst hr; rfl
  · rw [fixed_pure, PMF.mem_support_pure_iff] at hr
    subst hr; rfl

theorem brief_recs (c : ℕ) (x : Vals) : ∀ (p : PostCommit G Unit) (s : State G),
    ∀ y ∈ (fixed g (State.fastSettle realHooks c x p s)).support, ∀ z ∈ s.stored, z ∈ y.2.stored := by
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
      exact ih v.1 v.2 y hy z (serve_recs g s a q v hv z hz)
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
      show z ∈ v.2.stored
      rw [padded_recs g a f x s v hv]; exact hz
  | done b =>
    intro s y hy z hz
    simp only [State.fastSettle, fixed_pure, PMF.mem_support_pure_iff] at hy
    subst hy; exact hz
  | fail =>
    intro s y hy z hz
    simp only [State.fastSettle, fixed_pure, PMF.mem_support_pure_iff] at hy
    subst hy; exact hz

theorem enter_recs (e : Entry G) (s : State G) :
    ∀ y ∈ (fixed g (State.enter realHooks e s)).support, ∀ x ∈ s.stored, x ∈ y.2.stored := by
  intro y hy x hx
  simp only [State.enter] at hy
  split at hy
  all_goals
    rw [fixed_bind, PMF.mem_support_bind_iff] at hy
    obtain ⟨v, -, hy⟩ := hy
    exact settle_recs g _ _ _ y hy x hx

theorem answer_recs (x : OnlineMove G) (s : State G) :
    ∀ y ∈ (fixed g (State.answer realHooks x s)).support, ∀ z ∈ s.stored, z ∈ y.2.stored := by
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
        | inr k => exact settle_recs g c k _ y hy z hz
      · simp only [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact hz
    · simp only [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact hz
  | sign c ts msg =>
    simp only [State.answer] at hy
    repeat' split at hy
    all_goals first
      | exact settle_recs g _ _ _ y hy z hz
      | (simp only [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact hz)
  | fastSign c ts msg x =>
    simp only [State.answer] at hy
    repeat' split at hy
    all_goals first
      | exact brief_recs g _ _ _ _ y hy z hz
      | (simp only [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact hz)
  | fastNext c r x =>
    simp only [State.answer] at hy
    repeat' split at hy
    all_goals first
      | exact brief_recs g _ _ _ _ y hy z hz
      | (simp only [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact hz)
  | peek c r =>
    simp only [State.answer] at hy
    split at hy
    · rw [fixed_map, PMF.mem_support_map_iff] at hy; obtain ⟨_, -, rfl⟩ := hy; exact hz
    · rw [fixed_pure, PMF.mem_support_pure_iff] at hy; subst hy; exact hz

def Grows {α : Type} (p : Laws (later G g) α) : Prop :=
  ∀ (s : (later G g).σ), ∀ y ∈ (p.run s).support, ∀ x ∈ s.1.stored, x ∈ y.2.1.stored

variable {g}

theorem grows_pure {α : Type} (a : α) : Grows g (pure a : Laws (later G g) α) := by
  intro s y hy x hx
  rw [StateT.run_pure, pmf_pure_eq, PMF.mem_support_pure_iff] at hy; subst hy; exact hx

theorem grows_bind {α β : Type} {p : Laws (later G g) α} {f : α → Laws (later G g) β} (hp : Grows g p)
    (hf : ∀ a, Grows g (f a)) : Grows g (p >>= f) := by
  intro s y hy x hx
  rw [StateT.run_bind, pmf_bind_eq, PMF.mem_support_bind_iff] at hy
  obtain ⟨v, hv, hy⟩ := hy
  exact hf v.1 v.2 y hy x (hp s v hv x hx)

theorem grows_map {α β : Type} (f : α → β) {p : Laws (later G g) α} (hp : Grows g p) : Grows g (f <$> p) := by
  intro s y hy x hx
  rw [StateT.run_map, PMF.monad_map_eq_map, PMF.mem_support_map_iff] at hy
  obtain ⟨v, hv, rfl⟩ := hy; exact hp s v hv x hx

theorem grows_pick {α : Type} (q : PMF α) : Grows g ((later G g).pick q) := by
  intro s y hy x hx
  simp only [Above.pick, StateT.run, PMF.mem_support_map_iff] at hy
  obtain ⟨_, _, rfl⟩ := hy; exact hx

theorem grows_enter (e : Entry G) : Grows g ((later G g).enter e) := by
  intro s y hy x hx
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  exact enter_recs g e s.1 v hv x hx

theorem grows_after (a : OnlineMove G) : Grows g ((later G g).after a : Laws (later G g) a.Reply) := by
  intro s y hy x hx
  obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
  exact answer_recs g a s.1 v hv x hx

theorem grows_first (w : World G) (a : PrepRun G) (κ : PrepResult G) : Grows g ((at' Task.plan g).firstCommit w a κ) := by
  simp only [at', mode']
  split_ifs
  all_goals first | exact grows_pure _ | exact grows_pick _ | (exfalso; simp_all)

theorem grows_pass (w : World G) (a : PrepRun G) (κ : PrepResult G) : Grows g (w.commit (at' Task.plan g) a κ) := by
  unfold World.commit
  rcases h : a.transcript.sid with _ | I
  · exact grows_pure _
  · simp only [Option.elim]
    split
    · exact grows_bind (grows_pure _) fun w' => grows_map _ (grows_enter _)
    · exact grows_bind (grows_map _ (grows_first _ _ _)) fun w' => grows_map _ (grows_enter _)

theorem grows_settle (w : World G) (c : ℕ) (a : PrepRun G) (p : PreCommit G (PrepResult G)) :
    Grows g (w.settle (at' Task.plan g) c a p) := by
  cases p with
  | send m k => exact grows_pure _
  | done κ => exact grows_pass _ _ _
  | fail => exact grows_pure _
  | ask x k => exact grows_pure _

theorem grows_answer (x : Move G) (w : World G) : Grows g (answer Task.plan (at' Task.plan g) x w) := by
  cases x with
  | start j t =>
    simp only [answer]
    refine grows_bind (fun s y hy z hz => ?_) fun b => ?_
    · simp only [at', mode', StateT.run, pmf_pure_eq, PMF.mem_support_pure_iff] at hy
      subst hy; exact hz
    · split
      · exact grows_settle _ _ _ _
      · exact grows_pure _
  | reply c r p =>
    simp only [answer]
    rcases hc : w.runs[c]? with _ | a
    · exact grows_pure _
    dsimp only
    rcases ht : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
    · exact grows_pure _
    dsimp only
    split
    · rename_i k _
      have tail (w₁ : World G) (b : PrepRun G) (f : (ℕ → Pair) → Laws (later G g) (Response G × World G))
          (hf : ∀ v, Grows g (f v)) : Grows g (if a.transcript.past.length = 1 ∧ a.party ∈ a.transcript.task.rounders ∧ a.transcript.task.attempts ≠ 0 then
            (at' Task.plan g).dither w₁ b >>= f else pure a.own.2 >>= f) := by
        split
        · exact grows_bind (grows_pick _) hf
        · exact grows_bind (grows_pure _) hf
      rcases hd : (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · exact grows_bind (grows_pure _) fun w₁ => tail _ _ _ fun v => grows_settle _ _ _ _
      · dsimp only
        split
        · exact grows_bind (grows_pure _) fun w₁ => tail _ _ _ fun v => grows_settle _ _ _ _
        · exact grows_bind (grows_map _ (grows_pick _)) fun w₁ => tail _ _ _ fun v => grows_settle _ _ _ _
    · exact grows_pure _
  | abort c =>
    simp only [answer]
    split
    · exact grows_pure _
    · exact grows_pure _
  | look => exact grows_pure _
  | online a => exact grows_map _ (grows_after a)

theorem recs_step {x : Move G} {z : Play G} {r : x.Reply} {y : Play G}
    (h : (r, y) ∈ (step Task.plan (at' Task.plan g) x z).support) : ∀ u ∈ z.2.1.stored, u ∈ y.2.1.stored := by
  intro u hu
  obtain ⟨v, hv, hvy⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  have := grows_answer x z.1 z.2 v hv u hu
  have e : y = (v.1.2, v.2) := (congrArg (·.2) hvy).symm
  rw [e]; exact this

theorem recs_path' {xs : List (Move G)} {z z' : Play G} (h : Path Task.plan g z xs z') : ∀ u ∈ z.2.1.stored, u ∈ z'.2.1.stored := by
  induction h with
  | nil => exact fun u hu => hu
  | cons x z r y xs z' hx _ ih => exact fun u hu => ih u (recs_step hx u hu)
end MoulinHelped.Witness
