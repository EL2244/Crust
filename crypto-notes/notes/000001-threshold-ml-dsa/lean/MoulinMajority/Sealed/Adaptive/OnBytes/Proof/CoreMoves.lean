import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CorePhase
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
set_option linter.unusedSectionVars false
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac Still Upto put_same calls_none both_ask avg_unif_set fill_all puts_off puts_at puts avg_swap mean_sample mean_bind mean_map on_le_budget mean_ret serve_plain mean_draw serve_bind' serve_nest via_call' lookup_new)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
open MoulinMajority.Adaptive.Approvals (Does)
open MoulinMajority.Adaptive.Approvals.Core (μ₀)
variable {g : Fix G} {z z' : GameState G} {u : Shelf G}

/-! ## Rules for runs of the books -/
theorem rights_pure (a : α) (σ : Under G) : rights g (pure a) σ = .pure (a, σ) := rfl
theorem rights_bind (p : Calls G α) (f : α → Calls G β) (σ) : rights g (p >>= f) σ = (rights g p σ).bind fun r => rights g (f r.1) r.2 := by
  rw [rights, serve_bind', fixed_bind]; rfl
theorem rights_then {p : Calls G α} {a σ σ'} (f : α → Calls G β) (h : rights g p σ = .pure (a, σ')) : rights g (p >>= f) σ = rights g (f a) σ' := by
  rw [rights_bind, h, PMF.pure_bind]
theorem rights_map {p : Calls G α} {a σ σ'} (f : α → β) (h : rights g p σ = .pure (a, σ')) : rights g (f <$> p) σ = .pure (f a, σ') :=
  rights_then _ h
theorem rights_cell (c : Cell G) (σ : Under G) : rights g (cell c) σ = .pure (g (.inl c), σ) := rfl
theorem rights_mapM {f : α → Calls G β} {v : α → β} {σ} (l : List α) (h : ∀ a ∈ l, rights g (f a) σ = .pure (v a, σ)) :
    rights g (l.mapM f) σ = .pure (l.map v, σ) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.mapM_cons]
    exact (rights_then _ (h a (.head _))).trans (rights_then _ (ih fun b m => h b (.tail _ m)))
theorem rights_each {n : ℕ} {f : Fin n → Calls G β} {v : Fin n → β} {σ} (h : ∀ a, rights g (f a) σ = .pure (v a, σ)) :
    rights g (each n f) σ = .pure (v, σ) := by
  induction n with
  | zero => exact congrArg (fun v => PMF.pure (v, σ)) (funext fun j => j.elim0)
  | succ k ih =>
    exact (rights_then _ (h 0)).trans ((rights_then _ (ih fun j => h j.succ)).trans (congrArg (fun v => PMF.pure (v, σ)) (Fin.cons_self_tail v)))
theorem acts_pure (a : α) (b : Books D) (σ) : acts g (pure a) b σ = .pure ((a, b), σ) := rfl
theorem acts_then {p : Deed D α} {a b b' σ σ'} (f : α → Deed D β) (h : acts g p b σ = .pure ((a, b'), σ')) : acts g (p >>= f) b σ = acts g (f a) b' σ' :=
  rights_then (p := p.run b) (fun r => (f r.1).run r.2) h
theorem acts_lift {p : Calls G α} {a σ σ'} (b : Books D) (h : rights g p σ = .pure (a, σ')) : acts g (monadLift p : Deed D α) b σ = .pure ((a, b), σ') :=
  rights_then (fun a => pure (a, b)) h
theorem acts_get (b : Books D) (σ) : acts g get b σ = .pure ((b, b), σ) := rfl
theorem acts_set (b b' : Books D) (σ) : acts g (set b') b σ = .pure ((⟨⟩, b'), σ) := rfl
theorem acts_modify (f : Books D → Books D) (b σ) : acts g (modify f) b σ = .pure ((⟨⟩, f b), σ) := rfl

/-! ## The game over the tables is the game itself, but for streams and dithers -/
theorem down_bind (p : X α) (f : α → X β) : (down (p >>= f) : Low G β) = down p >>= fun a => down (f a) := Hop.via_bind ..
theorem down_map (f : α → β) (p : X α) : (down (f <$> p) : Low G β) = f <$> down p := down_bind p _
theorem fixed_down (p : X α) : fixed g (down p) = fixed (ora g) p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (PMF.bind q) (funext ih)
  | ask x k ih => exact ih _
theorem low_settle (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (s : State G) :
    State.settle (lowHooks G) c p s = down (State.settle realHooks c p s) := by
  induction p generalizing s with
  | ask x k ih =>
    rw [State.settle, State.settle]; cases s.runs[c]?
    · rfl
    rename_i a
    refine Eq.trans ?_ (down_bind (s.serve a x) fun r => State.settle realHooks c (k r.1) r.2).symm
    exact congrArg (down (s.serve a x) >>= ·) (funext fun r : x.Ans × State G => ih r.1 r.2)
  | send f k => rw [State.settle, State.settle]; cases s.runs[c]? <;> rfl
  | done | fail => rfl
theorem low_enter (e : Entry G) (s : State G) : State.enter (lowHooks G) e s = down (State.enter realHooks e s) := by
  unfold State.enter; dsimp only
  split
  · rw [bind_map_left, bind_map_left, down_bind]; exact congrArg _ (funext fun _ => low_settle ..)
  all_goals exact low_settle ..
theorem low_answer (x : OnlineMove G) (s : State G) : State.answer (lowHooks G) x s = down (State.answer realHooks x s) := by
  cases x with
  | ora z => rfl
  | look => rfl
  | next c r p =>
    rcases ha : s.runs[c]? with _ | a
    · simp only [State.answer, ha]; rfl
    rcases hy : a.take s.tags (fun _ => False) r p with _ | y | y <;> simp only [State.answer, ha, hy]
    exacts [rfl, rfl, low_settle ..]
  | sign c ts m =>
    rcases ha : s.runs[c]? with _ | a
    · simp only [State.answer, ha]; rfl
    rcases hr : a.result with _ | _ | pool <;> simp only [State.answer, ha, hr]
    · rfl
    · rfl
    split_ifs
    all_goals first | exact low_settle .. | rfl
theorem fed_settle (late o) (w : World G) (c a q s) : w.settle (fed late u o) c a q s = down (w.settle μ₀ c a q s) := by
  cases q with
  | ask x _ => exact x.elim
  | fail => rfl
  | send m k => rfl
  | done κ =>
    rw [settle_done, settle_done]
    rcases hI : ({ a with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI), pass_none (h := hI)]; rfl
    rw [pass_eq (h := hI), pass_eq (h := hI)]
    have en (w' : World G) (s : State G) : ((·, w') <$> (fed late u o).enter (w'.entryAt I { a with result := some κ } κ)) s =
        down (((·, w') <$> μ₀.enter (w'.entryAt I { a with result := some κ } κ)) s) := by
      show State.enter (lowHooks G) _ s >>= _ = down (State.enter realHooks _ s >>= _)
      rw [low_enter, down_bind]; rfl
    unfold World.firstAt; split_ifs
    · exact en _ s
    · exact en _ s
theorem rights_at (x : Move G) (o) : rights g (move x o) (z, u) =
    (fixed g (moveAt (lowHooks G) (fed false u o) x z)).map fun r => (r.1.1, r.2, u) := by
  show fixed g ((_ <$> _) >>= _) = _
  rw [bind_map_left, fixed_bind]; rfl
theorem core_at (x : Move G) : fixed (ora g) (Sessions.core x z) = (fixed (ora g) (moveAt realHooks μ₀ x z)).map fun r => (r.1.1, r.2) := fixed_map ..
/-- The moves that the game with falls answers as the static game does. -/
def Usual (w : World G) : Move G → Prop
  | .start .. | .online (.sign ..) => False | .reply c _ p => namesAt w c p = p | _ => True
theorem at_usual {M : Type → Type 1} [Monad M] [LawfulMonad M] (η : Hooks G M) (μ : Mode G (StateT (State G) M)) {x : Move G} (h : Usual z.1 x) :
    moveAt η μ x z = (fun r => ((r.1.1, []), r.1.2, r.2)) <$> Adaptive.answer Task.plan μ x z.1 z.2 := by
  rcases x with _ | _ | _ | _ | (_ | _ | _ | _)
  · exact False.elim h
  · rw [moveAt, show namesAt z.1 _ _ = _ from h]; exact Functor.map_map ..
  all_goals first | exact Functor.map_map .. | exact False.elim h
theorem rights_move {x : Move G} (h : Usual z.1 x) (o) : rights g (move x o) (z, u) =
    (fixed g (Adaptive.answer Task.plan (fed false u o) x z.1 z.2)).map fun r => (r.1.1, (r.1.2, r.2), u) := by
  rw [rights_at, at_usual _ _ h, fixed_map, PMF.map_comp]; rfl
theorem core_eq' {x : Move G} (h : Usual z.1 x) : fixed (ora g) (Sessions.core x z) =
    (fixed (ora g) (Adaptive.answer Task.plan μ₀ x z.1 z.2)).map fun r => (r.1.1, r.1.2, r.2) := by
  rw [core_at, at_usual _ _ h, fixed_map, PMF.map_comp]; rfl
theorem low_open (c ts m) (s : State G) : State.open (lowHooks G) c ts m s = down (State.open realHooks c ts m s) := by
  rcases ha : s.runs[c]? with _ | a
  · simp only [State.open, ha]; rfl
  rcases hr : a.result with _ | _ | pool <;> simp only [State.open, ha, hr]
  · rfl
  · rfl
  split_ifs
  · rw [low_settle, down_map]
  · rfl
/-- A start at party j. -/
theorem begin_at {M : Type → Type 1} [Monad M] [LawfulMonad M] (μ : Mode G M) (j : Party G) (t : Task G) (w : World G) : Adaptive.begin μ j t w =
    μ.takes t j >>= fun b => pure (if t.Ok ∧ j ∈ (t.parties ∪ t.receivers) \ G.corrupt ∧ w.runs.length < G.maxRuns ∧ b = true then
      (.sent {}, w.begun Task.plan j t) else (.quiet, w)) := by
  simp only [Adaptive.begin]
  congr 1; funext b
  split_ifs with hs
  · simp only [World.settle, World.begun, Plan.party, PartySteps.bind_eq, exchange, PartySteps.bind, PartySteps.cont]
    rw [List.set_append_right _ _ (le_refl _), Nat.sub_self]; rfl
  · rfl
/-- A move that reads no stream and no dither. -/
theorem rights_same {x : Move G} (nr : ∀ c r p, x ≠ .reply c r p) (o) {y} (h : fixed (ora g) (Sessions.core x z) = .pure (y, z')) :
    rights g (move x o) (z, u) = .pure (y, z', u) := by
  have e : moveAt (lowHooks G) (fed false u o) x z = down (moveAt realHooks μ₀ x z) := by
    rcases x with _ | _ | _ | _ | x
    · rw [moveAt, moveAt, begin_at, begin_at]; rfl
    · exact (nr _ _ _ rfl).elim
    · rw [at_usual _ _ (by trivial), at_usual _ _ (by trivial), answer_stop, answer_stop]; rfl
    · rfl
    have usual (v : Usual z.1 (.online x)) : moveAt (lowHooks G) (fed false u o) (.online x) z = down (moveAt realHooks μ₀ (.online x) z) := by
      rw [at_usual _ _ v, at_usual _ _ v, down_map]
      refine congrArg _ ?_
      show State.answer (lowHooks G) x z.2 >>= _ = down (State.answer realHooks x z.2 >>= _)
      rw [low_answer, down_bind]; rfl
    cases x with
    | sign => rw [moveAt, moveAt, low_open, down_map]
    | _ => exact usual trivial
  rw [rights_at, e, fixed_down]
  rw [core_at] at h
  exact ((PMF.map_comp ..).symm.trans (congrArg (PMF.map fun r : x.Reply × GameState G => (r.1, r.2, u)) h)).trans (PMF.pure_map ..)
theorem does_of {x : Move G} {y} (h : fixed (ora g) (Sessions.core x z) = .pure (y, z')) : Does (ora g) x z y z' := by
  unfold Does; rw [h]; exact (PMF.mem_support_pure_iff ..).2 rfl
theorem core_late {x : OnlineMove G} {y s} (h : fixed (ora g) (State.answer realHooks x z.2) = .pure (y, s)) (v : Usual z.1 (.online x) := by trivial) :
    fixed (ora g) (Sessions.core (.online x) z) = .pure (y, z.1, s) := by
  rw [core_eq' v]
  show PMF.map _ (fixed _ (State.answer realHooks x z.2 >>= _)) = _
  rw [fixed_bind, h, PMF.pure_bind]; exact PMF.pure_map ..
theorem core_open {c ts m y l s} (h : fixed (ora g) (State.open realHooks c ts m z.2) = .pure ((y, l), s)) :
    fixed (ora g) (Sessions.core (.online (.sign c ts m)) z) = .pure (y, z.1, s) := by
  rw [core_at, moveAt, fixed_map, h, PMF.pure_map, PMF.pure_map]
theorem rights_lateRuns : rights g lateRuns (z, u) = .pure (z.2.runs.length, z, u) :=
  (rights_map _ (rights_same (fun _ _ _ e => by cases e) none (core_late rfl))).trans (by simp)
theorem rights_look : rights g (move .look) (z, u) = .pure ((z.1.tags, z.1.runs.length), z, u) := rights_same (fun _ _ _ e => by cases e) none rfl
end MoulinMajority.Adaptive.Sealed.OnBytes.Core
