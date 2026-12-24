import MoulinHelped.Sealed.OnBytes.Proof.CoreDeaf
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.Core
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
open Moulin.Engine (nth)
variable {G : Setup} {V α β : Type} {D : Form G V}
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
theorem acts_then {p : Act D α} {a b b' σ σ'} (f : α → Act D β) (h : acts g p b σ = .pure ((a, b'), σ')) : acts g (p >>= f) b σ = acts g (f a) b' σ' :=
  rights_then (p := p.run b) (fun r => (f r.1).run r.2) h
theorem acts_lift {p : Calls G α} {a σ σ'} (b : Books D) (h : rights g p σ = .pure (a, σ')) : acts g (monadLift p : Act D α) b σ = .pure ((a, b), σ') :=
  rights_then (fun a => pure (a, b)) h
theorem acts_get (b : Books D) (σ) : acts g get b σ = .pure ((b, b), σ) := rfl
theorem acts_set (b b' : Books D) (σ) : acts g (set b') b σ = .pure ((⟨⟩, b'), σ) := rfl
theorem acts_modify (f : Books D → Books D) (b σ) : acts g (modify f) b σ = .pure ((⟨⟩, f b), σ) := rfl

/-! ## The game over the tables is the game itself, but for streams and dithers -/
abbrev μ₀ : Mode G (StateT (State G) X) := modeProbed realHooks fun _ _ _ => pure 0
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
theorem low_fast (c : ℕ) (v : Vals) (p : PostCommit G Unit) (s : State G) :
    State.fastSettle (lowHooks G) c v p s = down (State.fastSettle realHooks c v p s) := by
  induction p generalizing s with
  | ask x k ih =>
    rw [State.fastSettle, State.fastSettle]; cases s.runs[c]?
    · rfl
    rename_i a
    refine Eq.trans ?_ (down_bind (s.serve a x) fun r => State.fastSettle realHooks c v (k r.1) r.2).symm
    exact congrArg (down (s.serve a x) >>= ·) (funext fun r : x.Ans × State G => ih r.1 r.2)
  | send f k =>
    rw [State.fastSettle, State.fastSettle]; cases s.runs[c]?
    · rfl
    exact (down_map ..).symm
  | done | fail => rfl
theorem low_peek (a : OnlineRun G) (s : State G) (y : Vals) (p : PostCommit G Unit) :
    State.peekProbed (lowHooks G) a s y p = down (State.peekProbed realHooks a s y p) := by
  induction p with
  | ask x k ih =>
    rw [State.peekProbed, State.peekProbed]
    refine Eq.trans ?_ (down_bind (s.serve a x) fun r => State.peekProbed realHooks a s y (k r.1)).symm
    exact congrArg (down (s.serve a x) >>= ·) (funext fun r : x.Ans × State G => ih r.1)
  | send | done | fail => rfl
theorem low_answer (x : OnlineMove G) (s : State G) : State.answerProbed (lowHooks G) x s = down (State.answerProbed realHooks x s) := by
  cases x with
  | ora z => rfl
  | look => rfl
  | peek c r =>
    rcases ha : s.runs[c]? with _ | a <;> rcases hk : s.fast.waits.lookup c with _ | k <;> simp only [State.answerProbed, ha, hk]
    exacts [rfl, rfl, rfl, by rw [low_peek, down_map]]
  | fastNext c r v =>
    show State.answer (lowHooks G) (.fastNext c r v) s = down (State.answer realHooks (.fastNext c r v) s)
    rcases ha : s.runs[c]? with _ | a <;> rcases hk : s.fast.waits.lookup c with _ | k <;> simp only [State.answer, ha, hk]
    exacts [rfl, rfl, rfl, low_fast ..]
  | fastSign c ts m v =>
    show State.answer (lowHooks G) (.fastSign c ts m v) s = down (State.answer realHooks (.fastSign c ts m v) s)
    rcases ha : s.runs[c]? with _ | a
    · simp only [State.answer, ha]; rfl
    rcases hr : a.result with _ | _ | pool <;> simp only [State.answer, ha, hr]
    · rfl
    · rfl
    split_ifs
    all_goals first | exact low_fast .. | rfl
  | next c r p =>
    show State.answer (lowHooks G) (.next c r p) s = down (State.answer realHooks (.next c r p) s)
    rcases ha : s.runs[c]? with _ | a
    · simp only [State.answer, ha]; rfl
    rcases hy : a.take s.tags (fun _ => False) r p with _ | y | y <;> simp only [State.answer, ha, hy]
    exacts [rfl, rfl, low_settle ..]
  | sign c ts m =>
    show State.answer (lowHooks G) (.sign c ts m) s = down (State.answer realHooks (.sign c ts m) s)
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
theorem rights_move (x : Move G) (o) : rights g (move x o) (z, u) =
    (fixed g (MoulinHelped.answer Task.plan (fed false u o) x z.1 z.2)).map fun r => (r.1.1, (r.1.2, r.2), u) := by
  show fixed g ((_ <$> (_ <$> _)) >>= _) = _
  rw [bind_map_left, bind_map_left, fixed_bind]; rfl
theorem core_eq' (x : Move G) : fixed (ora g) (Sessions.core x z) =
    (fixed (ora g) (MoulinHelped.answer Task.plan μ₀ x z.1 z.2)).map fun r => (r.1.1, r.1.2, r.2) := fixed_map ..
/-- A move that reads no stream and no dither. -/
theorem rights_core {x : Move G} (nr : ∀ c r p, x ≠ .reply c r p) (o) :
    rights g (move x o) (z, u) = (fixed (ora g) (Sessions.core x z)).map fun r => (r.1, r.2, u) := by
  have e : MoulinHelped.answer Task.plan (fed false u o) x z.1 z.2 = down (MoulinHelped.answer Task.plan μ₀ x z.1 z.2) := by
    cases x with
    | reply => exact (nr _ _ _ rfl).elim
    | look => rfl
    | abort => rw [answer_stop, answer_stop]; rfl
    | start => rw [answer_start, answer_start]; rfl
    | online x =>
      show State.answerProbed (lowHooks G) x z.2 >>= _ = down (State.answerProbed realHooks x z.2 >>= _)
      rw [low_answer, down_bind]; rfl
  rw [rights_move, e, fixed_down, core_eq', PMF.map_comp]; rfl
theorem rights_same {x : Move G} (nr : ∀ c r p, x ≠ .reply c r p) (o) {y} (h : fixed (ora g) (Sessions.core x z) = .pure (y, z')) :
    rights g (move x o) (z, u) = .pure (y, z', u) := by rw [rights_core nr, h, PMF.pure_map]
theorem does_of {x : Move G} {y} (h : fixed (ora g) (Sessions.core x z) = .pure (y, z')) : Sessions.Does (ora g) x z y z' := by
  unfold Sessions.Does; rw [h]; exact (PMF.mem_support_pure_iff ..).2 rfl
theorem core_online (x : OnlineMove G) : fixed (ora g) (Sessions.core (.online x) z) =
    (fixed (ora g) (State.answerProbed realHooks x z.2)).map fun r => (r.1, z.1, r.2) := by
  show fixed _ (_ <$> (State.answerProbed realHooks x z.2 >>= _)) = _
  rw [fixed_map, fixed_bind, PMF.map_bind]
  exact congrArg (PMF.bind _) (funext fun _ => PMF.pure_map ..)
theorem core_late {x : OnlineMove G} {y s} (h : fixed (ora g) (State.answer realHooks x z.2) = .pure (y, s))
    (np : ∀ c r, x ≠ .peek c r := by intro _ _ e; cases e) : fixed (ora g) (Sessions.core (.online x) z) = .pure (y, z.1, s) := by
  have : State.answerProbed realHooks x z.2 = State.answer realHooks x z.2 := by cases x <;> first | rfl | exact (np _ _ rfl).elim
  rw [core_online, this, h, PMF.pure_map]
theorem rights_lateRuns : rights g lateRuns (z, u) = .pure (z.2.runs.length, z, u) :=
  (rights_map _ (rights_same (fun _ _ _ e => by cases e) none (core_late (x := .look) rfl))).trans (by simp)
theorem rights_look : rights g (move .look) (z, u) = .pure ((z.1.tags, z.1.runs.length), z, u) := rights_same (fun _ _ _ e => by cases e) none rfl
end MoulinHelped.Sealed.OnBytes.Core
