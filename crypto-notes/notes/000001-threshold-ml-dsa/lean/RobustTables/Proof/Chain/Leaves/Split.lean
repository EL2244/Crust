import RobustTables.Proof.Chain.Leaves.Shape
import RobustTables.Proof.Batches.Leaves.SplitTurns
import RobustTables.Proof.Batches.Leaves.SplitTop

/-! # Leaves set late beside the run for `u`: both games are the caller against its hosts -/
noncomputable section
namespace RobustTables.Chain.Leaves
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores.Wire.Locks (Reads)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Leaves
open scoped ENNReal

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {Q α β : Type} {A : Q → Type} (H : (c : Q) → World E → PMF (A c × World E)) (X : Rules F C C') {late : Bool}

/-! ## Code that reads no leaf and makes no act -/
/-- Batches answer by draws, on the oracles of the game. -/
def served : (x : E.Call ⊕ Inner Y) → World E → Flat Y (Two (Extra.Call.Ans E) Inner.Val x × World E)
  | .inl c, w => sample (engine E X.profile c w)
  | .inr z, w => (·, w) <$> call z
theorem keeper_feed (q : Code Y E.Call (Extra.Call.Ans E) α) (w : World E) (e : Stock p) :
    (q.serve (feed X) w).serve (keeper Y late) e = (·, e) <$> q.serve (served X) w := by
  induction q generalizing w with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b w)
  | ask x k ih =>
    rcases x with c | z
    · exact congrArg (Prog.draw (engine E X.profile c w)) (funext fun r => ih r.1 r.2)
    · exact congrArg (Prog.ask z) (funext fun v => ih v w)
/-- Code of the game runs as code on plain ports, and leaves the table of leaves as it is. -/
def Fed (c : Code Y Q A α) (c' : Code Y E.Call (Extra.Call.Ans E) α) : Prop :=
  ∀ w T, (c.serve (absorb H) (w, T)).Same ((fun r => (r.1, r.2, T)) <$> c'.serve (served X) w)
variable {H X} {c : Code Y Q A α} {c' : Code Y E.Call (Extra.Call.Ans E) α}
theorem Fed.pure (a : α) : Fed (Y := Y) H X (pure a) (pure a) := fun _ _ => .refl _
theorem Fed.sample (l : PMF α) : Fed (Y := Y) H X (sample l) (sample l) := fun _ _ => .refl _
theorem Fed.bind {f : α → Code Y Q A β} {f' : α → Code Y E.Call (Extra.Call.Ans E) β} (h : Fed H X c c') (k : ∀ a, Fed H X (f a) (f' a)) :
    Fed H X (c >>= f) (c' >>= f') := fun w T => by
  rw [serve_seq, serve_seq, _root_.map_bind]
  refine ((h w T).left _).trans ?_
  rw [bind_map_left]
  exact .right _ fun r => k r.1 r.2 T
theorem Fed.map (h : Fed H X c c') (f : α → β) : Fed H X (f <$> c) (f <$> c') := h.bind fun _ => .pure _
theorem Fed.serve {Z σ : Type} {V : Z → Type} {S : Z → Prop} {q : Prog Z V α} (r : Reads S q) {k : (z : Z) → σ → Code Y Q A (V z × σ)}
    {k' : (z : Z) → σ → Code Y E.Call (Extra.Call.Ans E) (V z × σ)} (h : ∀ z s, S z → Fed H X (k z s) (k' z s)) (s : σ) :
    Fed H X (q.serve k s) (q.serve k' s) := by
  induction q generalizing s with
  | ret a => exact .pure _
  | draw l c ih => exact (Fed.sample l).bind fun b => ih b (r b) s
  | ask z c ih => exact (h z s r.1).bind fun y => ih y.1 (r.2 _) y.2
theorem Fed.keeps {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) : Fed (Y := Y) H X
    (keeps (V := Two A Inner.Val) ν (.inr z) T) (keeps (V := Two (Extra.Call.Ans E) Inner.Val) ν (.inr z) T) := by
  rcases e : T z with _ | v <;> simp only [Common.keeps, e]
  exacts [(Fed.sample _).map _, .pure _]
variable {W : Ports E Q A} (ws : (R.words C).Table) (ts : (R.tallying C).Table)
theorem fed_port (reach : Reaches X Y H late W) (x : Asks R C E.Call) (t : Rest R C) (h : Tame x) :
    Fed H X ((port W x).serve (base ws ts) t) (base ws ts x t) := by
  rcases x with ((c | z) | z) | x
  · rw [port, base_below]
    exact Fed.map (c' := call (R := Two (Extra.Call.Ans E) Inner.Val) (.inl c)) (fun w T => reach.ask c (w, T)) _
  · rw [port, base_below]
    exact Fed.map (c' := call (R := Two (Extra.Call.Ans E) Inner.Val) (.inr z)) (fun w T => .of_eq (absorb_own H h _)) _
  · rw [show port W (.inl (.inr z)) = call (R := Asks.Val A) (.inl (.inr z)) from rfl, serve_call]
    refine Fed.map ?_ _
    exact Fed.keeps _ z t.2
  · rw [show port W (.inr x) = call (R := Asks.Val A) (.inr x) from rfl, serve_call]
    refine Fed.map ?_ _
    rcases x with x | x
    · exact .pure _
    · simp only [trueTools, serve_via, own, serve_call]
      refine Fed.serve (reads_all _) (fun z T _ => ?_) _
      exact Fed.keeps (Course.Extra.law (Y := R) (C := C)) (.inr z) T
theorem Shape.fed (reach : Reaches X Y H late W) {c : Over R C Q A α} {c'} (h : Shape W c c') (t : Rest R C) :
    Fed H X (c.serve (base ws ts) t) (c'.serve (base ws ts) t) := by
  rw [h.1, serve_via]; exact Fed.serve h.2 (fed_port ws ts reach) t

/-! ## The memory and the store -/
/-- The memory with the salts, Commits and leaves of the store. -/
def rejoin (s : Hall R) (e : Stock p) : Hall R := { s with home := join s.home e }
variable (N : ℕ) (spell : F.Dg → Bytes) (key : Key) (υ : F.Dg → Finset p.Party → F.Rounds)
theorem running_join (s : Home Y) (e : Stock p) (T : R.Track) (x : R.Turn C) : running W spell key (join s e) T x = running W spell key s T x := by
  cases x <;> rfl
theorem act_join {x : Act E R} (h : Outer x) (s : Hall R) (e : Stock p) :
    act X N late W spell key υ x (rejoin s e) = (fun r => (r.1, rejoin r.2 e)) <$> act X N late W spell key υ x s := by
  rcases x with x | x | ⟨j, c⟩
  · cases x with
    | cover a => rfl
    | move y => cases y <;> first | exact h.elim | rfl
    | _ => exact h.elim
  · simp only [act, rejoin, running_join, _root_.map_bind]
    refine congrArg _ (funext fun ⟨r, T, y⟩ => ?_)
    rcases y with _ | y
    · rfl
    · simp only [Option.elim, passing, below_map, Functor.map_map, note_join]
      rfl
  · rfl

/-! ## From single moves to the whole game -/
/-- Each move of the game, over the tools, is the move of the caller against its host. -/
theorem link_act (ok : Y.Ok) (reach : Reaches X Y H late W) (x : Act E R) (s : Hall R) (t : Rest R C) (w : World E) (e : Stock p) :
    (((fun r => (r.1.1, r.1.2, r.2)) <$> (act X N late W spell key υ x (rejoin s e)).serve (base ws ts) t).serve (absorb H) (w, e.table)).Same
      ((fun r => ((r.1.1, rejoin r.1.2.1.1 r.2, r.1.2.1.2), r.1.2.2, r.2.table)) <$> (hosting X N spell key υ ws ts (.inr x) ((s, t), w)).serve (keeper Y late) e) := by
  by_cases h : Outer x
  · have e' : hosting X N spell key υ ws ts (.inr x) ((s, t), w) = outside X N spell key υ ws ts x s t w := by
      rcases x with x | x | ⟨j, c⟩
      exacts [if_pos h, rfl, rfl]
    rw [e', outside, act_join N spell key υ h]
    simp only [serve_map, keeper_feed, Functor.map_map]
    refine ((((shape_act spell key X N υ late false h s).fed ws ts reach t) w e.table).map _).trans (.of_eq ?_)
    rw [Functor.map_map]
  rcases x with x | x | ⟨j, c⟩
  · rw [show hosting X N spell key υ ws ts (.inr (.batch x)) ((s, t), w) = inside X N key υ x s t w from if_neg h, inside, act_inner spell key X N υ late h]
    simp only [serve_map, base_below, Functor.map_map]
    refine ((turns p F Y C C' E X N Q A H late W key υ ok reach x s.home w e).map _).trans (.of_eq ?_)
    rw [Functor.map_map]; rfl
  all_goals exact (h trivial).elim
/-- The adversary, a host for it and the last test. -/
theorem tested (B : Player E R (Bytes × Sig)) (w₀ : World E)
    (k : (x : Bytes ⊕ Act E R) → Hall R → Over R C Q A (Two (fun _ => Out) Act.Reply x × Hall R)) (hash : ∀ z s, k (.inl z) s = (·, s) <$> below (hashed z))
    (ok : Y.Ok) (reach : Reaches X Y H late W) (moves : ∀ x s, k (.inr x) s = act X N late W spell key υ x s) :
    (Prod.fst <$> (tooled (trueTools ws ts) (.start _, ()) (B.serve k {}) >>= fun r =>
      (· ∨ r.2.split) <$> (forged key r.2.home.held.desk.book r.1).via hashed).serve (absorb H) (w₀, fun _ => none)).Same
      (Prod.fst <$> (B.serve (hosting X N spell key υ ws ts) (({}, (.start _, ()), fun _ => none), w₀) >>= fun r =>
        (· ∨ r.2.1.1.split) <$> (forged key r.2.1.1.home.held.desk.book r.1).via hashed).serve (keeper Y late) (empty p)) := by
  have := same_nest (k := fun x (u : Hall R × Rest R C) => (fun r => (r.1.1, r.1.2, r.2)) <$> (k x u.1).serve (base ws ts) u.2) (a := absorb H)
    (k' := hosting X N spell key υ ws ts) (b := keeper Y late) (fun s e => (rejoin s.1.1 e, s.1.2)) (fun s e => (s.2, e.table))
    (fun x s e => by
      rcases x with z | x
      · refine .of_eq ?_
        rw [hash, hosting]
        simp only [serve_map, base_below, Functor.map_map]
        rw [hashed, hashed, absorb_own H (z := .inl (.inl (.inl (.inl z)))) trivial, keeper_own]
        simp only [Functor.map_map]
      · rw [moves]; exact link_act ws ts N spell key υ ok reach x s.1.1 s.1.2 s.2 e) B (({}, (.start _, ()), fun _ => none), w₀) (empty p)
  have start : rejoin ({} : Hall R) (empty p) = {} := congrArg (fun h => ({ home := h } : Hall R)) join_empty
  have left (g : Prop → Prop) (x : P Prop) (u) : Prod.fst <$> (g <$> x.via hashed : Code Y Q A Prop).serve (absorb H) u = g <$> x.via hashing := by
    rw [serve_map, Functor.map_map, ← absorb_test H x u, Functor.map_map]
  have right (g : Prop → Prop) (x : P Prop) (e) : Prod.fst <$> (g <$> x.via hashed : Ops Y Prop).serve (keeper Y late) e = g <$> x.via hashing := by
    rw [serve_map, Functor.map_map, ← keeper_test late x e, Functor.map_map]
  dsimp only at this
  rw [start] at this
  rw [tooled_eq, serve_serve_pair, Functor.map_map, bind_map_left, serve_seq, serve_seq, _root_.map_bind, _root_.map_bind]
  simp only [left, right]
  refine (this.left _).trans (.of_eq ?_)
  rw [bind_map_left]; rfl
variable (H X W) (ν : Shares → PMF Pair) (P : KeyShown → Player E R (Bytes × Sig))
theorem play_eq (ok : Y.Ok) (reach : Reaches X Y H late W) (w₀ : World E) :
    mean (lawWith H (play X N spell ν late W P) w₀) (fun r => ind r.1) =
      mean (lazy (Inner.law ν) ((callerFrom X N spell P w₀).serve (keeper Y late) (empty p)) fun _ => none) fun r => ind r.1 := by
  have map {β γ : Type} (f : β → γ) (q : Flat Y β) : lazy (Inner.law ν) (f <$> q) (fun _ => none) = (lazy (Inner.law ν) q fun _ => none).map f := by
    rw [MoulinCores.Blur.lazy_ro, MoulinCores.Blur.lazy_ro, lawWith_map, PMF.map_comp, PMF.map_comp]; rfl
  rw [← mean_map _ Prod.fst ind, ← mean_map _ Prod.fst ind, ← map, play, aside, absorbed ν H _ w₀ (T' := fun _ => none) (T₀ := fun _ => none)
    ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩]
  refine congrArg (mean · ind) (Prog.Same.lazy_eq ?_ _ _)
  refine Prog.Same.sample_right (ideal Stock.key) fun key _ => Prog.Same.sample_right (maskedKey key.2) fun w _ =>
    Prog.Same.sample_right (unif (F.Dg → Finset p.Party → F.Rounds)) fun υ _ => Prog.Same.sample_right (wordStreams (R.words C)) fun ws _ =>
    Prog.Same.sample_right (tallyStreams (R.tallying C)) fun ts _ => ?_
  exact tested ws ts N spell key υ (P w) w₀ _ (fun _ _ => rfl) ok reach fun _ _ => rfl
theorem win_eq (late : Bool) : win (Inner.law ν) (code Y) (empty p) (caller X N spell P) late =
    mean (first E) fun w₀ => mean (lazy (Inner.law ν) ((callerFrom X N spell P w₀).serve (keeper Y late) (empty p)) fun _ => none) fun r => ind r.1 :=
  mean_bind (first E) (fun w₀ => lazy (Inner.law ν) ((callerFrom X N spell P w₀).serve (keeper Y late) (empty p)) fun _ => none) _

theorem earlySplit : EarlySplit := fun p F Y C C' E R _ _ X spell N ε J ν P => by
  refine le_of_eq ((run_first _ _).trans ?_)
  rw [win_eq]
  refine congrArg _ (funext fun w₀ => play_eq _ X _ N spell ν P J.joined.names ⟨fun c u => .refl _, fun _ j n u => ?_⟩ w₀)
  exact (Prog.Same.sample_map (PMF.pure ((peeked u.1 j n, u.1.1), u.1.2)) (fun r => (r.1.1, r.1.2, r.2)) fun r => pure (r.1, r.2, u.2)).trans
    (Prog.Same.sample_pure _ _)
theorem lateSplit : LateSplit := fun p F Y C C' E R _ _ X spell N ε J ν P => by
  refine le_of_eq (Eq.trans ?_ (run_first _ _).symm)
  rw [win_eq]
  exact congrArg _ (funext fun w₀ => (play_eq (late := true) _ X _ N spell ν P J.joined.names ⟨fun c u => .refl _, nofun⟩ w₀).symm)

end RobustTables.Chain.Leaves
