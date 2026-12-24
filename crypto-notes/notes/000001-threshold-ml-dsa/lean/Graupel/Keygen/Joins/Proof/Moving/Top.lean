import Graupel.Keygen.Joins.Proof.Moving.Bounds
import Graupel.Keygen.Joins.Proof.Moving.Couple
import Graupel.Keygen.Joins.Proof.Moving.Open
/-! # Resharing under one ML-KEM key: the step to the game of Sides -/
noncomputable section
namespace Graupel.Reshare.Joins.Moving
open Classical Finset Function Common Common.Threshold Common.Channels Graupel.Keygen Graupel.Keygen.Joins
open Links.Joins.OneKey (Sender Exchanged Drawn Kept offering joint hosting under_answer under_last relabeled)
open MoulinUnaided.KeyChain (publicSide)
open AfterKeygen (Rings)
open IdealKeygen (fill)
open Strong
variable {E : Evaluator} {L : Line} {kem : Kem} {α β : Type} {C : Finset (Seat L)} {R : ℕ}
  {J : Links.Joint (Program.setup (L.t 0) (L.n 0) (bad C 0) R)} {σ : Slots} [AddCommGroup Key] {party : Fin σ.U → Fin (L.n 0)}
  {G : Key → MoulinUnaided.Written.Input (Links.OnKem.format J) (capsule kem) → Key} {F : Prims E L kem.CT} {c : Count}
  {win : Win E L (shown C J party G) α} {out : α → α}
variable (B : Ideal.Adversary (held C J party G F c win out))

/-! ## The run on drawn keys lies below the run with second keys -/
section
variable (x₀ : Fin σ.U → kem.EK × kem.DK) (cap : Fin σ.n → kem.CT × Key) (k : Rings L (shown C J party G)) (K : Party × Party → Key)
variable (c win out) in
abbrev start : Plate C J party G F := Board.first (kem := shown C J party G) F C (rightKeys x₀ k)
variable (c win out) in
def oldHost (x : Ideal.Call (old C J party G F c win out)) (a : Left (kem := shown C J party G) F J.late) :
    Prog Oracles Oracles.Ans (x.Ans × Left (kem := shown C J party G) F J.late) :=
  ((unover _ routing x).via (undrawn (mover C J party G F c win out) (drawing (kem := shown C J party G) F C) (start x₀ k))).serve
    (Ideal.answer (L.t 0) (L.n 0) (bad C 0) (Later.from (mover C J party G F c win out) (start x₀ k)) routing.up K) a
variable (c win out) in
def rightHost (x : Ideal.Call (held C J party G F c win out)) (a : Table' J kem σ × Left (kem := shown C J party G) F J.late) :
    Prog Oracles Oracles.Ans (x.Ans × Table' J kem σ × Left (kem := shown C J party G) F J.late) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (inner (issued C (rightKeys x₀ k)) (fun a => (cap a).1) x a.1).serve (oldHost c win out x₀ k K) a.2
def Beside (a : Ideal.Stage J.late.Hist × Plate C J party G F × Org kem J σ) (b : Table' J kem σ × Left (kem := shown C J party G) F J.late) : Prop :=
  a = (b.2.1, blank x₀ k b.2.2, Links.Joins.OneKey.merged b.1 fun _ => none) ∧ True' x₀ k b.2.2
theorem along (inj : Injective (seat party)) (good : ∀ s ∈ C, ¬ ∃ u, s = seat party u) :
    Along (host (eager c win out (x₀, cap)) (storeE c win out) K) (rightHost c win out x₀ cap k K) (Beside (F := F) x₀ k) := by
  rintro x _ ⟨t, s, b⟩ φ φ' ⟨rfl, ok⟩ next
  have pick (j) (h : ∃ u, seat party j = seat party u) : h.choose = j := (inj h.choose_spec).symm
  have both {γ : Type} (p : Prog Oracles Oracles.Ans γ) {f f'} (P : γ → Prop) (u : Leaves P p)
      (l : host (eager c win out (x₀, cap)) (storeE c win out) K x (s, blank x₀ k b, Links.Joins.OneKey.merged t fun _ => none) = f <$> p)
      (l' : rightHost c win out x₀ cap k K x (t, s, b) = f' <$> p) (e : ∀ y, P y → (f y).1 = (f' y).1 ∧ Beside x₀ k (f y).2 (f' y).2) :
      (host (eager c win out (x₀, cap)) (storeE c win out) K x (s, blank x₀ k b, Links.Joins.OneKey.merged t fun _ => none) >>= φ).Below
        (rightHost c win out x₀ cap k K x (t, s, b) >>= φ') := by
    rw [l, l', bind_map_left, bind_map_left]
    refine below_leaves u fun y v => ?_
    have := next (f y).1 _ _ (e y v).2
    rwa [show ((f y).1, (f' y).2) = f' y from Prod.ext (e y v).1 rfl] at this
  have all {γ : Type} (p : Prog Oracles Oracles.Ans γ) := Links.Trim.leaves_all p
  rcases x with ((⟨m, r, x⟩ | z | y) | (_ | a | ⟨j, x, z⟩)) | z | h | d | i
  · obtain ⟨e, keep⟩ := step_blank (c := c) (win := win) (out := out) cap ok m r x
    refine both _ _ keep (f := fun y => (y.1, s, blank x₀ k y.2, Links.Joins.OneKey.merged t fun _ => none)) (f' := fun y => (y.1, t, s, y.2))
      ((Functor.map_map ..).trans ((congrArg _ e).trans (Functor.map_map ..))) ?_ fun y v => ⟨rfl, rfl, v⟩
    exact (congrArg _ ((serve_map ..).trans (congrArg _ ((serve_call ..).trans (serve_call ..))))).trans
      ((Functor.map_map ..).trans (Functor.map_map ..))
  · exact both (call (Sum.inr z)) _ (all _) (f := fun y => (y, s, _)) (f' := fun y => (y, t, s, b)) rfl rfl fun _ _ => ⟨rfl, rfl, ok⟩
  · refine both (pure ()) _ (all _) (f := fun _ => (_, s, _)) (f' := fun _ => (_, t, s, b)) rfl rfl fun _ _ => ⟨?_, rfl, ok⟩
    refine Prod.ext (funext fun m => same_keys x₀ k m) (funext fun m => ?_)
    simp only [issued]
    split_ifs with u
    · simp only [blank, placed, merged, dif_neg (good m u)]
    · rfl
  · refine both (pure ()) _ (all _) (f := fun _ => (_, s, _)) (f' := fun _ => (_, t, s, b)) rfl rfl fun _ _ => ⟨funext fun j => ?_, rfl, ok⟩
    simp only [issued, merged, dif_pos (⟨j, rfl⟩ : ∃ u, seat party j = seat party u), pick]
  · exact both (pure ()) _ (all _) (f := fun _ => (_, s, _)) (f' := fun _ => (_, t, s, b)) rfl rfl fun _ _ => ⟨rfl, rfl, ok⟩
  · rcases e : slotOf (κ := capsule kem) (fun a => (cap a).1) j x none with _ | a
    · refine both (pure ()) _ (all _) (f := fun _ => (table C J party G (kem.decaps (x₀ j).2 x) x (j, z), s, _))
        (f' := fun _ => (table C J party G (kem.decaps (x₀ j).2 x) x (j, z), t, s, b)) ?_ ?_ fun _ _ => ⟨rfl, rfl, ok⟩
      · simp only [host, eager, side, publicSide, byOrigin, e]; rfl
      · simp only [rightHost, inner, e, issued, merged, dif_pos (⟨j, rfl⟩ : ∃ u, seat party j = seat party u), pick]; rfl
    · refine both (Suite.lookup t (a, z, j, x)) _ (all _) (f := fun y => (y.1, s, blank x₀ k b, Links.Joins.OneKey.merged y.2 fun _ => none))
        (f' := fun y => (y.1, y.2, s, b)) ?_ ?_ fun _ _ => ⟨rfl, rfl, ok⟩
      · simp only [host, eager, side, publicSide, byOrigin, e, Option.elim]
        refine (Functor.map_map ..).trans (Eq.symm ?_)
        exact Links.Joins.OneKey.lookup_abs (U := t) (U' := Links.Joins.OneKey.merged t fun _ => none) (x := (a, z, j, x)) (f := id)
          (f' := fun V => (s, blank x₀ k b, V)) rfl (fun u => (s, blank x₀ k b, Links.Joins.OneKey.merged u fun _ => none)) rfl
          fun v => congrArg _ (congrArg _ (Links.Joins.OneKey.merged_left t _ a z j x _))
      · simp only [rightHost, inner, e, Option.elim]
        exact (congrArg _ (Links.Joins.OneKey.lookup_serve ..)).trans (Functor.map_map ..)
  · exact both (routing.up z) _ (all _) (f := fun y => (y, s, _)) (f' := fun y => (y, t, s, b)) rfl rfl fun _ _ => ⟨rfl, rfl, ok⟩
  · cases s with
    | choosing κ =>
      exact both (sample (h.draw κ)) _ (all _) (f := fun κ => (some (κ.table.bodiesSk, κ.table.bodiesOk), .naming κ, _))
        (f' := fun κ => (some (κ.table.bodiesSk, κ.table.bodiesOk), t, .naming κ, b)) rfl rfl fun _ _ => ⟨rfl, rfl, ok⟩
    | _ => exact next none _ _ ⟨rfl, ok⟩
  · cases s <;> exact next () _ _ ⟨rfl, ok⟩
  · cases s
    iterate 2 exact next () _ _ ⟨rfl, ok⟩
    rename_i κ d U
    have right : rightHost c win out x₀ cap k K (.store i) (t, .storing κ d U, b) = pure ((), t, if i ∈ Whole.honest (L.n 0) (bad C 0) ∧ i ∉ U then
      (.storing κ d (insert i U), (mover C J party G F c win out).store (d.stored (L.t 0) (L.n 0) (bad C 0) κ K i) b) else (.storing κ d U, b)) := rfl
    rw [right]
    by_cases m : i ∈ Whole.honest (L.n 0) (bad C 0) ∧ i ∉ U
    · simp only [host, if_pos m, pure_bind]
      obtain ⟨e, u⟩ := blank_store (c := c) (win := win) (out := out) ok (d.stored (L.t 0) (L.n 0) (bad C 0) κ K i)
      exact next () _ _ ⟨congrArg (fun v => (_, v, _)) e, u⟩
    · simp only [host, if_neg m, pure_bind]
      exact next () _ _ ⟨rfl, ok⟩
end
variable (c win out) in
abbrev cleaned (r : α × Ideal.Stage J.late.Hist × Plate C J party G F × Org kem J σ) :=
  clean (kem := shown C J party G) F C J.late c win out (r.1, r.2.1, r.2.2.1)
theorem clean_below (inj : Injective (seat party)) (good : ∀ s ∈ C, ¬ ∃ u, s = seat party u) (keyless : Keyless win) :
    (sample (drawAll (κ := capsule kem) (σ := σ)) >>= fun w => sample (keys L (shown C J party G)) >>= fun k =>
      eagerRun w B k >>= cleaned c win out).Below (readied (second B) (clean (kem := shown C J party G) F C J.late c win out)) := by
  let law (x₀ : Fin σ.U → kem.EK × kem.DK) := each σ.n fun a => (capsule kem).encaps (x₀ (σ.host a)).1
  refine below_of (p' := sample (each σ.U fun _ => kem.keygen) >>= fun x₀ => sample (keys L (shown C J party G)) >>= fun k =>
      (IdealKeygen.tiedKeys seeds).via routing.up >>= fun κ => sample (unif (Party × Party → Key)) >>= fun K => sample (law x₀) >>= fun cap =>
        (B (fill 0 κ.table)).serve (host (eager c win out (x₀, cap)) (storeE c win out) K)
          (.choosing κ, Board.first (kem := shown C J party G) F C (leftKeys x₀ k), fun _ => none) >>= cleaned c win out)
    (q' := sample (each σ.U fun _ => kem.keygen) >>= fun x₀ => sample (keys L (shown C J party G)) >>= fun k =>
      (IdealKeygen.tiedKeys seeds).via routing.up >>= fun κ => sample (unif (Party × Party → Key)) >>= fun K => sample (law x₀) >>= fun cap =>
        (B (fill 0 κ.table)).serve (rightHost c win out x₀ cap k K) (fun _ => none, .choosing κ, start x₀ k) >>= fun r =>
          clean (kem := shown C J party G) F C J.late c win out (r.1, r.2.2)) ?_ ?_ ?_
  · refine (Prog.Same.sample_bind _ _ _).trans (.right _ fun x₀ => (Prog.Same.sample_bind _ _ _).trans ?_)
    refine (Prog.Same.right _ fun cap => Prog.Same.sample_pure _ _).trans ((Prog.Same.sample_swap _ _ _).trans (.right _ fun k => ?_))
    simp only [eagerRun, played, LawfulMonad.bind_assoc]
    exact (Prog.Same.sample_comm _ _ _).trans (.right _ fun κ => Prog.Same.sample_swap _ _ _)
  · refine (play_drawn (F := mover C J party G F c win out) (μ := drawing (kem := shown C J party G) F C) (L.t 0) (L.n 0) (bad C 0) routing.up seeds
      (Ideal.Adversary.unover (second B)) _).trans ((Prog.Same.sample_map _ _ _).trans ?_)
    rw [← merges L kem C R J σ party G inj]
    refine (Prog.Same.sample_bind _ _ _).trans (.right _ fun x₀ => ?_)
    rw [merges L kem C R J σ party G inj]
    refine (Prog.Same.sample_map _ _ _).trans (.right _ fun k => .of_eq ?_)
    refine (LawfulMonad.bind_assoc ..).trans (bind_congr fun κ => (LawfulMonad.bind_assoc ..).trans (bind_congr fun K => ?_))
    have e : (((second B (fill 0 κ.table)).via (unover _ routing)).via (undrawn (mover C J party G F c win out)
        (drawing (kem := shown C J party G) F C) (start x₀ k))).serve (Ideal.answer (L.t 0) (L.n 0) (bad C 0)
          (Later.from (mover C J party G F c win out) (start x₀ k)) routing.up K) (.choosing κ, start x₀ k) =
        (second B (fill 0 κ.table)).serve (oldHost c win out x₀ k K) (.choosing κ, start x₀ k) :=
      (serve_via ..).trans ((serve_via ..).trans (congrArg (Prog.serve · _ _) (funext₂ fun _ _ => (serve_via ..).symm)))
    refine (congrArg (· >>= _) e).trans ?_
    have same : (each σ.n fun a => (capsule kem).encaps ((issued C (rightKeys x₀ k)).1 (seat party (σ.host a))).1) = law x₀ := by
      refine congrArg _ (funext fun a => congrArg _ ?_)
      have h : ∃ u, seat party (σ.host a) = seat party u := ⟨_, rfl⟩
      simp only [issued, merged, dif_pos h, (inj h.choose_spec).symm]
    rw [← same]
    show (sample _ >>= fun cap => Prog.serve (oldHost c win out x₀ k K) (Prod.fst <$> _) _) >>= _ = _
    refine (LawfulMonad.bind_assoc ..).trans (bind_congr fun cap => ?_)
    rw [serve_map, serve_serve_pair, Functor.map_map, bind_map_left]
    rfl
  · refine .right _ fun x₀ => .right _ fun k => .right _ fun κ => .right _ fun K => .right _ fun cap => ?_
    refine (along x₀ cap k K inj good).serve _ ⟨?_, (blank_first x₀ k).2⟩ ?_
    · rw [Links.Joins.OneKey.merged_none, (blank_first x₀ k).1]
    · rintro a _ ⟨t, s, b⟩ ⟨rfl, -⟩
      have e := congrArg (fun p => (fun w => (s.Passes (L.t 0) (L.n 0) (bad C 0) ∧ w) ∧
        ¬ Clash (kem := shown C J party G) s b) <$> (b.split ∨ ·) <$> p) (keyless F b.record (out a) (leftKeys x₀ k).1 b.g.log)
      cases s <;> exact .of_same (.of_eq e)

/-! ## The game held -/
theorem opened {h : Handler kem J σ} (B₀ : Ideal.Adversary ((under C party G F c win out h).drawn (firsts σ)))
    (ψ : α × Ideal.Stage J.late.Hist × (under C party G F c win out h).S → Prog Oracle Oracle.Ans Prop)
    (ψ' : Drawn (capsule kem) σ → α × Ideal.Stage J.late.Hist × Waiting C J party G F × Org kem J σ → Prog Oracles Oracles.Ans Prop)
    (u : ∀ w r t, ψ (r.1, r.2.1, seen c win out h w t r.2.2) = Prod.fst <$> (ψ' w r).serve (keeps weights) t)
    (v : ∀ w, Ideal.play (L.t 0) (L.n 0) (bad C 0) (Later.from _ (seen c win out h w (fun _ => none) (.inl [], fun _ => none))) call seeds
      (B₀.undrawn _) = (fun r => (r.1.1, r.1.2.1, seen c win out h w r.2 r.1.2.2)) <$> (lazyRun w B).serve (keeps weights) fun _ => none) :
    (Env.random Oracle.dist).Pr (Ideal.play (L.t 0) (L.n 0) (bad C 0) _ call seeds B₀ >>= fun r =>
      sample (Keygen.Joins.ready (μ := firsts σ) r.2.2) >>= fun g => ψ (r.1, r.2.1, g)) =
    (Env.random Oracles.dist).Pr (sample (drawAll (κ := capsule kem) (σ := σ)) >>= fun w => lazyRun w B >>= ψ' w) := by
  rw [show Oracles.dist = laws Oracle.dist weights from funext fun | .inl _ => rfl | .inr _ => rfl, ← pr_aside]
  refine ((play_drawn _ _ _ call seeds B₀ ψ).trans ((Prog.Same.sample_map _ _ _).trans (.of_eq ?_))).pr _
  rw [aside, serve_seq, serve_sample, bind_map_left, _root_.map_bind]
  refine bind_congr fun w => (congrArg (· >>= ψ) (v w)).trans ?_
  rw [bind_map_left, serve_seq, _root_.map_bind]
  exact bind_congr fun r => u w r.1 r.2
def drawnRuns (φ : α × Ideal.Stage J.late.Hist × Plate C J party G F × Org kem J σ → Prog Oracles Oracles.Ans β) : Prog Oracles Oracles.Ans β :=
  sample (drawAll (κ := capsule kem) (σ := σ)) >>= fun w => sample (keys L (shown C J party G)) >>= fun k => eagerRun w B k >>= φ
section
variable {h : Handler kem J σ} (hs : Serves party G F h) (B₀ : Ideal.Adversary ((under C party G F c win out h).drawn (firsts σ)))
  (v : ∀ w, Ideal.play (L.t 0) (L.n 0) (bad C 0) (Later.from _ (seen c win out h w (fun _ => none) (.inl [], fun _ => none))) call seeds
    (B₀.undrawn _) = (fun r => (r.1.1, r.1.2.1, seen c win out h w r.2 r.1.2.2)) <$> (lazyRun w B).serve (keeps weights) fun _ => none)
omit [AddCommGroup Key] in
theorem game_ready {D : Type} {X : After D α} {μ : PMF X.S} (T N C) (A : Ideal.Adversary (X.drawn μ)) : Ideal.chance T N C _ A =
    (Env.random Oracle.dist).Pr (Ideal.play T N C _ call seeds A >>= fun r => sample (Keygen.Joins.ready (μ := μ) r.2.2) >>= fun g =>
      (r.2.1.Passes T N C ∧ ·) <$> X.last r.1 g) := congrArg (Env.random Oracle.dist).Pr (bind_congr fun _ => _root_.map_bind ..)
include hs v in
theorem chance_of : Ideal.chance (L.t 0) (L.n 0) (bad C 0) _ B₀ = (Env.random Oracles.dist).Pr (drawnRuns B fun r =>
    (r.2.1.Passes (L.t 0) (L.n 0) (bad C 0) ∧ ·) <$> (mover C J party G F c win out).last r.1 r.2.2.1) := by
  have late := fun w => late_run w B fun r => (r.2.1.Passes (L.t 0) (L.n 0) (bad C 0) ∧ ·) <$> (mover C J party G F c win out).last r.1 r.2.2.1
  refine (game_ready _ _ _ B₀).trans (Eq.trans (opened B B₀ (fun r =>
    (r.2.1.Passes (L.t 0) (L.n 0) (bad C 0) ∧ ·) <$> (under C party G F c win out h).last r.1 r.2.2) (fun w r =>
      settle c win out w r.2.2.1 >>= fun b => (r.2.1.Passes (L.t 0) (L.n 0) (bad C 0) ∧ ·) <$> (mover C J party G F c win out).last r.1 b)
    (fun w r t => ?_) v) (Prog.Same.pr (.right _ late) _))
  have two {p : Prog Oracles Oracles.Ans (Plate C J party G F)} {q : _ → Prog Oracles Oracles.Ans Prop} (f : Prop → Prop) :
      f <$> Prod.fst <$> (p >>= q).serve (keeps weights) t = Prod.fst <$> (p >>= fun b => f <$> q b).serve (keeps (V := Oracle.Ans) weights) t := by
    rw [← _root_.map_bind, serve_map, Functor.map_map, Functor.map_map]
  exact (congrArg _ (last_open w hs r.1 r.2.2 t)).trans (two _)
omit [AddCommGroup Key] in
theorem waits (l : List (Stored J.late.Hist)) (t) :
    (l.foldr (under C party G F c win out h).store ((opener C J party G F c win out).init, t)).1.1 = .inl l := by
  induction l with
  | nil => rfl
  | cons y l ih => exact congrArg (Sum.map (y :: ·) ((mover C J party G F c win out).store y)) ih
variable (C J party G F) in
def Clashed (s : Ideal.Stage J.late.Hist) (u : Waiting C J party G F) : Prop := u.elim (fun _ => False) (Clash (kem := shown C J party G) s)
include v in
theorem clash_of : (Env.random Oracles.dist).Pr (drawnRuns B fun r => pure (Clash (kem := shown C J party G) r.2.1 r.2.2.1)) ≤
    (Env.random Oracle.dist).Pr (Ideal.play (L.t 0) (L.n 0) (bad C 0) _ call seeds B₀ >>= fun r =>
      pure (r.2.2.elim (fun _ => False) fun g => Clashed C J party G F r.2.1 g.1.1)) := by
  have empty (l : List (Stored J.late.Hist)) (k) : (l.foldr (mover C J party G F c win out).store
      (Board.first (kem := shown C J party G) F C k)).made = [] := by
    induction l with
    | nil => rfl
    | cons _ _ ih => exact ih
  have first : (drawnRuns B fun r => pure (Clash (kem := shown C J party G) r.2.1 r.2.2.1)).Below
      (sample (drawAll (κ := capsule kem) (σ := σ)) >>= fun w => lazyRun w B >>= fun r => pure (Clashed C J party G F r.2.1 r.2.2.1)) := by
    refine Prog.Below.right _ fun w => (Prog.Below.of_same (late_run w B _).symm).trans (.right _ ?_)
    rintro ⟨a, s, l | b, o⟩
    · refine below_of (.of_eq (LawfulMonad.bind_assoc ..)) (Prog.Same.sample_const (keys L (shown C J party G)) _).symm (.right _ fun k => .pure ?_)
      cases s
      exacts [id, id, fun ⟨_, h, _⟩ => by erw [empty] at h; cases h]
    · exact .pure id
  refine (first.pr _).trans ((opened B B₀ (fun r => pure (Clashed C J party G F r.2.1 r.2.2.1.1))
    (fun _ r => pure (Clashed C J party G F r.2.1 r.2.2.1)) (fun _ _ _ => rfl) v).symm.trans_le (Prog.Below.pr (Prog.Below.right _ ?_) _))
  rintro ⟨a, s, l | g⟩
  · refine below_of (.refl _) (Prog.Same.sample_const _ _).symm (below_draw _ fun g m => ?_)
    obtain ⟨_, n, rfl⟩ := (PMF.mem_support_map_iff ..).1 m
    obtain ⟨w, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 n
    exact .pure fun q => (congrArg (Clashed C J party G F s) (waits l _)).mp q
  · exact .of_same (Prog.Same.sample_pure g _)
end
theorem serves_held : ∃ h : Handler kem J σ, Serves party G F h ∧ ∃ B₀ : Ideal.Adversary ((under C party G F c win out h).drawn (firsts σ)),
    (∀ w, Ideal.play (L.t 0) (L.n 0) (bad C 0) (Later.from _ (seen c win out h w (fun _ => none) (.inl [], fun _ => none))) call seeds
      (B₀.undrawn _) = (fun r => (r.1.1, r.1.2.1, seen c win out h w r.2 r.1.2.2)) <$> (lazyRun w B).serve (keeps weights) fun _ => none) ∧
    Ideal.chance (L.t 0) (L.n 0) (bad C 0) _ B = Ideal.chance (L.t 0) (L.n 0) (bad C 0) _ B₀ ∧
    (Env.random Oracle.dist).Pr (Ideal.play (L.t 0) (L.n 0) (bad C 0) _ call seeds B₀ >>= fun r =>
      pure (r.2.2.elim (fun _ => False) fun g => Clashed C J party G F r.2.1 g.1.1)) ≤ clash B := by
  refine ⟨_, ?hs, B, fun w => play_open w ?hs B B fun K t u => (serve_via ..).trans (congrArg (Prog.serve · _ _) (funext₂ ?_)), rfl, ?_⟩
  case hs => exact ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩
  · rintro (_ | _ | _ | _ | _) ⟨s, g⟩ <;> cases s <;> exact serve_call ..
  rw [clash, Common.collision]
  erw [bind_map_left]
  refine Prog.Below.pr (Prog.Below.right _ ?_) _
  rintro ⟨a, s, l | ⟨⟨l | b, t⟩, o⟩⟩
  iterate 2 exact .pure False.elim
  cases s with
  | storing κ d U =>
    refine .pure fun ⟨x, m, e⟩ => ⟨nofun, ?_⟩
    obtain ⟨y, h⟩ := Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨x, m, decide_eq_true e⟩ :
      (b.made.find? fun x => F.hash (.inr (.handle x.1 x.2)) = J.late.digest d.origin).isSome)
    show J.late.hash _ = F.hash (.inr (.handle (Option.getD _ _ : Digest × ByParty Values).1 (Option.getD _ _ : Digest × ByParty Values).2))
    erw [h]
    exact (Channels.chain_eq ..).symm.trans (of_decide_eq_true (List.find?_some h :)).symm
  | _ => exact .pure False.elim
theorem chance_runs : Ideal.chance (L.t 0) (L.n 0) (bad C 0) _ B = (Env.random Oracles.dist).Pr (drawnRuns B fun r =>
    (r.2.1.Passes (L.t 0) (L.n 0) (bad C 0) ∧ ·) <$> (mover C J party G F c win out).last r.1 r.2.2.1) :=
  let ⟨_, hs, B₀, v, e, _⟩ := serves_held B; e.trans (chance_of B hs B₀ v)
theorem clash_runs : (Env.random Oracles.dist).Pr (drawnRuns B fun r => pure (Clash (kem := shown C J party G) r.2.1 r.2.2.1)) ≤ clash B :=
  let ⟨_, _, B₀, v, _, e⟩ := serves_held B; (clash_of B B₀ v).trans e
theorem split_runs : Ideal.chance (L.t 0) (L.n 0) (bad C 0) _ B ≤ (Env.random Oracles.dist).Pr (drawnRuns B fun r =>
    pure (Clash (kem := shown C J party G) r.2.1 r.2.2.1)) + (Env.random Oracles.dist).Pr (drawnRuns B (cleaned c win out)) := by
  let p := drawnRuns B fun r => (r, ·) <$> (mover C J party G F c win out).last r.1 r.2.2.1
  have map {A : _ × Prop → Prop} : A <$> p = drawnRuns B fun r => (fun w => A (r, w)) <$> (mover C J party G F c win out).last r.1 r.2.2.1 := by
    simp only [p, drawnRuns, _root_.map_bind, Functor.map_map]
  have := (Env.random Oracles.dist).pr_le_add_of_imp p (A := fun r => r.1.2.1.Passes (L.t 0) (L.n 0) (bad C 0) ∧ r.2)
    (B := fun r => Clash (kem := shown C J party G) r.1.2.1 r.1.2.2.1)
    (C := fun r => (r.1.2.1.Passes (L.t 0) (L.n 0) (bad C 0) ∧ r.2) ∧ ¬ Clash (kem := shown C J party G) r.1.2.1 r.1.2.2.1)
    fun r _ h => (Classical.em _).imp_right fun n => ⟨h, n⟩
  rw [map, map, map] at this
  refine (chance_runs B).trans_le (this.trans (add_le_add_left ?_ _))
  refine Prog.Below.pr (.right _ fun _ => .right _ fun _ => .right _ fun r s h t => ?_) _
  rw [mean_lawWith_map, mean_lawWith_pure]
  exact le_of_eq_of_le (by rfl) (mean_const ..).le
omit [AddCommGroup Key] in
theorem staged : Staged := fun c E L kem C R J σ _ party G F blind fit one hosts fits => by
  have inj : Injective (seat party) := fun u v e => one (Fin.ext (by
    have a := (party u).2; have b := (party v).2; have n := (fits.2 0).2.2
    simpa [seat, Fin.ext_iff, Nat.mod_eq_of_lt (a.trans_le n), Nat.mod_eq_of_lt (b.trans_le n)] using e))
  have good : ∀ s ∈ C, ¬ ∃ u, s = seat party u := by
    rintro _ m ⟨u, rfl⟩
    exact (mem_filter.1 ((hosts _).1 ⟨u, rfl⟩)).2.2 (mem_bad.2 m)
  have step {α : Type} {win : Win E L (shown C J party G) α} {out} (blank : Blank win) (keyless : Keyless win)
      (B : Ideal.Adversary (held C J party G F c win out)) := let j := joined c E L kem C R J σ party G F blind fit one hosts α win out B
    And.intro ((split_runs B).trans (add_le_add (clash_runs B) (((clean_below B inj good keyless).pr _).trans
      ((clean_le (second B) blind fit blank).trans_eq (congrArg _ j.1))))) j.2
  exact ⟨step blank_plain keyless_plain, fun _ => step blank_points keyless_points⟩
omit [AddCommGroup Key] in
theorem unforgeable (h : Links.Joins.OneKey.Carries) : Unforgeable := unforgeable_of staged h
end Graupel.Reshare.Joins.Moving
