import Nunatak.Engine.Proof.Games
import Nunatak.Engine.Proof.GlueKeys
import Common.Channels.Proof.KeysHops
/-! # The two ends of the PRF term

The term of the PRF under many keys compares two games. In the first, the seeds of the keys that the adversary lacks are the
PRF under uniform keys drawn as they are first used; this is the real game, in which those keys are drawn at the start. In the
second, each such seed is a fresh uniform value at each pair and name; the real game with random seeds wins at least as often,
since its engine notes every slip of the second game and more. -/
noncomputable section
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
namespace Nunatak.Engine
open Classical Common Function Nunatak.Protocol
open scoped ENNReal

/-! ## Keys drawn at first use, or at the start -/
section Eager
variable {O K X Y : Type} {RO : O → Type} [Fintype K] [Inhabited K] {n : ℕ}

/-- The PRF under the keys of the table `T`, and under `u` where it has none. -/
def filledKeys (F : K → X → Y) (T : Fin n → Option K) (u : Fin n → K) :
    (c : O ⊕ Fin n × X) → Prog O RO (Two RO (fun _ => Y) c)
  | .inl y => call y | .inr y => pure (F ((T y.1).getD (u y.1)) y.2)

theorem mean_unif_update' (i : Fin n) (g : (Fin n → K) → ℝ≥0∞) :
    mean (unif (Fin n → K)) g = mean (unif K) fun a => mean (unif (Fin n → K)) fun v => g (update v i a) := by
  rw [unif_pi, mean_each_update _ i]

/-- Keys that are drawn at first use may be drawn at the start. -/
theorem eagerKeys (E : Env O RO) (F : K → X → Y) (p : Prog (O ⊕ Fin n × X) (Two RO fun _ => Y) Prop) (T e) :
    Common.Channels.wins (under E.answer (Common.Channels.underKeys F)) p (T, e) =
      mean (unif (Fin n → K)) fun u => Common.Channels.wins E.answer (p.via (filledKeys F T u)) e := by
  simp only [Common.Channels.wins, lawWith_via]
  induction p generalizing T e with
  | ret a => simp only [Common.Channels.mean_lawWith_ret, mean_const]
  | draw q k ih => simp only [Common.Channels.mean_lawWith_draw]; rw [mean_comm]; exact mean_congr q fun b _ => ih b T e
  | ask x k ih =>
    simp only [Common.Channels.mean_lawWith_ask]
    rcases x with y | y
    · simp only [under, Common.Channels.underKeys, filledKeys, lawWith_map, lawWith_call, mean_map]
      rw [mean_comm]; exact mean_congr _ fun r _ => ih r.1 T r.2
    · simp only [under, Common.Channels.underKeys, lawWith_map, Common.Channels.lawWith_lookup, mean_map]
      have f (T u) : lawWith E.answer (filledKeys (RO := RO) F T u (.inr y)) e = .pure (F ((T y.1).getD (u y.1)) y.2, e) := rfl
      simp only [f, mean_pure]
      cases c : T y.1 with
      | some v => rw [Common.Channels.peek_some c, mean_pure]; exact ih _ T e
      | none =>
        rw [Common.Channels.peek_none c, mean_map, mean_unif_update' y.1]
        refine mean_congr _ fun a _ => (ih _ _ e).trans (mean_congr _ fun u _ => ?_)
        have (i i' : DecidableEq (Fin n)) :
            filledKeys (RO := RO) F (@update _ _ i T y.1 (some a)) u = filledKeys F T (@update _ _ i' u y.1 a) := by
          funext z
          rcases z with z | z
          · rfl
          · by_cases q : z.1 = y.1
            · simp only [filledKeys, q, update_self, c, Option.getD]
            · simp only [filledKeys, ne_eq, q, not_false_eq_true, update_of_ne]
        simp only [update_self, Option.getD]
        rw [this _ (instDecidableEqFin _)]
end Eager

/-! ## Random oracles aside, under a host with no state -/
section Aside
variable {Z Z' Q' α : Type} {V : Z → Type} {V' : Z' → Type} {R' : Q' → Type}

/-- A host of the first family, beside the second family passed on. -/
def besideG (G : (x : Z) → Prog Q' R' (V x)) : (c : Z ⊕ Z') → Prog (Q' ⊕ Z') (Two R' V') (Two V V' c)
  | .inl z => (G z).via fun y => call (Sum.inl y)
  | .inr z => call (Sum.inr z)

/-- Random oracles aside commute with a host that answers the other calls. -/
theorem aside_via (ν' : (z : Z') → PMF (V' z)) (P : Prog (Z ⊕ Z') (Two V V') α) (G : (x : Z) → Prog Q' R' (V x)) :
    (aside ν' P).via G = aside ν' (P.via (besideG G)) := by
  unfold aside
  rw [via_map, via_serve, serve_via]
  congr 2
  funext x T
  rcases x with z | z
  · simp only [keeps, besideG, via_map, via_call, serve_via, serve_call, serve_still, via_self]
  · simp only [besideG, serve_call, keeps]
    split
    · rfl
    · simp only [via_map, via_sample]
end Aside

/-! ## The first end: the real game -/
section First
variable {F : Field₂} {M : EtaMac} [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The calls of the opened engine answered with the hidden seeds from the PRF under the keys `u`. -/
def openedPrf (Fpr : PairKey → Sid → Seed F M) (u : Party → PairKey) : (y : (W.Q ⊕ Call F M) ⊕ Party × Sid) →
    Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (Two (Two W.R (Call.Reply F M)) (fun _ => Seed F M) y)
  | .inl y => call y
  | .inr y => pure (Fpr (u y.1) y.2)

/-- The keys of the real game: the uniform `u` where the adversary lacks the key, and the named `keys` elsewhere. -/
def realKey (keys u : Party → PairKey) : Party → PairKey := if c.active then fun p => if p = c.party then u p else keys p else u

/-- The opened hook with the hidden seeds from the PRF under `u` is the real hook. -/
theorem follows_real (Fpr : PairKey → Sid → Seed F M) (keys u : Party → PairKey) :
    Follows (Hook.opened W c a s piece Fpr keys) (Hook.real W c a s piece Fpr (realKey c keys u))
      (fun x (t : Unit) => (·, t) <$> openedPrf W Fpr u x) (fun st => (st, ())) where
  ora y st := by
    simp only [Hook.opened, Hook.real, serve_map, serve_call, openedPrf, Functor.map_map, up]
  hiddenKeys _ := rfl
  src p rq sd st := by
    simp only [Hook.opened, Hook.real]
    split_ifs with hp
    · have hk : realKey c keys u p = u p := by
        unfold realKey
        by_cases ha : c.active = true
        · rw [if_pos ha, if_pos (hp ha)]
        · rw [if_neg ha]
      simp only [serve_map, serve_call, openedPrf, Functor.map_map, map_pure, up, hk]
    · have hk : realKey c keys u p = keys p := by
        unfold realKey
        have ha : c.active = true := by
          by_contra h
          exact hp fun h' => absurd h' h
        rw [if_pos ha, if_neg fun e => hp fun _ => e]
      simp only [serve_pure, map_pure, up, hk]
  sign x st := by
    simp only [Hook.opened, Hook.real, serve_via, serve_call, openedPrf, serve_still, Functor.map_map, up]
    rfl
  settle sP rq sd z st := by
    simp only [Hook.opened, Hook.real, serve_pure, map_pure]

/-- The real game's body once the keys are drawn. -/
def gameBodyK (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (B : Forger F M W) (k : Party → PairKey) :
    Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) Prop := do
  let a ← (W.matrix).via fun y => call (Sum.inl y); let s ← sample Stock.key
  let (named, keys, x) ← (B.first (a, image a.2 s)).via fun y => call (Sum.inl y)
  let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ Finset.univ.erase c.party, named p)
  let key : Party → PairKey := realKey c keys k
  let ((m, σ), (z, st)) ← (B.rest x).serve (engine (Hook.real W c a s piece Fpr key) a.2 c piece)
    (RState.init F M, (⟨[], [], [], []⟩ : Protocol.State M))
  let ok ← (accepts W.hash 55 (.of a (image a.2 s)) m σ).via fun y => call (Sum.inl y)
  pure ((ok ∧ if strong then (m, some σ) ∉ st.log else m ∉ st.log.map Prod.fst) ∨ z.slips ≠ [])

/-- A draw after three steps that do not read it may come first. -/
theorem pull3 {Q : Type} {R : Q → Type} {α β γ κ δ : Type} (X : Prog Q R α) (Y : α → Prog Q R β) (Z : α → β → Prog Q R γ)
    (l : PMF κ) (f : α → β → γ → κ → Prog Q R δ) :
    (X >>= fun a => Y a >>= fun b => Z a b >>= fun w => sample l >>= fun k => f a b w k).Same
      (sample l >>= fun k => X >>= fun a => Y a >>= fun b => Z a b >>= fun w => f a b w k) := by
  refine (Prog.Same.right _ fun a => Prog.Same.right _ fun b => (Prog.Same.sample_comm _ _ _).symm).trans ?_
  refine (Prog.Same.right _ fun a => (Prog.Same.sample_comm _ _ _).symm).trans ?_
  exact (Prog.Same.sample_comm _ _ _).symm

/-- The keys of the real game may be drawn first. -/
theorem gameBody_same (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (B : Forger F M W) :
    (gameBody W c Fpr strong B).Same (sample (unif (Party → PairKey)) >>= gameBodyK W c Fpr strong B) := by
  unfold gameBody
  exact pull3 _ _ _ _ _

/-- The opened game under the PRF with the keys `u` is the real game with those keys. -/
theorem openProg_via (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (B : Forger F M W) (u : Party → PairKey) :
    (openProg W c Fpr strong B).via (filledKeys Fpr (fun _ => none) u) = aside (ν F M) (gameBodyK W c Fpr strong B u) := by
  have mid : ∀ (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey) (x : B.σ),
      (((B.rest x).serve (engine (Hook.opened W c a s piece Fpr keys) a.2 c piece)
        (RState.init F M, (⟨[], [], [], []⟩ : Protocol.State M))).via fun y =>
          (reorder W y).via (besideG (V' := Call.Reply F M) (filledKeys Fpr (fun _ => none) u))) =
      (fun r => (r.1, r.2.1, r.2.2)) <$> (B.rest x).serve (engine (Hook.real W c a s piece Fpr (realKey c keys u)) a.2 c piece)
        (RState.init F M, (⟨[], [], [], []⟩ : Protocol.State M)) := by
    intro a s piece keys x
    have e1 : (fun y => (reorder W y).via (besideG (V' := Call.Reply F M) (filledKeys Fpr (fun _ => none) u))) =
        openedPrf W Fpr u := by
      funext y
      rcases y with (y | y) | y <;> rfl
    rw [e1]
    have e2 := serve_still (openedPrf W Fpr u) ((B.rest x).serve (engine (Hook.opened W c a s piece Fpr keys) a.2 c piece)
        (RState.init F M, (⟨[], [], [], []⟩ : Protocol.State M))) ()
    have e3 := (follows_real W c a s piece Fpr keys u).serve a.2 c piece (B.rest x) (RState.init F M)
      (⟨[], [], [], []⟩ : Protocol.State M)
    simp only at e3
    rw [e3] at e2
    have e4 := congrArg (Prod.fst <$> ·) e2
    simp only [Functor.map_map, id_map'] at e4
    rw [← e4]
    rfl
  unfold openProg gameBodyK
  simp only []
  rw [aside_via]
  congr 1
  simp only [via_bind, via_pure, liftO, via_via, via_call, besideG, filledKeys, mid, bind_map_left]
  rfl

theorem aside_sample {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} (ν' : (z : Z') → PMF (V' z)) (l : PMF β)
    (f : β → Prog (Z ⊕ Z') (Two V V') α) : aside ν' (sample l >>= f) = sample l >>= fun b => aside ν' (f b) := by
  unfold aside
  simp only [serve_seq, serve_sample, bind_map_left, map_bind]

/-- **The first end.** The real game is the first game of the PRF term: the keys that the PRF reads, drawn at first use,
may be drawn at the start, and the opened engine with the PRF in place of its calls is the real engine. -/
theorem prf_first (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (B : Forger F M W) :
    W.env.Pr (Prod.fst <$> (openProg W c Fpr strong B).serve (Common.Channels.underKeys Fpr) fun _ => none) =
      W.Pr (game W c Fpr strong B) := by
  have hS : (game W c Fpr strong B).Same (sample (unif (Party → PairKey)) >>= fun u =>
      (openProg W c Fpr strong B).via (filledKeys Fpr (fun _ => none) u)) := by
    refine ((Prog.Same.serve (gameBody_same W c Fpr strong B) (keeps (ν F M)) fun _ => none).map Prod.fst).trans ?_
    refine Prog.Same.of_eq ?_
    show aside (ν F M) (sample _ >>= _) = _
    rw [aside_sample]
    congr 1
    funext u
    rw [openProg_via]
  rw [World.Pr, hS.pr, Env.pr_eq_mean, Env.pr_eq_mean]
  congr 1
  refine mean_congr _ fun e _ => ?_
  rw [mean_lawWith_map, mean_lawWith_serve, mean_lawWith_sample_seq]
  exact eagerKeys W.env Fpr (openProg W c Fpr strong B) (fun _ => none) e
end First


/-! ## Two families of random oracles aside, in either order -/
section Swap
variable {A B C α : Type} {RA : A → Type} {RB : B → Type} {RC : C → Type}

/-- The calls of the middle family answered from a table of random values, drawn as they are read; the others passed on. -/
def keepsMid (νB : (b : B) → PMF (RB b)) : (x : (A ⊕ B) ⊕ C) → ((b : B) → Option (RB b)) →
    Prog (A ⊕ C) (Two RA RC) (Two (Two RA RB) RC x × ((b : B) → Option (RB b)))
  | .inl (.inl a), T => (·, T) <$> call (R := Two RA RC) (.inl a)
  | .inl (.inr b), T => match T b with
    | some v => pure (v, T)
    | none => (fun v => (v, update T b (some v))) <$> sample (νB b)
  | .inr c, T => (·, T) <$> call (R := Two RA RC) (.inr c)

theorem aside_aside (νB : (b : B) → PMF (RB b)) (νC : (c : C) → PMF (RC c)) (P : Prog ((A ⊕ B) ⊕ C) (Two (Two RA RB) RC) α) :
    aside νB (aside νC P) = aside νC (Prod.fst <$> P.serve (keepsMid νB) fun _ => none) := by
  unfold aside
  simp only [serve_map, Functor.map_map]
  rw [serve_serve_pair, serve_serve_pair]
  have e := serve_abs (h := fun x (u : ((c : C) → Option (RC c)) × ((b : B) → Option (RB b))) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (keeps νC x u.1).serve (keeps νB) u.2)
    (h' := fun x (u : ((b : B) → Option (RB b)) × ((c : C) → Option (RC c))) =>
      (fun r => (r.1.1, r.1.2, r.2)) <$> (keepsMid νB x u.1).serve (keeps νC) u.2) Prod.swap ?_ P
    ((fun _ => none), (fun _ => none))
  · simp only [Prod.swap_prod_mk] at e
    rw [← e]
    simp only [Functor.map_map]
  · rintro ((a | b) | c) ⟨TC, TB⟩
    · simp only [keeps, keepsMid, serve_map, serve_call, Functor.map_map, Prod.swap_prod_mk]
    · rcases hb : TB b with _ | v <;> simp only [keeps, keepsMid, serve_map, serve_call, Functor.map_map, hb,
        serve_pure, map_pure, serve_sample, Prod.swap_prod_mk]
    · rcases hc : TC c with _ | v <;> simp only [keeps, keepsMid, serve_map, serve_call, Functor.map_map, hc,
        serve_pure, map_pure, serve_sample, Prod.swap_prod_mk]
end Swap

/-! ## The second end: the game with random seeds -/
section Second
variable {F : Field₂} {M : EtaMac} [EarlyRule] (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)

/-- The calls of the opened engine answered with the hidden seeds from a table of uniform seeds, drawn as they are read. -/
def openedTable : (y : (W.Q ⊕ Call F M) ⊕ Party × Sid) → (Party × Sid → Option (Seed F M)) →
    Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M))
      (Two (Two W.R (Call.Reply F M)) (fun _ => Seed F M) y × (Party × Sid → Option (Seed F M)))
  | .inl y, T => (·, T) <$> call y
  | .inr y, T => match T y with
    | some v => pure (v, T)
    | none => (fun v => (v, update T y (some v))) <$> sample (unif (Seed F M))

/-- The opened hook with the hidden seeds from a table of uniform seeds is the hook with random seeds that reports no hidden
keys. -/
theorem follows_mid (Fpr : PairKey → Sid → Seed F M) (keys : Party → PairKey) :
    Follows (Hook.opened W c a s piece Fpr keys) (Hook.random W c a s piece Fpr keys).noKeys (openedTable W)
      (fun rst : RandState F M => (rst.proto, rst.seeds)) where
  ora y st := by
    simp only [Hook.opened, noKeys_ora, Hook.random, serve_map, serve_call, openedTable, Functor.map_map, up]
  hiddenKeys _ := rfl
  src p rq sd st := by
    simp only [Hook.opened, Hook.noKeys, Hook.random]
    split_ifs with hp
    · rcases hs : st.seeds (p, sd) with _ | v <;> rcases rq with _ | rq <;>
        simp only [serve_map, serve_call, openedTable, Functor.map_map, hs, map_pure, up, map_bind, bind_map_left,
          pure_bind] <;> (try split_ifs) <;> rfl
    · simp only [serve_pure, map_pure, up]
  sign x st := by
    simp only [Hook.opened, Hook.noKeys, Hook.random, serve_via, serve_call, openedTable, serve_still, Functor.map_map, up]
  settle sP rq sd z st := by
    simp only [Hook.opened, Hook.noKeys, Hook.random, serve_pure, map_pure]

theorem below_aside {Z Z' : Type} {V : Z → Type} {V' : Z' → Type} (ν' : (z : Z') → PMF (V' z))
    {P P' : Prog (Z ⊕ Z') (Two V V') Prop} (e : P.Below P') : (aside ν' P).Below (aside ν' P') := by
  intro σ h s
  unfold aside
  rw [mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  exact e _ (under h (keeps ν')) ((fun _ => none), s)

/-- The game with random seeds, with the hook that reports no hidden keys: its engine notes no slip on keys. -/
def midBody (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (B : Forger F M W) :
    Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) Prop := do
  let a ← (W.matrix).via fun y => call (Sum.inl y); let s ← sample Stock.key
  let (named, keys, x) ← (B.first (a, image a.2 s)).via fun y => call (Sum.inl y)
  let piece := update named c.party ((modq s.1, modq s.2) - ∑ p ∈ Finset.univ.erase c.party, named p)
  let ((m, σ), (z, st)) ← (B.rest x).serve (engine (Hook.random W c a s piece Fpr keys).noKeys a.2 c piece)
    (RState.init F M, RandState.init)
  let ok ← (accepts W.hash 55 (.of a (image a.2 s)) m σ).via fun y => call (Sum.inl y)
  pure ((ok ∧ if strong then (m, some σ) ∉ st.proto.log else m ∉ st.proto.log.map Prod.fst) ∨ z.slips ≠ [])

/-- The opened game with a table of random seeds is the game with random seeds over the hook with no hidden keys. -/
theorem openProg_table (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (B : Forger F M W) :
    aside (fun _ => unif (Seed F M)) (openProg W c Fpr strong B) = aside (ν F M) (midBody W c Fpr strong B) := by
  have mid : ∀ (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey) (x : B.σ),
      ((B.rest x).serve (engine (Hook.opened W c a s piece Fpr keys) a.2 c piece)
        (RState.init F M, (⟨[], [], [], []⟩ : Protocol.State M))).serve
          (fun y T => (reorder W y).serve (keepsMid (RB := fun _ => Seed F M) fun _ => unif (Seed F M)) T) (fun _ => none) =
      (fun r => ((r.1, r.2.1, r.2.2.proto), r.2.2.seeds)) <$> (B.rest x).serve
        (engine (Hook.random W c a s piece Fpr keys).noKeys a.2 c piece) (RState.init F M, RandState.init) := by
    intro a s piece keys x
    have e1 : (fun y T => (reorder W y).serve (keepsMid (RB := fun _ => Seed F M) fun _ => unif (Seed F M)) T) =
        openedTable (F := F) (M := M) W := by
      funext y T
      rcases y with (y | y) | y
      · simp only [reorder, serve_call, keepsMid, openedTable]
      · simp only [reorder, serve_call, keepsMid, openedTable]
      · simp only [reorder, serve_call, keepsMid, openedTable]
        rcases hy : T y with _ | v
        · exact congrArg (fun f => f <$> sample (unif (Seed F M))) (funext fun v => by congr; exact Subsingleton.elim _ _)
        · rfl
    rw [e1]
    exact (follows_mid W c a s piece Fpr keys).serve a.2 c piece (B.rest x) (RState.init F M) RandState.init
  unfold openProg
  simp only []
  rw [aside_aside]
  congr 1
  unfold midBody
  simp only [serve_seq, serve_pure, serve_sample, liftO, serve_via, serve_call, keepsMid, serve_still, via_self,
    bind_map_left, map_bind, map_pure, Functor.map_map, mid]

/-- The game with random seeds over the hook with no hidden keys wins at most as often as the game with random seeds: the runs
are the same, and a slip of the first is a slip of the second. -/
theorem mid_below (Fpr : PairKey → Sid → Seed F M) (strong : Bool) (B : Forger F M W) :
    (aside (ν F M) (midBody W c Fpr strong B)).Below (randGame W c Fpr strong false B) := by
  have hmid : ∀ (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey) (x : B.σ),
      (B.rest x).serve (engine (Hook.random W c a s piece Fpr keys).noKeys a.2 c piece) (RState.init F M, RandState.init) =
      (fun r => (r.1, r.2.1.keyless, r.2.2)) <$>
        (B.rest x).serve (engine (Hook.random W c a s piece Fpr keys) a.2 c piece) (RState.init F M, RandState.init) := by
    intro a s piece keys x
    have e := serve_abs (h := engine (Hook.random W c a s piece Fpr keys) a.2 c piece)
      (h' := engine (Hook.random W c a s piece Fpr keys).noKeys a.2 c piece) (fun u => (u.1.keyless, u.2))
      (fun q u => keyless_step (h := Hook.random W c a s piece Fpr keys) (S' := (Hook.random W c a s piece Fpr keys).settle)
        (fun _ _ _ _ _ => rfl) a.2 c piece q u.1 u.2) (B.rest x) (RState.init F M, RandState.init)
    exact e.symm
  unfold randGame
  apply below_aside
  unfold midBody
  simp only [hmid, bind_map_left, Bool.false_eq_true, if_false, ite_false, via_bind, via_pure, Bad]
  refine Prog.Below.right _ fun a => Prog.Below.right _ fun s => Prog.Below.right _ fun w =>
    Prog.Below.right _ fun r => Prog.Below.right _ fun ok => Prog.Below.pure ?_
  rintro (h | h)
  · exact Or.inl h
  · refine Or.inr fun e => h ?_
    simp [RState.keyless, e]
end Second

/-- **The second end.** The second game of the PRF term wins at most as often as the real game with random seeds. -/
theorem prf_second {F : Field₂} {M : EtaMac} [EarlyRule] (W : World) (c : Corruption) (Fpr : PairKey → Sid → Seed F M)
    (strong : Bool) (B : Forger F M W) :
    W.env.Pr (aside (fun _ => unif (Seed F M)) (openProg W c Fpr strong B)) ≤ W.Pr (randGame W c Fpr strong false B) := by
  rw [openProg_table]
  exact (mid_below W c Fpr strong B).pr W.env
end Nunatak.Engine
