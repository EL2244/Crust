import Nunatak.Engine.Proof.SimHop.A2Cpl
import Nunatak.Engine.Proof.SimHop.A2Join
import Nunatak.Engine.Proof.AssembleSide
import Nunatak.Engine.Proof.AssembleSettle
import Nunatak.Engine.Proof.Bound.Calls
/-! # Hop A2: the operations of the two hooks

Each operation of the compact simulator's hook, from a state that `fill` draws, has the law of the same operation of the hook
with random seeds and redrawn records followed by `fill`: a read of seeds, a program of the honest parties, a naming call
with the engine's note of the name, a step of signing, and the joining of a batch. -/
noncomputable section
namespace Nunatak.Engine.SimHop
open Classical Function Common Nunatak.Engine.Hosts Nunatak.Engine.Coin
open Nunatak.Protocol hiding leaves_bind leaves_pure leaves_map leaves_mono
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

variable {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (Fpr : PairKey → Sid → Seed F M)
  (c : Corruption) (a : Rho × Mat) (s : Pair) (named : Party → ModPair) (keys : Party → PairKey)

/-- The hook of the engine with redrawn records. -/
def hookRedraw : Hook F M (EW H E) ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M)) (RandState F M) :=
  { hookRandom H E Fpr c a s named keys with settle := redraw c a.2 (truePiece c s named) (EW H E) }
/-- The programs of the two engines. -/
abbrev EProg (F : Field₂) (M : EtaMac) := Prog ((EW H E).Q ⊕ Call F M) (Two (EW H E).R (Call.Reply F M))
/-- The draw that completes the result of an operation of the hook, at the engine's state `z`. -/
def liftOp {γ : Type} (z : RState F M) (r : γ × RandState F M) : PMF (γ × PState F M) :=
  (fill a.2 named Fpr c keys z r.2).map (r.1, ·)
/-- The draw that completes the result of a step of the engine. -/
def liftStep {β : Type} (r : β × (RState F M × RandState F M)) : PMF (β × (RState F M × PState F M)) :=
  (fill a.2 named Fpr c keys r.2.1 r.2.2).map fun ps => (r.1, (r.2.1, ps))
/-- A result of a step is dead. -/
def DeadStep {β σ : Type} (r : β × (RState F M × σ)) : Prop := ¬ r.2.1.Live

section Rules
variable {H E Fpr c a s named keys} {β₁ β₂ γ : Type} {lift : β₂ → PMF β₁} {Dead : β₁ → Prop}

omit [EarlyRule] in
/-- An operation of the hook and what follows it. -/
theorem cpl_op {z : RState F M} {μ : PMF (PState F M)} {q₁ : PState F M → EProg H E F M (γ × PState F M)}
    {q₂ : EProg H E F M (γ × RandState F M)} {Post : γ × RandState F M → Prop} {k₁ : γ × PState F M → EProg H E F M β₁}
    {k₂ : γ × RandState F M → EProg H E F M β₂}
    (hq : Cpl (oracles H E) μ q₁ q₂ (liftOp Fpr c a named keys z) fun _ => False) (hp : Leaves Post q₂)
    (hk : ∀ v rs, Post (v, rs) → Cpl (oracles H E) (fill a.2 named Fpr c keys z rs) (fun ps => k₁ (v, ps)) (k₂ (v, rs)) lift Dead) :
    Cpl (oracles H E) μ (fun ps => q₁ ps >>= k₁) (q₂ >>= k₂) lift Dead :=
  Cpl.bind hq hp fun b hb => Cpl.map (hk b.1 b.2 hb)

omit [EarlyRule] in
theorem cpl_op_pure {z : RState F M} {rs : RandState F M} (v : γ) {Dead : γ × PState F M → Prop} :
    Cpl (oracles (F := F) (M := M) H E) (fill a.2 named Fpr c keys z rs) (fun ps => pure (v, ps)) (pure (v, rs))
      (liftOp Fpr c a named keys z) Dead :=
  Cpl.pure (by unfold liftOp; rfl)

omit [EarlyRule] in
theorem map_congr_support {α β : Type} (p : PMF α) {f g : α → β} (h : ∀ x ∈ p.support, f x = g x) : p.map f = p.map g :=
  bind_congr_support p fun x hx => by simp only [Function.comp, h x hx]
end Rules

/-! ## Reads of seeds -/
/-- The note of a hidden seed's keys at its first read at its own name, in the compact simulator. -/
def notePAt (p : Party) (o : Option Request) (sd : Sid) (v : Seed F M) (ps : PState F M) : PState F M :=
  match o with
  | some rq => if (p, sd) ∈ ps.readSeeds then ps else
      noteP (ps.readSeeds ++ [(p, sd)]) (ps.hiddenKeys ++ keysOf (pieceLackedBy rq.plan.roles p) v) ps
  | none => ps

omit [EarlyRule] in
theorem fill_noteAt (z : RState F M) (rs : RandState F M) (p : Party) (o : Option Request) (sd : Sid) (v : Seed F M) :
    fill a.2 named Fpr c keys z (noteAt p o sd v rs) = (fill a.2 named Fpr c keys z rs).map (notePAt p o sd v) := by
  cases o with
  | none => exact (PMF.map_id _).symm
  | some rq =>
    unfold noteAt
    dsimp only
    split_ifs with h
    · rw [map_congr_support _ (g := id) fun ps hps => by
        unfold notePAt; dsimp only; rw [if_pos (by rw [(over_fill hps).readSeeds]; exact h)]; rfl, PMF.map_id]
    · rw [fill_note]
      refine map_congr_support _ fun ps hps => ?_
      unfold notePAt
      dsimp only
      rw [if_neg (by rw [(over_fill hps).readSeeds]; exact h), (over_fill hps).readSeeds, (over_fill hps).hiddenKeys]

theorem srcC_some {p : Party} (hp : hiddenKey c p) (o : Option Request) {sd : Sid} {ps : PState F M} {v : Seed F M}
    (e : ps.seeds (p, sd) = some v) :
    (hookCompact H E Fpr c a s named keys).src p o sd ps = pure (v, notePAt p o sd v ps) := by
  unfold hookCompact
  dsimp only
  rw [if_pos hp, e]
  cases o <;> rfl
theorem srcC_none {p : Party} (hp : hiddenKey c p) (o : Option Request) {sd : Sid} {ps : PState F M}
    (e : ps.seeds (p, sd) = none) :
    (hookCompact H E Fpr c a s named keys).src p o sd ps =
      sample (unif (Seed F M)) >>= fun v => pure (v, notePAt p o sd v (seedP (p, sd) v ps)) := by
  unfold hookCompact
  dsimp only
  rw [if_pos hp, e]
  cases o <;> rfl
theorem srcK_some {p : Party} (hp : hiddenKey c p) (o : Option Request) {sd : Sid} {rs : RandState F M} {v : Seed F M}
    (e : rs.seeds (p, sd) = some v) :
    (hookRedraw H E Fpr c a s named keys).src p o sd rs = pure (v, noteAt p o sd v rs) := by
  refine (src_eq c (EW H E) a s (truePiece c s named) Fpr keys p o sd rs).trans ?_
  rw [if_pos hp]
  unfold drawAt
  rw [e]
  rfl
theorem srcK_none {p : Party} (hp : hiddenKey c p) (o : Option Request) {sd : Sid} {rs : RandState F M}
    (e : rs.seeds (p, sd) = none) :
    (hookRedraw H E Fpr c a s named keys).src p o sd rs = sample (unif (Seed F M)) >>= fun v =>
      pure (v, noteAt p o sd v { rs with seeds := update rs.seeds (p, sd) (some v) }) := by
  refine (src_eq c (EW H E) a s (truePiece c s named) Fpr keys p o sd rs).trans ?_
  rw [if_pos hp]
  unfold drawAt
  rw [e]
  rfl

theorem cpl_src_some (z : RState F M) {p : Party} (hp : hiddenKey c p) (o : Option Request) {sd : Sid} {rs : RandState F M}
    {v : Seed F M} (e : rs.seeds (p, sd) = some v) :
    Cpl (oracles H E) (fill a.2 named Fpr c keys z rs) ((hookCompact H E Fpr c a s named keys).src p o sd)
      (pure (v, noteAt p o sd v rs)) (liftOp Fpr c a named keys z) fun _ => False := by
  refine Cpl.eq_on (fun ps hps => srcC_some H E Fpr c a s named keys hp o ((over_fill hps).held _ _ e)) (Cpl.pure ?_)
  unfold liftOp
  rw [fill_noteAt, PMF.map_comp]
  rfl

/-- **A read of one seed.** -/
theorem cpl_src (z : RState F M) (p : Party) (o : Option Request) (sd : Sid) (rs : RandState F M) :
    Cpl (oracles H E) (fill a.2 named Fpr c keys z rs) ((hookCompact H E Fpr c a s named keys).src p o sd)
      ((hookRedraw H E Fpr c a s named keys).src p o sd rs) (liftOp Fpr c a named keys z) fun _ => False := by
  by_cases hp : hiddenKey c p
  swap
  · have e1 : (hookCompact H E Fpr c a s named keys).src p o sd = fun ps => pure (Fpr (keys p) sd, ps) :=
      funext fun ps => if_neg hp
    have e2 : (hookRedraw H E Fpr c a s named keys).src p o sd rs = pure (Fpr (keys p) sd, rs) := if_neg hp
    rw [e1, e2]
    exact Cpl.pure rfl
  cases e : rs.seeds (p, sd) with
  | some v => rw [srcK_some H E Fpr c a s named keys hp o e]; exact cpl_src_some H E Fpr c a s named keys z hp o e
  | none =>
    rw [srcK_none H E Fpr c a s named keys hp o e]
    by_cases hpl : p = c.party ∧ Planted c z sd
    · obtain ⟨rfl, hpl⟩ := hpl
      rw [fill_read a.2 named Fpr c keys z rs sd hpl e]
      exact Cpl.draw_right _ fun θ => cpl_src_some H E Fpr c a s named keys z hp o (update_self _ _ _)
    · have hfree : p ≠ c.party ∨ ¬ Planted c z sd := not_and_or.1 hpl
      refine Cpl.eq_on (fun ps hps => srcC_none H E Fpr c a s named keys hp o ?_) (Cpl.shared _ fun v => Cpl.pure ?_)
      · have h := over_fill hps
        rw [h.free p sd (hfree.imp_right fun hn => ?_), e]
        by_contra hs
        obtain ⟨rq, hrq⟩ := Option.ne_none_iff_exists'.1 hs
        exact hn ⟨_, (h.seed _ _ hrq).2.2, rfl, (h.seed _ _ hrq).2.1⟩
      · unfold liftOp
        rw [fill_noteAt, fill_free a.2 named Fpr c keys z rs p sd v hfree, PMF.map_comp, PMF.map_comp]
        rfl

/-- **The read of one party's seeds for a request.** -/
theorem cpl_fetch (z : RState F M) (p : Party) (rq : Request) (sd : Sid) (rs : RandState F M) :
    Cpl (oracles H E) (fill a.2 named Fpr c keys z rs) ((hookCompact H E Fpr c a s named keys).fetch p rq sd)
      ((hookRedraw H E Fpr c a s named keys).fetch p rq sd rs) (liftOp Fpr c a named keys z) fun _ => False := by
  have key : ∀ (l : List (Sid × Fin cap)) (acc : List (Sid × Seed F M)) (rs : RandState F M),
      Cpl (oracles H E) (fill a.2 named Fpr c keys z rs)
        (fun ps => l.foldlM (fun (acc : List (Sid × Seed F M) × PState F M) x => do
          let (v, s) ← (hookCompact H E Fpr c a s named keys).src p none x.1 acc.2
          pure (acc.1 ++ [(x.1, v)], s)) (acc, ps))
        (l.foldlM (fun (acc : List (Sid × Seed F M) × RandState F M) x => do
          let (v, s) ← (hookRedraw H E Fpr c a s named keys).src p none x.1 acc.2
          pure (acc.1 ++ [(x.1, v)], s)) (acc, rs)) (liftOp Fpr c a named keys z) fun _ => False := by
    intro l
    induction l with
    | nil => exact fun acc rs => Cpl.pure rfl
    | cons x l ih =>
      intro acc rs
      simp only [List.foldlM_cons, bind_assoc]
      exact cpl_op (cpl_src H E Fpr c a s named keys z p none x.1 rs) (leaves_true (P := fun _ => True) (fun _ => trivial) _)
        fun v rs' _ => ih (acc ++ [(x.1, v)]) rs'
  unfold Hook.fetch
  refine cpl_op (cpl_src H E Fpr c a s named keys z p _ sd rs) (leaves_true (P := fun _ => True) (fun _ => trivial) _)
    fun v rs' _ => ?_
  exact cpl_op (key rq.plan.old [] rs') (leaves_true (P := fun _ => True) (fun _ => trivial) _) fun olds rs'' _ => cpl_op_pure _

theorem cpl_seeds (z : RState F M) (rq : Request) (sd : Sid) (rs : RandState F M) :
    Cpl (oracles H E) (fill a.2 named Fpr c keys z rs) ((hookCompact H E Fpr c a s named keys).seeds rq sd)
      ((hookRedraw H E Fpr c a s named keys).seeds rq sd rs) (liftOp Fpr c a named keys z) fun _ => False := by
  unfold Hook.seeds
  refine cpl_op (cpl_fetch H E Fpr c a s named keys z _ rq sd rs) (leaves_true (P := fun _ => True) (fun _ => trivial) _)
    fun v₀ rs₀ _ => ?_
  refine cpl_op (cpl_fetch H E Fpr c a s named keys z _ rq sd rs₀) (leaves_true (P := fun _ => True) (fun _ => trivial) _)
    fun v₁ rs₁ _ => ?_
  exact cpl_op (cpl_fetch H E Fpr c a s named keys z _ rq sd rs₁) (leaves_true (P := fun _ => True) (fun _ => trivial) _)
    fun v₂ rs₂ _ => cpl_op_pure _

/-- What a read of a request's seeds leaves: the state of signing as it was, and the seeds that it returns held at the name
and at the old names. -/
def SeedsPost (rq : Request) (sd : Sid) (rs : RandState F M) (seed : Piece → Sid → Seed F M) (rs' : RandState F M) : Prop :=
  rs'.proto = rs.proto ∧ ∀ K s', (s' = sd ∨ s' ∈ rq.plan.old.map (·.1)) →
    seedAt c Fpr keys rs' (rq.plan.roles (lacking K)) s' = some (seed K s')

variable {H E Fpr c a s named keys} {β₁ β₂ : Type} {lift : β₂ → PMF β₁} {Dead : β₁ → Prop}
/-- **The read of a request's seeds**, with the engine's notes, and what follows it. -/
theorem cpl_seedsZ {z₀ z : RState F M} {rq : Request} {sd : Sid} {rs : RandState F M}
    {k₁ : (Piece → Sid → Seed F M) × RState F M × PState F M → EProg H E F M β₁}
    {k₂ : (Piece → Sid → Seed F M) × RState F M × RandState F M → EProg H E F M β₂}
    (hk : ∀ seed z' rs', z.Frame z' → SeedsPost Fpr c keys rq sd rs seed rs' →
      Cpl (oracles H E) (fill a.2 named Fpr c keys z₀ rs') (fun ps => k₁ (seed, z', ps)) (k₂ (seed, z', rs')) lift Dead) :
    Cpl (oracles H E) (fill a.2 named Fpr c keys z₀ rs)
      (fun ps => (hookCompact H E Fpr c a s named keys).seedsZ c rq sd z ps >>= k₁)
      ((hookRedraw H E Fpr c a s named keys).seedsZ c rq sd z rs >>= k₂) lift Dead := by
  have hq : Cpl (oracles H E) (fill a.2 named Fpr c keys z₀ rs) ((hookCompact H E Fpr c a s named keys).seedsZ c rq sd z)
      ((hookRedraw H E Fpr c a s named keys).seedsZ c rq sd z rs)
      (fun r => (fill a.2 named Fpr c keys z₀ r.2.2).map fun ps => (r.1, r.2.1, ps)) fun _ => False := by
    unfold Hook.seedsZ
    refine cpl_op (cpl_seeds H E Fpr c a s named keys z₀ rq sd rs) (leaves_true (P := fun _ => True) (fun _ => trivial) _)
      fun seed rs' _ => Cpl.pure (map_congr_support _ fun ps hps => ?_)
    show (seed, (z.known c rq sd seed).keyCheck ps.hiddenKeys, ps) = (seed, (z.known c rq sd seed).keyCheck rs'.hiddenKeys, ps)
    rw [(over_fill hps).hiddenKeys]
  exact Cpl.bind hq (leaves_and (seedsZ_frame (hookRedraw H E Fpr c a s named keys) c rq sd z rs)
    (seedsZ_view c Fpr keys (EW H E) a s (truePiece c s named) rq sd z rs))
    fun b hb => Cpl.map (hk b.1 b.2.1 b.2.2 hb.1 ⟨hb.2.2.1, hb.2.2.2.1⟩)

/-! ## Programs of the honest parties -/
theorem oraC_other {y : (EW H E).Q ⊕ Call F M} (hy : ∀ rq, y ≠ .inr (.sid rq)) (ps : PState F M) :
    (hookCompact H E Fpr c a s named keys).ora y ps = (·, ps) <$> call y := by
  rcases y with y | y
  · rfl
  · cases y with
    | sid rq => exact absurd rfl (hy rq)
    | _ => rfl

theorem runC_eq {α : Type} {p : Ask F M α} (hp : Bound.AllCalls Bound.Call.NotSid p) (ps : PState F M) :
    (hookCompact H E Fpr c a s named keys).run p ps = (·, ps) <$> p.via fun y => call (Sum.inr y) := by
  unfold Hook.run
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b (hp b))
  | ask x k ih =>
    show ((hookCompact H E Fpr c a s named keys).ora (.inr x) ps).bind _ = _
    rw [oraC_other (fun rq e => by cases e; exact hp.1)]
    exact congrArg (Prog.ask (Sum.inr x)) (funext fun r => ih r (hp.2 r))
theorem runK_eq {α : Type} (p : Ask F M α) (rs : RandState F M) :
    (hookRedraw H E Fpr c a s named keys).run p rs = (·, rs) <$> p.via fun y => call (Sum.inr y) := by
  unfold Hook.run
  induction p with
  | ret a => rfl
  | draw d k ih => exact congrArg (Prog.draw d) (funext fun b => ih b)
  | ask x k ih => exact congrArg (Prog.ask (Sum.inr x)) (funext fun r => ih r)

/-- **A program of the honest parties**, which calls no name, and what follows it. -/
theorem cpl_run {α : Type} {p : Ask F M α} (hp : Bound.AllCalls Bound.Call.NotSid p) {μ : PMF (PState F M)}
    {rs : RandState F M} {k₁ : α × PState F M → EProg H E F M β₁} {k₂ : α × RandState F M → EProg H E F M β₂}
    (hk : ∀ v, Cpl (oracles H E) μ (fun ps => k₁ (v, ps)) (k₂ (v, rs)) lift Dead) :
    Cpl (oracles H E) μ (fun ps => (hookCompact H E Fpr c a s named keys).run p ps >>= k₁)
      ((hookRedraw H E Fpr c a s named keys).run p rs >>= k₂) lift Dead := by
  simp only [runC_eq hp, runK_eq, bind_map_left]
  exact Cpl.shared _ hk
end Nunatak.Engine.SimHop
