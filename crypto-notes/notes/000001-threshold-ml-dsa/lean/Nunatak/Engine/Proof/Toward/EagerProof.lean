import Nunatak.Engine.Proof.Toward.Eager
import Common.Tools.Prog
/-! # The hidden seeds drawn at the start: proofs -/
noncomputable section
namespace Nunatak.Engine
open Classical Finset Function Common Nunatak.Protocol
open scoped ENNReal

/-- One entry of a uniform table may be drawn afresh. -/
theorem mean_unif_update {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V] (n : ι) (G : (ι → V) → ℝ≥0∞) :
    mean (unif (ι → V)) G = mean (unif V) fun v => mean (unif (ι → V)) fun T => G (update T n v) := by
  let e : (ι → V) × V ≃ (ι → V) × V :=
    ⟨fun x => (update x.1 n x.2, x.1 n), fun x => (update x.1 n x.2, x.1 n), fun x => by simp, fun x => by simp⟩
  have := mean_unif_equiv e fun x => G x.1
  rw [mean_unif_prod, mean_unif_prod] at this
  simp only [mean_const] at this
  rw [← this, mean_comm]; rfl

theorem readOnce : ReadOnce := by
  intro Q U N V R _ _ _ _ h h' read hread hmono hstep α p
  have dep : ∀ (p : Prog Q R α) (u : U) (T T' : N → V), (∀ n, ¬ read u n → T n = T' n) →
      lawWith (h T) p u = lawWith (h T') p u := by
    intro p
    induction p with
    | ret a => intro u T T' _; rfl
    | draw l k ih => intro u T T' e; exact congrArg l.bind (funext fun b => ih b u T T' e)
    | ask x k ih =>
      intro u T T' e
      show (h T x u).bind _ = (h T' x u).bind _
      rw [← hread T T' x u e]
      exact bind_congr_support _ fun r hr => ih r.1 r.2 T T' fun n hn => e n fun h0 => hn (hmono T x u r hr n h0)
  induction p with
  | ret a => intro u f; simp [lawWith]
  | draw l k ih =>
    intro u f
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun b => ih b u f)
  | ask x k ih =>
    intro u f
    simp only [lawWith, mean_bind]
    rw [hstep x u (fun r T => mean (lawWith (h T) (k r.1) r.2) f) fun r T T' e => by rw [dep (k r.1) r.2 T T' e]]
    exact congrArg _ (funext fun r => ih r.1 r.2 f)

section Fetch
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {W : World} {Q : Type} {R : Q → Type} {σ : Type} (h : Hook F M W Q R σ)
  (v : SeedView F M) (nt : Party → Option Request → Sid → σ → σ)

/-- A read of the seeds of one key over a hook whose reads draw nothing. -/
theorem Hook.fetch_pure (hs : ∀ p o sd st, h.src p o sd st = pure (v p sd, nt p o sd st)) (hn : ∀ p sd st, nt p none sd st = st)
    (p : Party) (rq : Request) (sd : Sid) (st : σ) : h.fetch p rq sd st = pure (cutAt rq sd (v p), nt p (some rq) sd st) := by
  have loop : ∀ (l : List (Sid × Fin cap)) (acc : List (Sid × Seed F M)) (st : σ),
      l.foldlM (fun (acc : List (Sid × Seed F M) × σ) x => (do
        let (w, s) ← h.src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, w)], s) : Prog Q R _)) (acc, st) =
      pure (acc ++ l.map (fun x => (x.1, v p x.1)), st) := by
    intro l
    induction l with
    | nil => intro acc st; simp
    | cons x l ih => intro acc st; rw [List.foldlM_cons, hs, hn, pure_bind, pure_bind, ih]; simp
  have find : ∀ (l : List (Sid × Fin cap)) (s' : Sid) (d : Seed F M),
      (((l.map fun x => (x.1, v p x.1)).find? (·.1 = s')).map (·.2)).getD d = if s' ∈ l.map (·.1) then v p s' else d := by
    intro l s' d
    induction l with
    | nil => simp
    | cons x l ih =>
      by_cases e : x.1 = s'
      · simp [e]
      · simp only [List.map_cons, List.find?_cons, e, decide_false, ih, List.mem_cons, Ne.symm e, false_or]
  unfold Hook.fetch
  rw [hs, pure_bind]
  dsimp only
  rw [loop, pure_bind]
  simp only [List.nil_append, find]
  refine congrArg (fun f : Sid → Seed F M => (pure (f, nt p (some rq) sd st) : Prog Q R _))
    (funext fun s' => ?_)
  by_cases e : s' = sd
  · simp [cutAt, namesOf, e]
  · simp only [cutAt, namesOf, e, if_false, List.mem_cons, false_or]

variable {c : Corruption} {Fpr : PairKey → Sid → Seed F M} {key : Party → PairKey} {Θ : SeedTable F M}
/-- A read of the seeds of a request over a hook that reads a table of seeds. -/
theorem Hook.seedsZ_table (h : Hook F M W Q R (EagerState F M))
    (hs : ∀ p o sd st, h.src p o sd st = pure (tableView c Fpr key Θ p sd, st.noteAt c Θ p o sd))
    (hk : ∀ st, h.hiddenKeys st = st.hiddenKeys) (rq : Request) (sd : Sid) (z : RState F M) (st : EagerState F M) :
    h.seedsZ c rq sd z st = pure (fetched c Fpr key Θ rq sd,
      (z.known c rq sd (fetched c Fpr key Θ rq sd)).keyCheck (st.fetch c Θ rq sd).hiddenKeys, st.fetch c Θ rq sd) := by
  have e : (![cutAt rq sd (tableView c Fpr key Θ (rq.plan.roles (lacking 0))),
      cutAt rq sd (tableView c Fpr key Θ (rq.plan.roles (lacking 1))),
      cutAt rq sd (tableView c Fpr key Θ (rq.plan.roles (lacking 2)))] : Piece → Sid → Seed F M) =
      fetched c Fpr key Θ rq sd := by
    funext K
    match K with
    | 0 => simp only [Matrix.cons_val_zero, fetched, SeedView.of]
    | 1 => simp only [Matrix.cons_val_one, Matrix.cons_val_zero, fetched, SeedView.of]
    | 2 => simp only [Matrix.cons_val, fetched, SeedView.of]
  unfold Hook.seedsZ Hook.seeds
  simp only [h.fetch_pure _ (fun p o sd st => st.noteAt c Θ p o sd) hs fun p sd st => ite_self _, pure_bind, hk, e]
  rfl

/-- A read of the seeds of a request over the hook over a table of seeds draws nothing. -/
theorem seedsZ_eager [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (κ : FieldKernel F M)
    (rq : Request) (sd : Sid) (z : RState F M) (st : EagerState F M) :
    (Hook.eager c Fpr key Θ W a s piece κ).seedsZ c rq sd z st = pure (fetched c Fpr key Θ rq sd,
      (z.known c rq sd (fetched c Fpr key Θ rq sd)).keyCheck (st.fetch c Θ rq sd).hiddenKeys, st.fetch c Θ rq sd) :=
  Hook.seedsZ_table _ (fun _ _ _ _ => rfl) (fun _ => rfl) rq sd z st

/-- A program of the honest parties over a hook whose oracle calls keep the state. -/
theorem Hook.run_still (g : (y : Call F M) → Prog Q R (Call.Reply F M y))
    (ho : ∀ y st, h.ora (Sum.inr y) st = (·, st) <$> g y) {α : Type} (p : Ask F M α) (st : σ) :
    h.run p st = (·, st) <$> p.via g := by
  unfold Hook.run
  simp only [ho]
  exact serve_still g p st
end Fetch

/-! ## Seeds drawn as they are read, against a table -/
section Lazy
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} {Q : Type} {R : Q → Type} {β β' γ γ' : Type}
/-- The seeds drawn so far. -/
abbrev Drawn (F : Field₂) (M : EtaMac) := Party × Sid → Option (Seed F M)
/-- The table that holds the seeds drawn so far, and the entries of `Θ` elsewhere. -/
def fill (D : Drawn F M) (Θ : SeedTable F M) : SeedTable F M := fun n => (D n).getD (Θ n)
/-- The state of the hook over a table that matches a state of the hook with random seeds. -/
def RandState.eager (st : RandState F M) : EagerState F M := ⟨st.proto, st.readSeeds, st.hiddenKeys⟩
/-- From the seeds `D` drawn so far, the program `p` that draws seeds as it reads them, followed by a uniform table for the rest,
has the law of a uniform table for the rest followed by the program `p'` over the table. The seeds drawn after `p` are `S` of its
result, and `tr` gives the result of `p'` from that of `p`. -/
def Early (D : Drawn F M) (p : Prog Q R β) (p' : SeedTable F M → Prog Q R β') (S : β → Drawn F M) (tr : β → β') : Prop :=
  ∀ (τ : Type) (g : (x : Q) → τ → PMF (R x × τ)) (t : τ) (Φ : β' → SeedTable F M → τ → ℝ≥0∞),
    (mean (unif (SeedTable F M)) fun Θ => mean (lawWith g (p' (fill D Θ)) t) fun r => Φ r.1 (fill D Θ) r.2) =
      mean (lawWith g p t) fun r => mean (unif (SeedTable F M)) fun Θ => Φ (tr r.1) (fill (S r.1) Θ) r.2
namespace Early
theorem bind {D : Drawn F M} {p : Prog Q R β} {p' : SeedTable F M → Prog Q R β'} {S : β → Drawn F M} {tr : β → β'}
    {k : β → Prog Q R γ} {k' : SeedTable F M → β' → Prog Q R γ'} {S₂ : γ → Drawn F M} {tr₂ : γ → γ'}
    (h₁ : Early D p p' S tr) (h₂ : ∀ b, Early (S b) (k b) (fun Θ => k' Θ (tr b)) S₂ tr₂) :
    Early D (p >>= k) (fun Θ => p' Θ >>= k' Θ) S₂ tr₂ := by
  intro τ g t Φ
  simp only [mean_lawWith_seq]
  rw [h₁ τ g t fun b' Θ t' => mean (lawWith g (k' Θ b') t') fun r => Φ r.1 Θ r.2]
  exact congrArg _ (funext fun r => h₂ r.1 τ g r.2 Φ)
theorem map {D : Drawn F M} {p : Prog Q R β} {p' : SeedTable F M → Prog Q R β'} {S : β → Drawn F M} {tr : β → β'}
    {f : β → γ} {f' : β' → γ'} {S₂ : γ → Drawn F M} {tr₂ : γ → γ'}
    (h₁ : Early D p p' S tr) (hS : ∀ b, S₂ (f b) = S b) (ht : ∀ b, f' (tr b) = tr₂ (f b)) :
    Early D (f <$> p) (fun Θ => f' <$> p' Θ) S₂ tr₂ := by
  intro τ g t Φ
  simp only [mean_lawWith_map]
  rw [h₁ τ g t fun b' Θ t' => Φ (f' b') Θ t']
  simp only [hS, ht]
/-- A program that reads no seed. -/
theorem still {D : Drawn F M} (p : Prog Q R β) : Early D p (fun _ => p) (fun _ => D) id := by
  intro τ g t Φ
  exact mean_comm _ _ _
theorem pure {D : Drawn F M} {b : β} {b' : SeedTable F M → β'} {S : β → Drawn F M} {tr : β → β'} (hS : S b = D)
    (ht : ∀ Θ, b' Θ = tr b) : Early (Q := Q) (R := R) D (Pure.pure b) (fun Θ => Pure.pure (b' Θ)) S tr := by
  intro τ g t Φ
  simp only [lawWith_pure, mean_pure, hS, ht]
theorem ite {D : Drawn F M} (P : Prop) [Decidable P] {p q : Prog Q R β} {p' q' : SeedTable F M → Prog Q R β'}
    {S : β → Drawn F M} {tr : β → β'} (h₁ : P → Early D p p' S tr) (h₂ : ¬ P → Early D q q' S tr) :
    Early D (if P then p else q) (fun Θ => if P then p' Θ else q' Θ) S tr := by
  by_cases hP : P
  · simpa only [if_pos hP] using h₁ hP
  · simpa only [if_neg hP] using h₂ hP
end Early

variable [EarlyRule] {W : World} {c : Corruption} {a : Rho × Mat} {s : Pair} {piece : Party → ModPair}
  {Fpr : PairKey → Sid → Seed F M} {key : Party → PairKey} {κ : FieldKernel F M}
/-- The hook with random seeds and the framed kernel of `κ`. -/
abbrev hookLazy (W : World) (c : Corruption) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair)
    (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey) (κ : FieldKernel F M) :
    Hook F M W (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (RandState F M) :=
  { Hook.random W c a s piece Fpr key with settle := framed c a.2 piece W κ }
/-- A result with the state of the hook over a table in place of the state of the hook with random seeds. -/
abbrev toEager {α : Type} (r : α × RandState F M) : α × EagerState F M := (r.1, r.2.eager)
/-- The same, with the engine's state between. -/
abbrev toEagerZ {α : Type} (r : α × RState F M × RandState F M) : α × RState F M × EagerState F M := (r.1, r.2.1, r.2.2.eager)

theorem early_src (p : Party) (o : Option Request) (sd : Sid) (st : RandState F M) :
    Early st.seeds ((hookLazy W c a s piece Fpr key κ).src p o sd st)
      (fun Θ => (Hook.eager c Fpr key Θ W a s piece κ).src p o sd st.eager) (·.2.seeds) toEager := by
  intro τ g t Φ
  simp only [Hook.eager, Hook.random, tableView, EagerState.noteAt]
  by_cases hp : hiddenKey c p
  · simp only [hp, if_true]
    rcases hv : st.seeds (p, sd) with _ | v
    · simp only [bind_map_left, mean_lawWith_sample_seq, lawWith_pure, mean_pure]
      rw [mean_unif_update (p, sd)]
      refine congrArg _ (funext fun v => ?_)
      have e (Θ : SeedTable F M) : fill st.seeds (update Θ (p, sd) v) = fill (update st.seeds (p, sd) (some v)) Θ := by
        funext n
        by_cases hn : n = (p, sd)
        · subst hn; simp [fill, hv]
        · simp [fill, update_of_ne hn]
      have e' (Θ : SeedTable F M) : fill (update st.seeds (p, sd) (some v)) Θ (p, sd) = v := by simp [fill]
      simp only [e, e']
      rcases o with _ | rq
      · simp only [lawWith_pure, mean_pure]; rfl
      · by_cases hr : (p, sd) ∈ st.readSeeds <;>
          simp only [lawWith_pure, mean_pure, EagerState.note, RandState.eager, toEager, hr, if_true, if_false]
    · have e (Θ : SeedTable F M) : fill st.seeds Θ (p, sd) = v := by simp [fill, hv]
      simp only [pure_bind, e]
      rcases o with _ | rq
      · simp only [lawWith_pure, mean_pure]
      · by_cases hr : (p, sd) ∈ st.readSeeds <;>
          simp only [lawWith_pure, mean_pure, EagerState.note, RandState.eager, toEager, hr, if_true, if_false]
  · simp only [hp, if_false, lawWith_pure, mean_pure]

attribute [local irreducible] Early
theorem early_fetch (p : Party) (rq : Request) (sd : Sid) (st : RandState F M) :
    Early st.seeds ((hookLazy W c a s piece Fpr key κ).fetch p rq sd st)
      (fun Θ => (Hook.eager c Fpr key Θ W a s piece κ).fetch p rq sd st.eager) (·.2.seeds) toEager := by
  have loop : ∀ (l : List (Sid × Fin cap)) (acc : List (Sid × Seed F M)) (st : RandState F M),
      Early st.seeds (l.foldlM (fun (acc : List (Sid × Seed F M) × RandState F M) x => (do
        let (w, s') ← (hookLazy W c a s piece Fpr key κ).src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, w)], s') : Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) _)) (acc, st))
      (fun Θ => l.foldlM (fun (acc : List (Sid × Seed F M) × EagerState F M) x => (do
        let (w, s') ← (Hook.eager c Fpr key Θ W a s piece κ).src p none x.1 acc.2
        pure (acc.1 ++ [(x.1, w)], s') : Prog (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) _)) (acc, st.eager))
      (·.2.seeds) toEager := by
    intro l
    induction l with
    | nil => intro acc st; exact Early.pure rfl (fun _ => rfl)
    | cons x l ih =>
      intro acc st
      simp only [List.foldlM_cons, bind_assoc]
      refine Early.bind (early_src p none x.1 st) ?_
      rintro ⟨w, st'⟩
      dsimp only [toEager, toEagerZ]
      exact ih _ st'
  unfold Hook.fetch
  refine Early.bind (early_src p _ sd st) ?_
  rintro ⟨w, st'⟩
  dsimp only [toEager, toEagerZ]
  refine Early.bind (loop _ [] st') ?_
  rintro ⟨olds, st''⟩
  dsimp only [toEager, toEagerZ]
  exact Early.pure rfl (fun _ => by with_reducible rfl)

theorem early_seedsZ (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) :
    Early st.seeds ((hookLazy W c a s piece Fpr key κ).seedsZ c rq sd z st)
      (fun Θ => (Hook.eager c Fpr key Θ W a s piece κ).seedsZ c rq sd z st.eager) (·.2.2.seeds) toEagerZ := by
  unfold Hook.seedsZ Hook.seeds
  simp only [bind_assoc]
  refine Early.bind (early_fetch _ rq sd st) ?_
  rintro ⟨s0, st⟩
  dsimp only [toEager, toEagerZ]
  refine Early.bind (early_fetch _ rq sd st) ?_
  rintro ⟨s1, st⟩
  dsimp only [toEager, toEagerZ]
  refine Early.bind (early_fetch _ rq sd st) ?_
  rintro ⟨s2, st⟩
  dsimp only [toEager, toEagerZ]
  exact Early.pure rfl (fun _ => rfl)

theorem early_ora (y : W.Q ⊕ Call F M) (st : RandState F M) :
    Early st.seeds ((hookLazy W c a s piece Fpr key κ).ora y st)
      (fun Θ => (Hook.eager c Fpr key Θ W a s piece κ).ora y st.eager) (·.2.seeds) toEager :=
  Early.map (Early.still _) (fun _ => rfl) fun _ => rfl

theorem early_run {α : Type} (p : Ask F M α) (st : RandState F M) :
    Early st.seeds ((hookLazy W c a s piece Fpr key κ).run p st)
      (fun Θ => (Hook.eager c Fpr key Θ W a s piece κ).run p st.eager) (·.2.seeds) toEager := by
  have e := (hookLazy W c a s piece Fpr key κ).run_still
    (fun y => call (R := Two W.R (Call.Reply F M)) (Sum.inr y)) (fun _ _ => rfl) p st
  have e' (Θ : SeedTable F M) := (Hook.eager c Fpr key Θ W a s piece κ).run_still
    (fun y => call (R := Two W.R (Call.Reply F M)) (Sum.inr y)) (fun _ _ => rfl) p st.eager
  simp only [e, e']
  exact Early.map (Early.still _) (fun _ => rfl) fun _ => rfl

theorem early_settle (seed : Piece → Sid → Seed F M) (rq : Request) (sd : Sid) (z : RState F M) (st : RandState F M) :
    Early st.seeds ((hookLazy W c a s piece Fpr key κ).settle seed rq sd z st)
      (fun Θ => (Hook.eager c Fpr key Θ W a s piece κ).settle seed rq sd z st.eager) (·.1.seeds)
      (fun r => (r.1.eager, r.2)) :=
  Early.bind (Early.still _) fun _ => Early.pure rfl (fun _ => rfl)

theorem early_sign (x : Protocol.Ask M) (st : RandState F M) :
    Early st.seeds ((hookLazy W c a s piece Fpr key κ).sign x st)
      (fun Θ => (Hook.eager c Fpr key Θ W a s piece κ).sign x st.eager) (·.2.seeds) toEager :=
  Early.map (Early.still _) (fun _ => rfl) fun _ => rfl

variable (A : Mat) (pc : Party → ModPair)
theorem early_take (i : ℕ) (r : Run F M) (b : Body F) (z : RState F M) (st : RandState F M) :
    Early st.seeds (z.takeBody (hookLazy W c a s piece Fpr key κ) A c pc i r b st)
      (fun Θ => z.takeBody (Hook.eager c Fpr key Θ W a s piece κ) A c pc i r b st.eager) (·.2.2.seeds) toEagerZ := by
  unfold RState.takeBody
  rcases r.request with _ | rq <;> rcases r.sid with _ | sd <;> rcases r.st.part with _ | P <;>
    try exact Early.pure rfl (fun _ => rfl)
  refine Early.ite _ (fun _ => ?_) fun _ => Early.pure rfl (fun _ => rfl)
  refine Early.bind (early_seedsZ rq sd z st) ?_
  rintro ⟨seed, z, st⟩
  dsimp only [toEager, toEagerZ]
  refine Early.bind (early_run _ st) ?_
  rintro ⟨⟨out, rs⟩, st⟩
  dsimp only [toEager, toEagerZ]
  rcases out with _ | o
  · exact Early.pure rfl (fun _ => rfl)
  · refine Early.ite _ (fun _ => ?_) fun _ => Early.pure rfl (fun _ => rfl)
    refine Early.ite _ (fun _ => ?_) fun _ => Early.pure rfl (fun _ => rfl)
    refine Early.bind (early_settle _ _ _ _ st) ?_
    rintro ⟨st, idx⟩
    dsimp only [toEager, toEagerZ]
    exact Early.pure rfl (fun _ => rfl)

theorem early_part (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid) (x : Part F M) (mac : B32) (z : RState F M)
    (st : RandState F M) :
    Early st.seeds ((Ops.ofHook (hookLazy W c a s piece Fpr key κ) A c pc).part i r rq sd x mac (z, st))
      (fun Θ => (Ops.ofHook (Hook.eager c Fpr key Θ W a s piece κ) A c pc).part i r rq sd x mac (z, st.eager))
      (·.2.2.seeds) toEagerZ := by
  unfold Ops.ofHook
  dsimp only
  refine Early.bind (early_seedsZ rq sd z st) ?_
  rintro ⟨seed, z, st⟩
  rcases x with p | p
  all_goals
    dsimp only [toEager, toEagerZ]
    refine Early.bind (early_run _ st) ?_
    rintro ⟨mac', st⟩
    dsimp only [toEager, toEagerZ]
    refine Early.ite _ (fun _ => ?_) fun _ => Early.pure rfl (fun _ => by with_reducible rfl)
    refine Early.bind (early_run _ st) ?_
    rintro ⟨gs, st⟩
    dsimp only [toEager, toEagerZ]
    refine Early.ite _ (fun _ => ?_) fun _ => Early.pure rfl (fun _ => by with_reducible rfl)
    refine Early.bind (early_run _ st) ?_
    rintro ⟨⟨out, rs⟩, st⟩
    dsimp only [toEager, toEagerZ]
    exact Early.pure rfl (fun _ => by with_reducible rfl)

theorem early_step (x : FCall W F M) (z : RState F M) (st : RandState F M) :
    Early st.seeds (engineWith c (Ops.ofHook (hookLazy W c a s piece Fpr key κ) A c pc) x (z, st))
      (fun Θ => engineWith c (Ops.ofHook (Hook.eager c Fpr key Θ W a s piece κ) A c pc) x (z, st.eager))
      (·.2.2.seeds) toEagerZ := by
  rcases x with y | x
  · unfold engineWith Ops.ofHook
    dsimp only
    refine Early.bind (early_ora y st) ?_
    rintro ⟨r, st⟩
    dsimp only [toEager, toEagerZ]
    refine Early.pure rfl (fun _ => ?_)
    rcases y with y | y
    · rfl
    · cases y <;> rfl
  cases x with
  | start plan =>
    simp only [engineWith]
    exact Early.ite _ (fun _ => Early.bind (Early.still _) fun _ => Early.pure rfl (fun _ => rfl)) fun _ => Early.pure rfl (fun _ => rfl)
  | join plan n₁ =>
    simp only [engineWith]
    refine Early.ite _ (fun _ => Early.bind (Early.still _) fun n => ?_) fun _ => Early.pure rfl (fun _ => rfl)
    refine Early.bind (early_ora (c := c) (a := a) (s := s) (piece := piece) (Fpr := Fpr) (key := key) (κ := κ)
      (.inr (.sid _)) st) ?_
    rintro ⟨sd, st⟩
    dsimp only [toEager, toEagerZ]
    refine Early.bind (early_seedsZ (a := a) (s := s) (piece := piece) (Fpr := Fpr) (key := key) (κ := κ) _ sd _ st) ?_
    rintro ⟨seed, z, st⟩
    dsimp only [toEager, toEagerZ]
    exact Early.pure rfl (fun _ => rfl)
  | adopt i n₂ =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · exact Early.pure rfl (fun _ => rfl)
    refine Early.ite _ (fun _ => ?_) fun _ => Early.pure rfl (fun _ => rfl)
    refine Early.bind (early_ora (c := c) (a := a) (s := s) (piece := piece) (Fpr := Fpr) (key := key) (κ := κ)
      (.inr (.sid _)) st) ?_
    rintro ⟨sd, st⟩
    dsimp only [toEager, toEagerZ]
    refine Early.bind (early_seedsZ (a := a) (s := s) (piece := piece) (Fpr := Fpr) (key := key) (κ := κ) _ sd _ st) ?_
    rintro ⟨seed, z, st⟩
    dsimp only [toEager, toEagerZ]
    exact Early.pure rfl (fun _ => rfl)
  | deal rq t₁ t₂ =>
    unfold engineWith Ops.ofHook
    dsimp only
    refine Early.ite _ (fun _ => ?_) fun _ => Early.pure rfl (fun _ => rfl)
    refine Early.bind (early_ora (c := c) (a := a) (s := s) (piece := piece) (Fpr := Fpr) (key := key) (κ := κ)
      (.inr (.sid _)) st) ?_
    rintro ⟨sd, st⟩
    dsimp only [toEager, toEagerZ]
    refine Early.bind (early_seedsZ (a := a) (s := s) (piece := piece) (Fpr := Fpr) (key := key) (κ := κ) _ sd _ st) ?_
    rintro ⟨seed, z, st⟩
    dsimp only [toEager, toEagerZ]
    refine Early.ite _ (fun _ => ?_) fun _ => Early.pure rfl (fun _ => rfl)
    refine Early.bind (early_run _ st) ?_
    rintro ⟨out, st⟩
    dsimp only [toEager, toEagerZ]
    exact Early.pure rfl (fun _ => rfl)
  | part i x mac =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · exact Early.pure rfl (fun _ => rfl)
    dsimp only
    rcases r.request with _ | rq <;> rcases r.sid with _ | sd <;> try exact Early.pure rfl (fun _ => rfl)
    exact Early.ite _ (fun _ => early_part A pc i r rq sd x mac z st) fun _ => Early.pure rfl (fun _ => rfl)
  | body i b =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · exact Early.pure rfl (fun _ => rfl)
    dsimp only
    rcases r.request with _ | rq
    · exact Early.pure rfl (fun _ => rfl)
    exact Early.ite _ (fun _ => early_take A pc i r b z st) fun _ => Early.pure rfl (fun _ => rfl)
  | relay i =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · exact Early.pure rfl (fun _ => rfl)
    dsimp only
    rcases r.request with _ | rq <;> rcases r.sid with _ | sd <;> try exact Early.pure rfl (fun _ => rfl)
    refine Early.ite _ (fun _ => Early.pure rfl (fun _ => rfl)) fun _ => ?_
    rcases z.runs.find? _ with _ | r'
    · exact Early.pure rfl (fun _ => rfl)
    dsimp only
    rcases r'.st.mine[r.st.theirs.length]? with _ | b
    · exact Early.pure rfl (fun _ => rfl)
    exact Early.ite _ (fun _ => early_take A pc i r b z st) fun _ => Early.pure rfl (fun _ => rfl)
  | sign x =>
    cases x <;> simp only [engineWith] <;> first
      | exact Early.pure rfl (fun _ => rfl)
      | exact Early.map (early_sign (c := c) (a := a) (s := s) (piece := piece) (Fpr := Fpr) (key := key) (κ := κ) _ st) (fun _ => rfl) fun _ => rfl
  | spoil i =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · exact Early.pure rfl (fun _ => rfl)
    exact Early.ite _ (fun _ => Early.pure rfl (fun _ => rfl)) fun _ => Early.pure rfl (fun _ => rfl)
  | view i => exact Early.pure rfl (fun _ => rfl)
  | onlineKey i =>
    simp only [engineWith]
    rcases z.runs[i]? with _ | r
    · exact Early.pure rfl (fun _ => rfl)
    dsimp only
    rcases r.request with _ | rq <;> rcases r.sid with _ | sd <;> try exact Early.pure rfl (fun _ => rfl)
    refine Early.bind (early_seedsZ rq sd z st) ?_
    rintro ⟨seed, z, st⟩
    dsimp only [toEager, toEagerZ]
    exact Early.pure rfl (fun _ => rfl)
end Lazy

/-- Steps that agree in the mean over a table that completes the state give runs that agree. -/
theorem mean_lawWith_fill {Q σ σ' ι α : Type} {R : Q → Type} (l : PMF ι) (h : ι → (x : Q) → σ' → PMF (R x × σ'))
    (h' : (x : Q) → σ → PMF (R x × σ)) (fl : σ → ι → ι) (abs : σ → σ')
    (hs : ∀ x u (Φ : R x × σ' → ι → ℝ≥0∞), (mean l fun Θ => mean (h (fl u Θ) x (abs u)) fun r => Φ r (fl u Θ)) =
      mean (h' x u) fun r => mean l fun Θ => Φ (r.1, abs r.2) (fl r.2 Θ))
    (p : Prog Q R α) (u : σ) (f : α × σ' → ℝ≥0∞) :
    (mean l fun Θ => mean (lawWith (h (fl u Θ)) p (abs u)) f) = mean (lawWith h' p u) fun r => f (r.1, abs r.2) := by
  induction p generalizing u with
  | ret a => simp [lawWith]
  | draw d k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun b => ih b u)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rw [hs x u fun r Θ => mean (lawWith (h Θ) (k r.1) r.2) f]
    exact congrArg _ (funext fun r => ih r.1 r.2)

theorem eagerAgree : EagerAgree := by
  intro _ H E F M Fpr c a s named keys pc κ α p f _
  rw [mean_const]
  have := mean_lawWith_fill (unif (SeedTable F M)) (hostEager H E Fpr c a s named keys pc κ)
    (hostKernel H E Fpr c a s named keys pc (framed c a.2 (truePiece c s named) (EW H E) κ))
    (fun u Θ => fill u.1.2.seeds Θ) (fun u => ((u.1.1, u.1.2.eager), u.2)) (fun x u Φ => by
      simp only [hostEager, hostKernel, under, mean_map]
      exact early_step a.2 pc x u.1.1 u.1.2 _ (oracles H E) u.2 fun b Θ t => Φ (b.1, b.2, t) Θ)
    p startRandom (fun r => f (r.1, seenEager r.2))
  have e₁ (Θ : SeedTable F M) : fill (startRandom (F := F) (M := M)).1.2.seeds Θ = Θ := rfl
  have e₂ : (((startRandom (F := F) (M := M)).1.1, (startRandom (F := F) (M := M)).1.2.eager),
      (startRandom (F := F) (M := M)).2) = startEager := by
    simp [startRandom, startEager, RandState.eager, RandState.init, EagerState.init]
  simp only [e₁, e₂] at this
  exact this.symm
end Nunatak.Engine
