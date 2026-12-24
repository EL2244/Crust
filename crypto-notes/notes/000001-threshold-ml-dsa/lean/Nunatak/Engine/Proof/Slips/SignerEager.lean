import Nunatak.Engine.Proof.Slips.SignerFree
import Nunatak.Engine.Proof.Slips.SignerTools
import Nunatak.Engine.Proof.Bound.Game
/-! # The hidden seeds and the weights drawn at the start

With a corrupt party, the hidden seeds are those of one pair key, one for each name. The names, the seeds, the field and the
weights are finite types. So the seeds that the engine draws as it reads them, and the answers of the weights oracle, have the
law of two tables drawn uniformly before the run. -/
noncomputable section
namespace Nunatak.Engine.Slips.Signer
open Classical Function Common Nunatak.Protocol Nunatak.Engine Nunatak.Engine.Bound
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-- A table of hidden seeds, by name. -/
abbrev Seeds (F : Field₂) (M : EtaMac) := Sid → Seed F M
/-- A table of weights, by the seed of the weights. -/
abbrev Wts (F : Field₂) := F.E → Weights F
instance (F : Field₂) (M : EtaMac) : Fintype (Seeds F M) := Fintype.ofFinite _
instance (F : Field₂) : Fintype (Wts F) := Fintype.ofFinite _
variable {F : Field₂} {M : EtaMac}

theorem hidden_iff (c : Corruption) (hc : c.active = true) (p : Party) : hiddenKey c p ↔ p = c.party :=
  ⟨fun h => h hc, fun h _ => h⟩
section Hook
variable (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (key : Party → PairKey)
/-- The seed of the key that each party lacks, by name: the table's entry for the hidden key, else the PRF under the named key. -/
def viewOf (Θ : Seeds F M) : Party → Sid → Seed F M := fun p sd => if hiddenKey c p then Θ sd else Fpr (key p) sd
/-- The note of a read of a seed: at the first read of a hidden seed at its own name, its keys join the hidden keys. -/
def note (p : Party) (o : Option Request) (sd : Sid) (v : Seed F M) (st : RandState F M) : RandState F M :=
  if hiddenKey c p then
    match o with
    | some rq => if (p, sd) ∈ st.readSeeds then st else
        { st with readSeeds := st.readSeeds ++ [(p, sd)], hiddenKeys := st.hiddenKeys ++ keysOf (pieceLackedBy rq.plan.roles p) v }
    | none => st
  else st
/-- An oracle call, with the weights read from a table. -/
def oraW (W : World) (Wt : Wts F) : (y : W.Q ⊕ Call F M) → HostProg (F := F) (M := M) W (Two W.R (Call.Reply F M) y)
  | .inr (.weights x) => pure (Wt x)
  | y => call y
/-- The hook with the seeds `v` and the weights `Wt` fixed. -/
def eagerHook [EarlyRule] (W : World) (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (v : Party → Sid → Seed F M)
    (Wt : Wts F) : Hook F M W (W.Q ⊕ Call F M) (Two W.R (Call.Reply F M)) (RandState F M) where
  ora y st := (·, st) <$> oraW W Wt y
  hiddenKeys st := st.hiddenKeys
  src p o sd st := pure (v p sd, note c p o sd (v p sd) st)
  sign x st := (fun r => (r.1, { st with proto := r.2 })) <$>
    (Protocol.parties W c a s piece (.inr x) st.proto).via fun y => call (Sum.inl y)
  settle seedP rq sd z st := pure (let r := records c a piece seedP rq sd z st.proto; ({ st with proto := r.1 }, r.2))
end Hook

section Defer
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (Fpr : PairKey → Sid → Seed F M) (a : Rho × Mat)
  (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey)
/-- One step of the engine over fixed tables of seeds and weights, with the other oracles drawn as they are read. -/
def eagerHost (Θ : Seeds F M) (Wt : Wts F) : (x : FAsk F M (Wp H E)) → RunSt F M →
    PMF (Two (Two (Wp H E).R (Call.Reply F M)) (RAsk.Reply F M) x × RunSt F M) :=
  under (rhW H E) (engine (eagerHook c (Wp H E) a s piece (viewOf c Fpr keys Θ) Wt) a.2 c piece)

/-- The hook's state and the table without the seeds and the weights drawn so far. -/
def bare (u : RandState F M × Tab (Call.Reply F M)) : RandState F M × Tab (Call.Reply F M) :=
  ({ u.1 with seeds := fun _ => none }, fun y => if ∃ x, y = .weights x then none else u.2 y)
/-- The seeds drawn so far, over a table. -/
def overSeeds (st : RandState F M) (Θ : Seeds F M) : Seeds F M := fun k => (st.seeds (c.party, k)).getD (Θ k)
/-- The weights drawn so far, over a table. -/
def overWts (T : Tab (Call.Reply F M)) (Wt : Wts F) : Wts F := fun x => (T (.weights x)).getD (Wt x)

omit [EarlyRule] in
theorem mean_under {Q Q' σ τ : Type} {R : Q → Type} {R' : Q' → Type} (g : (y : Q') → τ → PMF (R' y × τ))
    (k : (x : Q) → σ → Prog Q' R' (R x × σ)) (x : Q) (u : σ × τ) (φ : R x × σ × τ → ℝ≥0∞) :
    mean (under g k x u) φ = mean (lawWith g (k x u.1) u.2) fun r => φ (r.1.1, r.1.2, r.2) := mean_map _ _ _
omit [EarlyRule] in
theorem rhW_inr (y : Call F M) (T : Tab (Call.Reply F M)) : rhW H E (.inr y) T = ro (ν F M) y T := rfl

omit [EarlyRule] in
/-- A call of an oracle other than the weights, on the table with and without the weights. -/
theorem ro_bare (y : Call F M) (hy : ∀ x, y ≠ .weights x) (st : RandState F M) (T : Tab (Call.Reply F M))
    (G : Call.Reply F M y → Wts F → Tab (Call.Reply F M) → ℝ≥0∞) (Wt : Wts F) :
    mean (ro (ν F M) y T) (fun r => G r.1 (overWts r.2 Wt) (bare (st, r.2)).2) =
      mean (ro (ν F M) y (bare (st, T)).2) fun r => G r.1 (overWts T Wt) r.2 := by
  have hy' : ¬ ∃ x, y = .weights x := fun ⟨x, e⟩ => hy x e
  have e : (bare (st, T)).2 y = T y := if_neg hy'
  rcases h : T y with _ | v
  · rw [ro_none _ h, ro_none _ (e.trans h), mean_map, mean_map]
    refine congrArg _ (funext fun v => ?_)
    congr 1
    · funext x; simp only [overWts, update_of_ne (hy x).symm]
    · funext y'
      by_cases e' : y' = y
      · subst e'; simp only [bare, if_neg hy', update_self]
      · simp only [bare, update_of_ne e']
  · rw [ro_some _ h, ro_some _ (e.trans h), mean_pure, mean_pure]

theorem src_some {p : Party} (hp : hiddenKey c p) (o : Option Request) (sd : Sid) (st : RandState F M) {v : Seed F M}
    (h : st.seeds (p, sd) = some v) :
    (Hook.random (Wp H E) c a s piece Fpr keys).src p o sd st = pure (v, note c p o sd v st) := by
  cases o <;> simp only [Hook.random, if_pos hp, h, pure_bind, note]
theorem src_none {p : Party} (hp : hiddenKey c p) (o : Option Request) (sd : Sid) (st : RandState F M)
    (h : st.seeds (p, sd) = none) :
    (Hook.random (Wp H E) c a s piece Fpr keys).src p o sd st = sample (unif (Seed F M)) >>= fun v =>
      pure (v, note c p o sd v { st with seeds := update st.seeds (p, sd) (some v) }) := by
  cases o <;> simp only [Hook.random, if_pos hp, h, bind_map_left, note]

/-- One operation: drawn as read, then the tables; or the tables, then the operation over them. -/
theorem op_eager (hc : c.active = true) (o : Op (Wp H E) F M) (u : RandState F M × Tab (Call.Reply F M))
    (G : o.Ans → Seeds F M → Wts F → RandState F M × Tab (Call.Reply F M) → ℝ≥0∞) :
    mean (under (rhW H E) (opsOf (Hook.random (Wp H E) c a s piece Fpr keys)) o u) (fun r =>
      mean (unif (Seeds F M)) fun Θ => mean (unif (Wts F)) fun Wt => G r.1 (overSeeds c r.2.1 Θ) (overWts r.2.2 Wt) (bare r.2)) =
    mean (unif (Seeds F M)) fun Θ => mean (unif (Wts F)) fun Wt =>
      mean (under (rhW H E) (opsOf (eagerHook c (Wp H E) a s piece (viewOf c Fpr keys (overSeeds c u.1 Θ)) (overWts u.2 Wt))) o
        (bare u)) fun r => G r.1 (overSeeds c u.1 Θ) (overWts u.2 Wt) r.2 := by
  obtain ⟨st, T⟩ := u
  simp only [mean_under, opsOf, mean_lawWith_map, keyed]
  cases o with
  | ora y =>
    rcases y with e | y
    · exact e.elim
    by_cases hy : ∃ x, y = .weights x
    · obtain ⟨x, rfl⟩ := hy
      show mean (lawWith _ ((·, st) <$> call _) T) _ = mean _ fun Θ => mean _ fun Wt => mean (lawWith _ (pure _) _) _
      rw [mean_lawWith_map, lawWith_call, rhW_inr]
      simp only [mean_lawWith_pure]
      rcases h : T (.weights x) with _ | v
      · rw [ro_none _ h, mean_map, mean_comm]
        refine congrArg _ (funext fun Θ => ?_)
        rw [mean_update x]
        have eν : ν F M (.weights x) = unif (Weights F) := rfl
        rw [eν]
        refine congrArg _ (funext fun v => congrArg _ (funext fun Wt => ?_))
        have e₁ : overWts (update T (.weights x) (some v)) Wt = overWts T (update Wt x v) := by
          funext x'
          by_cases e : x' = x
          · subst e; simp [overWts, h]
          · have : Call.weights (M := M) x' ≠ .weights x := fun e' => e (by injection e')
            simp [overWts, update_of_ne this, update_of_ne e]
        have e₂ : bare (st, update T (.weights x) (some v)) = bare (st, T) := by
          refine Prod.ext rfl (funext fun y' => ?_)
          by_cases e : y' = .weights x
          · subst e; simp only [bare, exists_apply_eq_apply', if_true]
          · simp only [bare, update_of_ne e]
        have e₃ : overWts T (update Wt x v) x = v := by simp [overWts, h]
        show G (v, _) _ (overWts (update T _ _) Wt) (bare (st, update T _ _)) = G (overWts T (update Wt x v) x, _) _ _ _
        rw [e₁, e₂, e₃]; rfl
      · rw [ro_some _ h, mean_pure]
        refine congrArg _ (funext fun Θ => congrArg _ (funext fun Wt => ?_))
        have e₃ : overWts T Wt x = v := by simp [overWts, h]
        show G (v, _) _ _ _ = G (overWts T Wt x, _) _ _ _
        rw [e₃]; rfl
    · have hy' : ∀ x, y ≠ .weights x := fun x e => hy ⟨x, e⟩
      have eo : ∀ Wt : Wts F, oraW (Wp H E) Wt (.inr y) = call (Sum.inr y) := fun Wt => by
        cases y <;> first | rfl | exact absurd rfl (hy' _)
      show mean (lawWith _ ((·, st) <$> call _) T) _ = mean _ fun Θ => mean _ fun Wt =>
        mean (lawWith _ ((·, (bare (st, T)).1) <$> oraW _ _ _) _) _
      simp only [eo, mean_lawWith_map, lawWith_call, rhW_inr]
      rw [mean_comm]
      refine congrArg _ (funext fun Θ => ?_)
      rw [mean_comm]
      refine congrArg _ (funext fun Wt => ?_)
      exact ro_bare y hy' st T (fun r W' T' => G (r, st.hiddenKeys) (overSeeds c st Θ) W' ((bare (st, T)).1, T')) Wt
  | src p o sd =>
    show mean (lawWith _ (Hook.src _ _ _ _ _) T) _ = mean _ fun Θ => mean _ fun Wt => mean (lawWith _ (pure _) _) _
    simp only [mean_lawWith_pure]
    by_cases hp : hiddenKey c p
    · obtain rfl := (hidden_iff c hc p).1 hp
      have nb : ∀ (v : Seed F M) (st' : RandState F M), (bare (note c c.party o sd v st', T)).1 =
          note c c.party o sd v (bare (st', T)).1 ∧ (note c c.party o sd v st').seeds = st'.seeds := fun v st' => by
        cases o <;> simp only [note, if_pos hp, bare, and_self]
        split_ifs <;> exact ⟨rfl, rfl⟩
      rcases h : st.seeds (c.party, sd) with _ | v
      · rw [src_none H E c Fpr a s piece keys hp o sd st h, mean_lawWith_sample_seq, mean_update sd]
        refine congrArg _ (funext fun v => ?_)
        rw [mean_lawWith_pure]
        refine congrArg (mean _) (funext fun Θ => congrArg (mean _) (funext fun Wt => ?_))
        have e₁ : overSeeds c (note c c.party o sd v { st with seeds := update st.seeds (c.party, sd) (some v) }) Θ =
            overSeeds c st (update Θ sd v) := by
          funext k
          unfold overSeeds
          rw [(nb _ _).2]
          by_cases e : k = sd
          · subst e; simp [h]
          · have : (c.party, k) ≠ (c.party, sd) := fun e' => e (by injection e')
            simp [update_of_ne this, update_of_ne e]
        have e₃ : viewOf c Fpr keys (overSeeds c st (update Θ sd v)) c.party sd = v := by simp [viewOf, hp, overSeeds, h]
        have e₄ := (nb v { st with seeds := update st.seeds (c.party, sd) (some v) }).1
        simp only [e₁, e₃]
        congr 1
        · have e₅ := congrArg RandState.hiddenKeys e₄
          exact Prod.ext rfl e₅
        · exact Prod.ext e₄ rfl
      · rw [src_some H E c Fpr a s piece keys hp o sd st h, mean_lawWith_pure]
        refine congrArg (mean _) (funext fun Θ => congrArg (mean _) (funext fun Wt => ?_))
        have e₁ : overSeeds c (note c c.party o sd v st) Θ = overSeeds c st Θ := by
          funext k; unfold overSeeds; rw [(nb _ _).2]
        have e₃ : viewOf c Fpr keys (overSeeds c st Θ) c.party sd = v := by simp [viewOf, hp, overSeeds, h]
        have e₄ := (nb v st).1
        simp only [e₁, e₃]
        congr 1
        · have e₅ := congrArg RandState.hiddenKeys e₄
          exact Prod.ext rfl e₅
        · exact Prod.ext e₄ rfl
    · simp only [Hook.random, viewOf, note, if_neg hp, mean_lawWith_pure]
      rfl
  | sign x =>
    show mean (lawWith _ (_ <$> Prog.via _ _) T) _ = mean _ fun Θ => mean _ fun Wt => mean (lawWith _ (_ <$> Prog.via _ _) _) _
    simp only [mean_lawWith_map, lawWith_via_plain, mean_map]
    rw [mean_comm]
    refine congrArg _ (funext fun Θ => ?_)
    rw [mean_comm]
    rfl
  | settle seed rq sd z => 
    show mean (lawWith _ (pure _) T) _ = mean _ fun Θ => mean _ fun Wt => mean (lawWith _ (pure _) _) _
    simp only [mean_lawWith_pure]
    rfl

theorem ops_eager (hc : c.active = true) {α : Type} (p : Prog (Op (Wp H E) F M) Op.Ans α)
    (u : RandState F M × Tab (Call.Reply F M)) (φ : α → ℝ≥0∞) :
    mean (lawWith (under (rhW H E) (opsOf (Hook.random (Wp H E) c a s piece Fpr keys))) p u) (fun r => φ r.1) =
    mean (unif (Seeds F M)) fun Θ => mean (unif (Wts F)) fun Wt =>
      mean (lawWith (under (rhW H E) (opsOf (eagerHook c (Wp H E) a s piece (viewOf c Fpr keys (overSeeds c u.1 Θ))
        (overWts u.2 Wt)))) p (bare u)) fun r => φ r.1 := by
  induction p generalizing u with
  | ret x => simp only [lawWith, mean_pure, mean_const]
  | draw l k ih =>
    simp only [lawWith, mean_bind, ih]
    rw [mean_comm]
    exact congrArg _ (funext fun Θ => mean_comm _ _ _)
  | ask o k ih =>
    simp only [lawWith, mean_bind, ih]
    exact op_eager H E c Fpr a s piece keys hc o u fun r Θ Wt u' =>
      mean (lawWith (under (rhW H E) (opsOf (eagerHook c (Wp H E) a s piece (viewOf c Fpr keys Θ) Wt))) (k r) u') fun r => φ r.1

omit [EarlyRule] in
/-- A run under the engine over a hook, as a run over the operations. -/
theorem mean_free {σ α : Type} (h : Hook F M (Wp H E) ((Wp H E).Q ⊕ Call F M) (Two (Wp H E).R (Call.Reply F M)) σ)
    (p : Prog (FAsk F M (Wp H E)) (Two (Two (Wp H E).R (Call.Reply F M)) (RAsk.Reply F M)) α) (z : RState F M) (st : σ)
    (T : Tab (Call.Reply F M)) (φ : RState F M → ℝ≥0∞) :
    mean (lawWith (under (rhW H E) (engine h a.2 c piece)) p ((z, st), T)) (fun r => φ r.2.1.1) =
      mean (lawWith (under (rhW H E) (opsOf h)) (p.serve (engine (freeHook _ F M) a.2 c piece) (z, h.hiddenKeys st)) (st, T))
        fun r => φ r.1.2.1 := by
  have e₁ := mean_lawWith_serve (rhW H E) (engine h a.2 c piece) p (z, st) T fun r => φ r.1.2.1
  have e₂ := mean_lawWith_serve (rhW H E) (opsOf h) (p.serve (engine (freeHook _ F M) a.2 c piece) (z, h.hiddenKeys st)) st T
    fun r => φ r.1.1.2.1
  rw [serve_free, mean_lawWith_map] at e₂
  exact e₁.symm.trans e₂

/-- **Seeds and weights drawn at the start.** With a corrupt party, an event of the engine's last state has the same chance
when the hidden seeds and the weights are drawn as they are read as when they are two uniform tables. -/
theorem mean_eager (hc : c.active = true) {α : Type}
    (p : Prog (FAsk F M (Wp H E)) (Two (Two (Wp H E).R (Call.Reply F M)) (RAsk.Reply F M)) α) (φ : RState F M → ℝ≥0∞) :
    mean (lawWith (engHost H E c Fpr a s piece keys) p runStart) (fun r => φ r.2.1.1) =
      mean (unif (Seeds F M)) fun Θ => mean (unif (Wts F)) fun Wt =>
        mean (lawWith (eagerHost H E c Fpr a s piece keys Θ Wt) p runStart) fun r => φ r.2.1.1 := by
  unfold engHost eagerHost runStart
  simp only [mean_free]
  refine (ops_eager H E c Fpr a s piece keys hc _ _ fun r : α × RState F M × List B32 => φ r.2.1).trans ?_
  have e : bare ((RandState.init : RandState F M), fun _ => none) = (RandState.init, fun _ => none) :=
    Prod.ext rfl (funext fun y => ite_self _)
  rw [e]
  rfl
end Defer
end Nunatak.Engine.Slips.Signer
