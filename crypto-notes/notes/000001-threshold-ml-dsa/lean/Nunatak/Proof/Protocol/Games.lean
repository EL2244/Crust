import Nunatak.Proof.Protocol.Core
import Nunatak.Proof.Protocol.Couple.StepBase
/-! # From the core bound to the reduction of the games

Both games draw the seed, the matrix and the key, and run the forger's first stage; the rest of each game is a run of the
forger's second stage against the real parties or against the simulator above the online game. The core bound compares
these runs for each outcome of the first stage. -/
noncomputable section
namespace Nunatak.Protocol
variable [EarlyRule]
set_option linter.unusedSectionVars false
open Classical Finset Function Common
open scoped ENNReal

variable (H : Bytes → Out) (E : Rho → Mat)

/-- A program served by a host of this world has the law of the run under the host's laws. -/
theorem lawW_serve {Q σ α : Type} {R : Q → Type} (k : (x : Q) → σ → (PW H E).Prog (R x × σ)) (p : Prog Q R α)
    (s0 : σ) : lawW H E (p.serve k s0) = lawWith (fun x s => lawW H E (k x s)) p s0 := by
  induction p generalizing s0 with
  | ret a => exact lawW_pure H E _
  | draw q f ih =>
    show lawW H E (sample q >>= fun b => (f b).serve k s0) = q.bind fun b => lawWith _ (f b) s0
    rw [lawW_sample_bind]; exact congrArg _ (funext fun b => ih b s0)
  | ask x f ih =>
    show lawW H E (k x s0 >>= fun r => (f r.1).serve k r.2) = (lawW H E (k x s0)).bind fun r => lawWith _ (f r.1) r.2
    rw [lawW_bind]; exact congrArg _ (funext fun r => ih r.1 r.2)

/-- In this world a program makes no call, so a host serves it unchanged. -/
theorem serve_lift {σ α : Type} {R' : Nunatak.Ask → Type}
    (h : (x : (PW H E).Q ⊕ Nunatak.Ask) → σ → (PW H E).Prog (Two (PW H E).R R' x × σ)) (p : (PW H E).Prog α)
    (st : σ) : ((p.via fun y => call (R := Two (PW H E).R R') (Sum.inl y)).serve h st) = (fun a => (a, st)) <$> p := by
  induction p with
  | ret a => rfl
  | draw q f ih => exact congrArg (Prog.draw q) (funext fun b => ih b)
  | ask y f ih => exact Empty.elim y

theorem bind_true {α : Type} (p : PMF α) (f : α → PMF Prop) : (p.bind f) True = mean p fun a => f a True := by
  rw [← mean_ind_true, mean_bind]; simp only [mean_ind_true]

theorem lawW_test (pk : PK) (m : Bytes) (σ : Sig) (P : Prop) :
    lawW H E (do let b ← accepts (PW H E).hash 55 pk m σ; pure (b ∧ P)) True = ind (acceptsOf H E pk m σ ∧ P) := by
  rw [accepts_eq, pw_pure_bind, lawW_pure, ← mean_ind_true, mean_pure]

theorem lawW_test' (pk : PK) (m : Bytes) (σ : Sig) (P : Prop) :
    lawW H E (accepts (PW H E).hash 55 pk m σ >>= fun b => pure (b ∧ P)) True = ind (acceptsOf H E pk m σ ∧ P) :=
  lawW_test H E pk m σ P

/-- The online game's run, reshaped: the forger's first stage, then its second stage against the simulator above the
online game. -/
theorem online_shape {M : EtaMac} (c : Corruption) (B : Forger (PW H E) M) (a : Rho × Mat) (s : Pair) :
    Prog.serve (Nunatak.parties (fun y => call y) (PW H E).hash (PK.of a (image a.2 s)) (trueAnswer (PW H E) a.2 s))
      (do
        let y ← lift (PW H E) (B.first (a, image a.2 s))
        Prod.fst <$> Prog.serve (simulator (PW H E) c a (image a.2 s) y.1) (B.rest y.2)
          ⟨⟨[], [], [], []⟩, fun _ => none, fun _ => none, 0⟩)
      Nunatak.State.empty =
    B.first (a, image a.2 s) >>= fun y => (fun r => (r.1, r.2.2)) <$>
      (B.rest y.2).serve (fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$>
        (simulator (PW H E) c a (image a.2 s) y.1 x u.1).serve (onlineHost H E a s (trueAnswer (PW H E) a.2 s)) u.2)
        (simStart, Nunatak.State.empty) := by
  rw [serve_seq, lift, serve_lift, LowerBounds.Exact.prog_bind_map]
  refine congrArg _ (funext fun y => ?_)
  rw [serve_map, serve_serve_pair, Functor.map_map]
  rfl

theorem real_run {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair) (strong : Bool) (named : Party → ModPair)
    (p : Prog ((PW H E).Q ⊕ Ask M) (Two (PW H E).R Ask.Reply) (Bytes × Sig)) :
    lawW H E (Prog.serve (parties (PW H E) c a s (piecesOf s c named)) p ⟨[], [], [], []⟩ >>= fun r =>
      accepts (PW H E).hash 55 (PK.of a (image a.2 s)) r.1.1 r.1.2 >>= fun b =>
        pure (b ∧ if strong = true then (r.1.1, some r.1.2) ∉ r.2.log else r.1.1 ∉ List.map Prod.fst r.2.log)) True =
    mean (lawWith (hostR H E c a s (piecesOf s c named)) p ⟨[], [], [], []⟩) (winR H E a s strong) := by
  rw [lawW_bind, bind_true, lawW_serve]
  refine congrArg _ (funext fun r => ?_)
  rw [lawW_test]; rfl

theorem online_run {M : EtaMac} (c : Corruption) (a : Rho × Mat) (s : Pair) (strong : Bool) (named : Party → ModPair)
    (p : Prog ((PW H E).Q ⊕ Ask M) (Two (PW H E).R Ask.Reply) (Bytes × Sig)) :
    lawW H E (((fun r => (r.1, r.2.2)) <$> p.serve (fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$>
        (simulator (PW H E) c a (image a.2 s) named x u.1).serve (onlineHost H E a s (trueAnswer (PW H E) a.2 s)) u.2)
        (simStart, Nunatak.State.empty)) >>= fun r =>
      accepts (PW H E).hash 55 (PK.of a (image a.2 s)) r.1.1 r.1.2 >>= fun b =>
        pure (b ∧ (if strong = true then (r.1.1, some r.1.2) ∉ r.2.log else r.1.1 ∉ List.map Prod.fst r.2.log) ∧
          r.2.stopped = false)) True =
    mean (lawWith (hostO H E c a s named) p (simStart, Nunatak.State.empty)) (winO H E a s strong) := by
  rw [lawW_bind, bind_true, lawW_map, mean_map, lawW_serve]
  refine congrArg _ (funext fun r => ?_)
  rw [lawW_test]; rfl

theorem forgery_ne_top (M : EtaMac) (N : ℕ) : (N : ℝ≥0∞) * (1 / (q : ℝ≥0∞) ^ 9 + M.blocks / Fintype.card M.F) ≠ ⊤ := by
  have hq : (q : ℝ≥0∞) ≠ 0 := by norm_num [q]
  have hF : (Fintype.card M.F : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  refine ENNReal.mul_ne_top (by simp) (ENNReal.add_ne_top.2 ⟨?_, ?_⟩)
  · exact ENNReal.div_ne_top (by simp) (pow_ne_zero _ hq)
  · exact ENNReal.div_ne_top (by simp) hF

theorem forgery_toReal (M : EtaMac) (N : ℕ) :
    ((N : ℝ≥0∞) * (1 / (q : ℝ≥0∞) ^ 9 + M.blocks / Fintype.card M.F)).toReal = N * M.forgery := by
  have hq : (q : ℝ≥0∞) ≠ 0 := by norm_num [q]
  have hF : (Fintype.card M.F : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  rw [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.div_ne_top (by simp) (pow_ne_zero _ hq))
    (ENNReal.div_ne_top (by simp) hF), ENNReal.toReal_div, ENNReal.toReal_div]
  simp [EtaMac.forgery]

omit [EarlyRule] in
/-- **The reduction of the protocol to the online game**, from the core bound. -/
theorem reduces_of_core (h : CoreBound) : Reduces := by
  intro _ H E M strong c N B hB
  dsimp only
  have key : lawW H E (game (PW H E) M strong c B) True ≤
      lawW H E (Nunatak.game (PW H E) strong (toOnline (PW H E) c B)) True +
        N * (1 / (q : ℝ≥0∞) ^ 9 + M.blocks / Fintype.card M.F) := by
    simp only [game, Nunatak.game, Nunatak.play, toOnline]
    rw [lawW_bind, lawW_bind, bind_true, bind_true, ← mean_add_const]
    refine mean_mono _ fun a _ => ?_
    rw [lawW_sample_bind, lawW_sample_bind, bind_true, bind_true, ← mean_add_const]
    refine mean_mono _ fun s _ => ?_
    rw [online_shape H E c B a s, LowerBounds.Exact.prog_bind_assoc, lawW_bind, lawW_bind, bind_true, bind_true,
      ← mean_add_const]
    refine mean_mono _ fun y _ => ?_
    refine le_trans (le_of_eq (real_run H E c a s strong y.1 (B.rest y.2))) (le_trans (h H E M c a s y.1 strong N
      (B.rest y.2) (hB y.2)) (le_of_eq ?_))
    rw [← online_run H E c a s strong y.1 (B.rest y.2)]
  calc (lawW H E (game (PW H E) M strong c B) True).toReal
      ≤ (lawW H E (Nunatak.game (PW H E) strong (toOnline (PW H E) c B)) True +
          N * (1 / (q : ℝ≥0∞) ^ 9 + M.blocks / Fintype.card M.F)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, forgery_ne_top M N⟩) key
    _ = _ := by rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (forgery_ne_top M N), forgery_toReal]; rfl
end Nunatak.Protocol
