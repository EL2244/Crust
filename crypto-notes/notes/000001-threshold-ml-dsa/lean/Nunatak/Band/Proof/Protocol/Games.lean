import Nunatak.Band.Proof.Protocol.DeferA
import Nunatak.Band.Proof.Protocol.Answered
/-! # The games as runs

Both games draw the matrix and the key and run the forger's first stage; the rest of each game is a run of the forger's
second stage against the real parties, or against the simulator above the online game. -/
noncomputable section
namespace Nunatak.Band.Protocol
open Classical Finset Function Common
open Nunatak.Protocol (Party Roles Signer lackedBy roleOf pieceOf Corruption ModPair keyPieceAt Eta macKeys
  Challenge complete)
open LowerBounds.Exact (law)
open scoped BigOperators ENNReal

variable {M : Mac}

section Values
variable (H : Bytes → Out) (E : Rho → Mat)

/-- The value of a program of this world that draws nothing. -/
def valOf {α : Type} [Inhabited α] : (PW H E).Prog α → α
  | .ret a => a
  | _ => default

/-- Whether the stock verifier accepts. -/
def acceptsOf (pk : PK) (m : Bytes) (σ : Sig) : Prop := valOf H E (accepts (PW H E).hash 55 pk m σ)
theorem accepts_eq (pk : PK) (m : Bytes) (σ : Sig) : accepts (PW H E).hash 55 pk m σ = pure (acceptsOf H E pk m σ) :=
  rfl
theorem pw_pure_bind {α β : Type} (x : α) (f : α → (PW H E).Prog β) : (pure x >>= f) = f x := rfl
end Values

section Hosts
variable (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (a : Rho × Mat) (s : Pair)

/-- The online game's answers. -/
def onlineHost : (x : (PW H E).Q ⊕ Band.Ask) → Log → (PW H E).Prog (Two (PW H E).R (fun _ => Shown) x × Log)
  | .inl y, log => (·, log) <$> call y
  | .inr (n, m), log => do
    let r ← attempt (PW H E).hash a.2 s n (← digest (PW H E).hash (.of a (image a.2 s)) m)
    pure (r.1, (m, r.2) :: log)

/-- The simulator above the online game. -/
def hostO (named : Party → ModPair) (x : Empty ⊕ Ask M) (u : SimState M × Log) : PMF (PReply M x × SimState M × Log) :=
  law ((fun r => (r.1.1, r.1.2, r.2)) <$> (simulator (PW H E) c a (image a.2 s) named x u.1).serve
    (onlineHost H E a s) u.2)

/-- The simulator's first state. -/
def simStart : SimState M := ⟨⟨fun _ => none, [], []⟩, fun _ => none⟩

variable (strong : Bool)

/-- The forger wins against the real parties. -/
def winR (r : (Bytes × Sig) × State M) : ℝ≥0∞ :=
  ind (acceptsOf H E (.of a (image a.2 s)) r.1.1 r.1.2 ∧
    if strong then (r.1.1, some r.1.2) ∉ r.2.log else r.1.1 ∉ r.2.log.map Prod.fst)

/-- The forger wins against the simulator above the online game. -/
def winO (r : (Bytes × Sig) × SimState M × Log) : ℝ≥0∞ :=
  ind (acceptsOf H E (.of a (image a.2 s)) r.1.1 r.1.2 ∧
    if strong then (r.1.1, some r.1.2) ∉ r.2.2 else r.1.1 ∉ r.2.2.map Prod.fst)
end Hosts

/-! ## The runs -/

section Runs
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
theorem serve_lift {σ α : Type} {R' : Band.Ask → Type}
    (h : (x : (PW H E).Q ⊕ Band.Ask) → σ → (PW H E).Prog (Two (PW H E).R R' x × σ)) (p : (PW H E).Prog α)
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

/-- The pieces of the key, by the party that lacks them: the forger names two, and the third is the key less those. -/
def piecesOf (s : Pair) (c : Corruption) (named : Party → ModPair) : Party → ModPair :=
  update named c.party ((modq s.1, modq s.2) - ∑ p ∈ univ.erase c.party, named p)

/-- The online game's run, reshaped: the forger's first stage, then its second stage against the simulator above the
online game. -/
theorem online_shape (c : Corruption) (B : Forger (PW H E) M) (a : Rho × Mat) (s : Pair)
    (h : (x : (PW H E).Q ⊕ Band.Ask) → Log → (PW H E).Prog (Two (PW H E).R (fun _ => Shown) x × Log)) :
    Prog.serve h (do
        let y ← lift (PW H E) (B.first (a, image a.2 s))
        Prod.fst <$> Prog.serve (simulator (PW H E) c a (image a.2 s) y.1) (answered (B.rest y.2))
          { st := { table := fun _ => none, attempts := [], log := [] }, online := fun _ => none }) [] =
      B.first (a, image a.2 s) >>= fun y => (fun r => (r.1, r.2.2)) <$>
        (answered (B.rest y.2)).serve (fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$>
          (simulator (PW H E) c a (image a.2 s) y.1 x u.1).serve h u.2) (simStart, []) := by
  rw [serve_seq, lift, serve_lift, LowerBounds.Exact.prog_bind_map]
  refine congrArg _ (funext fun y => ?_)
  rw [serve_map, serve_serve_pair, Functor.map_map]
  rfl

theorem real_run (c : Corruption) (a : Rho × Mat) (s : Pair) (strong : Bool) (named : Party → ModPair)
    (p : Prog ((PW H E).Q ⊕ Ask M) (Two (PW H E).R Ask.Reply) (Bytes × Sig)) :
    lawW H E (Prog.serve (parties (PW H E) c a s (piecesOf s c named)) p ⟨fun _ => none, [], []⟩ >>= fun r =>
      accepts (PW H E).hash 55 (PK.of a (image a.2 s)) r.1.1 r.1.2 >>= fun b =>
        pure (b ∧ if strong = true then (r.1.1, some r.1.2) ∉ r.2.log else r.1.1 ∉ List.map Prod.fst r.2.log)) True =
    mean (lawWith (hostR H E c a s (piecesOf s c named)) p ⟨fun _ => none, [], []⟩) (winR H E a s strong) := by
  rw [lawW_bind, bind_true, lawW_serve]
  refine congrArg _ (funext fun r => ?_)
  rw [lawW_test]; rfl

theorem online_run (c : Corruption) (a : Rho × Mat) (s : Pair) (strong : Bool) (named : Party → ModPair)
    (p : Prog ((PW H E).Q ⊕ Ask M) (Two (PW H E).R Ask.Reply) (Bytes × Sig))
    (h : (x : (PW H E).Q ⊕ Band.Ask) → Log → (PW H E).Prog (Two (PW H E).R (fun _ => Shown) x × Log))
    (hh : ∀ x log, h x log = onlineHost H E a s x log) :
    lawW H E (((fun r => (r.1, r.2.2)) <$> p.serve (fun x u => (fun r => (r.1.1, r.1.2, r.2)) <$>
        (simulator (PW H E) c a (image a.2 s) named x u.1).serve h u.2) (simStart, [])) >>= fun r =>
      accepts (PW H E).hash 55 (PK.of a (image a.2 s)) r.1.1 r.1.2 >>= fun b =>
        pure (b ∧ if strong = true then (r.1.1, some r.1.2) ∉ r.2 else r.1.1 ∉ List.map Prod.fst r.2)) True =
    mean (lawWith (hostO H E c a s named) p (simStart, [])) (winO H E a s strong) := by
  obtain rfl : h = onlineHost H E a s := funext fun x => funext fun log => hh x log
  rw [lawW_bind, bind_true, lawW_map, mean_map, lawW_serve]
  refine congrArg _ (funext fun r => ?_)
  rw [lawW_test]; rfl

/-- **The core bound**: for each outcome of the first stage, the run against the real parties wins at most as often as
the run against the simulator above the online game, plus the loss. -/
def CoreBound : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (M : Mac) (c : Corruption) (a : Rho × Mat) (s : Pair),
  s ∈ Stock.key.support → ∀ (named : Party → ModPair) (strong : Bool) (N n : ℕ)
  (p : Prog (Empty ⊕ Ask M) (PReply M) (Bytes × Sig)),
  p.Calls (Sum.elim (fun _ => false) Ask.isRequest) N → p.Calls (Sum.elim (fun _ => false) Ask.isQuery) n →
  mean (lawWith (hostR H E c a s (piecesOf s c named)) p ⟨fun _ => none, [], []⟩) (winR H E a s strong) ≤
    mean (lawWith (hostO H E c a s named) p (simStart, [])) (winO H E a s strong) +
      (N * (M.blocks / Fintype.card M.F) + n / 2 ^ 384)

theorem loss_ne_top (M : Mac) (N n : ℕ) :
    ((N : ℝ≥0∞) * (M.blocks / Fintype.card M.F) + n / 2 ^ 384) ≠ ⊤ := by
  have hF : (Fintype.card M.F : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) hF), ?_⟩
  exact ENNReal.div_ne_top (by simp) (by simp)

theorem loss_toReal (M : Mac) (N n : ℕ) :
    ((N : ℝ≥0∞) * (M.blocks / Fintype.card M.F) + n / 2 ^ 384).toReal = M.loss N n := by
  have hF : (Fintype.card M.F : ℝ≥0∞) ≠ 0 := by simp [Fintype.card_ne_zero]
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by simp) (ENNReal.div_ne_top (by simp) hF))
    (ENNReal.div_ne_top (by simp) (by simp)), ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_div]
  simp [Mac.loss]

/-- **The reduction of the protocol to the online game**, from the core bound. -/
theorem reduces_of_core (h : CoreBound) : Reduces := by
  intro H E M strong c N n B hB
  dsimp only
  have key : lawW H E (game (PW H E) M strong c B) True ≤
      lawW H E (Band.game (PW H E) strong (toOnline (PW H E) c B)) True +
        (N * (M.blocks / Fintype.card M.F) + n / 2 ^ 384) := by
    simp only [game, Band.game, toOnline]
    rw [lawW_bind, lawW_bind, bind_true, bind_true, ← mean_add_const]
    refine mean_mono _ fun a _ => ?_
    rw [lawW_sample_bind, lawW_sample_bind, bind_true, bind_true, ← mean_add_const]
    refine mean_mono _ fun s hs => ?_
    rw [online_shape H E c B a s, LowerBounds.Exact.prog_bind_assoc, lawW_bind, lawW_bind, bind_true, bind_true,
      ← mean_add_const]
    refine mean_mono _ fun y _ => ?_
    refine le_trans (le_of_eq ?_) (le_trans (le_of_eq (real_run H E c a s strong y.1 (answered (B.rest y.2))))
      (le_trans (h H E M c a s hs y.1 strong N n (answered (B.rest y.2)) (answered_calls (hB y.2).1)
        (answered_calls (hB y.2).2)) (le_of_eq ?_)))
    · rw [real_answered H E c a s (piecesOf s c y.1), bind_map_left]
      rfl
    congr 1
    exact (online_run H E c a s strong y.1 (answered (B.rest y.2)) _
      (fun x log => by rcases x with y | ⟨n, m⟩ <;> rfl)).symm
  calc (lawW H E (game (PW H E) M strong c B) True).toReal
      ≤ (lawW H E (Band.game (PW H E) strong (toOnline (PW H E) c B)) True +
          (N * (M.blocks / Fintype.card M.F) + n / 2 ^ 384)).toReal :=
        ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨PMF.apply_ne_top _ _, loss_ne_top M N n⟩) key
    _ = _ := by rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) (loss_ne_top M N n), loss_toReal]; rfl
end Runs
end Nunatak.Band.Protocol
