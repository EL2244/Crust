import Nunatak.Statement.Strong
import Gyre.Online.Proof.Plan
import Common.Tools.Law
/-! # A run of the online game as a recursion over the forger's program

With fixed functions in place of the hash and of ExpandA, no program of the game makes a call. Each step of the parties
then has a distribution, and a run is the mean of a final value over `lawWith`, with the parties as a host whose state is the
game's `State`. -/
noncomputable section
namespace Nunatak
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- A forger once it has its key, in a world of fixed functions. -/
abbrev Run := Prog (Empty ⊕ Ask) (Two (fun _ : Empty => Unit) Ask.Reply) (Bytes × Sig)
/-- An answer that makes no calls. -/
abbrev Ans := Answer Empty fun _ => Unit
/-- The parties as a host whose answers are distributions. -/
def host (H : Bytes → Out) (pk : PK) (ans : Ans) (x : Empty ⊕ Ask) (st : State) :
    PMF (Two (fun _ : Empty => Unit) Ask.Reply x × State) :=
  law (parties (fun y => call y) (fixedHash H) pk ans x st)
/-- The stock verifier's verdict under a fixed hash. -/
def valid (H : Bytes → Out) (pk : PK) (o : Bytes × Sig) : ℝ≥0∞ := law (accepts (fixedHash H) 55 pk o.1 o.2) True
/-- The win of `play` at the end of a run, in the ordinary or the strong game. -/
def wins (H : Bytes → Out) (pk : PK) (strong : Bool) (o : Bytes × Sig) (st : State) : ℝ≥0∞ :=
  valid H pk o * ind ((if strong then (o.1, some o.2) ∉ st.log else o.1 ∉ st.log.map Prod.fst) ∧ st.stopped = false)
/-- The mean of `last` at the end of a run from the state `st`. -/
def val (H : Bytes → Out) (pk : PK) (ans : Ans) (last : Bytes × Sig → State → ℝ≥0∞) (p : Run) (st : State) : ℝ≥0∞ :=
  mean (lawWith (host H pk ans) p st) fun r => last r.1 r.2

section Laws
variable (H : Bytes → Out) (pk : PK) (ans : Ans)

/-- A served run followed by any last step is the mean over `lawWith` of that step. -/
theorem serve_law {β : Type} (fin : (Bytes × Sig) × State → Prog Empty (fun _ => Unit) β) (φ : β → ℝ≥0∞) (p : Run)
    (st : State) : mean (law ((p.serve (parties (fun y => call y) (fixedHash H) pk ans) st) >>= fin)) φ =
      mean (lawWith (host H pk ans) p st) fun r => mean (law (fin r)) φ := by
  induction p generalizing st with
  | ret o => simp only [Prog.serve, lawWith, mean_pure]; rfl
  | draw q k ih =>
    refine (congrArg (mean · φ) (Gyre.Online.law_draw q _)).trans ?_
    simp only [lawWith, mean_bind]
    exact congrArg _ (funext fun b => ih b st)
  | ask x k ih =>
    rcases x with y | x; · exact y.elim
    simp only [Prog.serve, bind_eq, Law.bind_assoc]
    rw [Gyre.Online.law_bind', mean_bind]
    simp only [lawWith, mean_bind]
    exact congrArg _ (funext fun r => ih r.1 r.2)

/-- The law of a served run, with the last state. -/
theorem serve_mean (φ : (Bytes × Sig) × State → ℝ≥0∞) (p : Run) (st : State) :
    mean (law (p.serve (parties (fun y => call y) (fixedHash H) pk ans) st)) φ =
      mean (lawWith (host H pk ans) p st) φ := by
  have := serve_law H pk ans (fun r => (pure r : Prog Empty (fun _ => Unit) _)) φ p st
  simp only [bind_pure, Gyre.Online.law_pure, mean_pure] at this
  exact this

theorem valid_le_one (o : Bytes × Sig) : valid H pk o ≤ 1 := PMF.coe_le_one _ _
theorem wins_le_one (strong : Bool) (o : Bytes × Sig) (st : State) : wins H pk strong o st ≤ 1 :=
  mul_le_one' (valid_le_one H pk o) (ind_le_one _)
theorem val_le_one {last : Bytes × Sig → State → ℝ≥0∞} (h : ∀ o st, last o st ≤ 1) (p : Run) (st : State) :
    val H pk ans last p st ≤ 1 := mean_le_one _ fun r => h r.1 r.2
end Laws

/-- The game `play` is the recursion `val` with the win at the end. -/
theorem play_eq (H : Bytes → Out) (expandA : Rho → Mat) (strong : Bool) (B : Forger (.plain H expandA))
    (a : Rho × Mat) (s : Pair) (ans : Ans) :
    law (play (.plain H expandA) strong B a s ans) True =
      val H (PK.of a (image a.2 s)) ans (wins H (PK.of a (image a.2 s)) strong) (B (a, image a.2 s)) State.empty := by
  rw [← mean_ind_true]
  refine (serve_law H (PK.of a (image a.2 s)) ans _ ind (B (a, image a.2 s)) State.empty).trans ?_
  unfold val
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨m, σ⟩, st⟩ := r
  refine (congrArg (mean · ind) (Gyre.Online.law_bind' (accepts (fixedHash H) 55 (PK.of a (image a.2 s)) m σ) _)).trans ?_
  rw [mean_bind, wins, valid, ← mean_ind_true, ← mean_mul_const]
  exact congrArg _ (funext fun b => by
    rw [← ind_and]; exact (congrArg (mean · ind) (Gyre.Online.law_ret _)).trans (mean_pure _ _))

/-- The law of `runOf` followed by a last step, as a mean over `lawWith`. -/
theorem runOf_law (H : Bytes → Out) (expandA : Rho → Mat) (B : Forger (.plain H expandA)) (a : Rho × Mat) (s : Pair)
    (ans : Ans) {β : Type} (fin : (Bytes × Sig) × State → Prog Empty (fun _ => Unit) β) (φ : β → ℝ≥0∞) :
    mean (law (runOf (.plain H expandA) B a s ans >>= fin)) φ =
      mean (lawWith (host H (PK.of a (image a.2 s)) ans) (B (a, image a.2 s)) State.empty) fun r => mean (law (fin r)) φ :=
  serve_law H _ ans fin φ _ _

/-! ## One step of the parties -/

/-- The state after an attempt on nonce `n`, whose record is `r`, on `msg`, with the answer `res`. -/
def State.afterAttempt (s : State) (n : ℕ) (r : NonceRec) (msg : Bytes)
    (res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool) : State :=
  { s with
    nonces := s.nonces.set n { r with X := res.1, last := some s.attempts.length },
    attempts := s.attempts ++ [⟨n, msg, res.1, res.2.1, res.2.2.1.1.1, res.2.2.1.1.2, res.2.2.1.2, res.2.2.2⟩],
    log := (msg, none) :: s.log }
/-- The reply to an attempt whose answer is `res`: `w₁` and `ψ'`. -/
def replyOf (res : (Piece → NoncePiece) × (Piece → AttemptPiece) × (Shown × Option Sig) × Bool) :
    Vec 6 (ZMod 16) × Vec 6 Fq := (res.2.2.1.1.1.1, res.2.2.1.1.1.2.1)
/-- An opening, which draws nothing. -/
def State.reveal (s : State) (a : ℕ) : Option (Vec 5 Fq × Option Rel) × State :=
  match s.attempts[a]? with
  | some t =>
    match s.nonces[t.nonce]? with
    | some r => if r.spent = false ∧ r.last = some a then
        (some (t.view.2.2, t.rel), { s with
          nonces := s.nonces.set t.nonce { r with spent := true },
          log := (if t.rel.isSome then [(t.msg, t.sig)] else []) ++ s.log,
          stopped := s.stopped || t.stops })
      else (none, s)
    | none => (none, s)
  | none => (none, s)

section Steps
variable (H : Bytes → Out) (pk : PK) (ans : Ans)

theorem host_nonce (J : Piece) (X : Piece → NoncePiece) (s : State) :
    host H pk ans (.inr (.nonce J X)) s = (unif NoncePiece).map fun x =>
      (gOf (update X J x), { s with nonces := s.nonces ++ [⟨J, update X J x, false, none⟩] }) := by
  simp only [host, parties]
  rw [Gyre.Online.law_bind, Gyre.Online.law_sample]
  simp only [Gyre.Online.law_pure]
  rfl

theorem host_attempt (n : ℕ) (P : Piece → AttemptPiece) (msg : Bytes) (s : State) :
    host H pk ans (.inr (.attempt n P msg)) s = match s.nonces[n]? with
      | some r => if r.spent then PMF.pure (none, s) else
          (law (ans s.attempts.length r.J r.X r.last P msg (Gyre.Online.muOf H pk msg))).map fun res =>
            (some (replyOf res), s.afterAttempt n r msg res)
      | none => PMF.pure (none, s) := by
  simp only [host, parties]
  rcases s.nonces[n]? with _ | r
  · exact Gyre.Online.law_pure _
  · dsimp only
    split_ifs
    · exact Gyre.Online.law_pure _
    · rw [show digest (fixedHash H) pk msg = pure (Gyre.Online.muOf H pk msg) from rfl, pure_bind,
        Gyre.Online.law_bind]
      refine ext_mean fun g => ?_
      rw [mean_bind, mean_map]
      refine congrArg _ (funext fun res => ?_)
      rw [Gyre.Online.law_pure, mean_pure]
      rfl

theorem host_reveal (a : ℕ) (s : State) : host H pk ans (.inr (.reveal a)) s = PMF.pure (s.reveal a) := by
  simp only [host, parties, State.reveal]
  rcases s.attempts[a]? with _ | t
  · exact Gyre.Online.law_pure _
  · dsimp only
    rcases s.nonces[t.nonce]? with _ | r
    · exact Gyre.Online.law_pure _
    · dsimp only
      split_ifs <;> exact Gyre.Online.law_pure _
end Steps
end Nunatak
