import Wrapped.Statement
import Nunatak.Proof.Mask.Defer
import Common.Tools.Law
/-! # A run of the abstract game as a recursion, and the hybrid over its attempts

With fixed functions in place of the hash and of ExpandA, each step of the parties has a distribution, and a run is the
mean of a final value over `lawWith`. A run reads only the answers to attempts still to come (`val_later`); the ordinary win
never reads a signature (`val_erase`), so after an attempt the rest of the run reads only what the attempt shows and whether
opening it stops the run; an inequality between four answers to one attempt then carries over to the whole run (`hop`); and
a value that only one attempt reads may be drawn at that attempt (`mix`). -/
noncomputable section
namespace Wrapped
open Classical Finset Function Common
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- The stock verifier's verdict under a fixed hash. -/
def valid (H : Bytes → Out) (pk : PK) (o : Bytes × Sig) : ℝ≥0∞ := law (accepts (fixedHash H) 55 pk o.1 o.2) True

namespace Prep
variable (P : Prep)

/-- A forger once it has its key, in a world of fixed functions. -/
abbrev Run := Prog (Empty ⊕ P.Ask) (Two (fun _ : Empty => Unit) Ask.Reply) (Bytes × Sig)
/-- An answer that makes no calls. -/
abbrev Ans := P.Answer Empty fun _ => Unit
/-- The parties as a host whose answers are distributions. -/
def host (H : Bytes → Out) (pk : PK) (ans : P.Ans) (x : Empty ⊕ P.Ask) (st : P.State) :
    PMF (Two (fun _ : Empty => Unit) Ask.Reply x × P.State) :=
  law (P.parties (fun y => call y) (fixedHash H) pk ans x st)
/-- The ordinary win at the end of a run. -/
def wins (H : Bytes → Out) (pk : PK) (o : Bytes × Sig) (st : P.State) : ℝ≥0∞ :=
  valid H pk o * ind (o.1 ∉ st.log.map Prod.fst ∧ st.stopped = false)
/-- The mean of `last` at the end of a run from the state `st`. -/
def val (H : Bytes → Out) (pk : PK) (ans : P.Ans) (last : Bytes × Sig → P.State → ℝ≥0∞) (p : P.Run) (st : P.State) :
    ℝ≥0∞ :=
  mean (lawWith (P.host H pk ans) p st) fun r => last r.1 r.2

section Laws
variable (H : Bytes → Out) (pk : PK) (ans : P.Ans)

theorem serve_law {β : Type} (fin : (Bytes × Sig) × P.State → Prog Empty (fun _ => Unit) β) (φ : β → ℝ≥0∞) (p : P.Run)
    (st : P.State) : mean (law ((p.serve (P.parties (fun y => call y) (fixedHash H) pk ans) st) >>= fin)) φ =
      mean (lawWith (P.host H pk ans) p st) fun r => mean (law (fin r)) φ := by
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

theorem valid_le_one (o : Bytes × Sig) : valid H pk o ≤ 1 := PMF.coe_le_one _ _
theorem wins_le_one (o : Bytes × Sig) (st : P.State) : P.wins H pk o st ≤ 1 :=
  mul_le_one' (valid_le_one H pk o) (ind_le_one _)
theorem val_le_one {last : Bytes × Sig → P.State → ℝ≥0∞} (h : ∀ o st, last o st ≤ 1) (p : P.Run) (st : P.State) :
    P.val H pk ans last p st ≤ 1 := mean_le_one _ fun r => h r.1 r.2
end Laws

/-- The game `play` is the recursion `val` with the win at the end. -/
theorem play_eq (H : Bytes → Out) (expandA : Rho → Mat) (B : P.Forger H expandA) (a : Rho × Mat) (s : Pair) (ans : P.Ans) :
    law (P.play H expandA B a s ans) True =
      P.val H (PK.of a (image a.2 s)) ans (P.wins H (PK.of a (image a.2 s))) (B (a, image a.2 s)) State.empty := by
  rw [← mean_ind_true]
  refine (P.serve_law H (PK.of a (image a.2 s)) ans _ ind (B (a, image a.2 s)) State.empty).trans ?_
  unfold val
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨m, σ⟩, st⟩ := r
  refine (congrArg (mean · ind) (Gyre.Online.law_bind' (accepts (fixedHash H) 55 (PK.of a (image a.2 s)) m σ) _)).trans ?_
  rw [mean_bind, wins, valid, ← mean_ind_true, ← mean_mul_const]
  exact congrArg _ (funext fun b => by
    rw [← ind_and]; exact (congrArg (mean · ind) (Gyre.Online.law_ret _)).trans (mean_pure _ _))

/-! ## One step of the parties -/

/-- The state after an attempt on nonce `n`, whose record is `r`, on `msg`, with the answer `res`. -/
def State.afterAttempt {P : Prep} (s : P.State) (n : ℕ) (r : P.NonceRec) (msg : Bytes)
    (res : (P.View × Option P.Rel) × Option Sig × Bool) : P.State :=
  { s with
    nonces := s.nonces.set n { r with last := some s.attempts.length },
    attempts := s.attempts ++ [⟨n, msg, res.1.1, res.1.2, res.2.1, res.2.2⟩],
    log := (msg, none) :: s.log }
/-- An opening, which draws nothing. -/
def State.reveal {P : Prep} (s : P.State) (i : ℕ) : Option (P.Late × Option P.Rel) × P.State :=
  match s.attempts[i]? with
  | some t =>
    match s.nonces[t.nonce]? with
    | some r => if r.spent = false ∧ r.last = some i then
        (some (P.late t.view, t.rel), { s with
          nonces := s.nonces.set t.nonce { r with spent := true },
          log := (if t.rel.isSome then [(t.msg, t.sig)] else []) ++ s.log,
          stopped := s.stopped || t.stops })
      else (none, s)
    | none => (none, s)
  | none => (none, s)

section Steps
variable (H : Bytes → Out) (pk : PK) (ans : P.Ans)

theorem host_nonce (k : P.Kn) (s : P.State) :
    P.host H pk ans (.inr (.nonce k)) s = (P.pub k).map fun g =>
      (g, { s with nonces := s.nonces ++ [⟨k, g, false, none⟩] }) := by
  simp only [host, parties]
  rw [Gyre.Online.law_bind, Gyre.Online.law_sample]
  simp only [Gyre.Online.law_pure]
  rfl

theorem host_attempt (n : ℕ) (a : P.Arg) (msg : Bytes) (s : P.State) :
    P.host H pk ans (.inr (.attempt n a msg)) s = match s.nonces[n]? with
      | some r => if r.spent then PMF.pure (none, s) else
          (law (ans s.attempts.length r.k r.pub a msg (Gyre.Online.muOf H pk msg))).map fun res =>
            (some (P.early res.1.1), s.afterAttempt n r msg res)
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

theorem host_reveal (i : ℕ) (s : P.State) : P.host H pk ans (.inr (.reveal i)) s = PMF.pure (s.reveal i) := by
  simp only [host, parties, State.reveal]
  rcases s.attempts[i]? with _ | t
  · exact Gyre.Online.law_pure _
  · dsimp only
    rcases s.nonces[t.nonce]? with _ | r
    · exact Gyre.Online.law_pure _
    · dsimp only
      split_ifs <;> exact Gyre.Online.law_pure _
end Steps
end Prep
end Wrapped
