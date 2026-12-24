import Wrapped.Proof.Run
import Nunatak.Witness.Play
/-! # The game can be played and won

For every preprocessing, a forger with no bound on its work asks for a nonce, starts `N` attempts on one message, and outputs
a signature on another message that it finds by search. It meets `Starts` with `N` and wins for sure. So the bound is no
statement about a game that cannot be played or won. -/
noncomputable section
namespace Wrapped.Witness
open Classical Function Common
open LowerBounds.Exact (fixedHash law)
open scoped BigOperators ENNReal
variable (P : Prep) (k : P.Kn) (x : P.Arg)

/-- `n` attempts on nonce 0, on the message `[0]`. -/
def tries : ℕ → Prog (Empty ⊕ P.Ask) (Two (fun _ : Empty => Unit) Prep.Ask.Reply) Unit
  | 0 => pure ()
  | n + 1 => call (Sum.inr (Prep.Ask.attempt 0 x [0])) >>= fun _ => tries n

/-- Asks for a nonce, starts `N` attempts on it, and outputs `o`. -/
def busyRun (N : ℕ) (o : Bytes × Sig) : P.Run :=
  call (Sum.inr (Prep.Ask.nonce k)) >>= fun _ => tries P x N >>= fun _ => pure o

/-- The forger: after its attempts it outputs a signature on the empty message, found with no bound on its work. -/
def busy (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) : P.Forger H expandA := fun pk =>
  busyRun P k x N ([], Nunatak.Witness.forgery H pk)

theorem tries_calls (n : ℕ) : (tries P x n).Calls (Sum.elim (fun _ => false) Prep.Ask.isAttempt) n := by
  induction n with
  | zero => exact Prog.Calls.pure _ _
  | succ n ih => exact Prog.Calls.bind_le (Prog.Calls.call _) (fun _ => ih) (by simp [Prep.Ask.isAttempt]; omega)

theorem busy_starts (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) : P.Starts H expandA (busy P k x H expandA N) N :=
  fun _ => show Prog.Calls _ (busyRun P k x _ _) N from Prog.Calls.bind_le (Prog.Calls.call_zero rfl 0)
    (fun _ => Prog.Calls.bind_le (tries_calls P x N) (fun _ => Prog.Calls.pure _ 0) le_rfl) (by omega)

/-- What the forger needs of the end of a run: no message in the log is empty, and the run has not stopped. -/
def Good (st : P.State) : Prop := (∀ e ∈ st.log, e.1 ≠ []) ∧ st.stopped = false

theorem good_attempt (H : Bytes → Out) (pk : PK) (ans : P.Ans) {st : P.State} (h : Good P st) :
    ∀ r ∈ (P.host H pk ans (.inr (.attempt 0 x [0])) st).support, Good P r.2 := by
  intro r hr
  rw [Prep.host_attempt] at hr
  split at hr
  · split_ifs at hr
    · rw [PMF.mem_support_pure_iff] at hr
      rw [hr]
      exact h
    · obtain ⟨res, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine ⟨fun e he => ?_, h.2⟩
      rcases List.mem_cons.1 he with rfl | he
      · simp
      · exact h.1 e he
  · rw [PMF.mem_support_pure_iff] at hr
    rw [hr]
    exact h

theorem good_tries (H : Bytes → Out) (pk : PK) (ans : P.Ans) (n : ℕ) {st : P.State} (h : Good P st) :
    ∀ r ∈ (lawWith (P.host H pk ans) (tries P x n) st).support, Good P r.2 := by
  induction n generalizing st with
  | zero =>
    intro r hr
    rw [show tries P x 0 = pure () from rfl, mem_lawWith_pure] at hr
    rw [hr]
    exact h
  | succ n ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call] at hy
    exact ih (good_attempt P x H pk ans h y hy) r hr

theorem busy_end (H : Bytes → Out) (N : ℕ) (pk : PK) (ans : P.Ans) (o : Bytes × Sig) :
    ∀ r ∈ (lawWith (P.host H pk ans) (busyRun P k x N o) Prep.State.empty).support, r.1 = o ∧ Good P r.2 := by
  intro r hr
  obtain ⟨z, hz, hr⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_call, Prep.host_nonce, PMF.mem_support_map_iff] at hz
  obtain ⟨g, -, rfl⟩ := hz
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure] at hr
  rw [hr]
  exact ⟨rfl, good_tries P x H pk ans N ⟨fun _ h => by simp [Prep.State.empty] at h, rfl⟩ y hy⟩

/-- **The game can be played and won.** For every preprocessing, hash and ExpandA, the forger that starts `N` attempts meets
`Starts` with `N` and wins with probability one. -/
theorem winnable (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) :
    P.Starts H expandA (busy P k x H expandA N) N ∧
      (World.plain H expandA).Pr (P.game H expandA (busy P k x H expandA N)) = 1 := by
  refine ⟨busy_starts P k x H expandA N, ?_⟩
  change (law (P.game H expandA (busy P k x H expandA N)) True).toReal = 1
  suffices e : law (P.game H expandA (busy P k x H expandA N)) True = 1 by
    rw [e, ENNReal.toReal_one]
  have e0 : law (P.game H expandA (busy P k x H expandA N)) =
      (law ((World.plain H expandA).matrix : Gyre.Online.Closed (Rho × Mat))).bind fun a => Stock.key.bind fun s =>
        law (P.play H expandA (busy P k x H expandA N) a s (P.trueAnswer H a.2 s) : Gyre.Online.Closed Prop) := by
    refine (Gyre.Online.law_bind _ _).trans (congrArg _ (funext fun a => ?_))
    refine (Gyre.Online.law_bind _ _).trans ?_
    congr 1
    exact Gyre.Online.law_sample _
  rw [e0, ← mean_ind_true, mean_bind]
  refine (mean_congr _ fun a _ => ?_).trans (mean_const _ 1)
  rw [mean_bind]
  refine (mean_congr _ fun s hs => ?_).trans (mean_const _ 1)
  have hs' : Gyre.Online.Short s := Stock.key_short hs
  rw [mean_ind_true]
  refine (P.play_eq H expandA _ a s _).trans ?_
  unfold Prep.val
  refine (mean_congr _ fun r hr => ?_).trans (mean_const _ 1)
  obtain ⟨e1, hg⟩ := busy_end P k x H N _ _ _ r hr
  obtain ⟨σ, hσ⟩ := Nunatak.Witness.valid_exists H a hs' []
  have hf : accepts (fixedHash H) 55 (PK.of a (image a.2 s)) [] (Nunatak.Witness.forgery H (a, image a.2 s)) = pure True :=
    epsilon_spec (p := fun σ => accepts (fixedHash H) 55 (PK.of a (image a.2 s)) [] σ = pure True) ⟨σ, hσ⟩
  unfold Prep.wins valid
  rw [e1]
  dsimp only
  rw [hf, Gyre.Online.law_pure, PMF.pure_apply_self, one_mul, ind_pos]
  refine ⟨?_, hg.2⟩
  simp only [List.mem_map, not_exists, not_and]
  exact fun e he h => hg.1 e he h
end Wrapped.Witness
