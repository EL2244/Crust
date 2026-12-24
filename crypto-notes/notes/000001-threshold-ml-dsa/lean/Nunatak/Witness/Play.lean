import Nunatak.Witness.Accept
import Nunatak.Proof.Run
/-! # The online game can be played and won

Under every hash and ExpandA, every short key has, on every message, a signature that the stock verifier accepts: an
accepted attempt gives one (`accepted_draw`). A forger with no bound on its work picks such a signature on the empty
message and wins the online game for sure, in the ordinary and the strong form. Before it forges it asks for a nonce and
starts `N` attempts on another message, so it meets the premise `Starts` with that `N`. The bound of the main theorem is
therefore no statement about a game that cannot be played or won. -/
noncomputable section
namespace Nunatak.Witness
open Classical Function Common
open LowerBounds.Exact (fixedHash law)
open scoped BigOperators ENNReal

/-- Under a short key, every message has a signature that the stock verifier accepts. -/
theorem valid_exists (H : Bytes → Out) (a : Rho × Mat) {s : Pair} (hs : Gyre.Online.Short s) (m : Bytes) :
    ∃ σ, accepts (fixedHash H) 55 (PK.of a (image a.2 s)) m σ = pure True := by
  obtain ⟨x, -, -, σ, hσ⟩ := accepted_draw H a.2 s 0 (fun _ => 0) 0 (fun _ => piece0)
    (Gyre.Online.muOf H (.of a (image a.2 s)) m) hs
  exact ⟨σ, Gyre.Online.passOut_valid hs (passOut_of_settle hs hσ)⟩

instance : Nonempty Sig := ⟨⟨[], 0, fun _ => false⟩⟩

/-- A signature on the empty message that the stock verifier accepts under the key, if there is one. -/
def forgery (H : Bytes → Out) (pk : Key) : Sig :=
  epsilon fun σ => accepts (fixedHash H) 55 (PK.of pk.1 pk.2) [] σ = pure True

/-- `n` attempts on nonce 0, on the message `[0]`. -/
def tries : ℕ → Prog (Empty ⊕ Ask) (Two (fun _ : Empty => Unit) Ask.Reply) Unit
  | 0 => pure ()
  | n + 1 => call (Sum.inr (Ask.attempt 0 (fun _ => piece0) [0])) >>= fun _ => tries n

/-- Asks for a nonce, starts `N` attempts on it, and outputs `o`. -/
def busyRun (N : ℕ) (o : Bytes × Sig) : Run :=
  call (Sum.inr (Ask.nonce 0 fun _ => 0)) >>= fun _ => tries N >>= fun _ => pure o

/-- The forger: it asks for a nonce, starts `N` attempts on it on the message `[0]`, and then outputs a signature on the
empty message that it finds with no bound on its work. -/
def busy (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) : Forger (.plain H expandA) := fun pk =>
  busyRun N ([], forgery H pk)

/-! ## Starts -/

theorem tries_calls (n : ℕ) : (tries n).Calls (Sum.elim (fun _ => false) Ask.isAttempt) n := by
  induction n with
  | zero => exact Prog.Calls.pure _ _
  | succ n ih => exact Prog.Calls.bind_le (Prog.Calls.call _) (fun _ => ih) (by simp [Ask.isAttempt]; omega)

/-- The forger starts at most `N` attempts. -/
theorem busy_starts (H : Bytes → Out) (expandA : Rho → Mat) (N : ℕ) : Starts _ (busy H expandA N) N := fun _ =>
  show Prog.Calls _ (busyRun _ _) N from Prog.Calls.bind_le (Prog.Calls.call_zero rfl 0) (fun _ => Prog.Calls.bind_le (tries_calls N)
    (fun _ => Prog.Calls.pure _ 0) le_rfl) (by omega)

/-! ## The run -/

/-- What the forger needs of the end of a run: no message in the log is empty, and the run has not stopped. -/
def Good (st : State) : Prop := (∀ e ∈ st.log, e.1 ≠ []) ∧ st.stopped = false

theorem good_empty : Good State.empty := ⟨fun _ h => by simp [State.empty] at h, rfl⟩

theorem good_nonce (H : Bytes → Out) (pk : PK) (ans : Ans) (J : Piece) (X : Piece → NoncePiece) {st : State}
    (h : Good st) : ∀ r ∈ (host H pk ans (.inr (.nonce J X)) st).support, Good r.2 := by
  intro r hr
  rw [host_nonce, PMF.mem_support_map_iff] at hr
  obtain ⟨x, -, rfl⟩ := hr
  exact h

theorem good_attempt (H : Bytes → Out) (pk : PK) (ans : Ans) (P : Piece → AttemptPiece) {st : State}
    (h : Good st) : ∀ r ∈ (host H pk ans (.inr (.attempt 0 P [0])) st).support, Good r.2 := by
  intro r hr
  rw [host_attempt] at hr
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

theorem good_tries (H : Bytes → Out) (pk : PK) (ans : Ans) (n : ℕ) {st : State} (h : Good st) :
    ∀ r ∈ (lawWith (host H pk ans) (tries n) st).support, Good r.2 := by
  induction n generalizing st with
  | zero =>
    intro r hr
    rw [show tries 0 = pure () from rfl, mem_lawWith_pure] at hr
    rw [hr]
    exact h
  | succ n ih =>
    intro r hr
    obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
    rw [lawWith_call] at hx
    exact ih (good_attempt H pk ans _ h x hx) r hr

/-- Every run of the forger ends with its output and a state in which it wins. -/
theorem busy_end (H : Bytes → Out) (N : ℕ) (pk : PK) (ans : Ans) (o : Bytes × Sig) :
    ∀ r ∈ (lawWith (host H pk ans) (busyRun N o) State.empty).support, r.1 = o ∧ Good r.2 := by
  intro r hr
  obtain ⟨x, hx, hr⟩ := mem_lawWith_seq.1 hr
  rw [lawWith_call] at hx
  obtain ⟨y, hy, hr⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure] at hr
  rw [hr]
  exact ⟨rfl, good_tries H pk ans N (good_nonce H pk ans 0 _ good_empty x hx) y hy⟩

/-! ## The game -/

/-- **The game can be played and won.** Under every hash and ExpandA, the forger that starts `N` attempts meets `Starts`
with `N` and wins the online game, ordinary or strong, with probability one. -/
theorem winnable (H : Bytes → Out) (expandA : Rho → Mat) (strong : Bool) (N : ℕ) :
    Starts _ (busy H expandA N) N ∧ (World.plain H expandA).Pr (game _ strong (busy H expandA N)) = 1 := by
  refine ⟨busy_starts H expandA N, ?_⟩
  change (law (game (.plain H expandA) strong (busy H expandA N)) True).toReal = 1
  suffices e : law (game (.plain H expandA) strong (busy H expandA N)) True = 1 by
    rw [e, ENNReal.toReal_one]
  have e0 : law (game (.plain H expandA) strong (busy H expandA N)) =
      (law ((World.plain H expandA).matrix : Gyre.Online.Closed (Rho × Mat))).bind fun a => Stock.key.bind fun s =>
        law (play (.plain H expandA) strong (busy H expandA N) a s (trueAnswer _ a.2 s) : Gyre.Online.Closed Prop) := by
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
  refine (play_eq H expandA strong _ a s _).trans ?_
  unfold val
  refine (mean_congr _ fun r hr => ?_).trans (mean_const _ 1)
  obtain ⟨e1, hg⟩ := busy_end H N _ _ _ r hr
  obtain ⟨σ, hσ⟩ := valid_exists H a hs' []
  have hf : accepts (fixedHash H) 55 (PK.of a (image a.2 s)) [] (forgery H (a, image a.2 s)) = pure True :=
    epsilon_spec (p := fun σ => accepts (fixedHash H) 55 (PK.of a (image a.2 s)) [] σ = pure True) ⟨σ, hσ⟩
  unfold wins valid
  rw [e1]
  dsimp only
  rw [hf, Gyre.Online.law_pure, PMF.pure_apply_self, one_mul, ind_pos]
  refine ⟨?_, hg.2⟩
  cases strong
  · simp only [Bool.false_eq_true, if_false, List.mem_map, not_exists, not_and]
    exact fun e he h => hg.1 e he h
  · simp only [if_true]
    exact fun he => hg.1 _ he rfl
end Nunatak.Witness
