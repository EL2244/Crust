import Stateless.Proof.Listed.Pr
import Nunatak.Proof.StrongMask.End
import Wrapped.Proof.Inside
/-! # The end of the mask phase

The last game of the mask phase answers each attempt that is not late by the simulation with the key's own stock signer,
and each late attempt by a uniform view. The reduction to the stock signer runs the same parties, with the stock game's
signing oracle in place of the signer, so the two runs are one run beside the oracle's log (`comb`). The oracle is asked
only on the message of an attempt, which the parties approve. So a win of the game that is no win of the strong stock game
has, as its forgery, an answer of the signer that an attempt asked for and did not show: the simulation showed a failing
view, drawn apart from the answer. Each such answer is the forgery with chance at most `L/2^25600`, and at most `N` attempts
ask (`bad_run`). -/
noncomputable section
namespace Stateless.Listed
open Classical Finset Function Common Common.Regularity
open LowerBounds.Exact (law fixedHash)
open Nunatak (NoncePiece View cOf Asker CallsIn callsIn_bind callsIn_pure callsIn_sample leaves_bind leaves_pure
  leaves_all leaves_and leaves_mono leaves_serve_fst mem_law_leaves orc signG logStep orc_eq leaves_serve_log serve_records
  serve_mean_closed upS serve_via_closed callOnce_dropped)
open scoped BigOperators ENNReal

/-- The message of an ask. -/
def Ask.msg : Ask → Bytes
  | .nonce msg .. => msg
  | .attempt msg .. => msg

/-- The public key of a seed and a key. -/
abbrev pubOf (a : Rho × Mat) (s : Pair) : PK := PK.of a (image a.2 s)

/-! ## Steps of the host -/
section Host
variable {Q : Type} {R : Q → Type} (H : Bytes → Out) (J : Party) (N : ℕ) (pk : PK) (t : Vec 6 Fq)

/-- A step of the host never lowers the count of settled attempts, keeps the signatures given and the approved messages,
and approves the message of the ask. -/
theorem host_leaves (ans : Answer Q R) (x : Ask) (st : State) :
    Leaves (fun r => st.settled ≤ r.2.settled ∧ st.given ⊆ r.2.given ∧ x.msg ∈ r.2.approved ∧
      st.approved ⊆ r.2.approved) (host H J N pk t ans x st) := by
  cases x with
  | nonce msg ν X =>
    simp only [host]
    split_ifs
    · exact leaves_bind (leaves_all _ fun _ => trivial) fun _ _ =>
        leaves_pure ⟨le_rfl, fun _ h => h, by simp [Ask.msg], fun _ h => List.mem_cons_of_mem _ h⟩
    · exact leaves_pure ⟨le_rfl, fun _ h => h, by simp [Ask.msg], fun _ h => List.mem_cons_of_mem _ h⟩
  | attempt msg ν P =>
    simp only [host]
    split
    · split
      · refine leaves_bind (leaves_all _ fun _ => trivial) fun y _ => ?_
        exact leaves_pure ⟨Nat.le_succ _, fun _ h => List.mem_append_right _ h, by simp [Ask.msg],
          fun _ h => List.mem_cons_of_mem _ h⟩
      · exact leaves_pure ⟨le_rfl, fun _ h => h, by simp [Ask.msg], fun _ h => List.mem_cons_of_mem _ h⟩
    · exact leaves_pure ⟨le_rfl, fun _ h => h, by simp [Ask.msg], fun _ h => List.mem_cons_of_mem _ h⟩

/-- The host reads its answer only below the cap. -/
theorem host_cap {ans ans' : Answer Q R} (h : ∀ j < N, ans j = ans' j) (x : Ask) (st : State) :
    host H J N pk t ans x st = host H J N pk t ans' x st := by
  cases x with
  | nonce msg ν X => rfl
  | attempt msg ν P =>
    simp only [host]
    split
    · split
      · rename_i hc
        rw [h _ hc.1]
      · rfl
    · rfl

/-- The host commutes with a change of host below it. -/
theorem via_host {Q' : Type} {R' : Q' → Type} (ans : Answer Q R) (g : (x : Q) → Prog Q' R' (R x)) (x : Ask) (st : State) :
    (host H J N pk t ans x st).via g =
      host H J N pk t (fun j late X prev P msg mu => (ans j late X prev P msg mu).via g) x st := by
  cases x with
  | nonce msg ν X =>
    simp only [host]
    split_ifs
    · simp only [via_bind, via_sample, via_pure]
    · rfl
  | attempt msg ν P =>
    simp only [host]
    split
    · split
      · rw [via_bind]
        rfl
      · rfl
    · rfl
end Host

/-! ## The reduction's run beside the oracle's log -/
section Answers
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N L : ℕ) (a : Rho × Mat) (s : Pair)

/-- The reduction's answer, as `toStock` writes it. -/
def ansC : Answer (Empty ⊕ Bytes) (Two (fun _ : Empty => Unit) fun _ => Option Sig) := fun _ late X _ P msg mu =>
  if late then idealLate X else do
    pure (X, ← prep.simulated H L a.2 (image a.2 s) (J, X) (gOf X) P
      (call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (Sum.inr msg)) mu, false)

/-- The same answer with the key's own stock signer in place of the oracle. -/
def ansV : Answer Empty fun _ => Unit := fun _ late X _ P msg mu =>
  if late then idealLate X else do
    pure (X, ← prep.simulated H L a.2 (image a.2 s) (J, X) (gOf X) P (Stock.sign (fixedHash H) 55 L a s msg) mu, false)

/-- The reduction's host, on the parties' state and the oracle's log. -/
def comb (x : Ask) (u : State × List (Bytes × Option Sig)) :
    Gyre.Online.Closed (x.Reply × State × List (Bytes × Option Sig)) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$>
    (host H J N (pubOf a s) (image a.2 s) (ansC H J L a s) x u.1).serve (orc H expandA L a s) u.2

theorem ansC_via : (fun j late X prev P msg mu => (ansC H J L a s j late X prev P msg mu).via (signG H L a s)) =
    ansV H J L a s := by
  funext j late X prev P msg mu
  simp only [ansC, ansV]
  split_ifs
  · simp only [idealLate, via_bind, via_sample, via_pure]
  · simp only [via_bind, via_pure]
    rw [Wrapped.Prep.via_simulated, via_call]
    rfl

/-- Without the oracle's log, the reduction's host is the host of the answers with the stock signer. -/
theorem comb_fst (x : Ask) (u : State × List (Bytes × Option Sig)) :
    (law (comb H expandA J N L a s x u)).map (fun r => (r.1, r.2.1)) =
      law (host H J N (pubOf a s) (image a.2 s) (ansV H J L a s) x u.1) := by
  calc (law (comb H expandA J N L a s x u)).map (fun r => (r.1, r.2.1))
      = law (Prod.fst <$> (host H J N (pubOf a s) (image a.2 s) (ansC H J L a s) x u.1).serve
          (orc H expandA L a s) u.2) := by
        unfold comb; rw [← Gyre.Online.law_map, Functor.map_map]
    _ = law ((host H J N (pubOf a s) (image a.2 s) (ansC H J L a s) x u.1).via (signG H L a s)) :=
        congrArg LowerBounds.Exact.law (serve_records (signG H L a s) logStep (orc_eq H expandA L a s) _ _)
    _ = _ := by rw [via_host, ansC_via]

/-- A program that asks nothing leaves the oracle's log as it is. -/
theorem serve_quiet {α : Type} (p : Asker α) (hp : CallsIn ∅ p) (log : List (Bytes × Option Sig)) :
    Leaves (fun r => r.2 = log) (p.serve (orc H expandA L a s) log) := by
  induction p with
  | ret b => rfl
  | draw q k ih => exact fun b => ih b (hp b)
  | ask x k ih =>
    obtain ⟨⟨m, hm, -⟩, -⟩ := hp
    simp at hm

/-- The reduction asks the oracle only on the message of the ask. -/
theorem callsIn_host (x : Ask) (st : State) :
    CallsIn {x.msg} (host H J N (pubOf a s) (image a.2 s) (ansC H J L a s) x st) := by
  cases x with
  | nonce msg ν X =>
    simp only [host]
    split
    · exact callsIn_bind _ (callsIn_sample _ _) fun _ => callsIn_pure _ _
    · exact callsIn_pure _ _
  | attempt msg ν P =>
    simp only [host]
    split
    · split
      · refine callsIn_bind _ ?_ fun _ => callsIn_pure _ _
        simp only [ansC]
        split
        · exact callsIn_bind _ (callsIn_sample _ _) fun _ => callsIn_pure _ _
        · exact callsIn_bind _ (prep.callsIn_simulatedS H L _ _ _ _ _ _ (Set.mem_singleton msg) _) fun _ =>
            callsIn_pure _ _
      · exact callsIn_pure _ _
    · exact callsIn_pure _ _

/-- The oracle's log holds only approved messages. -/
theorem comb_inv (x : Ask) (u : State × List (Bytes × Option Sig)) (hu : ∀ e ∈ u.2, e.1 ∈ u.1.approved) :
    ∀ r ∈ (law (comb H expandA J N L a s x u)).support, ∀ e ∈ r.2.2, e.1 ∈ r.2.1.approved := by
  intro r hr
  refine mem_law_leaves (P := fun r => ∀ e ∈ r.2.2, e.1 ∈ r.2.1.approved) ?_ hr
  unfold comb
  rw [map_eq_bind_pure_comp]
  have h1 := leaves_serve_log H expandA L a s {x.msg} u.2 _ (callsIn_host H J N L a s x u.1) u.2 fun e he => Or.inl he
  have h2 := leaves_serve_fst (host_leaves H J N (pubOf a s) (image a.2 s) (ansC H J L a s) x u.1)
    (orc H expandA L a s) u.2
  refine leaves_bind (leaves_and h1 h2) fun r' hr' => leaves_pure fun e he => ?_
  rcases hr'.1 e he with h | h
  · exact hr'.2.2.2.2 (hu e h)
  · rw [Set.mem_singleton_iff] at h
    rw [h]
    exact hr'.2.2.2.1

/-- A step of the reduction that asks nothing leaves the log as it is and settles no fewer attempts. -/
theorem comb_quiet (x : Ask) (u : State × List (Bytes × Option Sig))
    (hq : CallsIn ∅ (host H J N (pubOf a s) (image a.2 s) (ansC H J L a s) x u.1)) :
    ∀ r ∈ (law (comb H expandA J N L a s x u)).support, r.2.2 = u.2 ∧ u.1.settled ≤ r.2.1.settled := by
  intro r hr
  refine mem_law_leaves (P := fun r => r.2.2 = u.2 ∧ u.1.settled ≤ r.2.1.settled) ?_ hr
  unfold comb
  rw [map_eq_bind_pure_comp]
  exact leaves_bind (leaves_and (serve_quiet H expandA L a s _ hq u.2)
    (leaves_serve_fst (host_leaves H J N (pubOf a s) (image a.2 s) (ansC H J L a s) x u.1) (orc H expandA L a s) u.2))
    fun r' hr' => leaves_pure ⟨hr'.1, hr'.2.1⟩

/-- The simulation asks the oracle once at most, on its message, and returns the oracle's answer. -/
theorem serve_sim (A : Mat) (t : Vec 6 Fq) (k : prep.Kn) (g : prep.Pub) (x : prep.Arg) (msg mu : Bytes)
    (log : List (Bytes × Option Sig)) :
    Leaves (fun r : ((View × Option Rel) × Option Sig) × List (Bytes × Option Sig) =>
        (r.2 = log ∧ r.1.2 = none) ∨ r.2 = (msg, r.1.2) :: log)
      ((prep.simulated H L A t k g x (call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (Sum.inr msg)) mu).serve
        (orc H expandA L a s) log) := by
  rw [Wrapped.Prep.simulated_eq, serve_seq]
  refine leaves_bind (P' := fun r => r.2 = log) ?_ fun r1 h1 => ?_
  · rw [show (Gyre.Online.asks (fun x => (pure (H x) : Asker Out)) L t mu) =
      (Gyre.Online.asks (fun x => (pure (H x) : Gyre.Online.Closed Out)) L t mu).via upS by
        rw [Gyre.Online.via_asks]; rfl]
    exact serve_via_closed H expandA L a s _ _
  rw [serve_seq]
  refine leaves_bind (P' := fun r => (r.2 = r1.2 ∧ r.1 = none) ∨ r.2 = (msg, r.1) :: r1.2) ?_ fun r2 h2 => ?_
  · split_ifs
    · show Leaves _ ((Prog.ask (Sum.inr msg) Prog.ret).serve (orc H expandA L a s) r1.2)
      simp only [Prog.serve]
      rw [orc_eq]
      refine leaves_bind (P' := fun r => r.2 = (msg, r.1) :: r1.2) ?_ fun σ hσ => Or.inr hσ
      exact leaves_bind (leaves_all _ fun _ => trivial) fun _ _ => leaves_pure rfl
    · exact Or.inl ⟨rfl, rfl⟩
  have rest : Leaves (fun r : ((View × Option Rel) × Option Sig) × List (Bytes × Option Sig) =>
      r.2 = r2.2 ∧ r.1.2 = r2.1)
      ((r2.1.elim (pure none) (fun σ => sample (prep.fit H A t k g x σ)) >>= fun sh =>
        sh.elim ((·, none) <$> prep.failing H k g t mu 128) pure >>= fun v => pure (v, r2.1)).serve
        (orc H expandA L a s) r2.2) := by
    rw [serve_seq]
    refine leaves_bind (P' := fun r => r.2 = r2.2) ?_ fun r3 h3 => ?_
    · cases r2.1 with
      | none => exact rfl
      | some sg => exact fun _ => rfl
    rw [serve_seq]
    refine leaves_bind (P' := fun r => r.2 = r3.2) ?_ fun r4 h4 => ?_
    · cases r3.1 with
      | none =>
        rw [Option.elim_none, show (prep.failing H k g t mu 128 : Asker _) =
          (prep.failing H k g t mu 128 : Gyre.Online.Closed _).via upS from
          (Wrapped.Prep.via_failing prep H upS k g t mu 128).symm, ← via_map]
        exact serve_via_closed H expandA L a s _ _
      | some y => exact rfl
    exact ⟨h4.trans h3, rfl⟩
  refine leaves_mono rest fun r ⟨hr1, hr2⟩ => ?_
  rw [hr1, hr2, ← h1]
  rcases h2 with ⟨e1, e2⟩ | e
  · exact Or.inl ⟨e1, e2⟩
  · exact Or.inr e

/-- Without the log, the simulation on the oracle is the simulation with the stock signer. -/
theorem sim_fst (A : Mat) (t : Vec 6 Fq) (k : prep.Kn) (g : prep.Pub) (x : prep.Arg) (msg mu : Bytes)
    (log : List (Bytes × Option Sig)) :
    (law ((prep.simulated H L A t k g x (call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (Sum.inr msg))
      mu).serve (orc H expandA L a s) log)).map Prod.fst =
      law (prep.simulated H L A t k g x (Stock.sign (fixedHash H) 55 L a s msg) mu : Gyre.Online.Closed _) := by
  rw [← Gyre.Online.law_map, serve_records (signG H L a s) logStep (orc_eq H expandA L a s),
    Wrapped.Prep.via_simulated, via_call]
  rfl
end Answers

/-! ## An attempt that asks the oracle -/
section Call
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N L : ℕ) (a : Rho × Mat) (s : Pair)

/-- An attempt that is answered and not late runs the simulation on the oracle, and then steps as the host does. -/
theorem law_comb_attempt (msg : Bytes) (ν : ℕ) (P : Party → AttemptPiece) (u : State × List (Bytes × Option Sig))
    (nr : NonceRec) (hn : u.1.nonces (muOf H (pubOf a s) msg, ν) = some nr)
    (hc : u.1.settled < N ∧ nr.count < 1024 ∧ u.1.ResolvedBelow (muOf H (pubOf a s) msg) ν)
    (hl : ¬ (nr.found.isSome ∨ u.1.SignedBelow (muOf H (pubOf a s) msg) ν)) :
    law (comb H expandA J N L a s (.attempt msg ν P) u) =
      (law ((prep.simulated H L a.2 (image a.2 s) (J, nr.X) (gOf nr.X) P
        (call (R := Two (fun _ : Empty => Unit) fun _ => Option Sig) (Sum.inr msg)) (muOf H (pubOf a s) msg)).serve
          (orc H expandA L a s) u.2)).map fun z =>
        (some (shownOf H (image a.2 s) (muOf H (pubOf a s) msg) nr
            (nr.found.isSome ∨ u.1.SignedBelow (muOf H (pubOf a s) msg) ν) (nr.X, z.1, false)),
          next H (image a.2 s) { u.1 with approved := msg :: u.1.approved } (muOf H (pubOf a s) msg) ν nr
            (nr.found.isSome ∨ u.1.SignedBelow (muOf H (pubOf a s) msg) ν) (nr.X, z.1, false), z.2) := by
  rw [← Gyre.Online.law_map]
  congr 1
  simp only [comb, host, resolved_approved, signed_approved, hn]
  rw [if_pos hc]
  simp only [ansC]
  rw [if_neg hl]
  simp only [bind_assoc, pure_bind, serve_seq, serve_pure, map_bind, map_pure]
  rfl
end Call

/-! ## Runs beside the log -/
section Runs
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N L : ℕ) (a : Rho × Mat) (s : Pair)

/-- The reduction's host beside the log, as distributions. -/
def cw (x : Ask) (u : State × List (Bytes × Option Sig)) : PMF (x.Reply × State × List (Bytes × Option Sig)) :=
  law (comb H expandA J N L a s x u)
/-- The host of the answers with the stock signer, as distributions. -/
def hv (x : Ask) (st : State) : PMF (x.Reply × State) := law (host H J N (pubOf a s) (image a.2 s) (ansV H J L a s) x st)

/-- A test that does not read the log has one mean with the log and without it. -/
theorem mean_comb_run (p : Run) (u : State × List (Bytes × Option Sig)) (F : Bytes × Sig → State → ℝ≥0∞) :
    mean (lawWith (cw H expandA J N L a s) p u) (fun e => F e.1 e.2.1) =
      mean (lawWith (hv H J N L a s) p u.1) (fun e => F e.1 e.2) := by
  rw [← lawWith_abs Prod.fst (h' := hv H J N L a s) (fun x u => comb_fst H expandA J N L a s x u) p u, mean_map]
  rfl

/-- A signature given stays given. -/
theorem given_run (p : Run) (st : State) {g : Bytes × Sig} (hg : g ∈ st.given) :
    ∀ e ∈ (lawWith (hv H J N L a s) p st).support, g ∈ e.2.given :=
  lawWith_inv (Inv := fun st : State => g ∈ st.given) (fun x st hs _r hr =>
    (mem_law_leaves (host_leaves H J N (pubOf a s) (image a.2 s) (ansV H J L a s) x st) hr).2.1 hs) p hg
end Runs

/-! ## The forgery is an answer that the log holds and no attempt released -/

/-- The forgery is an answer of the signer in the log `E` that the game did not give. -/
def bad (H : Bytes → Out) (pk : PK) (E : List (Bytes × Option Sig)) (o : Bytes × Sig) (st : State) : ℝ≥0∞ :=
  ind ((o.1, some o.2) ∈ E ∧ (muOf H pk o.1, o.2) ∉ st.given)

theorem bad_cons (H : Bytes → Out) (pk : PK) (e : Bytes × Option Sig) (E : List (Bytes × Option Sig))
    (o : Bytes × Sig) (st : State) : bad H pk (e :: E) o st ≤ bad H pk [e] o st + bad H pk E o st := by
  unfold bad
  by_cases hc : (muOf H pk o.1, o.2) ∈ st.given
  · simp [hc]
  · simp only [hc, not_false_eq_true, and_true, List.mem_cons, List.not_mem_nil, or_false]
    by_cases h : (o.1, some o.2) = e
    · rw [ind_pos (Or.inl h), ind_pos h]; exact le_self_add
    · rw [ind_neg h, zero_add]; exact ind_mono fun h' => h'.resolve_left h

theorem bad_nil (H : Bytes → Out) (pk : PK) (o : Bytes × Sig) (st : State) : bad H pk [] o st = 0 :=
  ind_neg (by simp)

/-- The state after an attempt that released nothing does not read the signer's answer. -/
theorem next_drop (H : Bytes → Out) (t : Vec 6 Fq) (st : State) (mu : Bytes) (ν : ℕ) (r : NonceRec) (late : Prop)
    [Decidable late] (X : Party → NoncePiece) (v : View) (σ : Option Sig) (b : Bool) :
    next H t st mu ν r late (X, ((v, none), σ), b) = next H t st mu ν r late (X, ((v, none), none), b) := by
  simp [next]

section Dropped
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N L : ℕ) (a : Rho × Mat) (s : Pair)

/-- **A dropped answer.** After a simulated attempt that is not late, the forgery is the signer's answer, which the attempt
did not release, with chance at most `L/2^25600`. -/
theorem dropped_le (k : Option Shown → Run) (st : State) (msg : Bytes) (ν : ℕ) (P : Party → AttemptPiece)
    (nr : NonceRec) (late : Prop) [Decidable late] (hl : ¬ late) :
    mean (law (prep.simulated H L a.2 (image a.2 s) (J, nr.X) (gOf nr.X) P (Stock.sign (fixedHash H) 55 L a s msg)
        (muOf H (pubOf a s) msg) : Gyre.Online.Closed _)) (fun w =>
      mean (lawWith (hv H J N L a s) (k (some (shownOf H (image a.2 s) (muOf H (pubOf a s) msg) nr late (nr.X, w, false))))
        (next H (image a.2 s) st (muOf H (pubOf a s) msg) ν nr late (nr.X, w, false)))
        (fun e => bad H (pubOf a s) [(msg, w.2)] e.1 e.2)) ≤ L * 2⁻¹ ^ 25600 := by
  refine (congrArg (fun d => mean d _) (prep.law_simulated H L a s (J, nr.X) (gOf nr.X) P msg)).trans_le ?_
  refine le_trans (mean_mono _ fun w _ => ?_) (callOnce_dropped H L a.2 s (muOf H (pubOf a s) msg) _ _
    (fun x σ' => mean (lawWith (hv H J N L a s)
      (k (some (shownOf H (image a.2 s) (muOf H (pubOf a s) msg) nr late (nr.X, (x, none), false))))
      (next H (image a.2 s) st (muOf H (pubOf a s) msg) ν nr late (nr.X, (x, none), false)))
      (fun e => ind (e.1 = (msg, σ')))) (fun x => ?_) ?_)
  · rcases w with ⟨⟨v, rel⟩, σ⟩
    cases σ with
    | none =>
      have e0 : ∀ e : (Bytes × Sig) × State, bad H (pubOf a s) [(msg, none)] e.1 e.2 = 0 := fun e => ind_neg (by simp)
      simp only [e0, mean_const]
      exact bot_le
    | some σ' =>
      cases rel with
      | none =>
        simp only [if_true, Option.elim_some]
        rw [next_drop]
        refine mean_mono _ fun e _ => ind_mono fun h => ?_
        obtain ⟨h1, -⟩ := h
        simp only [List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at h1
        exact Prod.ext h1.1 h1.2
      | some rl =>
        simp only [reduceCtorEq, if_false]
        have hg : (muOf H (pubOf a s) msg, σ') ∈ (next H (image a.2 s) st (muOf H (pubOf a s) msg) ν nr late
            (nr.X, ((v, some rl), some σ'), false)).given := by
          simp [next, hl]
        refine (mean_le _ fun e he => ?_)
        refine le_of_eq (ind_neg fun h => ?_)
        obtain ⟨h1, h2⟩ := h
        simp only [List.mem_singleton, Prod.mk.injEq, Option.some.injEq] at h1
        rw [h1.1, h1.2] at h2
        exact h2 (given_run H J N L a s _ _ hg e he)
  · rw [Gyre.Online.tsum_mean]
    refine mean_le_one _ fun e => ?_
    rw [tsum_eq_single e.1.2 fun σ hσ => ind_neg fun he => hσ (by rw [he])]
    exact ind_le_one _
  · intro σ x hx y hy
    rw [Gyre.Online.law_sample] at hx
    obtain ⟨⟨u', p'⟩, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hx
    have key : ∀ (c : Prop) [Decidable c] (z : View × Option Rel), z.2.isSome → ∀ y,
        (if c then some z else none) = some y → y.2.isSome := by
      intro c _ z hz y hy
      split_ifs at hy
      rw [← Option.some.inj hy]
      exact hz
    exact key _ _ rfl y hy
end Dropped

/-! ## The bad event over a run -/
section Bad
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N L : ℕ) (a : Rho × Mat) (s : Pair)

/-- A step that asks the oracle nothing adds nothing to the log. -/
theorem step_quiet (x : Ask) (k : x.Reply → Run) (u : State × List (Bytes × Option Sig))
    (hq : CallsIn ∅ (host H J N (pubOf a s) (image a.2 s) (ansC H J L a s) x u.1)) :
    mean (cw H expandA J N L a s x u) (fun r => mean (lawWith (cw H expandA J N L a s) (k r.1) r.2)
        (fun e => bad H (pubOf a s) r.2.2 e.1 e.2.1) + ((N - r.2.1.settled : ℕ) : ℝ≥0∞) * (L * 2⁻¹ ^ 25600)) ≤
      mean (cw H expandA J N L a s x u) (fun r => mean (lawWith (cw H expandA J N L a s) (k r.1) r.2)
        (fun e => bad H (pubOf a s) u.2 e.1 e.2.1)) + ((N - u.1.settled : ℕ) : ℝ≥0∞) * (L * 2⁻¹ ^ 25600) := by
  rw [← mean_add_const]
  refine mean_mono _ fun r hr => ?_
  obtain ⟨e1, e2⟩ := comb_quiet H expandA J N L a s x u hq r hr
  rw [e1]
  exact add_le_add le_rfl (mul_le_mul' (Nat.cast_le.2 (Nat.sub_le_sub_left e2 N)) le_rfl)

/-- A step that may ask the oracle once settles one attempt, and the answer that it may add to the log is the forgery
with chance at most `L/2^25600`. -/
theorem step_call {W : Type} (Z : PMF (W × List (Bytes × Option Sig))) (rep : W → Option Shown) (nx : W → State)
    (sig : W → Option Sig) (msg : Bytes) (k : Option Shown → Run) (u : State × List (Bytes × Option Sig)) (n : ℕ)
    (hn : n < N) (hsup : ∀ z ∈ Z.support, z.2 = u.2 ∨ z.2 = (msg, sig z.1) :: u.2) (hset : ∀ w, (nx w).settled = n + 1)
    (hΨ : mean (Z.map Prod.fst) (fun w => mean (lawWith (hv H J N L a s) (k (rep w)) (nx w))
      (fun e => bad H (pubOf a s) [(msg, sig w)] e.1 e.2)) ≤ L * 2⁻¹ ^ 25600) :
    mean Z (fun z => mean (lawWith (cw H expandA J N L a s) (k (rep z.1)) (nx z.1, z.2))
        (fun e => bad H (pubOf a s) z.2 e.1 e.2.1) + ((N - (nx z.1).settled : ℕ) : ℝ≥0∞) * (L * 2⁻¹ ^ 25600)) ≤
      mean Z (fun z => mean (lawWith (cw H expandA J N L a s) (k (rep z.1)) (nx z.1, z.2))
        (fun e => bad H (pubOf a s) u.2 e.1 e.2.1)) + ((N - n : ℕ) : ℝ≥0∞) * (L * 2⁻¹ ^ 25600) := by
  have hpt : ∀ z ∈ Z.support, mean (lawWith (cw H expandA J N L a s) (k (rep z.1)) (nx z.1, z.2))
      (fun e => bad H (pubOf a s) z.2 e.1 e.2.1) ≤
      mean (lawWith (cw H expandA J N L a s) (k (rep z.1)) (nx z.1, z.2)) (fun e => bad H (pubOf a s) u.2 e.1 e.2.1) +
        mean (lawWith (hv H J N L a s) (k (rep z.1)) (nx z.1)) (fun e => bad H (pubOf a s) [(msg, sig z.1)] e.1 e.2) := by
    intro z hz
    rcases hsup z hz with e1 | e1
    · rw [e1]; exact le_self_add
    · have e2 := mean_comb_run H expandA J N L a s (k (rep z.1)) (nx z.1, z.2)
        (fun o st => bad H (pubOf a s) [(msg, sig z.1)] o st)
      dsimp only at e2
      rw [← e2, ← mean_add]
      refine mean_mono _ fun e _ => ?_
      rw [e1, add_comm]
      exact bad_cons H (pubOf a s) _ _ _ _
  refine (mean_mono _ fun z hz => add_le_add (hpt z hz) (le_of_eq (by rw [hset]))).trans ?_
  rw [mean_add_const, mean_add]
  refine (add_le_add (add_le_add le_rfl ((mean_map Z Prod.fst _).symm.trans_le hΨ)) le_rfl).trans (le_of_eq ?_)
  rw [show N - n = (N - (n + 1)) + 1 by omega]
  push_cast
  ring

/-- One step of the run. -/
theorem step_bound (x : Ask) (k : x.Reply → Run) (u : State × List (Bytes × Option Sig)) :
    mean (cw H expandA J N L a s x u) (fun r => mean (lawWith (cw H expandA J N L a s) (k r.1) r.2)
        (fun e => bad H (pubOf a s) r.2.2 e.1 e.2.1) + ((N - r.2.1.settled : ℕ) : ℝ≥0∞) * (L * 2⁻¹ ^ 25600)) ≤
      mean (cw H expandA J N L a s x u) (fun r => mean (lawWith (cw H expandA J N L a s) (k r.1) r.2)
        (fun e => bad H (pubOf a s) u.2 e.1 e.2.1)) + ((N - u.1.settled : ℕ) : ℝ≥0∞) * (L * 2⁻¹ ^ 25600) := by
  cases x with
  | nonce msg ν X =>
    refine step_quiet H expandA J N L a s _ k u ?_
    simp only [host]
    split
    · exact callsIn_bind _ (callsIn_sample _ _) fun _ => callsIn_pure _ _
    · exact callsIn_pure _ _
  | attempt msg ν P =>
    rcases hn : u.1.nonces (muOf H (pubOf a s) msg, ν) with _ | nr
    · refine step_quiet H expandA J N L a s _ k u ?_
      simp only [host, hn]
      exact callsIn_pure _ _
    by_cases hc : u.1.settled < N ∧ nr.count < 1024 ∧ u.1.ResolvedBelow (muOf H (pubOf a s) msg) ν
    swap
    · refine step_quiet H expandA J N L a s _ k u ?_
      simp only [host, hn, resolved_approved]
      rw [if_neg hc]
      exact callsIn_pure _ _
    by_cases hl : nr.found.isSome ∨ u.1.SignedBelow (muOf H (pubOf a s) msg) ν
    · refine step_quiet H expandA J N L a s _ k u ?_
      simp only [host, hn, resolved_approved, signed_approved]
      rw [if_pos hc]
      refine callsIn_bind _ ?_ fun _ => callsIn_pure _ _
      simp only [ansC]
      rw [if_pos hl]
      exact callsIn_bind _ (callsIn_sample _ _) fun _ => callsIn_pure _ _
    rw [cw, law_comb_attempt H expandA J N L a s msg ν P u nr hn hc hl, mean_map, mean_map]
    refine step_call H expandA J N L a s _
      (fun w => some (shownOf H (image a.2 s) (muOf H (pubOf a s) msg) nr
        (nr.found.isSome ∨ u.1.SignedBelow (muOf H (pubOf a s) msg) ν) (nr.X, w, false)))
      (fun w => next H (image a.2 s) { u.1 with approved := msg :: u.1.approved } (muOf H (pubOf a s) msg) ν nr
        (nr.found.isSome ∨ u.1.SignedBelow (muOf H (pubOf a s) msg) ν) (nr.X, w, false))
      Prod.snd msg k u u.1.settled hc.1 (fun z hz => ?_) (fun w => rfl) ?_
    · rcases mem_law_leaves (serve_sim H expandA L a s _ _ _ _ _ msg _ u.2) hz with ⟨h1, -⟩ | h1
      · exact Or.inl h1
      · exact Or.inr h1
    · rw [sim_fst]
      exact dropped_le H J N L a s k _ msg ν P nr _ hl

/-- **The bad event over a run.** The forgery is an answer of the signer that the log gained during the run and the game
did not give, with chance at most `L/2^25600` for each attempt still to settle. -/
theorem bad_run (p : Run) (u : State × List (Bytes × Option Sig)) :
    mean (lawWith (cw H expandA J N L a s) p u) (fun r => bad H (pubOf a s) r.2.2 r.1 r.2.1) ≤
      mean (lawWith (cw H expandA J N L a s) p u) (fun r => bad H (pubOf a s) u.2 r.1 r.2.1) +
        ((N - u.1.settled : ℕ) : ℝ≥0∞) * (L * 2⁻¹ ^ 25600) := by
  induction p generalizing u with
  | ret o => simp only [lawWith, mean_pure]; exact le_self_add
  | draw q k ih =>
    simp only [lawWith, mean_bind]
    rw [← mean_add_const]
    exact mean_mono q fun b _ => ih b u
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    exact (mean_mono _ fun r _ => ih r.1 r.2).trans (step_bound H expandA J N L a s x k u)
end Bad

/-! ## The last game against the strong stock game -/
section Top
variable (H : Bytes → Out) (expandA : Rho → Mat) (J : Party) (N L : ℕ) (B : Forger)

/-- The strong stock game that the reduction plays, for one seed and key. -/
def stockRun (a : Rho × Mat) (s : Pair) : ℝ≥0∞ :=
  mean (law ((toStock H expandA J N B L (a, image a.2 s)).serve
    (((World.plain H expandA).mldsa true Stock.key L 55).oracle (a, s)) [])) fun r =>
    valid H (pubOf a s) r.1 * ind ((r.1.1, some r.1.2) ∉ r.2)

theorem stock_eq : (World.plain H expandA).suf65 true L (toStock H expandA J N B L) =
    (Gyre.Online.overKeys expandA (stockRun H expandA J N L B)).toReal := by
  refine congrArg ENNReal.toReal ?_
  refine (mean_ind_true _).symm.trans ((congrArg (fun z => mean (law z) ind) (Law.bind_assoc ..)).trans ?_)
  refine (Gyre.Online.law_matrix H expandA _ _).trans (congrArg _ (funext fun rho => ?_))
  refine (Gyre.Online.law_sample_mean _ _ _).trans (congrArg _ (funext fun s => ?_))
  refine (congrArg (mean · ind) (Gyre.Online.law_bind' ((toStock H expandA J N B L
    ((rho, expandA rho), image (expandA rho) s)).serve
    (((World.plain H expandA).mldsa true Stock.key L 55).oracle ((rho, expandA rho), s)) []) _)).trans
    ((mean_bind _ _ _).trans (congrArg _ (funext fun r => ?_)))
  refine (congrArg (mean · ind) (Gyre.Online.law_bind' (accepts (fixedHash H) 55 _ r.1.1 r.1.2) _)).trans ?_
  dsimp only [valid]
  rw [mean_bind, ← mean_ind_true, ← mean_mul_const]
  exact congrArg _ (funext fun b => by
    rw [← ind_and]; exact (congrArg (mean · ind) (Gyre.Online.law_ret _)).trans (mean_pure _ _))

/-- The reduction's run in the stock game is a run beside the log. -/
theorem stockRun_eq (a : Rho × Mat) (s : Pair) : stockRun H expandA J N L B a s =
    mean (lawWith (cw H expandA J N L a s) (B (a, image a.2 s)) (State.empty, [])) fun r =>
      valid H (pubOf a s) r.1 * ind ((r.1.1, some r.1.2) ∉ r.2.2) := by
  have e1 : (toStock H expandA J N B L (a, image a.2 s)).serve (orc H expandA L a s) [] =
      (fun r => (r.1, r.2.2)) <$> (B (a, image a.2 s)).serve (comb H expandA J N L a s) (State.empty, []) := by
    show (Prod.fst <$> (B (a, image a.2 s)).serve (host H J N (pubOf a s) (image a.2 s) (ansC H J L a s))
      State.empty).serve (orc H expandA L a s) [] = _
    rw [serve_map, serve_serve_pair, Functor.map_map]
    rfl
  unfold stockRun
  calc _ = mean (law ((toStock H expandA J N B L (a, image a.2 s)).serve (orc H expandA L a s) [])) (fun r =>
        valid H (pubOf a s) r.1 * ind ((r.1.1, some r.1.2) ∉ r.2)) := rfl
    _ = _ := by
        rw [e1, Gyre.Online.law_map, mean_map, serve_mean_closed]
        rfl

/-- The last game's run is a run beside the log. -/
theorem chance_eq (a : Rho × Mat) (s : Pair) :
    chance H J N B (fun a s => maskAns H J L a s N) a s =
      mean (lawWith (cw H expandA J N L a s) (B (a, image a.2 s)) (State.empty, [])) fun r =>
        wins H (pubOf a s) r.1 (r.2.1, []) := by
  have e1 := lawWith_abs Prod.fst
    (h' := fun x st => law (host H J N (pubOf a s) (image a.2 s) (maskAns H J L a s N) x st))
    (fun x u => host_of H J N (pubOf a s) (image a.2 s) (maskAns H J L a s N) x u) (B (a, image a.2 s)) (State.empty, [])
  have e2 := lawWith_abs Prod.fst (h' := hv H J N L a s) (fun x u => comb_fst H expandA J N L a s x u)
    (B (a, image a.2 s)) (State.empty, [])
  have e3 : (fun x st => law (host H J N (pubOf a s) (image a.2 s) (maskAns H J L a s N) x st)) = hv H J N L a s := by
    funext x st
    unfold hv
    rw [host_cap H J N (pubOf a s) (image a.2 s) (ans' := ansV H J L a s) (fun j hj => ?_) x st]
    funext late X prev P msg mu
    simp only [maskAns, ansV, if_pos hj]
  calc _ = mean ((lawWith (kHost H J N (pubOf a s) (image a.2 s) (Kern.of (maskAns H J L a s N))) (B (a, image a.2 s))
          (State.empty, [])).map fun r => (r.1, r.2.1)) (fun r => wins H (pubOf a s) r.1 (r.2, [])) :=
        (mean_map _ _ _).symm
    _ = mean (lawWith (hv H J N L a s) (B (a, image a.2 s)) State.empty) (fun r => wins H (pubOf a s) r.1 (r.2, [])) := by
        rw [e1, e3]
    _ = _ := by rw [← e2, mean_map]; rfl

/-- A win of the game is a win of the strong stock game, or the forgery is in the log and the game did not give it. -/
theorem win_le (pk : PK) (o : Bytes × Sig) (st : State) (log : List (Bytes × Option Sig))
    (h : ∀ e ∈ log, e.1 ∈ st.approved) :
    wins H pk o (st, []) ≤ valid H pk o * ind ((o.1, some o.2) ∉ log) + bad H pk log o st := by
  unfold wins bad
  by_cases hin : (o.1, some o.2) ∈ log
  · rw [ind_neg (not_not.2 hin), mul_zero, zero_add]
    refine (mul_le_mul' (valid_le_one H pk o) (ind_mono fun hw => ⟨hin, ?_⟩)).trans (one_mul _).le
    exact hw.1.resolve_left (not_not.2 (h _ hin))
  · rw [ind_pos hin, mul_one]
    exact (mul_le_of_le_one_right' (ind_le_one _)).trans le_self_add

/-- **The end, for one seed and key.** -/
theorem end_le (a : Rho × Mat) (s : Pair) :
    chance H J N B (fun a s => maskAns H J L a s N) a s ≤ stockRun H expandA J N L B a s + N * (L * 2⁻¹ ^ 25600) := by
  rw [chance_eq H expandA J N L B a s, stockRun_eq H expandA J N L B a s]
  have hinv := lawWith_inv (h := cw H expandA J N L a s) (Inv := fun u => ∀ e ∈ u.2, e.1 ∈ u.1.approved)
    (fun x u hu r hr => comb_inv H expandA J N L a s x u hu r hr) (B (a, image a.2 s)) (s := (State.empty, []))
    (by simp)
  have hb := bad_run H expandA J N L a s (B (a, image a.2 s)) (State.empty, [])
  simp only [bad_nil, mean_const, zero_add] at hb
  refine (mean_mono _ fun r hr => win_le H (pubOf a s) r.1 r.2.1 r.2.2 (hinv r hr)).trans ?_
  rw [mean_add]
  refine add_le_add le_rfl (hb.trans (le_of_eq ?_))
  simp [State.empty]
end Top

/-- **The end of the mask phase.** The last game is the reduction's run in the strong stock game, but for answers of the
signer that no attempt showed, each the forgery with chance at most `L/2^25600`. -/
theorem endPhase : EndPhase := by
  intro H expandA J N L B _hL
  dsimp only
  rw [maskGame, pr_gameWith, stock_eq]
  have hle : Gyre.Online.overKeys expandA (chance H J N B fun a s => maskAns H J L a s N) ≤
      Gyre.Online.overKeys expandA (stockRun H expandA J N L B) + N * (L * 2⁻¹ ^ 25600) := by
    unfold Gyre.Online.overKeys
    rw [← mean_add_const]
    refine mean_mono _ fun rho _ => ?_
    rw [← mean_add_const]
    exact mean_mono _ fun s _ => end_le H expandA J N L B (rho, expandA rho) s
  have hc : ((N : ℝ≥0∞) * (L * 2⁻¹ ^ 25600)) ≠ ⊤ := by
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top N) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top L) ?_)
    exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.2 two_ne_zero)
  have hs : Gyre.Online.overKeys expandA (stockRun H expandA J N L B) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (Gyre.Online.overKeys_le_one _ fun _ _ =>
      mean_le_one _ fun _ => mul_le_one' (valid_le_one H _ _) (ind_le_one _))
  have last := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hs, hc⟩) hle
  rw [ENNReal.toReal_add hs hc] at last
  have hcr : ((N : ℝ≥0∞) * (L * 2⁻¹ ^ 25600)).toReal = (N : ℝ) * L / 2 ^ 25600 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
    field_simp
  rw [hcr] at last
  exact last
end Stateless.Listed
