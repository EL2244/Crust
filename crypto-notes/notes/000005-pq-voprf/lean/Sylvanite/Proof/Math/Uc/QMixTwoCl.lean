import Sylvanite.Proof.Math.Uc.QMixTwoGen
import Sylvanite.Proof.Math.Quantum.ClientAttempt
import Sylvanite.Proof.Math.Quantum.ViaCores
import Sylvanite.Proof.Math.Final.TransferVia
import Sylvanite.Proof.Math.Final.Played
import Sylvanite.Proof.Math.Final.ClientKey
/-! Typed jobs, lowered entries, and one session with simulated proofs. -/
open ENNReal
set_option linter.unusedSectionVars false
namespace Sylvanite.Final.Uc
open Quantum Privacy Suite Bridge Seeding
open Sylvanite.Comp hiding pure

section Lower
variable {Bq A Q : Type} {R : Q → Type} [Fintype A] [Nonempty A] [DecidableEq Bq] [DecidableEq Q]
  (β : Bridge Bq A Q R)

theorem eval_readAll' (O : Bq → A) (q : Q) : (β.readList q Finset.univ.toList).eval O =
    PMF.pure fun j => O (β.enc ⟨q, j⟩) := by
  have : ∀ is, (β.readList q is).eval O =
      PMF.pure fun j => if j ∈ is then O (β.enc ⟨q, j⟩) else Classical.arbitrary A := by
    intro is
    induction is with
    | nil => simp [readList]
    | cons i is ih =>
      simp only [readList, eval_query, eval_map, ih, PMF.pure_map]
      congr 1; funext j
      by_cases e : j = i
      · subst e; simp
      · simp [e]
  simpa using this Finset.univ.toList

theorem eval_restOf (H T) (q : Q) :
    (restOf β q).eval (β.toLocal.Φ H T) = PMF.pure (T (.inl q)) := by
  unfold restOf
  split_ifs with h
  · exact congrArg PMF.pure (h.elim _ _)
  · rw [eval_map, eval_readAll', PMF.pure_map]
    simp only [toLocal, dec_enc, Option.elim]
    exact congrArg (fun p => PMF.pure p.2) ((β.split q).apply_symm_apply _)

theorem eval_lowerLog (H T) (E : Log Q R) : ∃ E', (lowerLog β E).eval (β.toLocal.Φ H T) = PMF.pure E' ∧
    E'.overlay (β.toLocal.Φ H T) = β.toLocal.Φ (E.overlay H) T := by
  induction E with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons e E ih =>
    obtain ⟨E', h1, h2⟩ := ih
    obtain ⟨q, r⟩ := e
    refine ⟨_, by simp only [lowerLog, eval_bind, eval_restOf, PMF.pure_bind, eval_map, h1, PMF.pure_map]; rfl, ?_⟩
    rw [overlay_append, h2, overlay_cons']
    funext b
    have key : ∀ l : List (β.I q), Log.get (R := RB Bq A)
        (l.map fun i => ⟨β.enc ⟨q, i⟩, (β.split q).symm (r, T (.inl q)) i⟩) b =
        (l.find? fun i => β.enc ⟨q, i⟩ = b).map ((β.split q).symm (r, T (.inl q))) := by
      intro l
      induction l with
      | nil => rfl
      | cons i l ih =>
        by_cases e : β.enc ⟨q, i⟩ = b
        · subst e; simp
        · rw [List.map_cons, Log.get_cons_ne (Ne.symm e), ih]; simp [e]
    rw [Log.overlay, key]
    cases f : Finset.univ.toList.find? fun i => β.enc ⟨q, i⟩ = b with
    | some i =>
      obtain rfl : β.enc ⟨q, i⟩ = b := by simpa using List.find?_some f
      simp [toLocal, dec_enc]
    | none =>
      have f' : ∀ i, β.enc ⟨q, i⟩ ≠ b := by simpa using f
      simp only [Option.map_none, Option.getD_none, toLocal]
      cases e : β.dec b with
      | none => rfl
      | some x =>
        have : x.1 ≠ q := by
          rintro rfl; exact f' x.2 (β.dec_eq_some e)
        simp [Function.update_of_ne this]
end Lower

theorem run_patch {Q α : Type} {R : Q → Type} [DecidableEq Q] (c : Comp (AP R) APR α) (H : ∀ q, R q) :
    ((c.sim patch []).eval H).map (fun o => (o.1, o.2.overlay H)) = c.run tabP H := by
  rw [eval_sim]
  refine run_map_state' (h := fun q s => (patch q s).eval H) (Log.overlay · H) ?_ c []
  rintro (q | ⟨q, r⟩) P
  · cases e : P.get q <;> simp [patch, tabP, e, Log.overlay, PMF.pure_map]
  · simp [patch, tabP, PMF.pure_map, overlay_cons']

section Jobs
variable {Q Q' Leak : Type} {R : Q → Type} {R' : Q' → Type} (S : Scheme (Q ⊕ Q') (SumR R R') Leak)

/-- The jobs on typed queries. -/
noncomputable def workT (b : S.CK → Bytes → List Bytes → Comp (Q ⊕ Q') (SumR R R') (Leak × Option (Bytes × S.St))) :
    ∀ g : Job Q S.CK S.St, S.Servers × S.Clients →
      Comp (Q ⊕ Q') (SumR R R') (g.Ans R Leak × (S.Servers × S.Clients))
  | .hash q, s => (·, s) <$> ask (R := SumR R R') (.inl q)
  | .validate pk r, s => (·, s) <$> S.validate pk r
  | .stored sh r, s => (·, s) <$> S.stored sh r
  | .start ck t xs, s => (·, s) <$> b ck t xs
  | .finish x r, s => (·, s) <$> S.finalize x r
  | .out (.hash _ h), _ => h.elim
  | .out (.key src), s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.key src) s.1
  | .out (.corrupt i), s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.corrupt i) s.1
  | .out (.upkeep i), s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.upkeep i) s.1
  | .out (.eval i t r), s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.eval i t r) s.1
  | .out (.value i t x), s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.value i t x) s.1
  | .out (.check i t x y), s => (fun o => (o.1, o.2, s.2)) <$> S.servers (.check i t x y) s.1
  | .out (.cli q), s => (fun o => (o.1, s.1, o.2)) <$> S.clients ⊤ q s.2

variable [DecidableEq Q] {ι : ∀ q, Comp Q R (SumR R R' q)} (hι : ∀ q, ι (.inl q) = ask q)
include hι in
theorem work_eq (b st) (g : Job Q S.CK S.St) (s)
    (h : ∀ ck t xs, g = .start ck t xs → st ck t xs = (·, []) <$> (b ck t xs).subst ι) :
    work (S.lower ι) st g s = (·, []) <$> (workT S b g s).subst ι := by
  rcases g with q | _ | _ | ⟨ck, t, xs⟩ | _ | (⟨_, h'⟩ | _ | _ | _ | _ | _ | _ | _)
  case start => simp [work, workT, h _ _ _ rfl]
  case out.hash => exact h'.elim
  case hash => simp [work, workT, hι]
  all_goals simp only [work, workT, parties, subst_map, Functor.map_map, ← Scheme.lower_servers ι S,
    ← Scheme.lower_clients ι S]

theorem workT_cost {X cKey cLoad cBlind cB cEval cFin cVal} (h : S.Costs X cKey cLoad cBlind cEval cFin cVal)
    (hB : cBlind ≤ cB) {b} (hb : ∀ ck t xs, (b ck t xs).QBound cB) (g s) :
    (workT S b g s).QBound (g.cost cKey cLoad cB cEval cFin cVal) := by
  rcases g with q | _ | _ | ⟨ck, t, xs⟩ | _ | (⟨_, h⟩ | src | _ | _ | _ | _ | _ | q)
  case out.hash => exact h.elim
  · exact (Cost.ask _).map _
  · exact (h.validate ..).map _
  · exact (h.stored ..).map _
  · exact (hb ..).map _
  · exact (h.finalize ..).map _
  case out.cli =>
    refine ((S.qbound_clients ⟨h.validate, h.stored, h.blind, h.finalize⟩ ⊤ q _).map _).mono ?_
    cases q <;> simp [Job.cost, Cli.wLoad, Cli.wStart, Cli.wFinish, hB]
  all_goals
    refine ((Scheme.cost_servers h _ _ rfl rfl).map _).mono ?_
    simp [Job.cost, Scheme.wServe, Srv.wKey, Srv.wUpkeep, Srv.wEval, Srv.wValue, Srv.wCheck,
      Srv.wSession, add_comm]
end Jobs

/-- The simulator whose meaning is the code. -/
noncomputable def simOfCode {St Ctx Wit} {Y : ProofSys St Ctx Wit} {X : Y.Sim} (code : X.Code) : Y.Sim :=
  { X with sim := fun st ctx ρ z L => (code st ctx ρ z).run roP L }

section Session
variable {S : Suite} {X : S.cl.Sim} {code : X.Code} {cs cp cv : ℕ} {δ : ℕ → ℝ≥0∞} {ε₂ : ℝ≥0∞}
  {M : Reg S.cl.Q} {T : ℕ} (ck : S.ClientKey) (tag : S.H.Tag) {h : Fin S.P.e → S.P.F}

theorem inGame_sim (p) : inGame (M := M) (simAttempt code ck tag h p) = attemptV code ck tag h p := by
  simp only [simAttempt, attemptV, inGame, subst_bind, subst_coin]
  congr 1; funext o; cases o
  · rfl
  · exact subst_map ..

theorem simAttempt_cost (hc : ∀ st ctx ρ z, (code st ctx ρ z).QBound cs) (p) :
    (simAttempt code ck tag h p).QBound cs :=
  (Cost.coin _ 0).bind' (m := cs) (fun | none => .pure _ _ | some _ => (hc ..).map _) (by omega)

theorem oneAttempt_cost (hc : ∀ st ctx ρ z, (code st ctx ρ z).QBound cs) (xs x) :
    (oneAttempt code ck tag h xs x).QBound cs :=
  (Cost.coin _ 0).bind' (m := cs) (fun _ => (simAttempt_cost ck tag hc _).map _) (by omega)

variable (hZ : (simOfCode code).QZK code (fun _ _ _ => True) cs δ) (hS : S.ShortWhp ε₂)
  (hh : ∀ b, Neg.nsq (S.P.short (h b)) ≤ S.P.Fh2)
include hZ hS hh

theorem one_qcc (xs x) : QCC (M := M) all (δ T + ε₂) T T (Quantum.hon (S.blindAttempt ck tag xs h x))
    (inGame (oneAttempt code ck tag h xs x)) := by
  classical
  unfold Suite.blindAttempt oneAttempt
  rw [Quantum.hon_bind, Quantum.hon_coin]
  erw [inGame, subst_bind, subst_coin]
  refine QCC.coin_supp _ fun sel _ => ?_
  have h0 := attemptZ_qcc (M := M) (T := T) ck tag hZ hS hh (S.slotX x sel) fun c => S.P.slots c.w
  have e0 : attemptV (M := M) (X := simOfCode code) code ck tag h
      (S.view (simOfCode code) ck tag h (S.slotX x sel) fun c => S.P.slots c.w) =
      attemptV code ck tag h (S.view X ck tag h (S.slotX x sel) fun c => S.P.slots c.w) := by
    have : S.view (simOfCode code) ck tag h (S.slotX x sel) (fun c => S.P.slots c.w) =
        S.view X ck tag h (S.slotX x sel) fun c => S.P.slots c.w :=
      congrArg (PMF.bind _) (funext fun o => by cases o <;> rfl)
    rw [this]
    exact congrArg (Bind.bind _) (funext fun o => by cases o <;> rfl)
  rw [e0] at h0
  have h1 := h0.map
    (Option.map fun r => (r.1, (⟨ck.kid, tag, xs, r.1.ct, sel, S.blindOf (S.slotX x sel) r.2⟩ : S.ClientState)))
  rw [← inGame_sim] at h1
  refine QCC.wl (.of_eq ?_) (h1.wr (.of_eq (subst_map ..).symm))
  rw [attemptZ, Quantum.hon_bind, Quantum.hon_bind, Quantum.hon_coin, map_def, bind_assoc']
  congr 1; funext oc
  cases oc with
  | none => rfl
  | some c =>
    simp only [Quantum.hon_bind, bind_assoc']
    congr 1; funext o
    cases o with
    | none => rfl
    | some π => simp only [Option.bind]; split_ifs <;> rfl

theorem retry_one (hC : S.cl.Costs cp cv) (hcs : cp ≤ cs) (xs x) (n : ℕ) {TL TK : ℕ}
    (hT : TL + n * cs + TK ≤ T) :
    QCC (M := M) all (n * (δ T + ε₂)) TL TK (Quantum.hon (retryN (S.blindAttempt ck tag xs h x) n))
      (inGame (retryN (oneAttempt code ck tag h xs x) n)) := by
  have ci : ∀ {α} {c : Comp (AP S.cl.R) APR α} {m}, c.QBound m → (inGame (M := M) c).Cost (wq all) m :=
    fun hc => Cost.subst (w := fun _ => 1) (fun x => (Cost.ask _).mono (by
      cases x <;> simp [wq, weight])) hc
  induction n generalizing TL with
  | zero => exact (WE.refl _).qcc
  | succ n ih =>
    rw [add_mul, one_mul] at hT
    have a := (one_qcc (M := M) (T := T) ck tag hZ hS hh xs x).budget
      (TL' := TL) (TK' := n * cs + TK) (by omega) (by omega)
    have gb : ∀ {α β} (c : Comp (AP S.cl.R) APR α) (k : α → Comp (AP S.cl.R) APR β),
        inGame (M := M) (c >>= k) = inGame c >>= fun a => inGame (k a) := fun _ _ => subst_bind ..
    rw [retryN, retryN, Quantum.hon_bind, gb]
    refine QCC.mono ((a.left (m := n * cs) fun o => Quantum.hon_cost ?_).trans (δ := n * (δ T + ε₂)) ?_)
      (le_of_eq (by push_cast; ring))
    · cases o
      · exact ((retryN_qbound (blindAttempt_qbound hC ..) n).mono (by gcongr)).map _
      · exact .pure _ _
    refine QCC.right (ci (oneAttempt_cost (code := code) ck tag hZ.cost ..)) fun o => ?_
    cases o with
    | some r => exact .of_eq rfl
    | none =>
      exact QCC.wl (.of_eq (Quantum.hon_map ..)) (((ih (TL := TL + cs) (by omega)).map
        fun r => (r.1 + 1, r.2)).wr (.of_eq (subst_map ..).symm))
end Session

section Two
open Nizk
variable {St Wit Coins Msg Part Leaf X D : Type} [Inhabited D] [Inhabited X] [Inhabited Msg]
  [Inhabited Leaf] [Fintype D] [Fintype X] [Fintype Coins] [Nonempty Coins]
  [DecidableEq (Q St Msg Leaf D)] {P : Iop St Wit Coins Msg Part Leaf X}

theorem cost_progAll {Q : Type} {R : Q → Type} (E : Log Q R) : (progAll E).QBound E.length := by
  induction E with
  | nil => exact .pure _ _
  | cons e E ih => exact ih.bind fun _ => Cost.ask _

theorem cost_pinned {α} (h : D) (x : X) {c : Comp (Q St Msg Leaf D) (Ans St Msg Leaf D X) α} {n}
    (P : Iop St Wit Coins Msg Part Leaf X) (hc : c.QBound n) (E) :
    (reads (c.sim (pin true h x) E) >>= fun o => (fun _ => o.1) <$> progAll o.2).QBound (n + E.length) := by
  induction hc generalizing E with
  | pure a n => exact ((cost_progAll E).map _).mono (by omega)
  | sample p k n _ ih => exact .sample _ _ _ fun b => ih b E
  | query q k n _ ih =>
    rw [sim_query]
    rcases pin_cases (P := P) true h x q with ⟨-, r, e, -⟩ | ⟨-, r, e, -⟩ | ⟨-, -, e⟩ <;> rw [e]
    · exact (ih _ _).mono (by simp; omega)
    · exact (ih _ _).mono (by simp; omega)
    · exact Cost.mono (.query _ _ _ fun r => ih r E) (by omega)

theorem cost_two (st x w) :
    (P.two (D := D) st x w).QBound (2 * 2 ^ P.logN + 2 * P.n + P.maxNonce + 2) :=
  Cost.mono (.query _ _ (2 * 2 ^ P.logN + 2 * P.n + P.maxNonce + 1) fun h₀ => .sample _ _ _ fun ch =>
    (cost_pinned ch.2 x P ((P.runs_body st w).cost ch.1 h₀) []).mono (by rw [List.length_nil]; omega)) (by omega)

/-- The same with the numbers named, so that no kernel unfolds them. -/
theorem cost_two_of (st x w) {a n m b : ℕ} (ha : P.logN = a) (hn : P.n = n) (hm : P.maxNonce = m)
    (hb : b = 2 * 2 ^ a + 2 * n + m + 1) : (P.two (D := D) st x w).QBound (b + 1) := by
  subst ha hn hm hb
  exact cost_two ..
end Two

end Sylvanite.Final.Uc
