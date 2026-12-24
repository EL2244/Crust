import Rep3.EndToEnd.OracleGame
import Rep3.EndToEnd.Count
/-! The forger with oracles: its game under a fixed hash function, and its calls. -/
namespace Faest.Rep3.E2E.Oracle
open Prog hiding pure bind
open BlackBox Scenario
variable {α β : Type}

section
variable {G : Group} (H : Hash G.C.P.M)

def isHash : Static.Call G → Bool | .ro _ => true | _ => false

theorem answer_none {p : Prog (Static.Api G) α} (h : p.AtMost isHash 0) : p.lift (S := Static.Api G) (answering H) = p := by
  induction p with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i (h i))
  | query q k ih =>
    cases q with
    | ro => exact absurd ((atMost_query.1 h).1 rfl) (by decide)
    | _ => exact congrArg (Prog.query _) (funext fun r => ih r ((atMost_query.1 h).2 r))

theorem answer_run (E : Static.Setup G) (F k pk lbl sh) (X : Prog (Static.Api G) α) (t ring) :
    fix H (((X.lift (S := Static.Api G) (answering H)).simulate (Static.oracles E k pk lbl sh) t).simulate (Static.realPrf F) ring) =
      fix H ((X.simulate (Static.oracles E k pk lbl sh) t).simulate (Static.realPrf F) ring) := by
  induction X generalizing t ring with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i t ring)
  | query q k ih =>
    cases q with
    | ro q => exact ih _ t ring
    | _ =>
      simp only [lift_query, answering, simulate_bind, simulate_query, fix_bind, ih]
      rw [simulate_ask (S := Static.Api G)]

theorem answer_game (E : Static.Setup G) (F strong) (B : Static.Forger G) :
    probWith H (Static.game E F strong fun pk sh => (B pk sh).lift (S := Static.Api G) (answering H)) = probWith H (Static.game E F strong B) := by
  show (fix H _).prob = (fix H _).prob
  simp only [Static.game, Static.withPrf, Static.experiment, Static.play, bind_eq, simulate_bind, fix_bind, answer_run]

end

variable {D : Scenario} (M : Simulation D.C)

theorem others0 {c : Static.Call (trio D.C) → Bool} (h : ∀ q, c q = true → isHash q = true) (pk leak q s) :
    AtMost (S := D.Ideal) c (D.simulatedParties M pk leak q s) 0 := by
  have no (q) (e : isHash q = false) : c q = false := Bool.eq_false_iff.2 fun x => by simp [h q x] at e
  exact Count.passed D M (p := fun _ => false) (fun _ _ => no _ rfl) (fun _ _ _ => no _ rfl) (fun _ _ _ _ _ _ => h _)
    (fun _ _ _ _ _ => h _) (fun _ _ _ => h _) pk leak q s

section
variable {H : Hash D.C.P.M} (a : Agree H D.H)

theorem generated_eq {S} (pk sh n) : (under D H).generated (S := S) pk sh n = D.generated pk sh n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [generated, ih]

theorem move_eq (pk leak m s) : (under D H).simulatedMove M pk leak m s = D.simulatedMove M pk leak m s := by
  have r (I) : (under D H).record M (S := D.Ideal) bits m I = D.record M bits m I := by
    obtain ⟨job, x, _⟩ := m
    cases x <;> rfl
  have b (n x y z) : Fixed.maybeRun (under D H) pk leak n x y z = Fixed.maybeRun D pk leak n x y z := by
    have e : (under D H).runBatch = D.runBatch := by delta runBatch runBatch.match_1 runBatch.match_4 runBatch._sparseCasesOn_1; rfl
    cases x <;> cases y <;> cases z <;> simp only [Fixed.maybeRun, e]
  simp only [Fixed.simulatedMove_eq, r, b]
  rfl

include a

theorem simulated_eq (pk leak q s) : (D.oracleSimulated M pk leak (.inl q) s).lift (S := D.Ideal) (answering (G := trio D.C) H) =
    (under D H).simulatedParties M pk leak q s := by
  have e : (under D H).dummyOwner = D.dummyOwner := rfl
  have z := answer_none (G := trio D.C) H (others0 M (fun _ => id) pk leak q s)
  cases q with
  | round1 ses i Q msg key =>
    simp only [oracleSimulated, simulatedParties, ready_eq a, e]
    rw [← label_eq a pk]
    split <;> rfl
  | join job i ident =>
    refine z.trans ?_
    cases job with
    | keyGen => simp only [simulatedParties, move_eq]
    | presign b nonce =>
      have e' : (under D H).starting = D.starting := rfl
      simp only [simulatedParties, move_eq, holding_eq, e, e']
      cases D.holding (D.dummyOwner pk) s.memory i <;> cases D.starting s.memory.started b nonce i <;> rfl
  | _ =>
    refine z.trans ?_
    simp only [simulatedParties, move_eq, ready_eq a, e]

theorem forger_eq (A : OracleAdversary D.C) : (fun pk sh => (D.oracleForger M A pk sh).lift (S := D.Ideal) (answering (G := trio D.C) H)) =
    (under D H).forger M fun start => fixing H (A start) := by
  have run (pk leak) (X : Prog (AndHash (Api D.C) D.C.P.M) (Bits × List Bits)) (s) :
      (X.simulate (D.oracleSimulated M pk leak) s).lift (S := D.Ideal) (answering (G := trio D.C) H) =
        (fixing H X).simulate ((under D H).simulatedParties M pk leak) s := by
    induction X generalizing s with
    | pure a => rfl
    | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i s)
    | query q k ih =>
      cases q with
      | inl q => simp only [simulate_query, lift_bind, simulated_eq M a, ih]; rfl
      | inr q =>
        simp only [simulate_query, oracleSimulated]
        split
        · exact ih _ s
        next r => exact a q (by simpa using r) ▸ ih _ s
  funext pk sh
  simp only [oracleForger, Scenario.forger, bind_eq, pure_eq, lift_bind, run, generated_eq, lift_pure,
    answer_none (G := trio D.C) H (Count.generated0 D ..)]

end

/-! ## Its calls -/

def budget (D : Scenario) (qh : Tag → Nat) (qr qs : Nat) : Static.Budget :=
  { D.budget qr qs with hash := fun t => if isRandom t then qh t + if t = .H20 then qr else 0 else 0 }

variable {c : Static.Call (trio D.C) → Bool}

theorem digest_count (pk msg) : AtMost (S := D.Ideal) c ((D.C.digest pk msg).lift fun q => ask (S := D.Ideal) (.ro q))
    (if c (.ro ⟨.H20, D.C.z0 pk msg⟩) then 1 else 0) := (atMost_ask (S := D.Ideal) (p := c) (.ro _)).map _

/-- The calls other than hash queries are those of `simulatedParties`. -/
theorem call_count (hc : ∀ q, c (.ro q) = false) (h1 : ∀ a b d e f g, c (.round1 a b d e f) = c (.round1 a b d e g)) (pk leak q s)
    {f : _ → Prog D.Ideal β} {n} (h : AtMost (S := D.Ideal) c ((D.simulatedParties M pk leak q s).bind f) n) :
    AtMost (S := D.Ideal) c ((D.oracleSimulated M pk leak (.inl q) s).bind f) n := by
  cases q with
  | round1 ses i Q msg key =>
    simp only [oracleSimulated, simulatedParties] at h ⊢
    split <;> rename_i r <;> simp only [r, ite_true] at h
    · exact h
    · refine Thr.Count.query0 (S := D.Ideal) (hc _) fun _ => ?_
      have := atMost_query.1 h
      rw [h1] at this
      exact atMost_query.2 this
  | _ => exact h

theorem hash_free (hc : ∀ q, c (.ro q) = false) (pk leak q s) {f : _ → Prog D.Ideal β} {n} (h : ∀ x, AtMost (S := D.Ideal) c (f (x, s)) n) :
    AtMost (S := D.Ideal) c ((D.oracleSimulated M pk leak (.inr q) s).bind f) n := by
  simp only [oracleSimulated]
  split
  · exact Thr.Count.query0 (S := D.Ideal) (hc _) fun _ => h _
  · exact h _

theorem run_count (hs : Count.PerSession D c) (hc : ∀ q, c (.ro q) = false) (pk leak) (X : Prog (AndHash (Api D.C) D.C.P.M) β) {s n}
    (h : Count.Inv D s n) : AtMost (S := D.Ideal) c (X.simulate (D.oracleSimulated M pk leak) s) n := by
  induction X generalizing s n with
  | pure => trivial
  | unif _ _ ih => exact fun i => ih i h
  | query q k ih =>
    cases q with
    | inl q => exact call_count M hc (fun _ _ _ _ _ _ => by rw [hs.round1, hs.round1]) _ _ _ _ (Count.call_count M hs h _ _ q fun _ _ => ih _)
    | inr q => exact hash_free M hc _ _ _ _ fun _ => ih _ h

theorem forger_bounded {A : OracleAdversary D.C} {qh qr qs} (h : A.Bounded qh qr qs) :
    Static.Bounded (D.oracleForger M A) (budget D qh qr qs) := fun pk sh => by
  have wrap {c n} (k : ∀ start leak, AtMost (S := D.Ideal) c ((A start).simulate (D.oracleSimulated M pk leak) {}) n) :
      AtMost c (D.oracleForger M A pk sh) n :=
    Count.bind0 (Count.generated0 D ..) (all_of_forall (P := fun _ => True) (fun _ => trivial) _) fun _ _ => (k _ _).map _
  have go {c n} {p : Call D.C → Bool} (a : ∀ start, AtMost (S := AndHash (Api D.C) D.C.P.M) (Sum.elim p fun _ => false) (A start) n)
      (hc hr hx hy h1 h2 h3) : AtMost c (D.oracleForger M A pk sh) n :=
    wrap fun _ leak => Thr.Count.sim1 (S := AndHash (Api D.C) D.C.P.M) (fun
      | .inl q, s => bind_pure' (D.oracleSimulated M pk leak (.inl q) s) ▸
        call_count M hc hr _ _ _ _ ((Count.passed D M (c := c) (p := p) hx hy h1 h2 h3 _ _ q s).map id)
      | .inr q, s => bind_pure' (D.oracleSimulated M pk leak (.inr q) s) ▸ hash_free M hc _ _ _ _ fun _ => trivial) (a _) _
  have none (start) : AtMost (S := AndHash (Api D.C) D.C.P.M) (Sum.elim (fun _ => false) fun _ => false) (A start) 0 :=
    Thr.Count.congr (atMost_false _ _) fun | .inl _ | .inr _ => rfl
  refine ⟨fun t => wrap fun start leak => ?_, ?_, wrap fun _ _ => run_count M (Count.perSession_check D) (fun _ => rfl) _ _ _ (Count.inv_start D),
    wrap fun _ _ => run_count M (Count.perSession_presign D) (fun _ => rfl) _ _ _ (Count.inv_start D), ?_, ?_⟩
  · have step (q s) : AtMost (S := D.Ideal) (Static.Call.isRO t) (D.oracleSimulated M pk leak q s)
        ((if Sum.elim (fun _ => false) (fun x : Query => decide (x.tag = t)) q then if isRandom t then 1 else 0 else 0) +
          if Sum.elim Call.isRequest (fun _ => false) q then if t = .H20 then 1 else 0 else 0) := by
      have z (q s) : AtMost (S := D.Ideal) (Static.Call.isRO t) (D.simulatedParties M pk leak q s) 0 :=
        others0 M (fun q => by cases q <;> simp [Static.Call.isRO, isHash]) ..
      rcases q with q | q
      · have z := z q s
        cases q with
        | round1 =>
          simp only [oracleSimulated]
          split
          · trivial
          · refine ((digest_count ..).bind (m := 0) fun _ => Thr.Count.query0 (S := D.Ideal) rfl fun _ => atMost_pure _ _).mono ?_
            by_cases e : t = .H20 <;> simp [Static.Call.isRO, Call.isRequest, e, eq_comm (b := t)]
        | _ => exact z.mono (Nat.zero_le _)
      · simp only [oracleSimulated]
        split
        next r =>
          refine (Thr.Count.query1 (S := D.Ideal) fun _ => atMost_pure _ _).mono ?_
          by_cases e : q.tag = t <;> simp [Static.Call.isRO, e]
          simp [← e, r]
        · trivial
    cases r : isRandom t
    · have e : t ≠ .H20 := by rintro rfl; cases r
      simp only [r, e, Bool.false_eq_true, ite_false, ite_self] at step
      exact (Thr.Count.sim1 (S := AndHash (Api D.C) D.C.P.M) (p := fun _ => false) step (atMost_false _ 0) _).mono (Nat.zero_le _)
    · refine (atMost_simulate₂ (S := AndHash (Api D.C) D.C.P.M) step ((h start).1 t r) (h start).2.1 _).mono ?_
      simp only [budget, r, ite_true]
      split <;> omega
  · cases d : D.dealt <;> simp only [budget, Scenario.budget, d, ite_true]
    · apply go none <;> simp [Static.Call.isSign, d]
    · apply go (fun s => (h s).2.2) <;> simp [Static.Call.isSign, Call.isSign]
  · apply go (fun s => (h s).2.1) <;> simp [Static.Call.isRound1, Call.isRequest]
  · apply go (fun s => (h s).2.1) <;> simp [Static.Call.isRound2, Call.isRequest]

end Faest.Rep3.E2E.Oracle
