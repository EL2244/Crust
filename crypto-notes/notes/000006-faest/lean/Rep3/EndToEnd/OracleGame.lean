import Rep3.EndToEnd.OracleMean
import Rep3.EndToEnd.Fixed
import Rep3.EndToEnd.SanityRun
import Potluck.Threshold.Assemble
/-! With fixed functions for the four oracles, the oracle game is the game of `RealGame.lean`. -/
namespace Faest.Rep3.E2E.Oracle
open Prog hiding pure bind
open BlackBox Scenario
open Single.Detach (Det)
variable {m : Nat} {α : Type}

def Agree (H H₀ : Hash m) : Prop := ∀ q, isRandom q.tag = false → H q = H₀ q

theorem agree_merge (H₀ H : Hash m) : Agree (merge H₀ H) H₀ := fun q e => by simp [merge, e]

theorem Agree.same {H H₀ : Hash m} (a : Agree H H₀) {p : Prog (RO m) α} (h : Det BlackBox.Fixed p) : withHash H p = withHash H₀ p := by
  induction p with
  | pure a => rfl
  | unif n k _ => exact False.elim h
  | query q k ih => simp only [withHash, a q h.1]; exact ih _ (h.2 _)

section
variable {C : Ctx} {H H₀ : Hash C.P.M} (a : Agree H H₀)
include a

theorem label_eq (pk) : withHash H (C.label pk) = withHash H₀ (C.label pk) := a.same (fixed_label pk)

theorem readPub_eq : readPub C H = readPub C H₀ := by
  funext pk size opened j
  unfold readPub
  split
  · rfl
  · dsimp only
    rw [a.same]
    exact (fixed_label _).bind fun _ => (fixed_hashComs _).bind fun _ => (fixed_hash .H21 _ _).bind fun _ => fixed_hash .H22 _ _

theorem presignProgram_eq : presignProgram C H = presignProgram C H₀ := by
  funext pk b
  have e (x y j) : Presigning.presig ⟨H, pk, b, x, y⟩ j = Presigning.presig ⟨H₀, pk, b, x, y⟩ j := a.same (fixed_preSign ..)
  simp only [presignProgram, Presigning.opened, Presigning.maskedShares, Presigning.slope, Presigning.secret, Presigning.ticket,
    Presigning.tree, e]
  rfl

end

theorem listing_eq {s T sk} {H H₀ : Hash (faest s T sk).P.M} (a : Agree H H₀) (pk b plan masked sched) :
    Presigner.listing (set := s) (T := T) (sk := sk) ⟨H, pk, b, plan, masked, sched⟩ =
      Presigner.listing ⟨H₀, pk, b, plan, masked, sched⟩ := by
  let P : Presigner (faest s T sk) := ⟨H, pk, b, plan, masked, sched⟩
  let P₀ : Presigner (faest s T sk) := ⟨H₀, pk, b, plan, masked, sched⟩
  have hash (t x n) (h : isRandom t = false) : P.hash t x n = P₀.hash t x n := a.same (fixed_hash t x n h)
  have label : P.label = P₀.label := label_eq a pk
  have iv : P.iv = P₀.iv := funext fun _ => by simp only [Presigner.iv, hash .H4 _ _ rfl, label]
  have ch1 : P.ch1 = P₀.ch1 := by funext _ _; simp only [Presigner.ch1, hash .H1 _ _ rfl, hash .H21 _ _ rfl, label]
  have ch2 : P.ch2 = P₀.ch2 := by funext _ _ _; simp only [Presigner.ch2, hash .H22 _ _ rfl, ch1]
  have uh (x) : withHash P.H ((faest s T sk).uhash x) = withHash P₀.H ((faest s T sk).uhash x) := a.same (fixed_uhash x)
  have respond : P.respond = P₀.respond := by funext _ _ _; simp only [Presigner.respond, ch1, ch2]; rfl
  have circuit : P.circuit = P₀.circuit := by funext _; simp only [Presigner.circuit, iv, uh]; rfl
  show P.listing = P₀.listing
  simp only [Presigner.listing, respond, circuit]; rfl

variable {D : Scenario} {H : Hash D.C.P.M} (a : Agree H D.H)
include a

abbrev under (D : Scenario) (H : Hash D.C.P.M) : Scenario := { D with H }

theorem program_eq : (under D H).program = D.program := by
  funext job pk
  cases job
  · rfl
  · exact congrFun (congrFun (presignProgram_eq a) pk) _

omit a in
theorem holding_eq (o s i) : (under D H).holding o s i = D.holding o s i := by cases o <;> rfl

theorem ready_eq (o s ses i) : (under D H).ready o s ses i = D.ready o s ses i := by
  simp only [ready, readPub_eq a, holding_eq]

theorem expand_eq (pk ses i) : (under D H).expand pk ses i = D.expand pk ses i := by
  simp only [expand, label_eq a]

theorem mask_eq (pk r key i) : (under D H).mask pk r key i = D.mask pk r key i := by
  funext j; simp only [Scenario.mask, label_eq a]

attribute [local irreducible] Ctx.sign' Ctx.challenge Ctx.verifyBits' withHash

theorem parties_eq (o q s) : fixing H (D.oracleParties o (.inl q) s) = (under D H).parties o q s := by
  cases q with
  | send | deliver => exact fixing_calling ..
  | join job i ident =>
    refine (fixing_calling ..).trans ?_
    cases job
    · rfl
    next b nonce =>
      have e : (under D H).starting = D.starting := rfl
      simp only [parties, expand_eq a, holding_eq, e]
      cases D.holding o s i <;> cases D.starting s.started b nonce i <;> rfl
  | sign msg rho =>
    cases o
    · rfl
    · simp only [oracleParties, parties, bind_eq, fixing_bind, fixing_hashing H (Fixed.noCoin_sign ..)]; rfl
  | round1 ses i Q msg key =>
    simp only [oracleParties, parties, ready_eq a]
    rcases D.ready o s ses i with _ | ⟨pk, ch2⟩
    · rfl
    dsimp only
    split
    · rfl
    simp only [bind_eq, fixing_bind, fixing_hashing H (Thr.noCoin_digest D.C pk msg), fixing_calling, pure_bind', expand_eq a, mask_eq a]; rfl
  | round2 ses i msg x t =>
    simp only [oracleParties, parties, ready_eq a]
    rcases D.ready o s ses i with _ | ⟨pk, ch2⟩
    · rfl
    simp only [bind_eq, fixing_bind, fixing_hashing H (Thr.noCoin_digest D.C pk msg), fixing_calling, pure_bind', expand_eq a]
    congr 1; funext _
    split
    · rfl
    · simp only [fixing_bind, fixing_hashing H (Thr.noCoin_challenge ..), pure_bind']; rfl

omit a in
theorem wins_eq (o strong out s) : withHash H (D.oracleWins o strong out s) = (under D H).wins o strong out s := by
  have l {α β} (f : α → Prog D.C.O β) (l : List α) : Thr.val H (mapList f l) = l.map fun a => Thr.val H (f a) := by
    induction l <;> simp [mapList, *]
  simp only [oracleWins, wins, withHash_eq, bind_eq, pure_eq, Thr.val_bind, Thr.val_pure, l, List.any_map, holding_eq]
  congr 5; funext i
  dsimp only [Function.comp]
  cases D.holding o s i
  · rfl
  · simp [l, List.all_map]

omit a in
theorem noCoin_wins (o strong out s) : NoCoin (D.oracleWins o strong out s) := by
  refine (noCoin_mapList (fun i => ?_) _).bind fun _ => trivial
  cases D.holding o s i
  · trivial
  · exact (noCoin_mapList (Thr.Asm.noCoin_verify _ _ _) _).bind fun _ => trivial

theorem run_eq (o) (X : Prog (AndHash (Api D.C) D.C.P.M) α) (s) :
    fixing H (X.simulate (D.oracleParties o) s) = (fixing H X).simulate ((under D H).parties o) s := by
  induction X generalizing s with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i s)
  | query q k ih =>
    cases q with
    | inl q => simp only [simulate_query, fixing_bind, parties_eq a, ih]; rfl
    | inr q => exact ih _ s

theorem experiment_eq (strong A) : ((fixing H (D.oraclePlay strong A)).simulate (keys D.C) []).bind (.pure ·.1) =
    (under D H).experiment strong fun start => fixing H (A start) := by
  have o : fixing (S := Needs D.C) H D.drawOwner = (under D H).drawOwner := by unfold drawOwner; split <;> rfl
  simp only [oraclePlay, experiment, bind_eq, pure_eq, fixing_bind, o, run_eq a, fixing_hashing H (noCoin_wins ..), wins_eq,
    simulate_bind, Sanity.simulate_owner, bind_assoc', pure_bind', simulate_pure]
  rfl

end Oracle
open Oracle

theorem oraclesStayOutside : OraclesStayOutside := fun D H a => ⟨experiment_eq a, program_eq a, fun s T sk e => by
  obtain ⟨C⟩ := D
  dsimp only at e
  subst e
  funext t job pk
  cases job
  · rfl
  · exact listing_eq a ..⟩

end Faest.Rep3.E2E
