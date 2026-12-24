import Rep3.Spec.Callers
import Rep3.EndToEnd.Oracle
/-! The theorems of `Spec/Callers.lean`. -/
namespace Faest.Rep3.E2E
open Prog hiding pure bind
open Group (Sid Vote)
open Thr.Once
open Faest.Quantum
open Oracle (fixing_bind fixing_hashing)

namespace Callers
variable {D : Scenario} {C : Ctx} {α : Type}

/-! ## The three rules -/

def Quorate (votes : List (Vote (trio C))) : Prop := ∀ v ∈ votes, (trio C).isQuorum v.req.sid v.req.Q = true

theorem quorate_nil : Quorate (C := C) [] := fun _ h => nomatch h

theorem Quorate.rules {votes : List (Vote (trio C))} (h : Quorate votes) (c : Option Party) : RulesHold c votes := fun hc => by
  have h : Quorate (votes.filter (·.party ∉ c.toList)) := fun v m => h v (List.mem_filter.1 m).1
  show (trio C).singleUse { corrupt := c.toList, votes := votes.filter (·.party ∉ c.toList) } = true
  replace hc : ∀ sid, Coordinated (votes.filter (·.party ∉ c.toList)) sid := hc
  generalize votes.filter (·.party ∉ c.toList) = l at h hc ⊢
  refine decide_eq_true fun r hr r' hr' e => ?_
  obtain ⟨⟨v, hv, rfl⟩, cv⟩ := mem_complete.1 hr
  obtain ⟨⟨w, hw, rfl⟩, cw⟩ := mem_complete.1 hr'
  have mem {a} (ha : a ∈ l) (k : a.req.sid = w.req.sid) : a ∈ l.filter (·.req.sid = w.req.sid) := List.mem_filter.2 ⟨ha, decide_eq_true k⟩
  rcases hc w.req.sid with ha | ⟨once, hq⟩
  · exact ha v (mem hv e) w (mem hw rfl)
  have qv := quorum_iff.1 (h v hv)
  have qw := quorum_iff.1 (h w hw)
  have nd (Q) : ((trio C).members Q).Nodup := (List.nodup_finRange _).filter _
  have few : c.toList.length ≤ 1 := by cases c <;> simp
  obtain ⟨i, iv, iw, hi⟩ : ∃ i ∈ (trio C).members v.req.Q, i ∈ (trio C).members w.req.Q ∧ i ∉ c.toList := by
    rcases hq with hb | hb
    · rw [hb v (mem hv e) w (mem hw rfl)]
      exact meet (nd _) (nd _) (fun _ => id) (fun _ => id) (by have := qw.1; dsimp only at this; omega)
    · have := hb v (mem hv e)
      have := hb w (mem hw rfl)
      exact meet (nd _) (nd _) (e ▸ qv.2) qw.2 (by omega)
  obtain ⟨a, ha, ra, pa⟩ := (cv i iv).resolve_left hi
  obtain ⟨b, hb, rb, pb⟩ := (cw i iw).resolve_left hi
  have := once a (mem ha (ra ▸ e)) b (mem hb (rb ▸ rfl)) (pa.trans pb.symm)
  rwa [ra, rb] at this

/-- Only Round 1 adds a vote, for a quorum and for the digest under the `pk` that the signer holds. -/
theorem votes_step (D : Scenario) (owner q) (s : Memory D.C) : All (fun r => r.2.votes = s.votes ∨ ∃ ses i Q msg key h,
    q = .round1 ses i Q msg key ∧ D.holding owner s i = some h ∧ (trio D.C).isQuorum (ses.sid D.C) Q = true ∧
    r.2.votes = ⟨⟨ses.sid D.C, Q, withHash D.H (D.C.digest h.1 msg)⟩, i, msg⟩ :: s.votes) (D.parties owner q s) := by
  cases q with
  | round1 ses i Q msg key =>
    simp only [Scenario.parties, bind_eq, pure_eq]
    split
    · exact .inl rfl
    next pk _ e =>
    split
    · exact .inl rfl
    next hq =>
    obtain ⟨h, a, rfl⟩ : ∃ h, D.holding owner s i = some h ∧ pk = h.1 := by
      unfold Scenario.ready at e
      split at e
      · simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff, Prod.mk.injEq] at e
        obtain ⟨h, a, _, _, _, _, b, _⟩ := e
        exact ⟨h, a, b.symm⟩
      · cases e
    exact all_then fun _ => all_then fun _ => .inr ⟨_, _, _, _, _, h, rfl, a, Classical.byContradiction fun e => hq (.inr e), rfl⟩
  | send | deliver => exact fun _ => .inl rfl
  | join job =>
    cases job <;> simp only [Scenario.parties, bind_eq, pure_eq] <;> split
    · exact .inl rfl
    · exact fun _ => .inl rfl
    · exact all_then fun _ => fun _ => .inl rfl
    · exact .inl rfl
  | round2 =>
    simp only [Scenario.parties, bind_eq, pure_eq]
    split
    · exact .inl rfl
    refine all_then fun _ => ?_
    split <;> exact .inl rfl
  | sign => cases owner <;> exact .inl rfl

theorem refusal_step (D : Scenario) (owner ses i Q msg key) (s : Memory D.C) :
    All (fun r => Option.isSome r.1 = true ∨ r.2.votes = s.votes) (D.parties owner (.round1 ses i Q msg key) s) := by
  simp only [Scenario.parties, bind_eq, pure_eq]
  split
  · exact .inr rfl
  split
  · exact .inr rfl
  exact all_then fun _ => all_then fun _ => .inl rfl

theorem quorate_step (owner q) (s : Memory D.C) (h : Quorate s.votes) : All (fun r => Quorate r.2.votes) (D.parties owner q s) :=
  (votes_step D owner q s).mono fun _ e => by
    obtain e | ⟨_, _, _, _, _, _, _, _, q, e⟩ := e <;> rw [e]
    · exact h
    · exact List.forall_mem_cons.2 ⟨q, h⟩

theorem quorate_oracle (owner q) (s : Memory D.C) (h : Quorate s.votes) : All (fun r => Quorate r.2.votes) (D.oracleParties owner q s) := by
  rcases q with q | q
  · cases q with
    | join a b c => exact all_lift _ (quorate_step owner (.join a b c) s h)
    | send a b c => exact all_lift _ (quorate_step owner (.send a b c) s h)
    | deliver a b c => exact all_lift _ (quorate_step owner (.deliver a b c) s h)
    | sign => cases owner; exact h; exact all_then fun _ => h
    | round1 =>
      simp only [Scenario.oracleParties, bind_eq, pure_eq]
      split
      · exact h
      split
      · exact h
      next hq => exact all_then fun _ => all_then fun _ => all_then fun _ =>
        List.forall_mem_cons.2 ⟨Classical.byContradiction fun e => hq (.inr e), h⟩
    | round2 =>
      simp only [Scenario.oracleParties, bind_eq, pure_eq]
      split
      · exact h
      refine all_then fun _ => all_then fun _ => ?_
      split
      · exact h
      · exact all_then fun _ => h
  · exact fun _ => h

theorem quorate_adaptive (owner q) (s : Adaptive.Game D.C) (h : Quorate s.memory.votes) :
    All (fun r => Quorate r.2.memory.votes) (Adaptive.oracles D (Adaptive.realBox D) owner q s) := by
  cases q with
  | call q => exact ((quorate_step (D := D.corrupting s.corrupt) owner q _ h).simulate _ _).bind fun _ h => h
  | corrupt | key => simp only [Adaptive.oracles]; split <;> first | exact h | exact fun _ => h

/-! ## Callers with records -/
variable {ok : Sid (trio D.C) → (trio D.C).Quorum → Bool} {early : Bool}

theorem callers_round1 (dealt ses i Q msg key log) : callers D ok early dealt (.round1 ses i Q msg key) log =
    .query (.deliver .keyGen 0 0) fun v =>
      (dealt.or (((outputs v i).bind fun o => readKey D.C (o, [])).map (·.1))).elim (.pure (none, log)) fun pk =>
        let mu := withHash D.H (D.C.digest pk msg)
        if ok (ses.sid D.C) Q ∧ (log.lookup (ses.sid D.C, i)).all (· = mu) then
          .query (.round1 ses i Q msg key) fun y => .pure (y, if early || y.isSome then ((ses.sid D.C, i), mu) :: log else log)
        else .pure (none, log) := by
  refine congrArg (Prog.query _) (funext fun v => ?_)
  show fixing D.H (Option.elim _ _ _) = _
  cases dealt.or _
  · rfl
  simp only [Option.elim_some, bind_eq, fixing_bind, fixing_hashing D.H (Thr.noCoin_digest D.C _ msg), pure_bind']
  split <;> rfl

/-- Each vote was approved, and its digest is the record. -/
def Kept (ok : Sid (trio C) → (trio C).Quorum → Bool) (log : Records C) (votes : List (Vote (trio C))) : Prop :=
  Quorate votes ∧ ∀ v ∈ votes, ok v.req.sid v.req.Q = true ∧ log.lookup (v.req.sid, v.party) = some v.req.mu

theorem Kept.singleUse (hp : (trio D.C).Policy ok) {log votes} (h : Kept ok log votes) (c : Option Party) :
    (trio D.C).singleUse { corrupt := c.toList, votes := votes.filter (c ≠ some ·.party) } = true := by
  have e : votes.filter (c ≠ some ·.party) = votes.filter (·.party ∉ c.toList) := List.filter_congr fun v _ => by simp
  rw [e]
  refine h.1.rules c fun sid => ?_
  have get (v) (m : v ∈ (votes.filter (·.party ∉ c.toList)).filter (·.req.sid = sid)) :
      ok sid v.req.Q = true ∧ log.lookup (sid, v.party) = some v.req.mu :=
    of_decide_eq_true (List.mem_filter.1 m).2 ▸ h.2 v (List.mem_filter.1 (List.mem_filter.1 m).1).1
  exact .inr ⟨fun v a w b e => Option.some.inj ((get v a).2.symm.trans (e ▸ (get w b).2)),
    (hp sid).imp (fun e v a w b => e _ _ (get v a).1 (get w b).1) fun e v a => e _ (get v a).1⟩

theorem kept_step (owner : Option (Owner D.C)) (q log) (s : Memory D.C) (h : Kept ok log s.votes) :
    All (fun r => Kept ok r.1.2 r.2.votes) ((callers D ok early (owner.map (·.pk)) q log).simulate (D.parties owner) s) := by
  have other (q) (no : ∀ a b c d e, q ≠ .round1 a b c d e) : All (fun r => Kept ok r.1.2 r.2.votes)
      ((Prog.query (S := Api D.C) q fun r => .pure (r, log)).simulate (D.parties owner) s) :=
    (votes_step D owner q s).bind fun r e => by
      obtain e | ⟨_, _, _, _, _, _, e, _⟩ := e
      · exact show Kept ok log r.2.votes from e ▸ h
      · exact absurd e (no _ _ _ _ _)
  cases q with
  | round1 ses i Q msg key =>
    rw [callers_round1]
    intro v
    show All _ ((Option.elim _ _ _ : Prog (Api D.C) _).simulate _ { s with output := update s.output .keyGen (outputs v) })
    cases e : (owner.map (·.pk)).or (((outputs (shown v) i).bind fun o => readKey D.C (o, [])).map (·.1)) with
    | none => exact h
    | some pk =>
      simp only [Option.elim_some]
      split
      case isFalse => exact h
      next c =>
      have old (w) (m : w ∈ s.votes) : List.lookup (w.req.sid, w.party) (((ses.sid D.C, i), withHash D.H (D.C.digest pk msg)) :: log) = some w.req.mu := by
        rw [List.lookup_cons]
        split
        next k => rw [← eq_of_beq k, (h.2 w m).2] at c; exact congrArg some (of_decide_eq_true c.2).symm
        next => exact (h.2 w m).2
      refine ((votes_step D owner _ _).and (refusal_step D owner ..)).bind fun r ⟨k, y⟩ => ?_
      show Kept ok (if _ then _ :: log else log) r.2.votes
      split
      case isFalse n => exact y.resolve_left (fun e => n (by simp [e])) ▸ h
      obtain k | ⟨_, _, _, _, _, x, k, a, q, k'⟩ := k
      · exact k ▸ ⟨h.1, fun w m => ⟨(h.2 w m).1, old w m⟩⟩
      cases k
      obtain rfl : pk = x.1 := by
        unfold Scenario.holding at a
        split at a
        · cases a
        cases owner with
        | some o => cases a; exact (Option.some.inj e).symm
        | none =>
          simp only [update, ite_true, outputs, shown, Option.map_none, Option.none_or] at a e
          cases t : v.status i <;> simp only [t, Option.bind_none, Option.bind_some, reduceCtorEq, readKey] at a e
          split at a
          · cases a
          next u => cases a; rw [u] at e; exact (Option.some.inj e).symm
      exact k' ▸ ⟨List.forall_mem_cons.2 ⟨q, h.1⟩, List.forall_mem_cons.2 ⟨⟨c.1, by simp⟩, fun w m => ⟨(h.2 w m).1, old w m⟩⟩⟩
  | _ => exact other _ nofun

theorem kept_run {S S' S'' : Sig} {σ τ} {g : Handler S S' σ} {h : Handler S' S'' τ} {I : σ → τ → Prop}
    (step : ∀ q a b, I a b → All (fun r => I r.1.2 r.2) ((g q a).simulate h b)) (X : Prog S α) {a b} (e : I a b) :
    All (fun r => I r.1.2 r.2) ((X.simulate g a).simulate h b) := by
  induction X generalizing a b with
  | pure => exact e
  | unif _ _ ih => exact fun i => ih i e
  | query q k ih => rw [simulate_query, simulate_bind]; exact (step q a b e).bind fun r e => ih _ e

theorem callers_count {c : Call D.C → Bool} (o : Adaptive.Online c) (dealt q log) :
    (callers D ok early dealt q log).AtMost c (if c q then 1 else 0) := by
  cases q with
  | round1 ses i Q msg key =>
    rw [callers_round1]
    refine Thr.Count.query0 (S := Api D.C) (o.deliver ..) fun v => ?_
    cases dealt.or _
    · trivial
    simp only [Option.elim_some]
    split
    · exact (atMost_ask (S := Api D.C) (p := c) _).map _
    · trivial
  | _ => exact (atMost_ask (S := Api D.C) (p := c) _).map (·, log)

theorem wins_eq (owner strong out) (s : Memory D.C) : D.wins owner strong out s =
    ((trio D.C).singleUse { corrupt := D.corrupt.toList, votes := s.votes } && forged D owner strong out s) := by
  simp only [Scenario.wins, forged, Bool.and_assoc]

theorem no_corrupt_votes (owner) (X : Prog (Api D.C) α) : All (fun r => ∀ v ∈ r.2.votes, D.corrupt ≠ some v.party) (X.simulate (D.parties owner) {}) :=
  all_simulate (I := fun s : Memory D.C => ∀ v ∈ s.votes, D.corrupt ≠ some v.party) (fun q s h => (votes_step D owner q s).mono fun _ e => by
    obtain e | ⟨_, _, _, _, _, _, _, a, _, e⟩ := e <;> rw [e]
    · exact h
    · exact List.forall_mem_cons.2 ⟨fun c => by simp [Scenario.holding, c] at a, h⟩) X nofun

end Callers
open Callers

theorem rulesGiveSingleUse : RulesGiveSingleUse := fun D owner => by
  have a {α} (A : Prog (Api D.C) α) : All (fun r => RulesHold D.corrupt r.2.votes) (A.simulate (D.parties owner) {}) :=
    (all_simulate (I := fun s : Memory D.C => Quorate s.votes) (quorate_step owner) A quorate_nil).mono fun _ h => h.rules _
  have b {α} (A : Prog (Adaptive.Requests D.C) α) :
      All (fun r => RulesHold r.2.corrupt r.2.memory.votes) (A.simulate (Adaptive.oracles D (Adaptive.realBox D) owner) {}) :=
    (all_simulate (I := fun s : Adaptive.Game D.C => Quorate s.memory.votes) (quorate_adaptive owner) A quorate_nil).mono fun _ h => h.rules _
  exact ⟨fun A => always_of_all (a A), fun _ A => Lift.always_sim A a, fun A => always_of_all
    ((all_simulate (I := fun s : Memory D.C => Quorate s.votes) (quorate_oracle owner) A quorate_nil).mono fun _ h => h.rules _),
    fun A => always_of_all (b A), fun _ A => Lift.always_sim A b⟩

theorem callersPass : CallersPass := fun D ok early pk ses i Q msg key log h e => by
  rw [callers_round1]
  refine congrArg _ (funext fun _ => ite_eq_left ⟨h, ?_⟩)
  cases k : log.lookup (ses.sid D.C, i)
  · rfl
  · obtain ⟨l, r, k, -⟩ := List.lookup_eq_some_iff.1 k
    exact decide_eq_true (e _ (by rw [k]; exact List.mem_append_right _ List.mem_cons_self) rfl)

theorem callersSuffice : CallersSuffice := fun D ok early A => by
  refine ⟨fun hp strong => ?_, fun qr qs h s => ⟨(Thr.Count.sim1 (callers_count Adaptive.online_request _) (h s).1 _).map _,
    (Thr.Count.sim1 (callers_count Adaptive.online_sign _) (h s).2 _).map _⟩, fun strong pre => ?_⟩
  · rw [Sanity.playIsTheGame, forges]
    simp only [prob_eq, expect_bind, expect_pure]
    refine expect_congr_on (P := fun r => (trio D.C).singleUse { corrupt := D.corrupt.toList, votes := r.2.2.votes } = true) ?_
      fun r e => by rw [wins_eq, e, Bool.true_and]
    refine all_then fun owner => All.bind (All.simulate (All.simulate (P := fun r : _ × Memory D.C =>
      (trio D.C).singleUse { corrupt := D.corrupt.toList, votes := r.2.votes } = true) ?_ _ _) _ _) fun _ h => h
    have k := kept_run (I := fun log (s : Memory D.C) => Kept ok log s.votes) (kept_step (early := early) owner) (A (D.told owner)) (a := []) (b := {}) ⟨nofun, nofun⟩
    have t : (D.told owner).map (·.1) = owner.map (·.pk) := by cases owner <;> rfl
    rw [behind, t, simulate_bind]
    refine (k.and (no_corrupt_votes owner _)).bind fun r h => ?_
    have := h.1.singleUse hp D.corrupt
    rwa [List.filter_eq_self.2 fun v m => decide_eq_true (h.2 v m)] at this
  · simp only [forges, (Sanity.mirrors_ledger _ pre).groupWins, Bool.true_and, forged]

theorem unforgeableBehindCallers : UnforgeableBehindCallers := fun D L hD v ok early hp A qr qs hA strong η hη => by
  obtain ⟨a, b, -⟩ := callersSuffice (D.running L) ok early A
  rw [a hp]
  exact unforgeable D L hD v _ qr qs (b qr qs hA) strong η hη

theorem quantumCallersSuffice : QuantumCallersSuffice := fun D ok early => by
  have forges_eq {A : QuantumAdversary D.C} {B : Adversary D.C} (hB : ∀ s, Lift.Acts D.H (·.2 = []) (qinit A.d) (A.run s) (B s)) (strong) :
      quantumForges D strong A = qnorm (qinit A.d) * forges D strong B := by
    simp only [forges, Sanity.play, bind_eq, pure_eq, bind_assoc', pure_bind']
    exact QLift.acts_prob (Lift.Acts.after D.drawOwner fun o => ((((hB _).simulate (D.parties o) {}).simulate (keys D.C) []).simulate
      (realBoxes D) _).map (fun r => forged D o strong r.1.1.1 r.1.1.2) fun r (h : r.1.1.1.2 = []) => by simp [forged, h])
  refine ⟨fun A hp => ⟨fun strong => ?_, fun qh qr qs h s => ?_⟩, fun A => ⟨?_, fun strong => ?_⟩⟩
  · obtain ⟨B, hB⟩ := Classical.axiomOfChoice fun s => Lift.dequantise D.H (dead := (·.2 = [])) (z := ([], [])) rfl (A.run s) (qinit A.d)
    have acts (s) : Lift.Acts D.H (·.2 = []) (qinit A.d) ((quantumBehind D ok early A).run s) (behind D ok early B s) := QLift.acts_run (hB s).1 _ _
    rw [forges_eq acts, QLift.advantage_eq D acts, (callersSuffice D ok early B).1 hp]
  · have go {c c' n} (o : Adaptive.Online c) (h : (A.run s).AtMost c c' n) : ((quantumBehind D ok early A).run s).AtMost c c' n :=
      QProg.AtMost.map (Lift.count_sim (fun h => Thr.Count.sim1 (callers_count o _) h) h []) (·.1)
    exact ⟨fun t => go (by constructor <;> intros <;> rfl) ((h s).1 t), go Adaptive.online_request (h s).2.1, go Adaptive.online_sign (h s).2.2⟩
  · simp only [quantumBehind, behind, QProg.simulate_ofProg, ← QProg.ofProg_pure, ext_ofProg_bind]
  · rw [forges_eq (B := A) fun _ => QLift.acts_ofProg _, ext_qnorm_init, Rat.one_mul]

theorem oracleCallersSuffice : OracleCallersSuffice := fun D ok early A hp => by
  refine ⟨fun strong => ?_, fun qh qr qs h s => ?_⟩
  · have run (H dealt) (X : Prog (AndHash (Api D.C) D.C.P.M) (Bits × List Bits)) (log) :
        fixing H (X.simulate (oracleCallers ok early dealt) log) = (fixing H X).simulate (callers (Oracle.under D H) ok early dealt) log := by
      induction X generalizing log with
      | pure a => rfl
      | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i log)
      | query q k ih =>
        cases q with
        | inl q => simp only [simulate_query, fixing_bind, ih]; rfl
        | inr q => exact ih _ log
    have e (H) : (fun s => fixing H (oracleBehind D ok early A s)) = behind (Oracle.under D H) ok early fun s => fixing H (A s) :=
      funext fun s => by rw [oracleBehind, fixing_bind, run]; rfl
    have := (oraclesAverage D (Sanity.mute _) strong (oracleBehind D ok early A)).1
    simp only [e] at this
    exact (funext fun H => (callersSuffice (Oracle.under D H) ok early _).1 hp strong) ▸ this
  have step {c : Call D.C → Bool} (o : Adaptive.Online c) (c' : Query → Bool) {n} (hn : ∀ x, c' ⟨.H20, x⟩ → 1 ≤ n) (q log) :
      AtMost (S := AndHash (Api D.C) D.C.P.M) (Sum.elim c c') (oracleCallers ok early (s.map (·.1)) q log)
        ((if Sum.elim c c' q then 1 else 0) + if Sum.elim Call.isRequest (fun _ => false) q then n else 0) := by
    have plain (q n) : AtMost (S := AndHash (Api D.C) D.C.P.M) (Sum.elim c c') (.query q fun r => .pure (r, log))
        ((if Sum.elim c c' q then 1 else 0) + n) := ((atMost_ask (p := Sum.elim c c') q).map (·, log)).mono (Nat.le_add_right ..)
    rcases q with q | q
    case inr => exact plain _ _
    cases q with
    | round1 ses i Q msg key =>
      refine Thr.Count.query0 (S := AndHash (Api D.C) D.C.P.M) (o.deliver ..) fun v => ?_
      cases Option.or _ _
      · trivial
      next pk =>
      rw [Nat.add_comm]
      refine AtMost.bind (((atMost_ask (S := AndHash (Api D.C) D.C.P.M) (p := Sum.elim c c') (.inr ⟨.H20, D.C.z0 pk msg⟩)).map _).mono ?_) fun mu => ?_
      · simp only [Sum.elim_inr, Sum.elim_inl, Call.isRequest, ite_true]
        by_cases k : c' ⟨.H20, D.C.z0 pk msg⟩ = true
        · exact (ite_eq_left k).symm ▸ hn _ k
        · exact (ite_eq_right k).symm ▸ Nat.zero_le _
      · split
        · exact (atMost_ask (S := AndHash (Api D.C) D.C.P.M) (p := Sum.elim c c') _).map _
        · trivial
    | _ => exact plain _ _
  refine ⟨fun t r => AtMost.map ?_ _, AtMost.map ?_ _, AtMost.map ?_ _⟩
  · refine (atMost_simulate₂ (step (by constructor <;> intros <;> rfl) _ (n := if t = .H20 then 1 else 0)
      fun _ e => Nat.le_of_eq (ite_eq_left (of_decide_eq_true e).symm).symm) ((h s).1 t r) (h s).2.1 _).mono ?_
    dsimp only; split <;> omega
  · exact (atMost_simulate₂ (step Adaptive.online_request _ (n := 0) fun _ e => Bool.noConfusion e) (h s).2.1 (h s).2.1 _).mono (by omega)
  · exact (atMost_simulate₂ (step Adaptive.online_sign _ (n := 0) fun _ e => Bool.noConfusion e) (h s).2.2 (h s).2.1 _).mono (by omega)

namespace Adaptive
variable {D : Scenario} {ok : Sid (trio D.C) → (trio D.C).Quorum → Bool} {early : Bool}

theorem calls_run {α} (owner) (X : Prog (Api D.C) α) (s : Game D.C) :
    (X.lift (S := Api D.C) fun q => ask (S := Requests D.C) (.call q)).simulate (oracles D (realBox D) owner) s =
      ((X.simulate ((D.corrupting s.corrupt).parties owner) s.memory).simulate (serve (realBox D) s.corrupt) s.runs).bind fun r =>
        .pure (r.1.1, ⟨s.corrupt, r.1.2, r.2⟩) := by
  induction X generalizing s with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i s)
  | query q k ih =>
    rw [lift_query, simulate_bind, simulate_ask (S := Requests D.C)]
    simp only [pure_bind', simulate_query, oracles, bind_eq, pure_eq, bind_assoc', simulate_bind, ih]

theorem kept_step (owner : Option (Owner D.C)) (q log) (s : Game D.C) (h : Kept ok log s.memory.votes) :
    All (fun r => Kept ok r.1.2 r.2.memory.votes) ((callers D ok early (owner.map (·.pk)) q log).simulate (oracles D (realBox D) owner) s) := by
  cases q with
  | call q =>
    rw [callers, calls_run]
    exact ((Callers.kept_step (D := D.corrupting s.corrupt) owner q log _ h).simulate _ _).bind fun _ h => h
  | corrupt | key => simp only [callers, simulate_query, oracles]; split <;> first | exact h | exact fun _ => h

theorem callers_count {c : Call D.C → Bool} (o : Online c) (dealt q log) :
    (callers D ok early dealt q log).AtMost (Request.is c) (if Request.is c q then 1 else 0) := by
  cases q with
  | call q => exact (Callers.callers_count o dealt q log).lift fun q => atMost_ask (S := Requests D.C) (.call q)
  | _ => exact fun _ => trivial

theorem callersSuffice : CallersSuffice := fun D ok early => by
  refine ⟨fun A hp => ⟨fun strong => ?_, fun qr qs h s => ⟨(Thr.Count.sim1 (callers_count online_request _) (h s).1 _).map _,
    (Thr.Count.sim1 (callers_count online_sign _) (h s).2 _).map _⟩⟩, fun strong A pre => ?_, fun A => funext fun pk => ?_⟩
  · rw [playIsTheGame, forges]
    simp only [prob_eq, expect_bind, expect_pure]
    let P (s : Game D.C) := (trio D.C).singleUse
      { corrupt := s.corrupt.toList, votes := s.memory.votes.filter (s.corrupt ≠ some ·.party) } = true
    refine expect_congr_on (P := fun r => P r.2.2) ?_ fun r e => by rw [wins, wins_eq, e, Bool.true_and, forged]
    refine all_then fun owner => All.bind (All.simulate (P := fun r : _ × Game D.C => P r.2) ?_ _ _) fun _ h => h
    rw [behind, simulate_bind]
    exact (kept_run (I := fun log (s : Game D.C) => Kept ok log s.memory.votes) (kept_step (early := early) owner) _ ⟨quorate_nil, fun _ h => absurd h List.not_mem_nil⟩).bind
      fun r h => h.singleUse hp _
  · refine congrArg (fun f => ((play D A).bind f).prob) (funext fun ⟨owner, out, s⟩ => congrArg Prog.pure ?_)
    exact .trans (by simp only [forged, E2E.forged, Bool.true_and]) ((mirrors s pre).groupWins owner true strong out).symm
  · have e : (pk.map (·, (none : Option (Vector D.C.K 3)))).map (·.1) = pk := by cases pk <;> rfl
    simp only [behind, atOnce, E2E.behind, bind_eq, pure_eq, Option.elim_none, pure_bind', Option.bind_none, lift_bind, lift_pure,
      lift_simulate, simulate_lift, e]
    exact congrArg (fun h => (Prog.simulate h _ []).bind _) (funext fun q => funext fun log => simulate_ask (S := Requests D.C) ..)

theorem quantumCallersSuffice : QuantumCallersSuffice := fun D ok early => by
  have both {A : QuantumAttacker D.C} {B : Attacker D.C} (hB : ∀ s, Lift.Acts D.H (·.2 = []) (qinit A.d) (A.run s) (B s)) (strong) :
      quantumForges D strong A = qnorm (qinit A.d) * forges D strong B ∧
      quantumAdvantage D strong A = qnorm (qinit A.d) * advantage D strong B := by
    have a (o : Option (Owner D.C)) := ((hB (o.map (·.pk))).simulate (oracles D (realBox D) o) {}).simulate (drawKeys D.C _) []
    simp only [forges, play, bind_eq, pure_eq, bind_assoc', pure_bind']
    exact ⟨QLift.acts_prob (Lift.Acts.after D.drawOwner fun o => (a o).map (fun r => forged D o strong r.1.1 r.1.2)
        fun r (h : r.1.1.2 = []) => by simp [forged, E2E.forged, h]),
      QLift.acts_prob (Lift.Acts.after D.drawOwner fun o => (a o).map (fun r => wins D o strong r.1.1 r.1.2)
        fun r (h : r.1.1.2 = []) => by simp [wins, Scenario.wins, h])⟩
  refine ⟨fun A hp => ⟨fun strong => ?_, fun qh qr qs h s => ?_⟩, fun A => ⟨?_, fun strong => ?_⟩⟩
  · obtain ⟨B, hB⟩ := Classical.axiomOfChoice fun s => Lift.dequantise D.H (dead := (·.2 = [])) (z := ([], [])) rfl (A.run s) (qinit A.d)
    have := both (A := quantumBehind D ok early A) (B := behind D ok early B) (fun s => QLift.acts_run (hB s).1 _ _) strong
    rw [this.1, this.2, ((callersSuffice D ok early).1 B hp).1]
  · have go {c c' n} (o : Online c) (h : (A.run s).AtMost (Request.is c) c' n) : ((quantumBehind D ok early A).run s).AtMost (Request.is c) c' n :=
      QProg.AtMost.map (Lift.count_sim (fun h => Thr.Count.sim1 (callers_count o _) h) h []) (·.1)
    have e : Request.is (C := D.C) (fun _ => false) = fun _ => false := funext fun q => by cases q <;> rfl
    exact ⟨fun t => e ▸ go (by constructor <;> intros <;> rfl) (e ▸ (h s).1 t), go online_request (h s).2.1, go online_sign (h s).2.2⟩
  · simp only [quantumBehind, behind, QProg.simulate_ofProg, ← QProg.ofProg_pure, ext_ofProg_bind]
  · rw [(both (B := A) (fun _ => QLift.acts_ofProg _) strong).1, ext_qnorm_init, Rat.one_mul]

end Adaptive
end Faest.Rep3.E2E
