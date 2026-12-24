import Shamir.Spec.GamePins
import Shamir.EndToEnd.AdaptiveQuantum
import Shamir.Protocol.CompleteClash
import Shamir.Protocol.CompleteState
import Shamir.Protocol.CompleteMaterial
import Rep3.EndToEnd.AdaptiveSanity
/-! The theorems of Spec/GamePins.lean. -/
namespace Faest.Shamir.E2E.Pins
open Rep3 (Output withHash)
open Prog hiding pure bind
open List (finRange)
open Faest.Quantum
open Rep3.E2E.Sanity (nodup_eraseDups prob_zero)
open Rep3.E2E.Fixed (length_le)
variable {D : Scenario}

structure Mirrors (D : Scenario) (s : Memory D.G) (t : D.G.State) : Prop where
  corrupt : t.corrupt = D.corrupt
  votes : t.votes = s.votes
  signed : t.signed = s.signed
  nodup : (t.sessions.map (·.1)).Nodup
  covers : ∀ v ∈ s.votes, v.req.sid ∈ t.sessions.map (·.1)

variable {s : Memory D.G} {t : D.G.State}

theorem sessions_ledger (s : Memory D.G) (pre) : (ledger D s pre).sessions.map (·.1) = (s.votes.map (·.req.sid)).eraseDups := by
  simp [ledger, Function.comp_def]

theorem mirrors_ledger (s : Memory D.G) (pre) : Mirrors D s (ledger D s pre) :=
  ⟨rfl, rfl, rfl, sessions_ledger s pre ▸ nodup_eraseDups _,
    fun v h => sessions_ledger s pre ▸ List.mem_eraseDups.2 (List.mem_map.2 ⟨v, h, rfl⟩)⟩

theorem Mirrors.timesSigned (h : Mirrors D s t) (msg) : D.timesSigned s msg = D.G.timesSigned t msg := by
  unfold Scenario.timesSigned Group.timesSigned
  rw [h.corrupt, h.votes, h.signed, List.countP_eq_length_filter (l := t.sessions), ← List.length_map (as := List.filter _ t.sessions) (·.1)]
  congr 1
  refine Nat.le_antisymm (length_le (nodup_eraseDups _) fun a ha => ?_)
    (length_le (h.nodup.sublist (List.filter_sublist.map _)) fun a ha => ?_)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 (List.mem_eraseDups.1 ha)
    obtain ⟨v, m, rfl⟩ := List.mem_map.1 (List.mem_filter.1 hr).1
    obtain ⟨e, he, k⟩ := List.mem_map.1 (h.covers v (List.mem_filter.1 m).1)
    exact List.mem_map.2 ⟨e, List.mem_filter.2 ⟨he, List.any_eq_true.2 ⟨_, hr, decide_eq_true k.symm⟩⟩, k⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 ha
    obtain ⟨r, hr, e⟩ := List.any_eq_true.1 (List.mem_filter.1 he).2
    exact List.mem_eraseDups.2 (List.mem_map.2 ⟨r, hr, of_decide_eq_true e⟩)

theorem Mirrors.wins (h : Mirrors D s t) (owner strong out) : D.wins owner strong out s = groupWins D owner s strong t out := by
  have e : D.G.singleUse { corrupt := D.corrupt, votes := s.votes } = D.G.singleUse t := by simp only [Group.singleUse, h.corrupt, h.votes]
  simp only [Scenario.wins, e, groupWins, Group.wins, h.timesSigned, List.all_map, Function.id_comp]
  generalize decide out.2.Nodup = a, decide (_ < out.2.length) = b, (strong || _) = c, D.G.singleUse t = use
  cases use <;> cases a <;> cases b <;> cases c <;> simp

theorem sameWins : SameWins := fun _ owner strong out s pre => (mirrors_ledger s pre).wins owner strong out

theorem sameAdaptiveWins : SameAdaptiveWins := fun D owner strong out s pre => by
  have h := mirrors_ledger (D := D.corrupting s.corrupt) s.memory pre
  exact Mirrors.wins (D := D.corrupting s.corrupt) (s := { s.memory with votes := s.memory.votes.filter (·.party ∉ s.corrupt) })
    (t := D.G.honestPart (ledger (D.corrupting s.corrupt) s.memory pre))
    ⟨rfl, rfl, rfl, h.nodup, fun v m => h.covers v (List.mem_filter.1 m).1⟩ owner strong out

theorem strongAndWeak : StrongAndWeak := fun D o i msg σ x y strong hi ne hx hy => by
  have any : ((finRange D.G.n).any fun i => (D.holding (some o) { signed := [(msg, σ)] } i).any fun h =>
      [x, y].all fun z => withHash D.H (D.C.verifyBits' h.1 msg z)) = true :=
    List.any_eq_true.2 ⟨i, List.mem_finRange i, by simp [Scenario.holding, hi, hx, hy]⟩
  have n : D.timesSigned { signed := [(msg, σ)] } msg = 1 := by simp [Scenario.timesSigned, Group.complete]
  refine ⟨?_, by simp [Scenario.wins, n]⟩
  simp only [Scenario.wins, any, n]
  simp [Group.singleUse, Group.complete, ne]

theorem eraseDups_same {α} [DecidableEq α] {a : α} {l : List α} (ne : l ≠ []) (h : ∀ b ∈ l, b = a) : l.eraseDups.length = 1 := by
  refine Nat.le_antisymm (length_le (m := [a]) (nodup_eraseDups _) fun b m => by simp [h b (List.mem_eraseDups.1 m)]) ?_
  obtain ⟨b, l, rfl⟩ := List.exists_cons_of_ne_nil ne
  simp [List.eraseDups_cons]

theorem quorumsCount : QuorumsCount := fun D r msg voters ne => by
  have f : (voters.map fun i => (⟨r, i, msg⟩ : D.G.Vote)).filter (·.msg = msg) = voters.map (⟨r, ·, msg⟩) :=
    List.filter_eq_self.2 fun v m => by obtain ⟨_, _, rfl⟩ := List.mem_map.1 m; simp
  have t : ((D.G.members r.Q).all fun i => i ∈ D.corrupt || (voters.map fun i => (⟨r, i, msg⟩ : D.G.Vote)).any fun v => v.req = r ∧ v.party = i) =
      (D.G.members r.Q).all fun i => i ∈ D.corrupt ∨ i ∈ voters := by
    congr 1; funext i
    rw [Bool.eq_iff_iff]; simp
  simp only [Scenario.timesSigned, f, Group.complete, List.countP_nil, Nat.add_zero]
  split
  next y =>
    refine eraseDups_same (a := r.sid) ?_ fun b m => ?_
    · obtain ⟨i, l, e⟩ := List.exists_cons_of_ne_nil ne
      refine List.ne_nil_of_mem (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨?_, t.trans y⟩, rfl⟩)
      simp [e]
    · obtain ⟨r', m', rfl⟩ := List.mem_map.1 m
      have := (List.mem_filter.1 m').1
      simp only [List.map_map, List.mem_map, Function.comp] at this
      obtain ⟨_, _, rfl⟩ := this; rfl
  next y =>
    rw [List.filter_eq_nil_iff.2]; · rfl
    intro r' m
    simp only [List.map_map, List.mem_map, Function.comp] at m
    obtain ⟨_, _, rfl⟩ := m
    rwa [t]

theorem once_atMost {S : Sig} (c : S.Q → Bool) (q n) : (once q).AtMost c n ↔ (if c q then 1 else 0) ≤ n := by
  simp only [once, AtMost]; split <;> simp

theorem once_qAtMost {S : Sig} {m d} (c : S.Q → Bool) (c') (q n) :
    (QProg.ofProg (once q) : QProg S m d _).AtMost c c' n ↔ (if c q then 1 else 0) ≤ n := by
  simp only [once, QProg.ofProg, QProg.AtMost]; split <;> simp

theorem callsArePriced : CallsArePriced := fun G qh qr qs => by
  refine ⟨fun q => ?_, fun i _ => ?_, fun i _ => ?_, fun c A h pk => ?_⟩
  · simp only [Adversary.Bounded, QuantumAdversary.Bounded, Adaptive.Attacker.Bounded, Adaptive.QuantumAttacker.Bounded, once_atMost,
      once_qAtMost, Adaptive.Request.is]
    cases q <;> simp [price, Call.isRequest, Call.isSign]
  · simp [once_atMost, Adaptive.Request.is]
  · simp [once_atMost, Adaptive.Request.is]
  · have go {p : Call G → Bool} {n} (h : ∀ x, (A x).AtMost p n) : (Adaptive.atOnce c A pk).AtMost (Adaptive.Request.is p) n := by
      have z (l : List G.Party) : (mapList (β := Option (Adaptive.Exposed G)) (fun i => ask (S := Adaptive.Requests G) (.corrupt i)) l).AtMost
          (Adaptive.Request.is p) 0 := by
        induction l with
        | nil => trivial
        | cons a l ih => exact fun _ => AtMost.map ih _
      have := AtMost.bind (n := 0) (m := n) (z c) fun e => (h (pk.map (·, fun i => (e.getD (c.idxOf i) none).bind (·.share)))).lift
        fun q => atMost_ask (S := Adaptive.Requests G) (p := Adaptive.Request.is p) (.call q)
      rw [Nat.zero_add] at this
      exact this
    exact ⟨go fun x => (h x).1, go fun x => (h x).2⟩

theorem sessionsAddUp : SessionsAddUp := fun D started b nonce i hp hi => by
  by_cases m : (b, nonce) ∈ started <;> simp [Scenario.starting, hp, hi, m]

theorem ownerAnswers : OwnerAnswers := fun _ _ => ⟨fun _ _ _ => rfl, _, rfl, fun _ => rfl⟩

theorem corruptionIsLocal : CorruptionIsLocal := fun D c owner s key q h => by
  have hold {i} (h : i ∉ c) : (D.corrupting c).holding owner s i = (D.corrupting []).holding owner s i := by
    cases owner <;> simp [Scenario.holding, h]
  have ready {i} (h : i ∉ c) (ses) : (D.corrupting c).ready owner s ses i = (D.corrupting []).ready owner s ses i := by
    simp only [Scenario.ready, hold h]
  have out {i} (h : i ∉ c) : [i].find? (· ∈ c) = none := by simp [h]
  cases q with
  | send | deliver => rfl
  | sign => cases owner <;> rfl
  | join job i ident =>
    cases job with
    | keyGen =>
      have h : i ∉ c := h
      simp only [Scenario.parties, h, List.not_mem_nil]
      split <;> rfl
    | presign b nonce =>
      have e : (D.corrupting c).starting = (D.corrupting []).starting := rfl
      simp only [Scenario.parties, hold h, e]
      split
      · simp only [bind_eq, lift_bind, lift_mapList, Scenario.expand, lift_query, out h]; rfl
      · rfl
  | round2 ses i msg a m =>
    simp only [Scenario.parties, ready h]
    split
    · rfl
    simp only [bind_eq, Scenario.expand, lift_query, query_bind, out h, Option.elim_none, ask, pure_eq, pure_bind']
    congr 1; funext _; split <;> rfl
  | round1 ses i Q msg k =>
    obtain ⟨h, rfl⟩ := h
    simp only [Scenario.parties, ready h]
    split
    · rfl
    split
    · rfl
    simp only [bind_eq, lift_bind, lift_mapList, Scenario.expand, lift_query, out h, pure_eq, lift_pure]
    refine congrArg _ (funext fun _ => congrArg (Prog.bind · _) (congrArg (mapList · _) (funext fun j => ?_)))
    have : [(D.G.pair i j).1, (D.G.pair i j).2].find? (· ∈ c) = if j ∈ c then some j else none := by
      unfold Group.pair; split <;> by_cases e : j ∈ c <;> simp [h, e]
    simp only [Scenario.mask, List.not_mem_nil, ite_false, lift_query, this]
    split <;> rfl

open Adaptive in
theorem serve_static {α} (c) (P : Prog (Needs D.G) α) (runs ring) :
    (((P.simulate (serve (realBox D) c) runs).simulate (drawKeys D.G _) ring).bind fun r =>
      .pure ((r.1.1, r.2), fun job => net D c job (r.1.2 job))) =
    (P.simulate (keys D.G) ring).simulate (realBoxes (D.corrupting c)) fun job => net D c job (runs job) := by
  induction P generalizing runs ring with
  | pure a => rfl
  | unif n k ih => exact congrArg (Prog.unif n) (funext fun i => ih i runs ring)
  | query q k ih =>
    cases q with
    | box m =>
      have := staticBox_eq D c m (fun job => net D c job (runs job)) (runs m.job) rfl
      simp only [staticBox] at this
      simp only [simulate_query, simulate_bind, serve, realBox, keys, bind_eq, pure_eq, step_simulate, bind_assoc', pure_bind',
        simulate_pure, ih, this, update_map (net D c)]
    | key name =>
      simp only [simulate_query, simulate_bind, serve, keys, drawKeys, pure_eq, bind_assoc', pure_bind', simulate_pure, ih,
        Rep3.E2E.Keys.lazily_simulate]

theorem callsAreStatic : CallsAreStatic := fun D owner s q ring => by
  simp only [Adaptive.oracles, bind_eq, pure_eq, simulate_bind, simulate_pure, bind_assoc', pure_bind', ← serve_static]

theorem lateCorruptionShows : LateCorruptionShows := fun D owner s i =>
  ⟨fun h => ⟨_, _, by simp only [Adaptive.oracles, ite_eq_right (Nat.not_le.2 h)]; rfl, fun j => by simp, rfl, fun _ => rfl⟩,
    fun h => by simp only [Adaptive.oracles, ite_eq_left h]; rfl, fun _ => rfl⟩

open Adaptive in
theorem quantumAdaptiveExtends : QuantumAdaptiveExtends := fun D A => by
  refine ⟨fun _ _ h s => ⟨fun _ => QProg.atMost_ofProg (atMost_false _ _), QProg.atMost_ofProg (h s).1, QProg.atMost_ofProg (h s).2⟩,
    fun strong => ?_, fun c => ?_⟩
  · simp only [quantumAdvantage, advantage, QProg.simulate_ofProg, bind_eq, pure_eq, ← QProg.ofProg_pure, ext_ofProg_bind]
    rw [Rep3.E2E.QLift.acts_prob (Rep3.E2E.QLift.acts_ofProg _), ext_qnorm_init, Rat.one_mul]
  · simp only [quantumGuessing, guessing, QProg.simulate_ofProg, ← QProg.ofProg_pure, ext_ofProg_bind]

theorem until_none {S : Sig} {m d α β σ} {h : Handler S (RO m) σ} {f : σ → Option β} {bad : S.Q → Bool} {J : σ → Prop}
    (hf : ∀ s, J s → f s = none) (hh : ∀ q s, bad q = false → J s → All (fun r => J r.2) (h q s)) (c : β → Bool) (H)
    (p : QProg S m d α) (hp : p.AtMost bad (fun _ => false) 0) (s) (hs : J s) (ψ) :
    (untilFound h f p s).runK H ψ (fun o χ => b2r (o.any c) * qnorm χ) = 0 := by
  induction p generalizing s ψ with
  | pure => exact Rat.zero_mul _
  | unif n k ih => exact (avg_congr fun i => ih i (hp i) s hs ψ).trans avg_zero
  | gate U _ k ih => exact ih hp _ hs _
  | measure b k ih => simp only [untilFound, QProg.runK_measure, ih _ (hp _) s hs]; grind
  | qquery x put _ k ih => exact ih (by simpa [QProg.AtMost] using hp) _ hs _
  | query q k ih =>
    cases e : bad q
    case true => simp [QProg.AtMost, e] at hp
    simp only [QProg.AtMost, e, Bool.false_eq_true, ite_false] at hp
    simp only [untilFound, runK_ofProg_bind]
    refine (Prog.ev_congr_on (hh q s e hs) (g := fun _ => 0) fun r hr => ?_).trans (Prog.ev_const ..)
    simp only [hf _ hr, Option.isSome_none, Bool.false_eq_true, ite_false]
    exact ih _ (hp _) _ hr _

theorem all_simulate {S S' : Sig} {α σ} {h : Handler S S' σ} {bad : S.Q → Bool} {J : σ → Prop}
    (hh : ∀ q s, bad q = false → J s → All (fun r => J r.2) (h q s)) (p : Prog S α) (hp : p.AtMost bad 0) (s) (hs : J s) :
    All (fun r => J r.2) (p.simulate h s) := by
  induction p generalizing s with
  | pure => exact hs
  | unif n k ih => exact fun i => ih i (hp i) s hs
  | query q k ih =>
    cases e : bad q
    case true => simp [AtMost, e] at hp
    simp only [AtMost, e, Bool.false_eq_true, ite_false] at hp
    exact (hh q s e hs).bind fun r hr => ih _ (hp _) _ hr

def improper {G : Group} (m : Move G) : Bool := match m.job, m.action with | .presign b _, .join .. => !b.proper | _, _ => false
def improperNeed {G : Group} : Need G → Bool | .box m => improper m | .key _ => false

theorem parties_proper (owner q s) : (D.parties owner q s).AtMost (S := Needs D.G) improperNeed 0 := by
  have key {α} (name) (k : D.G.Seed → α) : AtMost (S := Needs D.G) improperNeed (.query (.key name) fun x => .pure (k x)) 0 := fun _ => trivial
  have mv (m s) (h : improper m = false) : (D.move m s).AtMost (S := Needs D.G) improperNeed 0 := by
    simp only [Scenario.move, AtMost, improperNeed, h, Bool.false_eq_true, ite_false]; exact fun _ => trivial
  have list {α β} (f : α → Prog (Needs D.G) β) (h : ∀ a, (f a).AtMost improperNeed 0) (l) : (mapList f l).AtMost improperNeed 0 := by
    simpa using atMost_mapList (l := l) fun a _ => h a
  unfold Scenario.parties
  split
  · split
    · trivial
    · exact (mv _ _ rfl).map _
  · split
    next e =>
      refine AtMost.bind (n := 0) (m := 0) (list _ (fun _ => key _ _) _) fun _ => (mv _ _ ?_).map _
      simp only [Scenario.starting] at e
      split at e <;> simp_all [improper]
    · trivial
  · exact mv _ _ (by unfold improper; split <;> simp_all)
  · exact mv _ _ (by unfold improper; split <;> simp_all)
  · split
    · trivial
    split
    · trivial
    refine AtMost.bind (n := 0) (m := 0) (key _ _) fun _ => AtMost.map (list _ (fun j => ?_) _) _
    unfold Scenario.mask; dsimp only; split
    · trivial
    · exact key _ _
  · split
    · trivial
    refine AtMost.bind (n := 0) (m := 0) (key _ _) fun _ => ?_
    split <;> trivial
  · split <;> trivial

theorem keys_proper (q s) : AtMost (S := Boxes D.G) improper (keys D.G q s) (if improperNeed q then 1 else 0) := by
  cases q with
  | box m => exact atMost_query.2 ⟨fun e => by simp [improperNeed, e], fun _ => trivial⟩
  | key name =>
    simp only [keys, Group.lazily]; split
    · trivial
    · exact fun _ => trivial

theorem owner_proper : (D.drawOwner (S := Boxes D.G)).AtMost improper 0 := Hybrid.drawOwner_quiet D _

def Idle (s : QLift.Log D) : Prop := ∀ job, ¬ job.Proper → (s.1 job).1.streams = none

theorem logged_idle (M) (m : Move D.G) (s) (e : improper m = false) (hs : Idle s) : All (fun r => Idle r.2) (QLift.logged D M m s) := by
  have r : All (fun I => ¬ m.job.Proper → I.streams = none) (D.record (S := Sig.empty) D.simulatorCoins m (s.1 m.job).1) := by
    by_cases p : m.job.Proper
    · exact all_of_forall (fun _ n => absurd p n) _
    unfold Scenario.record; dsimp only; split
    next h =>
      obtain ⟨job, a, pk⟩ := m
      cases job <;> simp_all [improper, Job.Proper]
    · exact fun _ => hs _ p
  simp only [QLift.logged, Scenario.idealBoxes, bind_assoc', pure_bind']
  refine r.bind fun I hI => Thr.Once.all_then fun out job n => ?_
  show (update s.1 m.job (I, out) job).1.streams = none
  unfold update; split
  next j => exact hI (j ▸ n)
  · exact hs job n

theorem findersNeedSimulators : FindersNeedSimulators := fun D M h strong => by
  have no (s : QLift.Log D) (hs : Idle s) : QLift.found D M s = none := List.find?_eq_none.2 fun x m => by
    obtain ⟨job, -, e⟩ := List.mem_filterMap.1 m
    simp only [Scenario.pairOf, Scenario.simulatorOf, Option.map_map, Option.map_eq_some_iff] at e
    obtain ⟨σ, y, rfl⟩ := e
    by_cases p : job.Proper
    · simp [h _ _ _ _ _ _ p]
    · rw [hs job p] at y; cases y
  refine ⟨fun A => prob_zero ?_, fun A => ?_⟩
  · have c : (D.experiment strong A).AtMost improper 0 := AtMost.bind (n := 0) (m := 0) owner_proper fun o =>
      AtMost.map (Thr.Count.sim1 keys_proper (Rep3.E2E.Sanity.quiet_simulate (parties_proper o) _ _) _) _
    simp only [Scenario.finder, bind_eq, pure_eq, bind_assoc', pure_bind']
    refine (all_simulate (logged_idle M) _ c _ fun _ _ => rfl).bind fun r hr => ?_
    rw [show List.find? _ _ = none from no r.2 hr]
    simp [Frame.collides]
  · have c : (D.quantumExperiment strong A).AtMost improper (fun _ => false) 0 := QProg.AtMost.bind0 (QProg.atMost_ofProg owner_proper) fun o =>
      QProg.AtMost.map (Lift.count_sim (fun h => Thr.Count.sim1 keys_proper h)
        (Lift.count_sim (c := fun _ => false) (fun {_ n _} _ t => (Rep3.E2E.Sanity.quiet_simulate (parties_proper o) _ t).mono (Nat.zero_le n))
          (QProg.atMost_false _ 0) _) _) _
    rw [Scenario.quantumAdvHash, Rep3.E2E.quantumProb, Lift.qProbWith_eq, QStop.lift_bind', run_bind, Scenario.quantumFinder, QStop.until_lift]
    exact until_none no (fun m s e hs => Thr.Once.all_lift _ (logged_idle M m s e hs)) _ _ _ c _ (fun _ _ => rfl) _

theorem honestMembersNeverClash : HonestMembersNeverClash := fun D L hL hc => findersNeedSimulators (D.running L) _ fun job pk I σ h out proper => by
  have a : ∀ i, ((D.running L).setting job I).corrupt i = false := fun i => by simp [Scenario.setting, Scenario.corrupted, hc]
  have : (D.simulation L job pk ((D.running L).setting job I) σ).pair h out = ([], []) := by
    unfold Scenario.simulation; split
    next ok =>
      refine clash_honest fun r => (stateStep materialStep _ (D.committee L job) _ (L.choice job pk (identOf _ h)) (D.program job pk) (D.length job)
        ⟨hL.1, hL.2 job pk _ proper ok, ?_, rfl, fun s e i j => ?_⟩ (by exact a) r).published
      · simp [Members.size, List.countP_eq_zero.2, a]
      · simp only [streamsAfter, Setting.streams] at e ⊢; simp [e]
    next => rfl
  rw [this]; simp [Frame.collides]

theorem quantumBoundExtends : QuantumBoundExtends := fun D M strong A qr η => by
  obtain ⟨-, -, ctr, -, forger⟩ := quantumExtends D A
  obtain ⟨a, b, c⟩ := Rep3.E2E.static_terms D.setup D.H D.prf strong (D.forger M A)
    (Q := D.quantumForger M ⟨1, fun start => .ofProg (A start)⟩) (congrArg _ (funext fun pk => funext fun sh => forger M pk sh))
  intro Q
  rw [Scenario.quantumBound, Scenario.bound, ctr, a, b, c]; grind

theorem ctrIsCounterMode : CtrIsCounterMode := fun counter key s j =>
  (eq_bvOfFn fun n h => by
    simp only [ctrStream, Nat.mul_add_div (by decide : 128 > 0), Nat.mul_add_mod, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h, Nat.add_zero]).symm

end Faest.Shamir.E2E.Pins
