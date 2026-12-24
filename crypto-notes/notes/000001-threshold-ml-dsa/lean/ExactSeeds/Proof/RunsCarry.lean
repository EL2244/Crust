import ExactSeeds.Proof.RunsFirst
/-! # A second batch that carries the kept part -/
noncomputable section
namespace ExactSeeds.Proof.Runs
open Classical Finset Function Common Protocol Completes Loop
open LowerBounds.Exact (law fixedHash)

variable {E : Scene} {x : Session E.Γ E.ρ} {st s : E.St}
/-- The second batch and the second run. -/
abbrev second (x : Session E.Γ E.ρ) : BatchReq E.Γ.N := ⟨x.prep, x.online, 0, 1, 0, [((0, 0), (1, 0))]⟩
abbrev again (x : Session E.Γ E.ρ) : RunReq E.Γ.N := ⟨x.msg, x.O, x.S, [(1, 0)], [(0, 0)], E.Γ.approval⟩
/-- All honest preparers have closed the first attempt, and hold its kept part and the gate as free. -/
structure Freed (x : Session E.Γ E.ρ) (s : E.St) : Prop where
  batches : ∃ p, s.batches = [⟨x.first 1 1, true, false, p⟩]
  count : s.count = 1
  clean : Clean s
  items : ∀ j ∈ x.prep \ E.C, (s.party j).hold .kept (0, 0) = .free ∧ (s.party j).hold .gate (0, 0) = .free ∧
    (s.party j).joined 1 = none
  online : ∀ j ∈ x.O \ E.C, (s.party j).runs.length = 1 ∧ (j ∈ x.S → x.msg ∈ (s.party j).approves) ∧
    (E.Γ.approval = true → (x.msg, x.O, x.S) ∈ (s.party j).tokens)

theorem ends_close (sub : x.O ⊆ x.prep) (carry : E.Γ.carry = true) {w p o}
    (R : Ran (x.request 1 1) 0 (batched (approvedBy x.S x.msg (State.start (Held.empty E.ρ))) (x.first 1 1) w p) o s)
    (three : o.2.length = 3) : E.Ends (toAll E.Γ E.ρ E.C (x.prep \ x.O) (.closeAttempt · (0, 0))) s fun _ s' =>
      Freed x s' ∧ s'.values = w ∧ s'.given = s.given ∧ s'.signed = s.signed := by
  have blank := (Blank.start (E := E)).approve x.S x.msg
  have other j (hj : j ∈ (x.prep \ x.O) \ E.C) : ∃ l, s.party j = prepared x 1 1 l := by
    simp only [mem_sdiff] at hj
    exact ⟨_, (R.others j fun c => hj.1.2 (mem_sdiff.1 c).1).trans (batched_party blank (mem_sdiff.2 ⟨hj.1.1, hj.2⟩))⟩
  refine ends_mono (ends_put _ _ (fun _ p => p.close E.Γ [(0, 0)]) fun j hj s' c _ => ?_) fun _ s' e => ?_
  · obtain ⟨l, e⟩ := other j hj
    rw [← c]
    exact if_pos (by rw [c, e]; simp [prepared, Local.verdict, Session.first])
  subst e
  have online j (hj : j ∈ x.O \ E.C) : (E.putAll s ((x.prep \ x.O) \ E.C) fun _ p => p.close E.Γ [(0, 0)]).party j =
      (begun (x.request 1 1) 0 (prepared x 1 1 ((approvedBy x.S x.msg (State.start (Held.empty E.ρ))).party j).approves)).closeRun
        E.Γ 0 ⟨x.request 1 1, true, o.2, true⟩ := by
    rw [putAll_out (by simp [(mem_sdiff.1 hj).1]), R.closed three j hj,
      batched_party blank (mem_sdiff.2 ⟨sub (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩)]
  refine ⟨⟨⟨p, R.same.2.1⟩, R.same.2.2.1, R.clean, fun j hj => ?_, fun j hj => ?_⟩, R.same.1, rfl, rfl⟩
  · by_cases c : j ∈ x.O
    · rw [online j (mem_sdiff.2 ⟨c, (mem_sdiff.1 hj).2⟩), begun]
      split_ifs <;> simp [Local.closeRun, Local.close, agreed, started, prepared, Local.verdict, joinedTo, Session.first,
        Session.request, partsOf, newOf, carry]
    · have hj' : j ∈ (x.prep \ x.O) \ E.C := by simp_all
      obtain ⟨l, e⟩ := other j hj'
      rw [putAll_in hj', e]
      simp [Local.close, prepared, Local.verdict, joinedTo, Session.first, partsOf, newOf, carry]
  · have ok : j ∈ x.S → _ := fun c => approves_approvedBy (msg := x.msg) (st := State.start (Held.empty E.ρ))
      (mem_sdiff.2 ⟨c, (mem_sdiff.1 hj).2⟩)
    rw [online j hj, begun]
    split_ifs with c
    · exact ⟨rfl, ok, fun _ => List.mem_cons_self⟩
    · exact ⟨rfl, ok, fun a => absurd ⟨a, rfl⟩ c⟩

theorem Freed.mayBatch (h : Freed x s) (F : Fits E.C E.s x) (hc : 2 ≤ E.cap) : MayBatch s (second x) 0 := by
  obtain ⟨p, e⟩ := h.batches
  refine ⟨fun j hj => ⟨(mem_sdiff.1 hj).1, F.sets.1, ?_, online_fits ⟨F.sets.2.1, F.sets.2.2.1⟩, fun i => ?_⟩, F.sets.1,
    by rw [h.count]; exact hc, fun _ _ => ⟨le_rfl, by simp⟩⟩
  · rw [e]; exact (h.items j hj).2.2
  · rw [e]
    cases i <;> simp [partsOf, newOf, (h.items j hj).1, State.From, Session.first]
theorem Freed.ready (h : Freed x s) (F : Fits E.C E.s x) (w p) : Ready (again x) 1 (batched s (second x) w p) := by
  obtain ⟨p', e⟩ := h.batches
  have sub {j} (hj : j ∈ x.O \ E.C) : j ∈ (second x).prep \ E.C := mem_sdiff.2 ⟨F.sets.2.1 (mem_sdiff.1 hj).1, (mem_sdiff.1 hj).2⟩
  refine ⟨online_of_fits F rfl, fun j hj => ?_, fun j hj => by rw [batched_in (sub hj)]; exact (h.online j hj).1,
    fun y hy => ⟨(0, 0), by simp_all [batched, partsOf]⟩, h.clean⟩
  unfold MayStart
  rw [batched_in (sub hj), e]
  refine ⟨(mem_sdiff.1 hj).1, F.sets.2.2.1, F.sets.2.2.2.1, F.sets.2.2.2.2, by simp, by simp, by simp, by simp, ?_, ?_,
    ⟨x.prep, F.sets.2.1, ?_⟩, (h.online j hj).2.1, fun a => ⟨a, (h.online j hj).2.2 a⟩⟩
  · simp [Local.verdict]
  · simp [Local.verdict, joinedTo, partsOf, (h.items j (sub hj)).2.1]
  · simp [State.From, batched, e, Session.first, Session.online]

/-- A run on one wired attempt and one gate gives the result of the steps on true values. -/
theorem output_one (M : Marks) (F : Fits E.C E.s x) {r : RunReq E.Γ.N} {a g : Name} (e : r.attempts = [a] ∧ r.gates = [g])
    {h : Held E.ρ} (w : Wired E.Γ.σ E.a.2 h a) (hg : ∀ p, 0 ≤ h.gate g p ∧ h.gate g p ≤ E.Γ.setting.B) :
    honest (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu r.msg) (h.nonce a) (h.gate g) = pure (output r h) := by
  rw [← output_eq M F.short.2 (small_of_valid F.valid) (by simpa [e.1] using w) (by simpa [e.2] using hg), e.1, e.2]
  exact (inTurn_one _ _).symm
theorem three_iff (M : Marks) {r : RunReq E.Γ.N} {a : Name} (e : r.attempts = [a]) {h : Held E.ρ} (w : Wired E.Γ.σ E.a.2 h a) :
    unmarked r [E.φ0 r h] = [] ↔ ¬ LowClear E.H E.Γ.σ E.a.2 E.s (E.mu r.msg) (h.nonce a) := by
  have n : E.name r 0 = a := by simp [Scene.name, e]
  rw [← n, ← φ0_iff M (by simp [e]) (n ▸ w)]
  simp [unmarked, e]

/-- What the coordinator does after the first batch. -/
def afterFirst (x : Session E.Γ E.ρ) : Driver E.Γ E.ρ (Option Sig) := do
  let (o, v) ← run E.H E.Γ E.ρ E.C E.pk (x.request 1 1) 0
  if v.length = 3 then
    let _ ← toAll E.Γ E.ρ E.C (x.prep \ x.O) (.closeAttempt · (0, 0))
    batch E.Γ E.ρ E.C 1 (second x) x.z 0
    Prod.fst <$> run E.H E.Γ E.ρ E.C E.pk (again x) 1
  else pure o
theorem same_afterFirst (M : Marks) (F : Fits E.C E.s x) (carry : E.Γ.carry = true) (hc : 2 ≤ E.cap) (kp f m ω ζ p) :
    ((fun r => ((r.1, {y | y ∈ r.2.given}, {m | m ∈ r.2.signed}) : Outcome)) <$> (afterFirst x).serve E.host
      (batched (approvedBy x.S x.msg (State.start (Held.empty E.ρ))) (x.first 1 1)
        (laid E (x.first 1 1) 0 x.named (Held.empty E.ρ) kp f m ω ζ) p)).Same (do
      let f' ← several 1 (nonce 2) 0
      (fun o => (o, {y | ∃ σ ∈ o, y = (x.msg, σ)}, {x.msg})) <$> honest (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s (E.mu x.msg)
        (join (kp 0) (if LowClear E.H E.Γ.σ E.a.2 E.s (E.mu x.msg) (join (kp 0) (f 0)) then f 0 else f' 0))
        fun p => (m 0 p).val + x.named 0 p) := by
  set h := laid E (x.first 1 1) 0 x.named (Held.empty E.ρ) kp f m ω ζ
  obtain ⟨w, en⟩ : Wired _ _ h (0, 0) ∧ h.nonce (0, 0) = _ := values_first one_pos
  obtain ⟨⟨o, v⟩, s, e, R⟩ := ends_run (ready_request F one_pos one_pos h p)
  have out := output_one M F (r := x.request 1 1) ⟨rfl, rfl⟩ w (gate_range (F.named 0) (m 0))
  have given := fun y => (R.given y).trans (or_iff_right List.not_mem_nil)
  have only := fun m hm => (R.settles.only m hm).resolve_left List.not_mem_nil
  have signed := R.settles.new (0, 0) rfl (R.settled _ List.mem_cons_self)
  have three := R.three.trans (three_iff M (r := x.request 1 1) rfl w)
  erw [← R.out, en] at out
  erw [en] at three
  rw [afterFirst, serve_seq, e, pure_bind]
  by_cases c : LowClear E.H E.Γ.σ E.a.2 E.s (E.mu x.msg) (join (kp 0) (f 0))
  · simp only [if_neg fun d => three.1 d c, if_pos c]
    erw [out]
    rw [serve_pure, map_pure, map_pure, outcome_eq given only signed]
    exact ((Prog.Same.of_eq (by simp only [several, each_succ, each_zero, map_bind, bind_assoc, map_pure, pure_bind]; rfl)).trans
      (.sample_const (nonce 2) _)).symm
  obtain rfl : o = none := Prog.ret.inj (out.symm.trans (honest_marked (fun d => c d.1) _))
  obtain ⟨_, s', e', free, ev, eg, es⟩ := ends_close F.sets.2.1 carry R (three.2 c)
  obtain ⟨p', eb⟩ := free.batches
  simp only [if_pos (three.2 c), if_neg c]
  rw [serve_seq, e', pure_bind]
  have e1 : s'.batches.length = 1 := by rw [eb]; rfl
  have := law_batch (z := x.z) (free.mayBatch F hc) (Prod.fst <$> run E.H E.Γ E.ρ E.C E.pk (again x) 1)
    (fun r => ((r.1, {y | y ∈ r.2.given}, {m | m ∈ r.2.signed}) : Outcome))
    fun _ f' _ => (fun o => (o, {y | ∃ σ ∈ o, y = (x.msg, σ)}, {x.msg})) <$> honest (fixedHash E.H) E.Γ.σ E.Γ.setting.B E.a.2 E.s
      (E.mu x.msg) (join (kp 0) (f' 0)) fun p => (m 0 p).val + x.named 0 p
  rw [e1, ev] at this
  refine (this fun k' f' m' ω' ζ' p => ?_).trans (.of_eq (by simp only [several, each_zero, map_pure, pure_bind]))
  set h' := laid E (second x) 1 0 h k' f' m' ω' ζ'
  obtain ⟨w', en'⟩ : Wired _ _ h' (1, 0) ∧ h'.nonce (1, 0) = _ :=
    wired_laid (y := (0, 0)) (j := 0) one_pos rfl (keptLaid_old (by simp) keptLaid_new)
  obtain ⟨⟨o, v'⟩, s'', e'', R'⟩ := ends_run (free.ready F h' p)
  have out' := output_one M F (r := again x) ⟨rfl, rfl⟩ w' (gate_range (F.named 0) (m 0))
  erw [← R'.out, en'] at out'
  erw [serve_map, e'', out']
  simp only [map_pure]
  refine .of_eq (congrArg pure (outcome_eq (fun y => (R'.given y).trans (or_iff_right fun d => ?_)) (fun m hm => ?_)
    (R'.settles.more (es ▸ signed))))
  · simpa using (given y).1 (eg ▸ d)
  · exact (R'.settles.only m hm).elim (fun d => only m (es ▸ d)) id
end Runs

open Runs Common Completes Loop in
theorem carried_of (M : Protocol.Marks) : Carried := fun H Γ ρ C cap a s x F carry hc => by
  let E : Scene := ⟨H, Γ, ρ, C, cap, a, s⟩
  have := (same_first (E := E) (k := 1) (g := 1) F (Nat.le_of_succ_le hc) (afterFirst (E := E) x) _ _
    (same_afterFirst (E := E) M F carry hc)).env_law Env.closed
  rw [expected_eq, carried_eq]
  unfold outcome signCarried opening
  simp only [bind_assoc]
  refine Eq.trans this (ext_mean fun φ => ?_)
  change mean (LowerBounds.Exact.law _) φ = _
  simp only [law_bind, law_map, ← many.eq_1, many_succ, many_zero, mean_bind, mean_map, mean_pure, Loop.cons]
  rfl
end ExactSeeds.Proof
