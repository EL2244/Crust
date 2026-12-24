import ExactSeeds.SlotBatch.Proof.Joined.RulesActs
import ExactSeeds.SlotBatch.Proof.Joined.UsableFade
import ExactSeeds.SlotRuns.Proof.StepStartRules
/-! # The tests of a party under other numbers of batches, and the asks on items -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined.Proof
open Classical Finset Function Common Setup
open SlotRuns (Engine)
open SlotRuns.Engine (memory)
open Protocol (Local Run State Started MayStart MayJoin challenges topsIn partsOf newOf)
open ExactSeeds.Proof (put joinAt startAt approvedAt dropAt restartAt)

variable {Γ : Profile} {φ : ℕ → ℕ} {reqs : List (BatchReq Γ.N)} {i : Fin Γ.N} {p : Local Γ.N} {τ : Type}

theorem alone_batch (b : ℕ) : (alone reqs p).batches[b]? = reqs[b]?.map (⟨·, true, false, false⟩) := List.getElem?_map ..
theorem from_iff {st : State Γ.N τ} (hs : Holds φ reqs st) {x : Name} (hx : x.1 < reqs.length) (prep online) :
    st.From (onName φ x) prep online ↔ (alone reqs p).From x prep online := by
  obtain ⟨⟨T, hT, e⟩, -⟩ := hs x.1 _ (List.getElem?_eq_getElem hx)
  simp only [State.From, alone_batch, List.getElem?_eq_getElem hx, onName, Option.mem_def.1 hT, Option.map_some, Option.mem_def,
    Option.some.injEq, exists_eq_left', e, onBatch]
theorem mayStart_iff {st : State Γ.N τ} (h : Minds φ reqs.length p (st.party i)) (hs : Holds φ reqs st) {r : RunReq Γ.N}
    (hr : ∀ x ∈ r.attempts ++ r.gates, x.1 < reqs.length) : MayStart Γ st i (onRun φ r) ↔ MayStart Γ (alone reqs p) i r := by
  have ha : ∀ x ∈ r.attempts, x.1 < reqs.length := fun x hx => hr x (List.mem_append_left _ hx)
  have hg : ∀ x ∈ r.gates, x.1 < reqs.length := fun x hx => hr x (List.mem_append_right _ hx)
  simp only [MayStart, onRun, ← List.map_append, List.forall_mem_map, Apart.nodup h.inj ha, Apart.nodup h.inj hg, h.approves,
    h.tokens, ne_eq, List.map_eq_nil_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr (forall₂_congr fun x hx => ?_) (and_congr (forall₂_congr fun x hx => ?_) (and_congr_left fun _ =>
      exists_congr fun prep => and_congr_right fun _ => forall₂_congr fun x hx => from_iff hs (hr x hx) _ _))
  · rw [h.ready (ha x hx)]; rfl
  · rw [h.hold (hg x hx), onHold_free]; rfl
theorem mayJoin_iff {st : State Γ.N τ} (h : Minds φ reqs.length p (st.party i)) {r : BatchReq Γ.N} (hs : Holds φ (reqs ++ [r]) st)
    (hn : ∀ b < reqs.length, φ b ≠ φ reqs.length) :
    MayJoin Γ st i (φ reqs.length) (onBatch φ r) ↔ MayJoin Γ (alone (reqs ++ [r]) p) i reqs.length r := by
  have hr := (hs reqs.length r (by simp)).2
  have inj := (h.join hn hr).inj
  have hp (k) : ∀ x ∈ partsOf r k, x.1 < reqs.length + 1 := fun x hx => Nat.lt_succ_of_le (parts_below hr k x hx)
  simp only [MayJoin, partsOf_onBatch, newOf_onBatch, List.forall_mem_map, (h.outside _ hn).2.2]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr (iff_of_true trivial (h.above _ le_rfl).2.2)
    (and_congr_right fun _ => forall_congr' fun k => and_congr (Apart.nodup inj (hp k)) (forall₂_congr fun x hx => ?_))
  by_cases e : x.1 = reqs.length
  · rw [if_pos e, if_pos (show (onName φ x).1 = _ from congrArg φ e)]; rfl
  · have l : x.1 < reqs.length := by have := hp k x hx; omega
    rw [if_neg e, if_neg (show ¬ (onName φ x).1 = _ from hn _ l), h.hold l, onHold_free, from_iff (p := p) hs (by simp; omega)]; rfl

theorem keeps_refl (p : Local Γ.N) : KeepsRuns p p := fun u hu => ⟨u, hu, rfl, fun _ => rfl, id⟩
theorem keeps_set {q : Local Γ.N} {m : ℕ} {u u' : Run Γ.N} (hu : p.runs[m]? = some u) (hl : u.live = true) (e : u'.req = u.req)
    (hq : q.runs = p.runs.set m u') (hs : u.sent = true → u'.sent = true := by simp) : KeepsRuns p q := fun y hy => by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
  by_cases c : m = j
  · subst c
    obtain rfl : u = y := Option.some.inj (hu.symm.trans hj)
    exact ⟨u', hq ▸ List.mem_set (List.getElem?_eq_some_iff.1 hu).1 _, e, fun f => (nomatch hl.symm.trans f), hs⟩
  · exact ⟨y, hq ▸ List.mem_of_getElem? ((List.getElem?_set_ne c).trans hj), rfl, fun _ => rfl, id⟩

section Asks
variable {G : Engine Γ} (J : Setup Γ G) {ρ : Rule} (H : Bytes → Out) (C : Finset G.H) (cap : ℕ) (a : Rho × Mat) (s : Pair)
  (Q : Type) (R : Q → Type)
variable (φ reqs i) in
/-- What `RulesRenamed` says of one ask. -/
def Renamed (x : Protocol.Ask Γ.N noRule) (p : Local Γ.N) (st : State Γ.N (Held ρ)) : Prop :=
  ∃ o p' o' st', rules (J := J) H C a s i reqs x p = pure (o, p') ∧
    memory (G := G) (Q := Q) (R := R) ρ C cap (fun z => pure (H z)) a s (onAsk φ x) st = pure (o', st') ∧
    ((o = .done ∧ o' = .done) ∨ (o = .refused ∧ o' = .refused ∧ p' = p ∧ st' = st)) ∧
    Minds φ reqs.length p' (st'.party i) ∧ KeepsRuns p p' ∧ (∀ j, j ≠ i → st'.party j = st.party j) ∧
    st'.values = st.values ∧ st'.count = st.count ∧
    (st'.batches = st.batches ∨ ∃ b pass T, x = .verdict i b pass ∧ o = .done ∧ st.batches[φ b]? = some T ∧
      st'.batches = st.batches.set (φ b) { T with passed := T.passed || pass }) ∧
    (∀ m ∈ st'.signed, m ∈ st.signed ∨ ∃ r : RunReq Γ.N, r.msg = m ∧ r.S ⊆ r.O ∧ #r.S = Γ.approvers ∧
      Started Γ C st' (if Γ.fixed then r.S else r.O) r ∧ Tested Γ p' r) ∧
    ∀ y ∈ st'.given, y ∈ st.given ∨ ∃ u ∈ p'.runs, ∃ c b,
      challenges Γ (LowerBounds.Exact.fixedHash H) (a, image a.2 s) u.req u.view = pure c ∧
      step Γ u.req (fun b => scale (c b).2 (low (image a.2 s))) u.view = .release b ∧
      Started Γ C st' u.req.O (onRun φ u.req) ∧ y = (u.req.msg, assemble a.2 (image a.2 s) (topsIn u.view b) (c b).1 (c b).2
        (modq (st.values.nonce ((onRun φ u.req).attempts.getD b default)) + scale (c b).2 (modq s.1)))
variable {J H C cap a s Q R} {x : Protocol.Ask Γ.N noRule} {st : State Γ.N (Held ρ)}
/-- The rules on the state of one party alone. -/
abbrev Solo (x : Protocol.Ask Γ.N noRule) : J.Code (Protocol.Answer noRule × State Γ.N (Held noRule)) :=
  memory (G := G) noRule C 0 (fun z => pure (H z)) a s x (alone reqs p)
theorem rules_of {o v} (e : Solo (J := J) (H := H) (C := C) (a := a) (s := s) (reqs := reqs) (p := p) x = pure (o, v)) :
    rules (J := J) H C a s i reqs x p = pure (o, v.party i) := (congrArg _ e).trans (map_pure _ _)
theorem renamed_no (h : Minds φ reqs.length p (st.party i))
    (e : Solo (J := J) (H := H) (C := C) (a := a) (s := s) (reqs := reqs) (p := p) x = pure (.refused, alone reqs p))
    (e' : memory (G := G) (Q := Q) (R := R) ρ C cap (fun z => pure (H z)) a s (onAsk φ x) st = pure (.refused, st)) :
    Renamed φ reqs i J H C cap a s Q R x p st :=
  ⟨_, _, _, _, rules_of e, e', .inr ⟨rfl, rfl, rfl, rfl⟩, h, keeps_refl _, fun _ _ => rfl, rfl, rfl, .inl rfl,
    fun _ => .inl, fun _ => .inl⟩
theorem renamed_put {q q' : Local Γ.N} (h : Minds φ reqs.length q q') (k : KeepsRuns p q)
    (e : Solo (J := J) (H := H) (C := C) (a := a) (s := s) (reqs := reqs) (p := p) x = pure (.done, put (alone reqs p) i q))
    (e' : memory (G := G) (Q := Q) (R := R) ρ C cap (fun z => pure (H z)) a s (onAsk φ x) st = pure (.done, put st i q')) :
    Renamed φ reqs i J H C cap a s Q R x p st :=
  ⟨_, q, _, _, (rules_of e).trans (by simp [put]), e', .inl ⟨rfl, rfl⟩, by simpa [put] using h, k,
    fun _ c => update_of_ne c _ _, rfl, rfl, .inl rfl, fun _ => .inl, fun _ => .inl⟩

variable (h : Minds φ reqs.length p (st.party i))
include h
theorem renamed_approve (m : Bytes) : Renamed φ reqs i J H C cap a s Q R (.approve i m) p st :=
  renamed_put (h.approve m) (keeps_refl p) rfl rfl
theorem renamed_restart : Renamed φ reqs i J H C cap a s Q R (.restart i) p st :=
  renamed_put h.restart (fun u hu => ⟨_, List.mem_map_of_mem hu, rfl, fun e => by cases u; cases e; rfl, id⟩) rfl rfl
theorem renamed_drop (k) {y : Name} (hy : y.1 < reqs.length) : Renamed φ reqs i J H C cap a s Q R (.drop i k y) p st := by
  have t : (st.party i).hold k (onName φ y) = .free ↔ p.hold k y = .free := by rw [h.hold hy, onHold_free]
  by_cases c : p.hold k y = .free
  · exact renamed_put (h.drop k hy) (keeps_refl p) (if_pos c) (if_pos (t.2 c))
  · exact renamed_no h (if_neg c) (if_neg (mt t.1 c))
theorem renamed_closeAttempt {y : Name} (hy : y.1 < reqs.length) :
    Renamed φ reqs i J H C cap a s Q R (.closeAttempt i y) p st := by
  by_cases c : p.ready y = true
  · exact renamed_put (h.close Γ (as := [y]) (by simpa)) (keeps_refl p) (if_pos c) (if_pos ((h.ready hy).trans c))
  · exact renamed_no h (if_neg c) (if_neg fun e => c ((h.ready hy).symm.trans e))
theorem renamed_closeRun (m : ℕ) : Renamed φ reqs i J H C cap a s Q R (.closeRun i m) p st := by
  have e' := h.run m
  cases e : p.runs[m]? with
  | none =>
    rw [e] at e'
    exact renamed_no h (by simp only [Solo, memory, Protocol.host, alone, e]) (by simp only [onAsk, memory, Protocol.host, e']; rfl)
  | some u =>
    rw [e] at e'
    by_cases c : u.live = true
    · exact renamed_put (h.closeRun Γ m (h.inside.2.2 u (List.mem_of_getElem? e))) (keeps_set (u' := { u with live := false }) e c rfl rfl)
        (by simp only [Solo, memory, Protocol.host, alone, e, if_pos c]; rfl)
        (by simp only [onAsk, memory, Protocol.host, e', Option.map_some, if_pos c]; rfl)
    · exact renamed_no h (by simp only [Solo, memory, Protocol.host, alone, e, if_neg c])
        (by simp only [onAsk, memory, Protocol.host, e', Option.map_some, if_neg c])
theorem renamed_verdict (hs : Holds φ reqs st) {b : ℕ} (hb : b < reqs.length) (pass : Bool)
    (go : pass = true → ∀ T ∈ st.batches[φ b]?, T.going = true ∧ T.spoiled = false) :
    Renamed φ reqs i J H C cap a s Q R (.verdict i b pass) p st := by
  obtain ⟨⟨T, hT, e⟩, hr⟩ := hs b _ (List.getElem?_eq_getElem hb)
  have hB := (alone_batch (p := p) b).trans (congrArg _ (List.getElem?_eq_getElem hb))
  have j := (h.within b hb).2.2.1
  by_cases c : i ∉ C ∧ p.joined b = some true
  · have c' : i ∉ C ∧ (st.party i).joined (φ b) = some true ∧ (pass = true → T.going = true ∧ (!T.spoiled) = true) :=
      ⟨c.1, j.trans c.2, fun t => by simp [go t T hT]⟩
    refine ⟨.done, p.verdict b reqs[b] pass, .done, { put st i ((st.party i).verdict (φ b) T.req pass) with
        batches := st.batches.set (φ b) { T with passed := T.passed || pass } },
      (rules_of (o := .done) (v := { put (alone reqs p) i (p.verdict b reqs[b] pass) with
        batches := (alone reqs p).batches.set b ⟨reqs[b], true, false, false || pass⟩ }) ?_).trans (by simp [put]),
      by simp only [onAsk, memory, Protocol.host, Option.mem_def.1 hT, if_pos c']; rfl, .inl ⟨rfl, rfl⟩, ?_, keeps_refl p,
      fun _ c => update_of_ne c _ _, rfl, rfl, .inr ⟨b, pass, T, rfl, rfl, hT, rfl⟩, fun _ => .inl, fun _ => .inl⟩
    · simp only [Solo, memory, Protocol.host, hB, Option.map_some]
      exact if_pos ⟨c.1, c.2, fun _ => ⟨trivial, rfl⟩⟩
    · simpa [e, put] using h.verdict hb hr pass
  · refine renamed_no h ?_ ?_
    · simp only [Solo, memory, Protocol.host, hB, Option.map_some]
      exact if_neg fun t => c ⟨t.1, t.2.1⟩
    · simp only [onAsk, memory, Protocol.host, Option.mem_def.1 hT]
      exact if_neg fun t => c ⟨t.1, j.symm.trans t.2.1⟩
end Asks
end ExactSeeds.SlotBatch.Joined.Proof
