import ExactSeeds.Robust.Proof.Join.RulesActs
import ExactSeeds.Robust.Proof.StepStartRules
/-! # The tests of a party under other numbers of batches, and the asks on items -/
noncomputable section
namespace ExactSeeds.Robust.Join.Proof
open Classical Finset Function Common Setup
open Engine (memory)
open Protocol (topsIn partsOf newOf)
open Robust.Proof (put joinAt startAt auditAt dropAt restartAt)

variable {Γ : Profile} {φ : ℕ → ℕ} {reqs : List (BatchReq Γ.N)} {i : Fin Γ.N} {p : Local Γ} {τ : Type}

theorem alone_batch (b : ℕ) : (alone reqs p).batches[b]? = reqs[b]?.map (⟨·, true, false, false⟩) := List.getElem?_map ..
theorem preparers_eq {st : Robust.State Γ τ} (hs : Stands φ reqs st) {x : Name} (hx : x.1 < reqs.length) :
    st.preparers (onName φ x) = (alone reqs p).preparers x := by
  obtain ⟨⟨T, hT, e⟩, -⟩ := hs x.1 _ (List.getElem?_eq_getElem hx)
  simp only [State.preparers, alone_batch, List.getElem?_eq_getElem hx, onName, Option.mem_def.1 hT, Option.map_some, e, onBatch]
theorem mayStart_iff {st : Robust.State Γ τ} (h : Minds φ reqs.length p (st.party i)) (hs : Stands φ reqs st) {r : Request Γ}
    (hr : ∀ x ∈ r.attempts ++ r.gates, x.1 < reqs.length) : MayStart st i (onRun φ r) ↔ MayStart (alone reqs p) i r := by
  have ha : ∀ x ∈ r.attempts, x.1 < reqs.length := fun x hx => hr x (List.mem_append_left _ hx)
  have hg : ∀ x ∈ r.gates, x.1 < reqs.length := fun x hx => hr x (List.mem_append_right _ hx)
  simp only [MayStart, onRun, ← List.map_append, List.forall_mem_map, Apart.nodup h.inj ha, Apart.nodup h.inj hg, h.approves,
    ne_eq, List.map_eq_nil_iff, List.length_map]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ =>
    and_congr (forall₂_congr fun x hx => ?_) (and_congr (forall₂_congr fun x hx => ?_) (and_congr_left fun _ =>
      forall₂_congr fun x hx => by rw [preparers_eq (p := p) hs (hr x hx)]))
  · rw [h.ready (ha x hx)]; rfl
  · rw [h.hold (hg x hx), onHold_free]; rfl
theorem mayJoin_iff {st : Robust.State Γ τ} (h : Minds φ reqs.length p (st.party i)) {r : BatchReq Γ.N} (hs : Stands φ (reqs ++ [r]) st)
    (hn : ∀ b < reqs.length, φ b ≠ φ reqs.length) :
    MayJoin st i (φ reqs.length) (onBatch φ r) ↔ MayJoin (alone (reqs ++ [r]) p) i reqs.length r := by
  have hr := (hs reqs.length r (by simp)).2
  have inj := (h.join hn hr).inj
  have hp (k) : ∀ x ∈ partsOf r k, x.1 < reqs.length + 1 := fun x hx => Nat.lt_succ_of_le (parts_below hr k x hx)
  simp only [MayJoin, partsOf_onBatch, newOf_onBatch, List.forall_mem_map, (h.outside _ hn).2.2]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr (iff_of_true trivial (h.above _ le_rfl).2.2)
    (forall_congr' fun k => and_congr (Apart.nodup inj (hp k)) (forall₂_congr fun x hx => ?_))
  by_cases e : x.1 = reqs.length
  · rw [if_pos e, if_pos (show (onName φ x).1 = _ from congrArg φ e)]; rfl
  · have l : x.1 < reqs.length := by have := hp k x hx; omega
    rw [if_neg e, if_neg (show ¬ (onName φ x).1 = _ from hn _ l), h.hold l, onHold_free, preparers_eq (p := p) hs (by simp; omega)]; rfl
theorem mayAudit_iff {n : ℕ} {p' : Local Γ} (h : Minds φ n p p') {l : List (Refusal Γ)}
    (hl : ∀ y ∈ l, ∀ x ∈ y.req.attempts ++ y.req.gates, x.1 < n) : p'.MayAudit (l.map (onRefusal φ)) ↔ p.MayAudit l := by
  have old (y) (hy : y ∈ l) : onRefusal φ y ∈ p'.refused ↔ y ∈ p.refused := by
    rw [h.refused.1, List.mem_map]
    exact ⟨fun ⟨z, hz, e⟩ => (Apart.refusal h.inj (h.inside.2.2.2 z (List.mem_append_left _ hz)) (hl y hy)).1 e ▸ hz, fun m => ⟨y, m, rfl⟩⟩
  by_cases c : ∀ y ∈ l, y ∈ p.refused
  swap
  · exact iff_of_false (fun k => c fun y hy => (old y hy).1 (k.2.2.2 _ (List.mem_map_of_mem hy)).1) fun k => c fun y hy => (k.2.2.2 y hy).1
  have names {z : List (Refusal Γ)} (hz : ∀ y ∈ z, y ∈ p.refused ++ p.audits.flatten) :
      (z.map (onRefusal φ)).map (·.name) = (z.map (·.name)).map (onName φ) ∧ ∀ x ∈ z.map (·.name), x.1 < n := by
    refine ⟨?_, fun x hx => ?_⟩
    · rw [List.map_map, List.map_map]
      exact List.map_congr_left fun y hy => name_onRun (h.placed y (hz y hy))
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      exact h.inside.2.2.2 y (hz y hy) _ (List.mem_append_left _ (name_mem (h.placed y (hz y hy))))
  have here := names fun y hy => List.mem_append_left _ (c y hy)
  unfold Local.MayAudit
  rw [here.1, Apart.nodup h.inj here.2, h.refused.2]
  simp only [List.forall_mem_map, ne_eq, List.map_eq_nil_iff, List.length_map]
  refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => forall₂_congr fun y hy =>
    and_congr (old y hy) (and_congr_right fun _ => forall₂_congr fun z hz => not_congr ?_)
  have there := names fun w hw => List.mem_append_right _ (List.mem_flatten.2 ⟨z, hz, hw⟩)
  rw [there.1, show (onRefusal φ y).name = onName φ y.name from name_onRun (h.placed y (List.mem_append_left _ (c y hy)))]
  exact Apart.mem h.inj there.2 (here.2 _ (List.mem_map_of_mem hy))

theorem keeps_refl (p : Local Γ) : KeepsRuns p p := fun u hu => ⟨u, hu, rfl, fun _ => rfl⟩
theorem keeps_set {q : Local Γ} {m : ℕ} {u u' : Run Γ} (hu : p.runs[m]? = some u) (hl : u.live = true) (e : u'.req = u.req)
    (hq : q.runs = p.runs.set m u') : KeepsRuns p q := fun y hy => by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hy
  by_cases c : m = j
  · subst c
    obtain rfl : u = y := Option.some.inj (hu.symm.trans hj)
    exact ⟨u', hq ▸ List.mem_set (List.getElem?_eq_some_iff.1 hu).1 _, e, fun f => (nomatch hl.symm.trans f)⟩
  · exact ⟨y, hq ▸ List.mem_of_getElem? ((List.getElem?_set_ne c).trans hj), rfl, fun _ => rfl⟩

section Asks
variable {G : Engine Γ} (J : Setup Γ G) {ρ : Rule} (H : Bytes → Out) (cap : ℕ) (a : Rho × Mat) (s : Pair)
  (Q : Type) (R : Q → Type)
variable (φ reqs i) in
/-- What `RulesRenamed` says of one ask. -/
def Renamed (x : Robust.Ask Γ noRule) (p : Local Γ) (st : Robust.State Γ (Held ρ)) : Prop :=
  ∃ o p' o' st', rules (J := J) H a s i reqs x p = pure (o, p') ∧
    memory (G := G) (Q := Q) (R := R) ρ cap (fun z => pure (H z)) a s (onAsk φ x) st = pure (o', st') ∧
    ((o = .done ∧ o' = .done) ∨ (o = .refused ∧ o' = .refused ∧ p' = p ∧ st' = st)) ∧
    Minds φ reqs.length p' (st'.party i) ∧ KeepsRuns p p' ∧ (∀ j, j ≠ i → st'.party j = st.party j) ∧
    st'.values = st.values ∧ st'.count = st.count ∧
    (st'.batches = st.batches ∨ ∃ b pass T, x = .verdict i b pass ∧ o = .done ∧ st.batches[φ b]? = some T ∧
      st'.batches = st.batches.set (φ b) { T with passed := T.passed || pass }) ∧
    (∀ m ∈ st'.signed, m ∈ st.signed ∨ ∃ u ∈ p'.runs, u.req.msg = m ∧ i ∉ G.corrupt ∧ Quorum G.corrupt st' (onRun φ u.req)) ∧
    ∀ y ∈ st'.given, y ∈ st.given ∨ ∃ u ∈ p'.runs, ∃ c b,
      challenges (LowerBounds.Exact.fixedHash H) (a, image a.2 s) u.req u.view = pure c ∧
      u.req.step (fun b => scale (c b).2 (low (image a.2 s))) u.view = .release b ∧
      Sent G.corrupt st' (onRun φ u.req) [] ∧ y = (u.req.msg, assemble a.2 (image a.2 s) (topsIn u.view b) (c b).1 (c b).2
        (modq (st.values.nonce ((onRun φ u.req).name b)) + scale (c b).2 (modq s.1)))
variable {J H cap a s Q R} {x : Robust.Ask Γ noRule} {st : Robust.State Γ (Held ρ)}
/-- The rules on the state of one party alone. -/
abbrev Solo (x : Robust.Ask Γ noRule) : J.Code (Robust.Answer noRule × Robust.State Γ (Held noRule)) :=
  memory (G := G) noRule 0 (fun z => pure (H z)) a s x (alone reqs p)
theorem rules_of {o v} (e : Solo (J := J) (H := H) (a := a) (s := s) (reqs := reqs) (p := p) x = pure (o, v)) :
    rules (J := J) H a s i reqs x p = pure (o, v.party i) := (congrArg _ e).trans (map_pure _ _)
theorem renamed_no (h : Minds φ reqs.length p (st.party i))
    (e : Solo (J := J) (H := H) (a := a) (s := s) (reqs := reqs) (p := p) x = pure (.refused, alone reqs p))
    (e' : memory (G := G) (Q := Q) (R := R) ρ cap (fun z => pure (H z)) a s (onAsk φ x) st = pure (.refused, st)) :
    Renamed φ reqs i J H cap a s Q R x p st :=
  ⟨_, _, _, _, rules_of e, e', .inr ⟨rfl, rfl, rfl, rfl⟩, h, keeps_refl _, fun _ _ => rfl, rfl, rfl, .inl rfl,
    fun _ => .inl, fun _ => .inl⟩
theorem renamed_put {q q' : Local Γ} (h : Minds φ reqs.length q q') (k : KeepsRuns p q)
    (e : Solo (J := J) (H := H) (a := a) (s := s) (reqs := reqs) (p := p) x = pure (.done, put (alone reqs p) i q))
    (e' : memory (G := G) (Q := Q) (R := R) ρ cap (fun z => pure (H z)) a s (onAsk φ x) st = pure (.done, put st i q')) :
    Renamed φ reqs i J H cap a s Q R x p st :=
  ⟨_, q, _, _, (rules_of e).trans (by simp [put]), e', .inl ⟨rfl, rfl⟩, by simpa [put] using h, k,
    fun _ c => update_of_ne c _ _, rfl, rfl, .inl rfl, fun _ => .inl, fun _ => .inl⟩

variable (h : Minds φ reqs.length p (st.party i))
include h
theorem renamed_approve (m : Bytes) : Renamed φ reqs i J H cap a s Q R (.approve i m) p st :=
  renamed_put (h.approve m) (keeps_refl p) rfl rfl
theorem renamed_restart : Renamed φ reqs i J H cap a s Q R (.restart i) p st :=
  renamed_put h.restart (fun u hu => ⟨_, List.mem_map_of_mem hu, rfl, fun e => by cases u; cases e; rfl⟩) rfl rfl
theorem renamed_audit {l : List (Refusal Γ)} (hl : ∀ y ∈ l, ∀ x ∈ y.req.attempts ++ y.req.gates, x.1 < reqs.length) :
    Renamed φ reqs i J H cap a s Q R (.audit i l) p st := by
  have t := mayAudit_iff h hl
  by_cases c : i ∉ G.corrupt ∧ p.MayAudit l
  · exact renamed_put (h.audit fun y hy => (c.2.2.2.2 y hy).1) (keeps_refl p) (if_pos c) (if_pos ⟨c.1, t.2 c.2⟩)
  · exact renamed_no h (if_neg c) (if_neg fun f => c ⟨f.1, t.1 f.2⟩)
theorem renamed_drop (k) {y : Name} (hy : y.1 < reqs.length) : Renamed φ reqs i J H cap a s Q R (.drop i k y) p st := by
  have t : (st.party i).hold k (onName φ y) = .free ↔ p.hold k y = .free := by rw [h.hold hy, onHold_free]
  by_cases c : p.hold k y = .free
  · exact renamed_put (h.drop k hy) (keeps_refl p) (if_pos c) (if_pos (t.2 c))
  · exact renamed_no h (if_neg c) (if_neg (mt t.1 c))
theorem renamed_closeAttempt {y : Name} (hy : y.1 < reqs.length) :
    Renamed φ reqs i J H cap a s Q R (.closeAttempt i y) p st := by
  by_cases c : p.ready y = true
  · exact renamed_put (h.close (as := [y]) (by simpa)) (keeps_refl p) (if_pos c) (if_pos ((h.ready hy).trans c))
  · exact renamed_no h (if_neg c) (if_neg fun e => c ((h.ready hy).symm.trans e))
theorem renamed_closeRun (m : ℕ) : Renamed φ reqs i J H cap a s Q R (.closeRun i m) p st := by
  have e' := h.run m
  cases e : p.runs[m]? with
  | none =>
    rw [e] at e'
    exact renamed_no h (by simp only [Solo, memory, Robust.host, alone, e]) (by simp only [onAsk, memory, Robust.host, e']; rfl)
  | some u =>
    rw [e] at e'
    by_cases c : u.live = true
    · exact renamed_put (h.closeRun m (h.inside.2.2.1 u (List.mem_of_getElem? e))) (keeps_set (u' := { u with live := false }) e c rfl rfl)
        (by simp only [Solo, memory, Robust.host, alone, e, if_pos c]; rfl)
        (by simp only [onAsk, memory, Robust.host, e', Option.map_some, if_pos c]; rfl)
    · exact renamed_no h (by simp only [Solo, memory, Robust.host, alone, e, if_neg c])
        (by simp only [onAsk, memory, Robust.host, e', Option.map_some, if_neg c])
theorem renamed_verdict (hs : Stands φ reqs st) {b : ℕ} (hb : b < reqs.length) (pass : Bool)
    (go : pass = true → ∀ T ∈ st.batches[φ b]?, T.going = true ∧ T.spoiled = false) :
    Renamed φ reqs i J H cap a s Q R (.verdict i b pass) p st := by
  obtain ⟨⟨T, hT, e⟩, hr⟩ := hs b _ (List.getElem?_eq_getElem hb)
  have hB := (alone_batch (p := p) b).trans (congrArg _ (List.getElem?_eq_getElem hb))
  have j := (h.within b hb).2.2.1
  by_cases c : i ∉ G.corrupt ∧ p.joined b = some true
  · have c' : i ∉ G.corrupt ∧ (st.party i).joined (φ b) = some true ∧ (pass = true → T.going = true ∧ (!T.spoiled) = true) :=
      ⟨c.1, j.trans c.2, fun t => by simp [go t T hT]⟩
    refine ⟨.done, p.verdict b reqs[b] pass, .done, { put st i ((st.party i).verdict (φ b) T.req pass) with
        batches := st.batches.set (φ b) { T with passed := T.passed || pass } },
      (rules_of (o := .done) (v := { put (alone reqs p) i (p.verdict b reqs[b] pass) with
        batches := (alone reqs p).batches.set b ⟨reqs[b], true, false, false || pass⟩ }) ?_).trans (by simp [put]),
      by simp only [onAsk, memory, Robust.host, Option.mem_def.1 hT, if_pos c']; rfl, .inl ⟨rfl, rfl⟩, ?_, keeps_refl p,
      fun _ c => update_of_ne c _ _, rfl, rfl, .inr ⟨b, pass, T, rfl, rfl, hT, rfl⟩, fun _ => .inl, fun _ => .inl⟩
    · simp only [Solo, memory, Robust.host, hB, Option.map_some]
      exact if_pos ⟨c.1, c.2, fun _ => ⟨trivial, rfl⟩⟩
    · simpa [e, put] using h.verdict hb hr pass
  · refine renamed_no h ?_ ?_
    · simp only [Solo, memory, Robust.host, hB, Option.map_some]
      exact if_neg fun t => c ⟨t.1, t.2.1⟩
    · simp only [onAsk, memory, Robust.host, Option.mem_def.1 hT]
      exact if_neg fun t => c ⟨t.1, j.symm.trans t.2.1⟩
end Asks
end ExactSeeds.Robust.Join.Proof
