import ExactSeeds.Proof.RulesRuns
/-! # One chain of views for an attempt, and the message on which it settles -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Function Common Protocol

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : RunReq Γ.N → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ.N τ} {j : Fin Γ.N}

/-- Party `j` has started a run on the request `r`. -/
def Has (st : State Γ.N τ) (j : Fin Γ.N) (r : RunReq Γ.N) : Prop := ∃ x ∈ (st.party j).runs, x.req = r
theorem Has.mono {r} (h : Has st j r) (g : Keeps st st') : Has st' j r :=
  let ⟨_, hx, e⟩ := h; let ⟨x', h', k⟩ := g.mem_runs hx; ⟨x', h', k.1.trans e⟩
theorem Runs.has (R : Runs st j) {r} (h : Has st j r) : Static st j r := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨n, hx⟩ := List.getElem?_of_mem hx
  exact R.static hx
theorem Runs.same (R : Runs st j) {x x' a} (h : x ∈ (st.party j).runs) (h' : x' ∈ (st.party j).runs)
    (ha : a ∈ x.req.attempts) (ha' : a ∈ x'.req.attempts) : x = x' := by
  obtain ⟨n, h⟩ := List.getElem?_of_mem h
  obtain ⟨n', h'⟩ := List.getElem?_of_mem h'
  obtain rfl := R.once h h' ha ha'
  simpa [h] using h'
theorem Runs.one (R : Runs st j) {r r' a} (h : Has st j r) (h' : Has st j r') (ha : a ∈ r.attempts) (ha' : a ∈ r'.attempts) :
    r = r' := by
  obtain ⟨x, hx, rfl⟩ := h
  obtain ⟨x', hx', rfl⟩ := h'
  rw [R.same hx hx' ha ha']
theorem Sent.started {r v} (h : Sent Γ C st r v) : Started Γ C st r.O r := fun j hj hc => let ⟨x, a, b, _⟩ := h j hj hc; ⟨x, a, b⟩
theorem honest_online (V : Γ.Valid) (hC : #C ≤ Γ.f) {r : RunReq Γ.N} (h : #r.O = Γ.T) : ∃ j ∈ r.O, j ∉ C :=
  exists_honest hC (by have := V.online; omega)
/-- Two requests that name one attempt or gate have the same online set if it is fixed, and an honest online party in common. -/
theorem Static.meet (V : Γ.Valid) (hC : #C ≤ Γ.f) (B : Batches C st) {i r r' x} (S : Static st j r) (S' : Static st i r')
    (h : x ∈ r.attempts ++ r.gates) (h' : x ∈ r'.attempts ++ r'.gates) :
    (Γ.fixed = true → r.O = r'.O) ∧ ∃ k ∈ r.O, k ∈ r'.O ∧ k ∉ C := by
  obtain ⟨p, sub, fr⟩ := S.source
  obtain ⟨p', sub', fr'⟩ := S'.source
  obtain ⟨b, hb, rfl, o⟩ := from_iff.1 (fr x h)
  obtain ⟨b', hb', rfl, o'⟩ := from_iff.1 (fr' x h')
  rw [hb] at hb'; cases hb'
  have fx (e : Γ.fixed = true) : r.O = r'.O := by simpa [e, o] using o'
  refine ⟨fx, ?_⟩
  rcases V.meet with e | e
  · exact let ⟨k, a, c⟩ := honest_online V hC S.card; ⟨k, a, fx e ▸ a, c⟩
  · have ps : Passed st x.1 := (List.mem_append.1 h).elim (fun k => (S.attempt x k).1) fun k => (S.gate x k).2.1
    obtain ⟨b', hb', m, -⟩ := B.going (B.passed ps)
    rw [hb] at hb'; cases hb'
    have := card_union_add_card_inter r.O r'.O
    have := card_le_card (union_subset sub sub')
    obtain ⟨k, a, c⟩ := exists_honest hC (P := r.O ∩ r'.O) (by have := S.card; have := S'.card; omega)
    exact ⟨k, (mem_inter.1 a).1, (mem_inter.1 a).2, c⟩
section Chain
variable (V : Γ.Valid) (hC : #C ≤ Γ.f) (B : Batches C st) (R : ∀ j, Runs st j)
include V hC R
theorem started_static {r} (c : #r.O = Γ.T) (h : Started Γ C st r.O r) : ∃ j, j ∉ C ∧ Static st j r :=
  let ⟨j, a, b⟩ := honest_online V hC c; ⟨j, b, (R j).has (h j a b)⟩
include B
theorem started_one {r r' a} (c : #r.O = Γ.T) (c' : #r'.O = Γ.T) (h : Started Γ C st r.O r) (h' : Started Γ C st r'.O r')
    (ha : a ∈ r.attempts) (ha' : a ∈ r'.attempts) : r = r' := by
  obtain ⟨j, -, S⟩ := started_static V hC R c h
  obtain ⟨j', -, S'⟩ := started_static V hC R c' h'
  obtain ⟨k, x, y, z⟩ := (S.meet V hC B S' (List.mem_append_left _ ha) (List.mem_append_left _ ha')).2
  exact (R k).one (h k x z) (h' k y z) ha ha'
/-- All that runs on an attempt has one request and one chain of views. -/
theorem one_chain {r r' v v' a} (c : #r.O = Γ.T) (c' : #r'.O = Γ.T) (h : Sent Γ C st r v) (h' : Sent Γ C st r' v')
    (ha : a ∈ r.attempts) (ha' : a ∈ r'.attempts) : r = r' ∧ (v <+: v' ∨ v' <+: v) ∧ r.attempts.Nodup := by
  obtain rfl := started_one V hC B R c c' (Sent.started h) (Sent.started h') ha ha'
  obtain ⟨j, hj, hc⟩ := honest_online V hC c
  obtain ⟨x, hx, e, -, p⟩ := h j hj hc
  obtain ⟨x', hx', e', -, p'⟩ := h' j hj hc
  obtain rfl := (R j).same hx hx' (e ▸ ha) (e' ▸ ha)
  exact ⟨rfl, List.prefix_or_prefix_of_prefix p p', ((R j).has ⟨x, hx, e⟩).nodup⟩
end Chain

/-! ## Settled attempts -/

/-- No run of the new memory is new or has newly passed a round of approval. -/
def Quiet (p p' : Local Γ.N) : Prop :=
  (∀ x' ∈ p'.runs, ∃ x ∈ p.runs, x'.req = x.req ∧ (x'.sent = true → x.sent = true)) ∧ ∀ t ∈ p'.tokens, t ∈ p.tokens
theorem Quiet.refl (p : Local Γ.N) : Quiet p p := ⟨fun x h => ⟨x, h, rfl, id⟩, fun _ => id⟩
theorem quiet_put {i p} (h : Quiet (st.party i) p) (j) : Quiet (st.party j) (update st.party i p j) := by
  by_cases e : j = i
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact .refl _
theorem quiet_set {l : List (Run Γ.N)} {n : ℕ} {x y : Run Γ.N} (h : l[n]? = some x) (e : y.req = x.req)
    (s : y.sent = true → x.sent = true) : ∀ x' ∈ l.set n y, ∃ x ∈ l, x'.req = x.req ∧ (x'.sent = true → x.sent = true) :=
  fun x' k => (List.mem_or_eq_of_mem_set k).elim (fun k => ⟨x', k, rfl, id⟩) fun k => ⟨x, List.mem_of_getElem? h, k ▸ e, k ▸ s⟩
variable (C) in
/-- The step is a start or the pass of a round of approval at party `i`, on the request `r`. -/
structure Begins (st st' : State Γ.N τ) (i : Fin Γ.N) (r : RunReq Γ.N) (fires : Prop) : Prop where
  honest : i ∉ C
  has : Has st' i r
  runs : ∀ j, ∀ x' ∈ (st'.party j).runs, (∃ x ∈ (st.party j).runs, x'.req = x.req ∧ (x'.sent = true → x.sent = true)) ∨
    (x'.req = r ∧ (Γ.approval = true → x'.sent = true → fires))
  tokens : ∀ j, ∀ t ∈ (st'.party j).tokens, t ∈ (st.party j).tokens ∨ (t = (r.msg, r.O, r.S) ∧ Started Γ C st' r.S r)
  quiet : ¬ fires → st'.settled = st.settled ∧ st'.signed = st.signed ∧ ¬ Fires Γ C st' r
  settled : fires → st'.settled = (fun a => if a ∈ r.attempts ∧ st.settled a = none then some r.msg else st.settled a) ∧
    SignedAfter r.attempts r.msg st st'.signed
  cause : fires → (Γ.approval = true ∧ (r.msg, r.O, r.S) ∈ (st'.party i).tokens) ∨
    (Γ.approval = false ∧ Started Γ C st' (if Γ.fixed then r.S else r.O) r)
theorem Next.settle_cases (R : ∀ j, Runs st j) (h : Next Γ C cap E T st st') :
    ((∀ j, Quiet (st.party j) (st'.party j)) ∧ st'.settled = st.settled ∧ st'.signed = st.signed) ∨
      ∃ i r fires, Begins C st st' i r fires := by
  have g := h.keeps
  have new {i r fires} (k : Γ.approval = true → r.again = true → fires) (j) :
      ∀ x' ∈ (update st.party i (startAt Γ (st.party i) r) j).runs,
      (∃ x ∈ (st.party j).runs, x'.req = x.req ∧ (x'.sent = true → x.sent = true)) ∨
        (x'.req = r ∧ (Γ.approval = true → x'.sent = true → fires)) := by
    intro x' hx
    by_cases e : j = i
    · subst e; rw [update_self] at hx
      rcases List.mem_append.1 hx with hx | hx
      · exact .inl ⟨x', hx, rfl, id⟩
      · obtain rfl := List.mem_singleton.1 hx
        exact .inr ⟨rfl, fun a s => k a (by simpa [a] using s)⟩
    · rw [update_of_ne e] at hx; exact .inl ⟨x', hx, rfl, id⟩
  have tok {i r} (j) : ∀ t ∈ (update st.party i (startAt Γ (st.party i) r) j).tokens, t ∈ (st.party j).tokens := by
    by_cases e : j = i
    · subst e; rw [update_self]; exact fun _ => id
    · rw [update_of_ne e]; exact fun _ => id
  cases h with
  | start i r hi m f =>
    exact .inr ⟨i, r, False, hi, ⟨⟨r, !Γ.approval || r.again, [], true⟩, by simp [put, startAt], rfl⟩, new fun a b => f (by simp [Fires, a, b]),
      fun j t k => .inl (tok j t k), fun _ => ⟨rfl, rfl, f⟩, False.elim, False.elim⟩
  | fire i r l z hi m f s =>
    refine .inr ⟨i, r, True, hi, ⟨⟨r, !Γ.approval || r.again, [], true⟩, by simp [settleAll, put, startAt], rfl⟩, new fun _ _ => trivial,
      fun j t k => .inl (tok j t k), fun k => (k trivial).elim, fun _ => ⟨rfl, s⟩, fun _ => ?_⟩
    cases a : Γ.approval
    · exact .inr ⟨rfl, by rw [Fires, if_neg (by simp [a])] at f; exact f⟩
    · exact .inl ⟨rfl, by simpa [settleAll, put, startAt] using (m.2.2.2.2.2.2.2.2.2.2.2.2 (by simpa [Fires, a] using f)).2⟩
  | approved i n r v l z hx hi s sg =>
    refine .inr ⟨i, r, True, hi, Has.mono ⟨_, List.mem_of_getElem? hx, rfl⟩ g, fun j x' k => ?_, fun j t k => ?_,
      fun k => (k trivial).elim, fun _ => ⟨rfl, sg⟩, fun _ => .inl ⟨((R i).sent hx rfl).2, by simp [settleAll, put, approvedAt]⟩⟩
    · by_cases e : j = i
      · subst e
        simp only [settleAll, put, update_self, approvedAt] at k
        exact (List.mem_or_eq_of_mem_set k).imp (fun k => ⟨x', k, rfl, id⟩) fun k : x' = _ => ⟨by rw [k], fun _ _ => trivial⟩
      · simp only [settleAll, put, update_of_ne e] at k; exact .inl ⟨x', k, rfl, id⟩
    · by_cases e : j = i
      · subst e
        simp only [settleAll, put, update_self, approvedAt, List.mem_cons] at k
        exact k.symm.imp_right fun k => ⟨k, g.started s⟩
      · simp only [settleAll, put, update_of_ne e] at k; exact .inl k
  | reply i n r v x l gv z hx =>
    refine .inl ⟨quiet_put ⟨?_, act_tokens Γ _ _ _ _⟩, rfl, rfl⟩
    obtain ⟨b, -, e⟩ := act_runs Γ (st.party i) n ⟨r, true, v ++ [x], true⟩ (stepAt Γ E r (v ++ [x]))
    rw [e]; exact quiet_set hx rfl id
  | closeRun i n x hx => exact .inl ⟨quiet_put ⟨quiet_set hx rfl id, fun _ => id⟩, rfl, rfl⟩
  | restart i =>
    refine .inl ⟨quiet_put ⟨fun x' k => ?_, by simp [restartAt]⟩, rfl, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 k
    exact ⟨x, hx, rfl, id⟩
  | approve => exact .inl ⟨quiet_put (.refl _), rfl, rfl⟩
  | join => exact .inl ⟨quiet_put (.refl _), rfl, rfl⟩
  | verdict => exact .inl ⟨quiet_put (.refl _), rfl, rfl⟩
  | closeAttempt => exact .inl ⟨quiet_put (.refl _), rfl, rfl⟩
  | drop => exact .inl ⟨quiet_put (.refl _), rfl, rfl⟩
  | _ => exact .inl ⟨fun _ => .refl _, rfl, rfl⟩
variable (C) in
/-- All honest members of some set of approvers approve the message. -/
def Approve (st : State Γ.N τ) (m : Bytes) : Prop :=
  ∃ S : Finset (Fin Γ.N), #S = Γ.approvers ∧ ∀ j ∈ S, j ∉ C → m ∈ (st.party j).approves
theorem Approve.mono {m} (h : Approve C st m) (g : Keeps st st') : Approve C st' m :=
  let ⟨S, a, b⟩ := h; ⟨S, a, fun j x y => g.approves (b j x y)⟩
theorem approve_of_started (R : ∀ j, Runs st j) {i r} (h : Has st i r) (s : Started Γ C st r.S r) : Approve C st r.msg :=
  ⟨r.S, ((R i).has h).approvers, fun j a b => ((R j).has (s j a b)).approves a⟩
variable (C) in
/-- Why attempts have settled, and when they must have. -/
structure Settles (st : State Γ.N τ) : Prop where
  source : ∀ {a m}, st.settled a = some m →
    ∃ j r, j ∉ C ∧ Has st j r ∧ r.msg = m ∧ a ∈ r.attempts ∧ (Γ.fixed = true ∨ Started Γ C st r.O r)
  fired : ∀ {j x}, j ∉ C → x ∈ (st.party j).runs →
    (if Γ.approval then x.sent = true else Started Γ C st (if Γ.fixed then x.req.S else x.req.O) x.req) →
    ∀ a ∈ x.req.attempts, st.settled a ≠ none
  tokens : ∀ {j t}, t ∈ (st.party j).tokens → Approve C st t.1
  signed : ∀ {m}, m ∈ st.signed → Approve C st m
theorem Settles.step (S : Settles C st) (V : Γ.Valid) (R : ∀ j, Runs st j) (R' : ∀ j, Runs st' j)
    (h : Next Γ C cap E T st st') : Settles C st' := by
  have g := h.keeps
  have src {a m} (e : st.settled a = some m) :
      ∃ j r, j ∉ C ∧ Has st' j r ∧ r.msg = m ∧ a ∈ r.attempts ∧ (Γ.fixed = true ∨ Started Γ C st' r.O r) :=
    let ⟨j, r, a, b, c, d, e⟩ := S.source e; ⟨j, r, a, b.mono g, c, d, e.imp_right g.started⟩
  have keep {a} (e : st.settled a ≠ none) : st'.settled a ≠ none := by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 e; simp [g.settled e]
  rcases h.settle_cases R with ⟨q, e, e'⟩ | ⟨i, r, fires, b⟩
  · refine ⟨fun k => src (e ▸ k), fun {j x'} hj hx c a ha => ?_, fun k => (S.tokens ((q _).2 _ k)).mono g,
      fun k => (S.signed (e' ▸ k)).mono g⟩
    obtain ⟨x, hx, rq, s⟩ := (q j).1 x' hx
    rw [rq] at c ha
    refine keep (S.fired hj hx ?_ a ha)
    by_cases ap : Γ.approval = true
    · rw [if_pos ap] at c ⊢; exact s c
    · rw [if_neg ap] at c ⊢
      exact fun k a b => let ⟨y, hy, e⟩ := c k a b; let ⟨z, hz, e', _⟩ := (q k).1 y hy; ⟨z, hz, e'.symm.trans e⟩
  · have tk {j t} (k : t ∈ (st'.party j).tokens) : Approve C st' t.1 := by
      rcases b.tokens j t k with k' | ⟨rfl, k'⟩
      exacts [(S.tokens k').mono g, approve_of_started R' b.has k']
    have now (f : fires) : ∀ a ∈ r.attempts, st'.settled a ≠ none := fun a ha => by
      rw [(b.settled f).1]; simp only; split_ifs with k <;> simp_all
    refine ⟨fun {a m} k => ?_, fun {j x'} hj hx c a ha => ?_, tk, fun {m} k => ?_⟩
    · by_cases f : fires
      · rw [(b.settled f).1] at k; simp only at k
        split_ifs at k with n
        · refine ⟨i, r, b.honest, b.has, Option.some.inj k, n.1, ?_⟩
          rcases b.cause f with c | c
          · exact .inl (V.approval c.1)
          · by_cases fx : Γ.fixed = true
            exacts [.inl fx, .inr (by simpa [fx] using c.2)]
        · exact src k
      · exact src ((b.quiet f).1 ▸ k)
    · by_cases ap : Γ.approval = true
      · rw [if_pos ap] at c
        rcases b.runs j x' hx with ⟨x, hx, rq, s⟩ | ⟨rq, f⟩
        · exact keep (S.fired hj hx (by simpa [ap] using s c) a (rq ▸ ha))
        · exact now (f ap c) a (rq ▸ ha)
      · rw [if_neg ap] at c
        by_cases rq : x'.req = r
        · by_cases f : fires
          · exact now f a (rq ▸ ha)
          · exact ((b.quiet f).2.2 (by rw [Fires, if_neg ap]; exact rq ▸ c)).elim
        · obtain ⟨x, hx, e, -⟩ := (b.runs j x' hx).resolve_right fun k => rq k.1
          rw [e] at c ha rq
          refine keep (S.fired hj hx ?_ a ha)
          rw [if_neg ap]
          intro k a c'
          obtain ⟨y, hy, e⟩ := c k a c'
          obtain ⟨z, hz, e', -⟩ := (b.runs k y hy).resolve_right fun k => rq (e.symm.trans k.1)
          exact ⟨z, hz, e'.symm.trans e⟩
    · by_cases f : fires
      · rcases ((b.settled f).2 m).1 k with k | ⟨rfl, -⟩
        · exact (S.signed k).mono g
        · rcases b.cause f with c | c
          · exact tk c.2
          · refine approve_of_started R' b.has fun k a => c.2 k ?_
            split_ifs
            exacts [a, ((R' i).has b.has).sub a]
      · exact (S.signed ((b.quiet f).2.1 ▸ k)).mono g
theorem Reach.settles (V : Γ.Valid) (h : Reach Γ C cap E T st) : Settles C st := by
  induction h with
  | start x => constructor <;> simp [State.start]
  | step r n s ih => exact ih.step V r.runs (r.step n s).runs n
/-- What runs on an attempt runs on the message on which it settled. -/
theorem Settles.sent (S : Settles C st) (V : Γ.Valid) (hC : #C ≤ Γ.f) (B : Batches C st) (R : ∀ j, Runs st j) {r v}
    (c : #r.O = Γ.T) (h : Sent Γ C st r v) : ∀ a ∈ r.attempts, st.settled a = some r.msg := by
  intro a ha
  obtain ⟨j, hj, hc⟩ := honest_online V hC c
  obtain ⟨x, hx, rfl, s, -⟩ := h j hj hc
  have sx := (R j).has ⟨x, hx, rfl⟩
  obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 (S.fired hc hx (by
    split_ifs
    exacts [s, fun k a => Sent.started h k (sx.sub a), Sent.started h]) a ha)
  obtain ⟨i, r', hi, hr, rfl, ha', k⟩ := S.source e
  have sr := (R i).has hr
  rcases k with k | k
  · have o := (sx.meet V hC B sr (List.mem_append_left _ ha) (List.mem_append_left _ ha')).1 k
    rw [(R i).one (Sent.started h i (o ▸ sr.mem) hi) hr ha ha', e]
  · rw [started_one V hC B R c sr.card (Sent.started h) k ha ha', e]
end ExactSeeds.Proof
