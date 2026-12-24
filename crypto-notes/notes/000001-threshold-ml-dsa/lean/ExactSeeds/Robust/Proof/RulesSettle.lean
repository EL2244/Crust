import ExactSeeds.Robust.Proof.RulesRuns
/-! # One chain of views for an attempt, and the message on which it settles -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ τ} {j : Fin Γ.N}

/-- Party `j` has started a run on the request `r`. -/
def Has (st : State Γ τ) (j : Fin Γ.N) (r : Request Γ) : Prop := ∃ x ∈ (st.party j).runs, x.req = r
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
/-- A party has one run on a request. -/
theorem Runs.same_req (R : Runs st j) {x x'} (h : x ∈ (st.party j).runs) (h' : x' ∈ (st.party j).runs) (e : x.req = x'.req) :
    x = x' :=
  let ⟨_, ha⟩ := List.exists_mem_of_ne_nil _ (R.has ⟨x, h, rfl⟩).ne; R.same h h' ha (e ▸ ha)
/-- All honest online parties that have sent a step make a quorum with the corrupt ones. -/
theorem Sent.quorum {r v} (c : 2 * Γ.f + 1 ≤ #r.O) (h : Sent C st r v) : Quorum C st r := by
  unfold Quorum
  rwa [filter_true_of_mem fun j hj => (Classical.em (j ∈ C)).imp_right fun hc => let ⟨x, a, b, _⟩ := h j hj hc; ⟨x, a, b⟩]
theorem honest_online (_ : Γ.Valid) (hC : #C ≤ Γ.f) {r : Request Γ} (h : 2 * Γ.f + 1 ≤ #r.O) : ∃ j ∈ r.O, j ∉ C :=
  exists_honest hC (by omega)
/-- Two sets of `2f + 1` among `3f + 1` holders share an honest one. -/
theorem honest_meet (V : Γ.Valid) (hC : #C ≤ Γ.f) {P P' : Finset (Fin Γ.N)} (h : 2 * Γ.f + 1 ≤ #P) (h' : 2 * Γ.f + 1 ≤ #P') :
    ∃ k ∈ P, k ∈ P' ∧ k ∉ C := by
  have := card_union_add_card_inter P P'
  have : #(P ∪ P') ≤ Γ.N := by simpa using card_le_univ (P ∪ P')
  obtain ⟨k, a, c⟩ := exists_honest hC (P := P ∩ P') (by have := V.holders; omega)
  exact ⟨k, (mem_inter.1 a).1, (mem_inter.1 a).2, c⟩
/-- Two quorums share an honest party, which has started on both requests. -/
theorem Quorum.meet (V : Γ.Valid) (hC : #C ≤ Γ.f) {r r'} (h : Quorum C st r) (h' : Quorum C st r') :
    ∃ k, k ∉ C ∧ Has st k r ∧ Has st k r' :=
  let ⟨k, a, b, c⟩ := honest_meet V hC h h'
  ⟨k, c, (mem_filter.1 a).2.resolve_left c, (mem_filter.1 b).2.resolve_left c⟩
theorem Quorum.has (hC : #C ≤ Γ.f) {r} (h : Quorum C st r) : ∃ k, k ∉ C ∧ Has st k r :=
  let ⟨k, a, c⟩ := exists_honest hC (lt_of_lt_of_le (by omega) h); ⟨k, c, (mem_filter.1 a).2.resolve_left c⟩
theorem Quorum.back {r} (h : Quorum C st' r) (b : ∀ j, Has st' j r → Has st j r) : Quorum C st r :=
  h.trans (card_le_card fun j hj => mem_filter.2 ⟨(mem_filter.1 hj).1, (mem_filter.1 hj).2.imp_right (b j)⟩)
section Chain
variable (V : Γ.Valid) (hC : #C ≤ Γ.f) (R : ∀ j, Runs st j)
include V hC R
/-- Two requests with a quorum and an attempt in common are one. -/
theorem quorum_one {r r' a} (h : Quorum C st r) (h' : Quorum C st r') (ha : a ∈ r.attempts) (ha' : a ∈ r'.attempts) : r = r' :=
  let ⟨k, _, x, y⟩ := Quorum.meet V hC h h'; (R k).one x y ha ha'
/-- All that runs on an attempt has one request and one chain of views. -/
theorem one_chain {r r' v v' a} (c : 2 * Γ.f + 1 ≤ #r.O) (c' : 2 * Γ.f + 1 ≤ #r'.O) (h : Sent C st r v) (h' : Sent C st r' v')
    (ha : a ∈ r.attempts) (ha' : a ∈ r'.attempts) : r = r' ∧ (v <+: v' ∨ v' <+: v) ∧ r.attempts.Nodup := by
  obtain rfl := quorum_one V hC R (Sent.quorum c h) (Sent.quorum c' h') ha ha'
  obtain ⟨j, hj, hc⟩ := honest_online V hC c
  obtain ⟨x, hx, e, p⟩ := h j hj hc
  obtain ⟨x', hx', e', p'⟩ := h' j hj hc
  obtain rfl := (R j).same hx hx' (e ▸ ha) (e' ▸ ha)
  exact ⟨rfl, List.prefix_or_prefix_of_prefix p p', ((R j).has ⟨x, hx, e⟩).nodup⟩
end Chain

/-! ## Settled attempts -/

variable (C) in
/-- The step is a start of party `i` on the request `r`. -/
structure Begins (st st' : State Γ τ) (i : Fin Γ.N) (r : Request Γ) : Prop where
  honest : i ∉ C
  may : MayStart st i r
  has : Has st' i r
  runs : ∀ j r', Has st' j r' → Has st j r' ∨ r' = r
  quiet : ¬ Quorum C st' r → st'.settled = st.settled ∧ st'.signed = st.signed
  settled : Quorum C st' r → st'.settled = (fun a => if a ∈ r.attempts ∧ st.settled a = none then some r.msg else st.settled a) ∧
    SignedAfter r.attempts r.msg st st'.signed
theorem Next.settle_cases (h : Next C cap E T st st') :
    ((∀ j r, Has st' j r → Has st j r) ∧ st'.settled = st.settled ∧ st'.signed = st.signed) ∨ ∃ i r, Begins C st st' i r := by
  have new {i r} (j r') : (∃ x ∈ (update st.party i (startAt (st.party i) r) j).runs, x.req = r') → Has st j r' ∨ r' = r := by
    rintro ⟨x, hx, rfl⟩
    by_cases e : j = i
    · subst e; rw [update_self] at hx
      exact (List.mem_append.1 hx).imp (fun k => ⟨x, k, rfl⟩) fun k => by rw [List.mem_singleton.1 k]
    · rw [update_of_ne e] at hx; exact .inl ⟨x, hx, rfl⟩
  have old {i p} (q : ∀ x' ∈ p.runs, ∃ x ∈ (st.party i).runs, x.req = x'.req) (j r) :
      (∃ x ∈ (update st.party i p j).runs, x.req = r) → Has st j r := by
    rintro ⟨x, hx, rfl⟩
    by_cases e : j = i
    · subst e; rw [update_self] at hx; exact q x hx
    · rw [update_of_ne e] at hx; exact ⟨x, hx, rfl⟩
  have set {i} {n : ℕ} {x y : Run Γ} (k : (st.party i).runs[n]? = some x) (e : x.req = y.req) :
      ∀ x' ∈ (st.party i).runs.set n y, ∃ x ∈ (st.party i).runs, x.req = x'.req := fun x' m =>
    (List.mem_or_eq_of_mem_set m).elim (fun m => ⟨x', m, rfl⟩) fun m => ⟨x, List.mem_of_getElem? k, m ▸ e⟩
  cases h with
  | start i r hi m f =>
    exact .inr ⟨i, r, hi, m, ⟨⟨r, [], true⟩, by simp [put, startAt], rfl⟩, new, fun _ => ⟨rfl, rfl⟩, fun k => (f k).elim⟩
  | fire i r l z hi m f s =>
    exact .inr ⟨i, r, hi, m, ⟨⟨r, [], true⟩, by simp [settleAll, put, startAt], rfl⟩, new, fun k => (k f).elim, fun _ => ⟨rfl, s⟩⟩
  | reply i n r v x l gv z hx =>
    refine .inl ⟨old ?_, rfl, rfl⟩
    obtain ⟨b, e⟩ := replyAt_runs (st.party i) n r (E r (v ++ [x]).head?) v x
    rw [e]; exact set hx rfl
  | closeRun i n x hx => exact .inl ⟨old (set hx rfl), rfl, rfl⟩
  | restart i =>
    refine .inl ⟨old fun x' k => ?_, rfl, rfl⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 k
    exact ⟨x, hx, rfl⟩
  | approve => exact .inl ⟨old fun x k => ⟨x, k, rfl⟩, rfl, rfl⟩
  | join => exact .inl ⟨old fun x k => ⟨x, k, rfl⟩, rfl, rfl⟩
  | verdict => exact .inl ⟨old fun x k => ⟨x, k, rfl⟩, rfl, rfl⟩
  | audit => exact .inl ⟨old fun x k => ⟨x, k, rfl⟩, rfl, rfl⟩
  | closeAttempt => exact .inl ⟨old fun x k => ⟨x, k, rfl⟩, rfl, rfl⟩
  | drop => exact .inl ⟨old fun x k => ⟨x, k, rfl⟩, rfl, rfl⟩
  | _ => exact .inl ⟨fun _ _ => id, rfl, rfl⟩
variable (C) in
/-- The profile admits the message, and the honest holders that approve it number `2f + 1` with the corrupt ones. -/
def Approve (st : State Γ τ) (m : Bytes) : Prop := Γ.admits m ∧ 2 * Γ.f + 1 ≤ #C + #{j ∉ C | m ∈ (st.party j).approves}
theorem Approve.mono {m} (h : Approve C st m) (g : Keeps st st') : Approve C st' m :=
  ⟨h.1, h.2.trans (Nat.add_le_add_left (card_le_card fun _ hj =>
    mem_filter.2 ⟨(mem_filter.1 hj).1, g.approves (mem_filter.1 hj).2⟩) _)⟩
theorem approve_of_quorum (R : ∀ j, Runs st j) {i r} (h : Has st i r) (q : Quorum C st r) : Approve C st r.msg :=
  ⟨((R i).has h).admits, q.trans ((card_le_card fun j hj => mem_union.2 ((Classical.em (j ∈ C)).imp_right fun hc =>
    mem_filter.2 ⟨mem_compl.2 hc, ((R j).has ((mem_filter.1 hj).2.resolve_left hc)).approves⟩)).trans (card_union_le _ _))⟩
variable (C) in
/-- Why attempts have settled, and when they must have. -/
structure Settles (st : State Γ τ) : Prop where
  source : ∀ {a m}, st.settled a = some m → ∃ j r, j ∉ C ∧ Has st j r ∧ r.msg = m ∧ a ∈ r.attempts ∧ Quorum C st r
  fired : ∀ {j r}, Has st j r → Quorum C st r → ∀ a ∈ r.attempts, st.settled a ≠ none
  signed : ∀ {m}, m ∈ st.signed → Approve C st m
theorem Settles.step (S : Settles C st) (R' : ∀ j, Runs st' j) (h : Next C cap E T st st') : Settles C st' := by
  have g := h.keeps
  have src {a m} (e : st.settled a = some m) : ∃ j r, j ∉ C ∧ Has st' j r ∧ r.msg = m ∧ a ∈ r.attempts ∧ Quorum C st' r :=
    let ⟨j, r, a, b, c, d, e⟩ := S.source e; ⟨j, r, a, b.mono g, c, d, g.quorum e⟩
  have keep {a} (e : st.settled a ≠ none) : st'.settled a ≠ none := by
    obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 e; simp [g.settled e]
  rcases h.settle_cases with ⟨q, e, e'⟩ | ⟨i, r, b⟩
  · exact ⟨fun k => src (e ▸ k), fun {j r} k c a ha => keep (S.fired (q j r k) (Quorum.back c fun j => q j r) a ha),
      fun k => (S.signed (e' ▸ k)).mono g⟩
  refine ⟨fun {a m} k => ?_, fun {j r'} k c a ha => ?_, fun {m} k => ?_⟩
  · by_cases f : Quorum C st' r
    · rw [(b.settled f).1] at k; simp only at k
      split_ifs at k with n
      exacts [⟨i, r, b.honest, b.has, Option.some.inj k, n.1, f⟩, src k]
    · exact src ((b.quiet f).1 ▸ k)
  · by_cases rq : r' = r
    · subst rq
      rw [(b.settled c).1]; simp only; split_ifs with k <;> simp_all
    · exact keep (S.fired ((b.runs j r' k).resolve_right rq) (Quorum.back c fun j k => (b.runs j r' k).resolve_right rq) a ha)
  · by_cases f : Quorum C st' r
    · rcases ((b.settled f).2 m).1 k with k | ⟨rfl, -⟩
      exacts [(S.signed k).mono g, approve_of_quorum R' b.has f]
    · exact (S.signed ((b.quiet f).2 ▸ k)).mono g
theorem Reach.settles (h : Reach C cap E T st) : Settles C st := by
  induction h with
  | start x => constructor <;> simp [State.start, Has]
  | step r n s ih => exact ih.step (r.step n s).runs n
/-- Top has run on a request with a quorum, on its message. -/
theorem Settles.quorum (S : Settles C st) (V : Γ.Valid) (hC : #C ≤ Γ.f) (R : ∀ j, Runs st j) {r} (q : Quorum C st r) :
    ∀ a ∈ r.attempts, st.settled a = some r.msg := by
  intro a ha
  obtain ⟨j, -, k⟩ := Quorum.has hC q
  obtain ⟨m, e⟩ := Option.ne_none_iff_exists'.1 (S.fired k q a ha)
  obtain ⟨i, r', -, -, rfl, ha', q'⟩ := S.source e
  rw [quorum_one V hC R q q' ha ha', e]
/-- What runs on an attempt runs on the message on which it settled. -/
theorem Settles.sent (S : Settles C st) (V : Γ.Valid) (hC : #C ≤ Γ.f) (R : ∀ j, Runs st j) {r v}
    (c : 2 * Γ.f + 1 ≤ #r.O) (h : Sent C st r v) : ∀ a ∈ r.attempts, st.settled a = some r.msg :=
  S.quorum V hC R (Sent.quorum c h)
end ExactSeeds.Robust.Proof
