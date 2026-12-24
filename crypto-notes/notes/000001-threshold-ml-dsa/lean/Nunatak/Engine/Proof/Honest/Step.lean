import Nunatak.Engine.Proof.Honest.Base
/-! # The small moves that make up a step of the engine

A step of the engine over a table of seeds and the computations `π` is a chain of small moves (`Move`): notes that change no
run, a new run, a run that gets its name, an answer of the dealer, a run that fails, and a run that takes its part or a body. -/
noncomputable section
namespace Nunatak.Engine.Honest
open Classical Finset Function Common Nunatak.Protocol Tools Hosts
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

/-- The ways in which a run takes a body, from the table `T`: it refuses it; it takes it after its own end; it takes it and
has nothing to send; or it takes it and sends its next body. -/
inductive Took (π : Play F M) (I J : Inputs F M) (P Q : Part F M) (st : RunState F M) (b : Body F) (T : Table F M) :
    Option (Option (Body F) × Bool) → RunState F M → Table F M → Prop
  | refuse {a : Prop} {T₁ : Table F M} : (a, T₁) ∈ (lr (π.accepts I J P Q st b) T).support → ¬ a →
      Took π I J P Q st b T none { st with failed := true } T₁
  | last {a : Prop} {T₁ : Table F M} {d : Bool} : (a, T₁) ∈ (lr (π.accepts I J P Q st b) T).support → a →
      st.mine.filterMap (·.fin) ≠ [] → Took π I J P Q st b T (some (none, d)) { st with theirs := st.theirs ++ [b] } T₁
  | stuck {a : Prop} {T₁ T₂ : Table F M} : (a, T₁) ∈ (lr (π.accepts I J P Q st b) T).support → a →
      st.mine.filterMap (·.fin) = [] →
      (⟨none, [], none, none, none⟩, T₂) ∈ (lr (π.next I P { st with theirs := st.theirs ++ [b] }) T₁).support →
      Took π I J P Q st b T none { st with theirs := st.theirs ++ [b], failed := true } T₂
  | send {a : Prop} {T₁ T₂ : Table F M} {out : Body F} {d : Bool} : (a, T₁) ∈ (lr (π.accepts I J P Q st b) T).support → a →
      st.mine.filterMap (·.fin) = [] → (out, T₂) ∈ (lr (π.next I P { st with theirs := st.theirs ++ [b] }) T₁).support →
      Took π I J P Q st b T (some (some out, d)) { st with theirs := st.theirs ++ [b], mine := st.mine ++ [out] } T₂
theorem mem_send {π : Play F M} {I : Inputs F M} {P : Part F M} {st : RunState F M} {T : Table F M}
    {r : (Body F × RunState F M) × Table F M} (hr : r ∈ (lr (π.send I P st) T).support) :
    (r.1.1, r.2) ∈ (lr (π.next I P st) T).support ∧ r.1.2 = { st with mine := st.mine ++ [r.1.1] } := by
  obtain ⟨x, hx, h⟩ := mem_lawWith_seq.1 hr
  rw [mem_lawWith_pure.1 h]; exact ⟨hx, rfl⟩
theorem took_of_mem {π : Play F M} {I J : Inputs F M} {P Q : Part F M} {st : RunState F M} {b : Body F} {T : Table F M}
    {r : (Option (Option (Body F) × Bool) × RunState F M) × Table F M} (hr : r ∈ (lr (π.take I J P Q st b) T).support) :
    Took π I J P Q st b T r.1.1 r.1.2 r.2 := by
  obtain ⟨⟨a, T₁⟩, hx, h⟩ := mem_lawWith_seq.1 hr
  dsimp only at h
  split_ifs at h with ha hf
  · rw [mem_lawWith_pure.1 h]; exact .last hx ha hf
  · obtain ⟨⟨⟨out, st'⟩, T₂⟩, hy, h⟩ := mem_lawWith_seq.1 h
    obtain ⟨h₁, h₂⟩ := mem_send hy
    dsimp only at h h₁ h₂
    subst h₂
    split_ifs at h with he
    · rw [mem_lawWith_pure.1 h]; exact .stuck hx ha (not_not.1 hf) (he.1 ▸ h₁)
    · rw [mem_lawWith_pure.1 h]; exact .send hx ha (not_not.1 hf) h₁
  · rw [mem_lawWith_pure.1 h]; exact .refuse hx ha
theorem Took.facts {π : Play F M} {I J : Inputs F M} {P Q : Part F M} {st : RunState F M} {b : Body F} {T T' : Table F M}
    {out : Option (Option (Body F) × Bool)} {st' : RunState F M} (h : Took π I J P Q st b T out st' T') :
    st'.part = st.part ∧ st.mine <+: st'.mine ∧ (st'.theirs = st.theirs ∨ st'.theirs = st.theirs ++ [b]) ∧
      (out.isSome → st'.failed = st.failed ∧ st'.theirs = st.theirs ++ [b]) ∧ (out = none → st'.failed = true) ∧
      Extends T T' := by
  cases h with
  | refuse h _ => exact ⟨rfl, List.prefix_refl _, .inl rfl, by simp, fun _ => rfl, replayGrows _ _ _ _ h⟩
  | last h _ _ => exact ⟨rfl, List.prefix_refl _, .inr rfl, fun _ => ⟨rfl, rfl⟩, by simp, replayGrows _ _ _ _ h⟩
  | stuck h _ _ h' =>
    exact ⟨rfl, List.prefix_refl _, .inr rfl, by simp, fun _ => rfl,
      extends_trans (replayGrows _ _ _ _ h) (replayGrows _ _ _ _ h')⟩
  | send h _ _ h' =>
    exact ⟨rfl, List.prefix_append _ _, .inr rfl, fun _ => ⟨rfl, rfl⟩, by simp,
      extends_trans (replayGrows _ _ _ _ h) (replayGrows _ _ _ _ h')⟩

theorem both_of_ne {c : Corruption} {roles : Roles} {i j : Signer} (h : i ≠ j) (hi : ¬ c.At roles (roleOf i))
    (hj : ¬ c.At roles (roleOf j)) : BothHonest c roles := by
  fin_cases i <;> fin_cases j
  · exact absurd rfl h
  · exact ⟨hi, hj⟩
  · exact ⟨hj, hi⟩
  · exact absurd rfl h
theorem both_other {c : Corruption} {roles : Roles} (h : BothHonest c roles) (i : Signer) : ¬ c.At roles (roleOf i) := by
  fin_cases i
  · exact h.1
  · exact h.2
theorem one_sub_ne (i : Signer) : 1 - i ≠ i := by fin_cases i <;> decide
theorem eq_one_sub {i j : Signer} (h : i ≠ j) : i = 1 - j := by fin_cases i <;> fin_cases j <;> first | rfl | exact absurd rfl h
/-- The body comes from the other signer's run of the name, in its place, under equal digests. -/
def Relayed (z : RState F M) (r : Run F M) (sd : Sid) (b : Body F) : Prop :=
  ∃ r' ∈ z.runs, r'.me = 1 - r.me ∧ r'.sid = some sd ∧ r'.st.mine[r.st.theirs.length]? = some b ∧ r'.gs = r.gs
theorem plan_eq {c : Corruption} {z : RState F M} (hz : z.Good c) {r : Run F M} (hr : r ∈ z.runs) {rq : Request} {sd : Sid}
    (hn : (rq, sd) ∈ z.names) (hs : r.sid = some sd) : r.request = some rq ∧ r.plan = rq.plan := by
  obtain ⟨rq', h₁, h₂⟩ := hz.names.runs r hr sd hs
  obtain rfl : rq' = rq := hz.names.one _ h₂ _ hn rfl
  exact ⟨h₁, (Run.request_some h₁).1.symm⟩
theorem named_of_run {c : Corruption} {z : RState F M} (hz : z.Good c) {r : Run F M} (hr : r ∈ z.runs) {rq : Request} {sd : Sid}
    (hq : r.request = some rq) (hs : r.sid = some sd) : (rq, sd) ∈ z.names := by
  obtain ⟨rq', h₁, h₂⟩ := hz.names.runs r hr sd hs
  rw [hq] at h₁; cases h₁; exact h₂

/-- The structural invariant after a run takes a body. -/
theorem good_take {c : Corruption} {z z' : RState F M} (hz : z.Good c) {i : ℕ} {r : Run F M} {rq : Request} {sd : Sid}
    {P : Part F M} {b : Body F} {st' : RunState F M} {out : Option (Option (Body F) × Bool)} (hi : z.runs[i]? = some r)
    (hq : r.request = some rq) (hs : r.sid = some sd) (hP : r.st.part = some P) (hf : r.st.failed = false) (hd : r.done = false)
    (ho : BothHonest c r.plan.roles → Relayed z r sd b) (h₁ : st'.part = r.st.part) (h₂ : r.st.mine <+: st'.mine)
    (h₃ : st'.theirs = r.st.theirs ∨ st'.theirs = r.st.theirs ++ [b])
    (h₄ : out.isSome → st'.failed = r.st.failed ∧ st'.theirs = r.st.theirs ++ [b]) (h₅ : out = none → st'.failed = true)
    (hr : z'.runs = z.runs.set i { r with st := st', done := decide (st'.delivered ∧ ¬ st'.failed) })
    (hn : z'.names = z.names) (hrd : z'.read = z.read) (g : Fin cap → Vec 5 (ZMod 8))
    (hk : z'.kept = if out.isSome ∧ st'.delivered then
      z.kept ++ (List.range r.plan.fresh).map fun k => (r.party, sd, k, r.plan.roles, g (toCap k)) else z.kept)
    (hj : (z'.settled = z.settled ∧ z'.index = z.index ∧ (out.isSome → st'.delivered → ¬ z'.ready c rq sd)) ∨
      ∃ idx : List ℕ, idx.length = rq.plan.fresh ∧ z'.settled = z.settled ++ [sd] ∧
        z'.index = z.index ++ (List.range rq.plan.fresh).zipWith (fun k i => ((sd, k), i)) idx) : z'.Good c := by
  have hm : r ∈ z.runs := List.mem_of_getElem? hi
  have hp : rq.plan = r.plan := (Run.request_some hq).1
  have hnm := named_of_run hz hm hq hs
  have hdone : decide (st'.delivered ∧ ¬ st'.failed) = true → out.isSome ∧ st'.delivered := fun h => by
    simp only [decide_eq_true_eq] at h
    refine ⟨?_, h.1⟩
    rcases out with _ | o
    · exact absurd (h₅ rfl) h.2
    · rfl
  refine hz.updateRun hi hr hn (hrd ▸ fun _ x => x) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (by simp [hs]) (.inl h₁) h₂
    (fun _ => by simp [h₁, hP]) ?_ (fun h => by simp [h₁, hP] at h) (fun h => by simp [hd] at h) ?_ ?_ ?_ ?_ ?_ ?_
  · rcases h₃ with h | h
    · exact .inl h
    · refine .inr ⟨b, h, fun rq' hq' c₁ c₂ => ?_⟩
      rw [hq] at hq'; cases hq'
      obtain ⟨r', a₁, a₂, a₃, a₄, -⟩ := ho (hp ▸ ⟨c₁, c₂⟩)
      exact ⟨r', a₁, a₂ ▸ one_sub_ne _, a₃.trans hs.symm, a₄⟩
  · rw [hk]; split
    · exact List.subset_append_left _ _
    · exact fun _ x => x
  · rw [hk]; intro e he
    split at he
    · rename_i h
      rcases List.mem_append.1 he with he | he
      · exact .inl he
      · obtain ⟨k, hk', rfl⟩ := List.mem_map.1 he
        refine .inr ⟨rfl, hs, ?_, rq, hq, hp ▸ rfl, by rw [hp]; exact List.mem_range.1 hk'⟩
        simp [h.2, (h₄ h.1).1, hf]
    · exact .inl he
  · rcases hj with h | ⟨idx, -, h, -⟩
    · rw [h.1]
    · rw [h]; exact List.subset_append_left _ _
  · rcases hj with h | ⟨idx, -, -, h⟩
    · rw [h.2.1]
    · rw [h]; exact List.subset_append_left _ _
  · rcases hj with h | ⟨idx, hl, h, h'⟩
    · rw [h.1]; exact fun _ a b => absurd a b
    · rw [h, h']; intro sd' a b
      obtain rfl : sd' = sd := by simpa [b] using a
      refine ⟨(rq, sd'), hnm, rfl, fun k hk => ⟨idx[k]'(hl ▸ hk), List.mem_append_right _ ?_⟩⟩
      exact List.mem_iff_getElem.2 ⟨k, by simp [hl, hk], by simp⟩
  · intro h sd' e
    obtain rfl : sd = sd' := Option.some.inj (hs.symm.trans e)
    obtain ⟨ho', hdl⟩ := hdone h
    rcases hj with ⟨a, -, a'⟩ | ⟨idx, -, a, -⟩
    · by_contra hns
      have hi' : i < z.runs.length := (List.getElem?_eq_some_iff.1 hi).1
      have hme : ({ r with st := st', done := decide (st'.delivered ∧ ¬ st'.failed) } : Run F M) ∈ z'.runs :=
        hr ▸ List.mem_set hi' _
      refine a' ho' hdl ⟨hns, ⟨_, hme, hs, h⟩, fun j hj => ?_⟩
      by_cases e : j = r.me
      · exact ⟨_, hme, e.symm, hs, by rw [e, hp]; exact (hz.honest r hm).1, by simp [h₁, hP], hdl.1⟩
      · obtain ⟨r', a₁, a₂, a₃, a₄, -⟩ := ho (both_of_ne e (hp ▸ hj) (hz.honest r hm).2.1)
        have hb := both_of_ne e hj (hp ▸ (hz.honest r hm).2.1)
        have hpre := List.prefix_concat_of_getElem? (hz.bodies r hm r' a₁ rq sd hq hs a₃ (a₂ ▸ one_sub_ne _) hb.1 hb.2) a₄
        have hfin : r'.st.mine.filterMap (·.fin) ≠ [] := fun h0 => hdl.2 (by
          rw [(h₄ ho').2]; exact List.prefix_nil.1 (h0 ▸ hpre.filterMap _))
        have hj' : r'.me = j := a₂.trans (eq_one_sub e).symm
        refine ⟨r', hr ▸ List.mem_set_of_ne' a₁ hi (fun h => one_sub_ne r.me (a₂ ▸ h ▸ rfl)), hj', a₃, ?_,
          hz.sentPart r' a₁ (fun h0 => hfin (by rw [h0]; rfl)), hfin⟩
        rw [(hz.honest r' a₁).1, (plan_eq hz a₁ hnm a₃).2, hj']
    · rw [a]; simp

namespace Setup
variable [EarlyRule] (S : Setup F M) (Θ : SeedTable F M) (π : Play F M)
/-- The inputs of a run, as it reads the seeds. -/
def inp (r : Run F M) (rq : Request) (sd : Sid) : Inputs F M :=
  Run.inputs F M S.a.2 r rq sd ((π.pick S.c r).view (S.seeds Θ rq sd))
/-- The inputs of the other signer of a run, as the run reads the seeds. -/
def oth (r : Run F M) (rq : Request) (sd : Sid) : Inputs F M :=
  r.otherInputs S.a.2 rq sd ((π.pick S.c r).view (S.seeds Θ rq sd))
/-- The honest dealer's message on a request. -/
def deal (rq : Request) (sd : Sid) : Ask F M ((PartOne F M × B32) × (PartTwo F M × B32)) :=
  dealer S.a.2 rq sd (S.seeds Θ rq sd 0) (S.seeds Θ rq sd 1) (keyPieceAt S.pc rq.plan.roles 0) (keyPieceAt S.pc rq.plan.roles 1)
/-- The seeds of a request were just read: the key of the ends is noted, and on a live state no hidden key is the forger's. -/
def Fetched (z : RState F M) (st : EagerState F M) (rq : Request) (sd : Sid) : Prop :=
  (hiddenKey S.c (rq.plan.roles 0) → (rq.plan.roles 0, sd) ∈ st.readSeeds) ∧
  (¬ hiddenKey S.c (rq.plan.roles 0) → (S.seeds Θ rq sd 2 sd).exchangeMac ∈ z.forgerKeys) ∧
  (z.Live → ∀ k ∈ z.forgerKeys, k ∉ st.hiddenKeys)
/-- Each value of the table at a MAC on an end is under a hidden key or one of the forger's, and the keys of each hidden seed
that was read at its own name are hidden keys. -/
def Keyed (u : U F M) : Prop :=
  (∀ k i tr, (u.2 (.mac k (.fin i tr))).isSome → k ∈ u.1.2.hiddenKeys ∨ k ∈ u.1.1.forgerKeys) ∧
  ∀ p sd, (p, sd) ∈ u.1.2.readSeeds → ∃ rq, (rq, sd) ∈ u.1.1.names ∧
    keysOf (pieceLackedBy rq.plan.roles p) (Θ (p, sd)) ⊆ u.1.2.hiddenKeys
/-- The padded part is the one that the honest dealer gave for the request. -/
def Given (z : RState F M) (rq : Request) (sd : Sid) (x : Part F M) : Prop :=
  ∃ d ∈ z.dealt, d.1 = rq ∧ d.2.1 = sd ∧ x = x.map (fun _ => d.2.2.1.1) fun _ => d.2.2.2.1
/-- The kinds of small moves. -/
inductive Kind : U F M → U F M → Prop
  | note {u u' : U F M} : u'.1.1.runs = u.1.1.runs → u'.1.1.kept = u.1.1.kept → u'.1.1.dealt = u.1.1.dealt →
      (u.1.1.Good S.c → u'.1.1.Live → Keyed Θ u → Keyed Θ u') → Kind u u'
  | add {z : RState F M} {st : EagerState F M} {T : Table F M} (r : Run F M) : r.st = ⟨none, [], [], false⟩ → r.done = false →
      r.gs = none → r.gOld = z.gOf r.party r.plan →
      (∀ x ∈ r.plan.old, ∃ g, (r.party, x.1, x.2.val, r.plan.roles, g) ∈ z.kept) →
      Kind ((z, st), T) (({ z with runs := z.runs ++ [r] }, st), T)
  | adopt {z : RState F M} {st : EagerState F M} {T : Table F M} (i : ℕ) (r : Run F M) (n₂ : B32) (sd : Sid) :
      z.runs[i]? = some r → r.other = none →
      Kind ((z, st), T) ((z.setRun i { r with other := some n₂, sid := some sd }, st), T)
  | deal {z : RState F M} {st : EagerState F M} {T T' : Table F M} (rq : Request) (sd : Sid)
      (out : (PartOne F M × B32) × (PartTwo F M × B32)) : (out, T') ∈ (lr (S.deal Θ rq sd) T).support →
      Kind ((z, st), T) (({ z with dealt := z.dealt ++ [(rq, sd, out)] }, st), T')
  | fail {z z' : RState F M} {st : EagerState F M} {T : Table F M} (i : ℕ) (r : Run F M) : z.runs[i]? = some r →
      z'.runs = z.runs.set i { r with st := { r.st with failed := true } } → z'.kept = z.kept → z'.dealt = z.dealt →
      z'.forgerKeys = z.forgerKeys → Kind ((z, st), T) ((z', st), T)
  | part {z : RState F M} {st : EagerState F M} {T T₁ T' : Table F M} (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid)
      (x P : Part F M) (gs : Fin 6 → B64) (st' : RunState F M) : z.runs[i]? = some r → r.request = some rq →
      r.sid = some sd → r.st.part = none → r.st.failed = false → (x.isLeft ↔ r.me = 0) → S.Fetched Θ z st rq sd →
      (z.Live → ¬ S.c.At rq.plan.roles 0 → Given z rq sd x) → (π.pick S.c r).plain (S.inp Θ π r rq sd) x = some P →
      (gs, T₁) ∈ (lr ((π.pick S.c r).digests (S.inp Θ π r rq sd) P) T).support →
      ((r.me = 0 ∧ ∃ out, (out, T') ∈ (lr ((π.pick S.c r).next (S.inp Θ π r rq sd) P { r.st with part := some P }) T₁).support ∧
          st' = { r.st with part := some P, mine := r.st.mine ++ [out] }) ∨
        (r.me ≠ 0 ∧ T' = T₁ ∧ st' = { r.st with part := some P })) →
      Kind ((z, st), T) ((z.setRun i { r with st := st', gs := some gs }, st), T')
  | take {z z' : RState F M} {st st₂ : EagerState F M} {T T' : Table F M} (i : ℕ) (r : Run F M) (rq : Request) (sd : Sid)
      (P : Part F M) (b : Body F) (out : Option (Option (Body F) × Bool)) (st' : RunState F M) : z.runs[i]? = some r →
      r.request = some rq → r.sid = some sd → r.st.part = some P → r.st.failed = false → r.done = false →
      S.Fetched Θ z st rq sd → (BothHonest S.c r.plan.roles → Relayed z r sd b) →
      Took (π.pick S.c r) (S.inp Θ π r rq sd) (S.oth Θ π r rq sd) P (z.otherPart r sd P) r.st b T out st' T' →
      z'.runs = z.runs.set i { r with st := st', done := decide (st'.delivered ∧ ¬ st'.failed) } →
      z'.kept = (if out.isSome ∧ st'.delivered then z.kept ++ (List.range r.plan.fresh).map fun k =>
        (r.party, sd, k, r.plan.roles, (π.pick S.c r).g (S.inp Θ π r rq sd) st' (toCap k)) else z.kept) →
      z'.dealt = z.dealt → z'.forgerKeys = z.forgerKeys → st₂.readSeeds = st.readSeeds → st₂.hiddenKeys = st.hiddenKeys →
      Kind ((z, st), T) ((z', st₂), T')
/-- The parts that the computations hold decode. -/
def Decodes (π : Play F M) : Prop := ∀ I x P, π.plain I x = some P → (Part.tags F M P).isSome
/-- A small move: its kind, and what every move keeps. -/
structure Move (u u' : U F M) : Prop where
  kind : S.Kind Θ π u u'
  good : Decodes π → u.1.1.Good S.c → u'.1.1.Live → u'.1.1.Good S.c
  slips : u.1.1.slips <+: u'.1.1.slips
  names : u.1.1.names ⊆ u'.1.1.names
  grows : Extends u.2 u'.2
/-- A chain of small moves. -/
abbrev Moves := Relation.ReflTransGen (S.Move Θ π)
end Setup
end Nunatak.Engine.Honest
