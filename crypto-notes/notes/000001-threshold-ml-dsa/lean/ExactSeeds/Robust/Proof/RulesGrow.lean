import ExactSeeds.Robust.Proof.RulesBase
import ExactSeeds.Proof.RulesGrow
/-! # What each step keeps, and how it moves one party -/
noncomputable section
namespace ExactSeeds.Robust.Proof
open Classical Finset Function Common
open Protocol (Hold Item Batch Val partsOf newOf topsIn)

section Act
variable {Γ : Profile}
/-- The step `s` marks the gate at position `g` as spent: it is the reveal of check 1. -/
def Spends (s : Step) (g : ℕ) : Prop := ∃ a, s = .reveal .first a g ∨ s = .reveal .early a g
/-- The attempts that go on after the marks `φ` of the low part. -/
def nextOf (r : Request Γ) (φ : ℕ → PerSlot (ZMod 2)) : List Name := (r.unmarked [φ]).map r.name
def spendKept (p : Local Γ) (as : List Name) : Local Γ :=
  { p with hold := fun k y => if k = .kept ∧ ∃ a ∈ as, p.hold k y = .bound a then .gone else p.hold k y }
def spendGate (p : Local Γ) (y₀ : Option Name) : Local Γ :=
  { p with hold := fun k y => if k = .gate ∧ y₀ = some y then .gone else p.hold k y }
def setRun (p : Local Γ) (n : ℕ) (x : Run Γ) : Local Γ := { p with runs := p.runs.set n x }
/-- The four forms of the act in which a party sends a step. -/
theorem act_cases (p : Local Γ) (n : ℕ) (x : Run Γ) (s : Step) :
    (∃ u u' φ, s = .shift true ∧ x.view = [u, u', .marks φ] ∧ p.act n x s =
      (spendKept (setRun p n x) (nextOf x.req φ)).close (x.req.attempts.filter (· ∉ nextOf x.req φ))) ∨
    (∃ g, Spends s g ∧ p.act n x s = spendGate (setRun p n x) x.req.gates[g]?) ∨
    ((s = .stop ∨ ∃ a, s = .release a) ∧ p.act n x s = (setRun p n x).closeRun n x) ∨
    (p.act n x s = setRun p n x ∧ (∀ g, ¬ Spends s g) ∧ s ≠ .stop ∧ (∀ a, s ≠ .release a) ∧
      ¬ ∃ u u' φ, s = .shift true ∧ x.view = [u, u', .marks φ]) := by
  unfold Local.act
  split
  · exact .inl ⟨_, _, _, rfl, ‹_›, rfl⟩
  · exact .inr (.inl ⟨_, ⟨_, .inl rfl⟩, rfl⟩)
  · exact .inr (.inl ⟨_, ⟨_, .inr rfl⟩, rfl⟩)
  · exact .inr (.inr (.inl ⟨.inr ⟨_, rfl⟩, rfl⟩))
  · exact .inr (.inr (.inl ⟨.inl rfl, rfl⟩))
  · rename_i h2 h3 h4 h5 h1
    refine .inr (.inr (.inr ⟨rfl, fun g => ?_, h5, h4, fun ⟨_, _, _, e, e'⟩ => h1 _ _ _ e e'⟩))
    rintro ⟨a, e | e⟩
    exacts [h2 _ _ e, h3 _ _ e]
theorem act_approves (p : Local Γ) (n x s) : (p.act n x s).approves = p.approves := by
  rcases act_cases p n x s with ⟨_, _, _, -, -, e⟩ | ⟨_, -, e⟩ | ⟨-, e⟩ | ⟨e, -⟩ <;> rw [e] <;> rfl
theorem act_joined (p : Local Γ) (n x s) : (p.act n x s).joined = p.joined := by
  rcases act_cases p n x s with ⟨_, _, _, -, -, e⟩ | ⟨_, -, e⟩ | ⟨-, e⟩ | ⟨e, -⟩ <;> rw [e] <;> rfl
theorem act_refused (p : Local Γ) (n x s) : (p.act n x s).refused = p.refused := by
  rcases act_cases p n x s with ⟨_, _, _, -, -, e⟩ | ⟨_, -, e⟩ | ⟨-, e⟩ | ⟨e, -⟩ <;> rw [e] <;> rfl
theorem act_audits (p : Local Γ) (n x s) : (p.act n x s).audits = p.audits := by
  rcases act_cases p n x s with ⟨_, _, _, -, -, e⟩ | ⟨_, -, e⟩ | ⟨-, e⟩ | ⟨e, -⟩ <;> rw [e] <;> rfl
theorem act_runs (p : Local Γ) (n x s) : ∃ b, (b = true → x.live = true) ∧
    (p.act n x s).runs = p.runs.set n { x with live := b } := by
  rcases act_cases p n x s with ⟨_, _, _, -, -, e⟩ | ⟨_, -, e⟩ | ⟨-, e⟩ | ⟨e, -⟩ <;> rw [e]
  · exact ⟨_, id, rfl⟩
  · exact ⟨_, id, rfl⟩
  · exact ⟨false, by simp, List.set_set ..⟩
  · exact ⟨_, id, rfl⟩
variable (p : Local Γ) (n : ℕ) (r : Request Γ) (e : ℕ → Vec 6 ℤ) (v : List Reply) (x : Reply)
/-- The attempts that the reply `x` to the view `v` closes for an audit. -/
def refusals : List (Refusal Γ) := ((List.range r.attempts.length).filter (r.Refuses e v x)).map (⟨r, v ++ [x], ·⟩)
theorem mem_refusals {r : Request Γ} {e v x y} :
    y ∈ refusals r e v x ↔ y.req = r ∧ y.view = v ++ [x] ∧ y.a < r.attempts.length ∧ r.Refuses e v x y.a := by
  obtain ⟨r', v', a⟩ := y
  simp only [refusals, List.mem_map, List.mem_filter, List.mem_range, decide_eq_true_eq, Refusal.mk.injEq]
  exact ⟨fun ⟨_, h, e1, e2, e3⟩ => ⟨e1.symm, e2.symm, e3 ▸ h⟩, fun ⟨e1, e2, h⟩ => ⟨a, h, e1.symm, e2.symm, rfl⟩⟩
theorem replyAt_approves : (replyAt p n r e v x).approves = p.approves := act_approves ..
theorem replyAt_joined : (replyAt p n r e v x).joined = p.joined := act_joined ..
theorem replyAt_audits : (replyAt p n r e v x).audits = p.audits := act_audits ..
theorem replyAt_refused : (replyAt p n r e v x).refused = refusals r e v x ++ p.refused :=
  congrArg (refusals r e v x ++ ·) (act_refused ..)
theorem replyAt_hold : (replyAt p n r e v x).hold = (p.act n ⟨r, v ++ [x], true⟩ (r.step e (v ++ [x]))).hold := rfl
theorem replyAt_ready : (replyAt p n r e v x).ready = (p.act n ⟨r, v ++ [x], true⟩ (r.step e (v ++ [x]))).ready := rfl
theorem replyAt_runs' : (replyAt p n r e v x).runs = (p.act n ⟨r, v ++ [x], true⟩ (r.step e (v ++ [x]))).runs := rfl
theorem replyAt_runs : ∃ b, (replyAt p n r e v x).runs = p.runs.set n ⟨r, v ++ [x], b⟩ :=
  let ⟨b, _, e⟩ := act_runs p n ⟨r, v ++ [x], true⟩ (r.step e (v ++ [x])); ⟨b, e⟩
/-- The four forms of the memory after a reply. -/
theorem replyAt_cases : ∃ q : Local Γ, replyAt p n r e v x = { q with refused := refusals r e v x ++ p.refused } ∧
    ((∃ u u' φ, r.step e (v ++ [x]) = .shift true ∧ v ++ [x] = [u, u', .marks φ] ∧
      q = (spendKept (setRun p n ⟨r, v ++ [x], true⟩) (nextOf r φ)).close (r.attempts.filter (· ∉ nextOf r φ))) ∨
    (∃ g, Spends (r.step e (v ++ [x])) g ∧ q = spendGate (setRun p n ⟨r, v ++ [x], true⟩) r.gates[g]?) ∨
    ((r.step e (v ++ [x]) = .stop ∨ ∃ a, r.step e (v ++ [x]) = .release a) ∧
      q = (setRun p n ⟨r, v ++ [x], true⟩).closeRun n ⟨r, v ++ [x], true⟩) ∨
    (q = setRun p n ⟨r, v ++ [x], true⟩ ∧ (∀ g, ¬ Spends (r.step e (v ++ [x])) g) ∧ r.step e (v ++ [x]) ≠ .stop ∧
      (∀ a, r.step e (v ++ [x]) ≠ .release a) ∧ ¬ ∃ u u' φ, r.step e (v ++ [x]) = .shift true ∧ v ++ [x] = [u, u', .marks φ])) :=
  ⟨_, by rw [← replyAt_refused p n r e v x]; rfl, act_cases p n ⟨r, v ++ [x], true⟩ (r.step e (v ++ [x]))⟩
end Act

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : Request Γ → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ τ}

variable (C E T) in
/-- How a step moves party `j`. -/
inductive Move (st st' : State Γ τ) (j : Fin Γ.N) : Local Γ → Prop
  | same : Move st st' j (st.party j)
  | approve msg : Move st st' j { st.party j with approves := msg :: (st.party j).approves }
  | join b r : reqOf st b = some r → MayJoin st j b r → Move st st' j (joinAt (st.party j) b r)
  | verdict b r (pass : Bool) : reqOf st b = some r → (st.party j).joined b = some true →
      (pass → Going st b ∧ Passed st' b) → Move st st' j ((st.party j).verdict b r pass)
  | start r : j ∉ C → MayStart st j r → Move st st' j (startAt (st.party j) r)
  | act n r v x : (st.party j).runs[n]? = some ⟨r, v, true⟩ → Allowed C E T st r v x →
      Move st st' j (replyAt (st.party j) n r (E r (v ++ [x]).head?) v x)
  | audit l : (st.party j).MayAudit l → Move st st' j (auditAt (st.party j) l)
  | closeRun n x : (st.party j).runs[n]? = some x → x.live → Move st st' j ((st.party j).closeRun n x)
  | closeAttempt a : (st.party j).ready a → Move st st' j ((st.party j).close [a])
  | drop k x : (st.party j).hold k x = .free → Move st st' j (dropAt (st.party j) k x)
  | restart : Move st st' j (restartAt (st.party j))

theorem reqOf_eq {B : Batch Γ.N} {b : ℕ} (h : st.batches[b]? = some B) : reqOf st b = some B.req := by simp [reqOf, h]
theorem move_put {i j : Fin Γ.N} {p : Local Γ} (h : Move C E T st st' i p) :
    Move C E T st st' j (update st.party i p j) := by
  by_cases e : j = i
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact .same
theorem Next.move (h : Next C cap E T st st') (j : Fin Γ.N) : Move C E T st st' j (st'.party j) := by
  cases h with
  | approve i msg => exact move_put (.approve msg)
  | join i b B h _ m => exact move_put (.join b _ (reqOf_eq h) m)
  | verdict i b B pass h _ m g =>
    refine move_put (.verdict b _ pass (reqOf_eq h) m fun e => ⟨⟨B, h, (g e).1⟩, { B with passed := B.passed || pass }, ?_, by simp [e]⟩)
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1
  | start i r hi m => exact move_put (.start r hi m)
  | fire i r l z hi m => exact move_put (.start r hi m)
  | reply i n r v x l gv z h _ a => exact move_put (.act n r v x h a)
  | audit i l _ m => exact move_put (.audit l m)
  | closeRun i n x h l => exact move_put (.closeRun n x h l)
  | closeAttempt i a h => exact move_put (.closeAttempt a h)
  | drop i k x h => exact move_put (.drop k x h)
  | restart i => exact move_put .restart
  | _ => exact .same

/-- The run `x'` goes on from `x`. -/
def Extends (x x' : Run Γ) : Prop := x'.req = x.req ∧ x.view <+: x'.view ∧ (x'.live = true → x.live = true)
theorem Extends.refl (x : Run Γ) : Extends x x := ⟨rfl, List.prefix_rfl, id⟩
theorem runs_set {l : List (Run Γ)} {n m : ℕ} {x y z : Run Γ} (h : l[n]? = some x) (e : Extends x y)
    (hz : l[m]? = some z) : ∃ z', (l.set n y)[m]? = some z' ∧ Extends z z' := by
  by_cases k : n = m
  · subst k
    obtain rfl : x = z := by simpa [h] using hz
    exact ⟨y, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, e⟩
  · exact ⟨z, by rwa [List.getElem?_set_ne k], .refl z⟩
theorem Move.runs {j p} (h : Move C E T st st' j p) {m : ℕ} {z : Run Γ} (hz : (st.party j).runs[m]? = some z) :
    ∃ z', p.runs[m]? = some z' ∧ Extends z z' := by
  cases h with
  | start r => exact ⟨z, by simp [startAt, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hz).1, hz], .refl z⟩
  | act n r v x h =>
    obtain ⟨b, e⟩ := replyAt_runs (st.party j) n r (E r (v ++ [x]).head?) v x
    rw [e]; exact runs_set h ⟨rfl, List.prefix_append _ _, fun _ => rfl⟩ hz
  | closeRun n x h => exact runs_set h ⟨rfl, List.prefix_rfl, by simp⟩ hz
  | restart => exact ⟨{ z with live := false }, by simp [restartAt, hz], rfl, List.prefix_rfl, by simp⟩
  | _ => exact ⟨z, hz, .refl z⟩

/-- What every step keeps. -/
structure Keeps (st st' : State Γ τ) : Prop where
  batch : ∀ {b : ℕ} {B : Batch Γ.N}, st.batches[b]? = some B → ∃ B' : Batch Γ.N, st'.batches[b]? = some B' ∧ B'.req = B.req ∧
    (B.going = true → B'.going = true) ∧ (B.passed = true → B'.passed = true) ∧ (B.spoiled = true → B'.spoiled = true)
  approves : ∀ {j m}, m ∈ (st.party j).approves → m ∈ (st'.party j).approves
  runs : ∀ {j} {n : ℕ} {x}, (st.party j).runs[n]? = some x → ∃ x', (st'.party j).runs[n]? = some x' ∧ Extends x x'
  joined : ∀ {j b}, (st.party j).joined b ≠ none → (st'.party j).joined b ≠ none
  done : ∀ {j b}, (st.party j).joined b = some false → (st'.party j).joined b = some false
  audits : ∀ {j l}, l ∈ (st.party j).audits → l ∈ (st'.party j).audits
  settled : ∀ {a m}, st.settled a = some m → st'.settled a = some m
  errors : ∀ {a s δ}, st.errors a s = some δ → st'.errors a s = some δ
  seen : ∀ {e}, e ∈ st.seen → e ∈ st'.seen
  signed : ∀ {m}, m ∈ st.signed → m ∈ st'.signed
theorem Next.keeps (h : Next C cap E T st st') : Keeps st st' where
  batch {c D} hD := by
    cases h with
    | name r => exact ⟨D, by simp [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hD).1, hD], rfl, id, id, id⟩
    | go b B z h => exact ExactSeeds.Proof.batch_set h.1 hD ⟨rfl, fun _ => rfl, id, id⟩
    | spoil b r z h => exact ExactSeeds.Proof.batch_set h hD ⟨rfl, id, id, fun _ => rfl⟩
    | verdict i b B pass h => exact ExactSeeds.Proof.batch_set h hD ⟨rfl, id, fun e => by simp [e], id⟩
    | _ => exact ⟨D, hD, rfl, id, id, id⟩
  approves {j m} hm := by
    have := h.move j
    generalize st'.party j = p at this
    cases this with
    | approve => exact List.mem_cons_of_mem _ hm
    | act => rwa [replyAt_approves]
    | _ => exact hm
  runs hx := (h.move _).runs hx
  joined {j b} hb := by
    have := h.move j
    generalize st'.party j = p at this
    cases this with
    | join c => by_cases e : b = c <;> simp [joinAt, e, hb]
    | verdict c => by_cases e : b = c <;> simp [Local.verdict, e, hb]
    | act => rwa [replyAt_joined]
    | restart => simpa [restartAt] using hb
    | _ => exact hb
  done {j b} hb := by
    have := h.move j
    generalize st'.party j = p at this
    cases this with
    | join c r _ m =>
      have e : b ≠ c := fun e => by simp [← e, MayJoin, hb] at m
      simp [joinAt, e, hb]
    | verdict c => by_cases e : b = c <;> simp [Local.verdict, e, hb]
    | act => rwa [replyAt_joined]
    | restart => simp [restartAt, hb]
    | _ => exact hb
  audits {j l} hl := by
    have := h.move j
    generalize st'.party j = p at this
    cases this with
    | audit => exact List.mem_cons_of_mem _ hl
    | act => rwa [replyAt_audits]
    | _ => exact hl
  settled {a m} ha := by
    cases h with
    | fire => simp [settleAll, put, ha]
    | _ => exact ha
  errors {a s δ} ha := by
    cases h with
    | shift r v b side =>
      by_cases e : a = r.name b
      · subst e
        by_cases e : s = side
        · subst e; simp only [update_self, ha, Option.getD_some]
        · simp only [update_self, update_of_ne e, ha]
      · simp only [update_of_ne e, ha]
    | _ => exact ha
  seen {e} he := by
    cases h with
    | shift => exact List.mem_cons_of_mem _ he
    | mark => exact List.mem_cons_of_mem _ he
    | reply => exact List.mem_append_right _ he
    | _ => exact he
  signed {m} hm := by
    cases h with
    | fire i r l z _ _ _ s => exact (s m).2 (.inl hm)
    | _ => exact hm

theorem preparers_iff {x P} : st.preparers x = some P ↔ ∃ r, reqOf st x.1 = some r ∧ r.prep = P := by
  simp only [State.preparers, reqOf, Option.map_eq_some_iff]
  exact ⟨fun ⟨B, h, e⟩ => ⟨_, ⟨B, h, rfl⟩, e⟩, fun ⟨_, ⟨B, h, e⟩, e'⟩ => ⟨B, h, e ▸ e'⟩⟩
namespace Keeps
variable (g : Keeps st st')
include g
theorem req {b r} (h : reqOf st b = some r) : reqOf st' b = some r := by
  obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨B', hB', e, -⟩ := g.batch hB
  rw [reqOf_eq hB', e]
theorem going {b} : Going st b → Going st' b := fun ⟨_, h, e⟩ => let ⟨B', h', k⟩ := g.batch h; ⟨B', h', k.2.1 e⟩
theorem passed {b} : Passed st b → Passed st' b := fun ⟨_, h, e⟩ => let ⟨B', h', k⟩ := g.batch h; ⟨B', h', k.2.2.1 e⟩
theorem spoiled {b} : Spoiled st b → Spoiled st' b := fun ⟨_, h, e⟩ => let ⟨B', h', k⟩ := g.batch h; ⟨B', h', k.2.2.2 e⟩
theorem names {b k x} : Names st b k x → Names st' b k x := fun ⟨r, h, e⟩ => ⟨r, g.req h, e⟩
theorem partOf {k a x} : PartOf st k a x → PartOf st' k a x := fun ⟨r, h, e⟩ => ⟨r, g.req h, e⟩
theorem makes {k x} : Makes st k x → Makes st' k x := fun ⟨r, h, e⟩ => ⟨r, g.req h, e⟩
theorem isAttempt {a} : IsAttempt st a → IsAttempt st' a := fun ⟨r, h, e⟩ => ⟨r, g.req h, e⟩
theorem preparers {x P} (h : st.preparers x = some P) : st'.preparers x = some P :=
  let ⟨r, h, e⟩ := preparers_iff.1 h; preparers_iff.2 ⟨r, g.req h, e⟩
theorem names_back {b k x r} (h : reqOf st b = some r) : Names st' b k x → Names st b k x := fun ⟨_, h', e⟩ =>
  ⟨r, h, by rw [g.req h] at h'; cases h'; exact e⟩
theorem partOf_back {k} {a x : Name} {r} (h : reqOf st a.1 = some r) : PartOf st' k a x → PartOf st k a x := fun ⟨_, h', e⟩ =>
  ⟨r, h, by rw [g.req h] at h'; cases h'; exact e⟩
theorem mem_runs {j x} (h : x ∈ (st.party j).runs) : ∃ x' ∈ (st'.party j).runs, Extends x x' := by
  obtain ⟨n, h⟩ := List.getElem?_of_mem h
  obtain ⟨x', h', e⟩ := g.runs h
  exact ⟨x', List.mem_of_getElem? h', e⟩
theorem quorum {r} (h : Quorum C st r) : Quorum C st' r := h.trans (card_le_card fun _ hj =>
  mem_filter.2 ⟨(mem_filter.1 hj).1, (mem_filter.1 hj).2.imp_right fun ⟨_, hx, e⟩ =>
    let ⟨x', h', k⟩ := g.mem_runs hx; ⟨x', h', k.1.trans e⟩⟩)
theorem sent {r v} (h : Sent C st r v) : Sent C st' r v := fun j hj hc =>
  let ⟨_, hx, e⟩ := h j hj hc; let ⟨x', h', k⟩ := g.mem_runs hx; ⟨x', h', k.1.trans e.1, e.2.trans k.2.1⟩
end Keeps
theorem Sent.take {r : Request Γ} {u v} (h : Sent C st r v) (e : u <+: v) : Sent C st r u := fun j hj hc =>
  let ⟨x, hx, k⟩ := h j hj hc; ⟨x, hx, k.1, e.trans k.2⟩
end ExactSeeds.Robust.Proof
