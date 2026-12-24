import ExactSeeds.Proof.RulesBase
/-! # What each step keeps, and how it moves one party -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Function Common Protocol

section Act
variable (Γ : Profile) {N : ℕ}
/-- The step `s` of a run on `r` marks the gate at position `g` as spent. -/
def Spends (r : RunReq Γ.N) (s : Step) (g : ℕ) : Prop :=
  (s = .mark true ∧ Γ.short r = true ∧ Γ.late = false ∧ g = 0) ∨ (∃ a, s = .verdict .first a g ∧ Γ.late = false) ∨
    ∃ a, s = .low a g ∧ Γ.late = true
/-- The attempts that go on after the marks `φ` of the low part. -/
def nextOf (r : RunReq N) (φ : ℕ → PerSlot (ZMod 2)) : List Name := (unmarked r [φ]).filterMap (r.attempts[·]?)
def spendKept (p : Local N) (as : List Name) : Local N :=
  { p with hold := fun k y => if k = .kept ∧ ∃ a ∈ as, p.hold k y = .bound a then .gone else p.hold k y }
def spendGate (p : Local N) (y₀ : Option Name) : Local N :=
  { p with hold := fun k y => if k = .gate ∧ y₀ = some y then .gone else p.hold k y }
def setRun (p : Local N) (n : ℕ) (x : Run N) : Local N := { p with runs := p.runs.set n x }
/-- The four forms of the act in which a party sends a step. -/
theorem act_cases (p : Local Γ.N) (n : ℕ) (x : Run Γ.N) (s : Step) :
    (∃ u u' φ, s = .shift true ∧ x.view = [u, u', .marks φ] ∧ p.act Γ n x s =
      (spendKept (setRun p n x) (nextOf x.req φ)).close Γ (x.req.attempts.filter (· ∉ nextOf x.req φ))) ∨
    (∃ g, Spends Γ x.req s g ∧ p.act Γ n x s = spendGate (setRun p n x) x.req.gates[g]?) ∨
    ((s = .stop ∨ ∃ a, s = .release a) ∧ ∃ tk, (∀ t ∈ tk, t ∈ p.tokens) ∧
      p.act Γ n x s = { (setRun p n x).closeRun Γ n x with tokens := tk }) ∨
    (p.act Γ n x s = setRun p n x ∧ (∀ g, ¬ Spends Γ x.req s g) ∧ s ≠ .stop ∧
      ¬ ∃ u u' φ, s = .shift true ∧ x.view = [u, u', .marks φ]) := by
  unfold Local.act
  split
  · exact .inl ⟨_, _, _, rfl, ‹_›, rfl⟩
  · split_ifs with h
    · exact .inr (.inl ⟨0, .inl ⟨rfl, h.1, by simpa using h.2, rfl⟩, rfl⟩)
    · exact .inr (.inr (.inr ⟨rfl, by simp only [Spends]; grind, by simp, by simp⟩))
  · split_ifs with h
    · exact .inr (.inr (.inr ⟨rfl, by simp [Spends, h], by simp, by simp⟩))
    · exact .inr (.inl ⟨_, .inr (.inl ⟨_, rfl, by simpa using h⟩), rfl⟩)
  · split_ifs with h
    · exact .inr (.inl ⟨_, .inr (.inr ⟨_, rfl, h⟩), rfl⟩)
    · exact .inr (.inr (.inr ⟨rfl, by simp [Spends, h], by simp, by simp⟩))
  · exact .inr (.inr (.inl ⟨.inr ⟨_, rfl⟩, _, fun t ht => ht, rfl⟩))
  · exact .inr (.inr (.inl ⟨.inl rfl, _, fun t ht => ht, rfl⟩))
  · rename_i h2 h3 h4 h5 h6 h1
    refine .inr (.inr (.inr ⟨rfl, fun g => ?_, h6, fun ⟨_, _, _, e, e'⟩ => h1 _ _ _ e e'⟩))
    rintro (⟨e, -⟩ | ⟨a, e, -⟩ | ⟨a, e, -⟩)
    exacts [h2 e, h3 _ _ e, h4 _ _ e]
theorem act_approves (p : Local Γ.N) (n x s) : (p.act Γ n x s).approves = p.approves := by
  rcases act_cases Γ p n x s with ⟨_, _, _, -, -, e⟩ | ⟨_, -, e⟩ | ⟨-, _, -, e⟩ | ⟨e, -⟩ <;> rw [e] <;> rfl
theorem act_joined (p : Local Γ.N) (n x s) : (p.act Γ n x s).joined = p.joined := by
  rcases act_cases Γ p n x s with ⟨_, _, _, -, -, e⟩ | ⟨_, -, e⟩ | ⟨-, _, -, e⟩ | ⟨e, -⟩ <;> rw [e] <;> rfl
theorem act_tokens (p : Local Γ.N) (n x s) : ∀ t ∈ (p.act Γ n x s).tokens, t ∈ p.tokens := by
  rcases act_cases Γ p n x s with ⟨_, _, _, -, -, e⟩ | ⟨_, -, e⟩ | ⟨-, _, h, e⟩ | ⟨e, -⟩ <;> rw [e] <;>
    first | exact h | exact fun _ h => h
theorem act_runs (p : Local Γ.N) (n x s) : ∃ b, (b = true → x.live = true) ∧
    (p.act Γ n x s).runs = p.runs.set n { x with live := b } := by
  rcases act_cases Γ p n x s with ⟨_, _, _, -, -, e⟩ | ⟨_, -, e⟩ | ⟨-, _, -, e⟩ | ⟨e, -⟩ <;> rw [e]
  · exact ⟨_, id, rfl⟩
  · exact ⟨_, id, rfl⟩
  · exact ⟨false, by simp, List.set_set ..⟩
  · exact ⟨_, id, rfl⟩
end Act

variable {Γ : Profile} {C : Finset (Fin Γ.N)} {cap : ℕ} {τ : Type}
  {E : RunReq Γ.N → Option Reply → ℕ → Vec 6 ℤ} {T : Name → τ → Tops} {st st' : State Γ.N τ}

variable (Γ C E T) in
/-- How a step moves party `j`. -/
inductive Move (st st' : State Γ.N τ) (j : Fin Γ.N) : Local Γ.N → Prop
  | same : Move st st' j (st.party j)
  | approve msg : Move st st' j { st.party j with approves := msg :: (st.party j).approves }
  | join b r : reqOf st b = some r → MayJoin Γ st j b r → Move st st' j (joinAt (st.party j) b r)
  | verdict b r (pass : Bool) : reqOf st b = some r → (st.party j).joined b = some true →
      (pass → Going st b ∧ Passed st' b) → Move st st' j ((st.party j).verdict b r pass)
  | start r : j ∉ C → MayStart Γ st j r → Move st st' j (startAt Γ (st.party j) r)
  | approved n r v : (st.party j).runs[n]? = some ⟨r, false, v, true⟩ → Started Γ C st r.S r →
      Move st st' j (approvedAt (st.party j) n r v)
  | act n r v x : (st.party j).runs[n]? = some ⟨r, true, v, true⟩ → Allowed Γ C E T st r v x →
      Move st st' j ((st.party j).act Γ n ⟨r, true, v ++ [x], true⟩ (stepAt Γ E r (v ++ [x])))
  | closeRun n x : (st.party j).runs[n]? = some x → x.live → Move st st' j ((st.party j).closeRun Γ n x)
  | closeAttempt a : (st.party j).ready a → Move st st' j ((st.party j).close Γ [a])
  | drop k x : (st.party j).hold k x = .free → Move st st' j (dropAt (st.party j) k x)
  | restart : Move st st' j (restartAt (st.party j))

theorem reqOf_eq {B : Batch Γ.N} {b : ℕ} (h : st.batches[b]? = some B) : reqOf st b = some B.req := by simp [reqOf, h]
theorem move_put {i j : Fin Γ.N} {p : Local Γ.N} (h : Move Γ C E T st st' i p) :
    Move Γ C E T st st' j (update st.party i p j) := by
  by_cases e : j = i
  · subst e; rwa [update_self]
  · rw [update_of_ne e]; exact .same
theorem Next.move (h : Next Γ C cap E T st st') (j : Fin Γ.N) : Move Γ C E T st st' j (st'.party j) := by
  cases h with
  | approve i msg => exact move_put (.approve msg)
  | join i b B h _ m => exact move_put (.join b _ (reqOf_eq h) m)
  | verdict i b B pass h _ m g =>
    refine move_put (.verdict b _ pass (reqOf_eq h) m fun e => ⟨⟨B, h, (g e).1⟩, { B with passed := B.passed || pass }, ?_, by simp [e]⟩)
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1
  | start i r hi m => exact move_put (.start r hi m)
  | fire i r l z hi m => exact move_put (.start r hi m)
  | approved i n r v l z h _ s => exact move_put (.approved n r v h s)
  | reply i n r v x l gv z h _ a => exact move_put (.act n r v x h a)
  | closeRun i n x h l => exact move_put (.closeRun n x h l)
  | closeAttempt i a h => exact move_put (.closeAttempt a h)
  | drop i k x h => exact move_put (.drop k x h)
  | restart i => exact move_put .restart
  | _ => exact .same

/-- The run `x'` goes on from `x`. -/
def Extends {N : ℕ} (x x' : Run N) : Prop :=
  x'.req = x.req ∧ (x.sent = true → x'.sent = true) ∧ x.view <+: x'.view ∧ (x'.live = true → x.live = true)
theorem Extends.refl {N : ℕ} (x : Run N) : Extends x x := ⟨rfl, id, List.prefix_rfl, id⟩
theorem runs_set {N : ℕ} {l : List (Run N)} {n m : ℕ} {x y z : Run N} (h : l[n]? = some x) (e : Extends x y)
    (hz : l[m]? = some z) : ∃ z', (l.set n y)[m]? = some z' ∧ Extends z z' := by
  by_cases k : n = m
  · subst k
    obtain rfl : x = z := by simpa [h] using hz
    exact ⟨y, List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, e⟩
  · exact ⟨z, by rwa [List.getElem?_set_ne k], .refl z⟩
theorem Move.runs {j p} (h : Move Γ C E T st st' j p) {m : ℕ} {z : Run Γ.N} (hz : (st.party j).runs[m]? = some z) :
    ∃ z', p.runs[m]? = some z' ∧ Extends z z' := by
  cases h with
  | start r => exact ⟨z, by simp [startAt, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hz).1, hz], .refl z⟩
  | approved n r v h => exact runs_set h ⟨rfl, fun _ => rfl, List.prefix_rfl, id⟩ hz
  | act n r v x h =>
    obtain ⟨b, -, e⟩ := act_runs Γ (st.party j) n ⟨r, true, v ++ [x], true⟩ (stepAt Γ E r (v ++ [x]))
    rw [e]; exact runs_set h ⟨rfl, id, List.prefix_append _ _, fun _ => rfl⟩ hz
  | closeRun n x h => exact runs_set h ⟨rfl, id, List.prefix_rfl, by simp⟩ hz
  | restart => exact ⟨{ z with live := false }, by simp [restartAt, hz], rfl, id, List.prefix_rfl, by simp⟩
  | _ => exact ⟨z, hz, .refl z⟩

/-- What every step keeps. -/
structure Keeps (st st' : State Γ.N τ) : Prop where
  batch : ∀ {b : ℕ} {B : Batch Γ.N}, st.batches[b]? = some B → ∃ B' : Batch Γ.N, st'.batches[b]? = some B' ∧ B'.req = B.req ∧
    (B.going = true → B'.going = true) ∧ (B.passed = true → B'.passed = true) ∧ (B.spoiled = true → B'.spoiled = true)
  approves : ∀ {j m}, m ∈ (st.party j).approves → m ∈ (st'.party j).approves
  runs : ∀ {j} {n : ℕ} {x}, (st.party j).runs[n]? = some x → ∃ x', (st'.party j).runs[n]? = some x' ∧ Extends x x'
  joined : ∀ {j b}, (st.party j).joined b ≠ none → (st'.party j).joined b ≠ none
  done : ∀ {j b}, (st.party j).joined b = some false → (st'.party j).joined b = some false
  settled : ∀ {a m}, st.settled a = some m → st'.settled a = some m
  errors : ∀ {a s δ}, st.errors a s = some δ → st'.errors a s = some δ
  seen : ∀ {e}, e ∈ st.seen → e ∈ st'.seen
  signed : ∀ {m}, m ∈ st.signed → m ∈ st'.signed
theorem batch_set {N : ℕ} {l : List (Batch N)} {b c : ℕ} {B B' D : Batch N} (h : l[b]? = some B) (hD : l[c]? = some D)
    (e : B'.req = B.req ∧ (B.going = true → B'.going = true) ∧ (B.passed = true → B'.passed = true) ∧
      (B.spoiled = true → B'.spoiled = true)) : ∃ D', (l.set b B')[c]? = some D' ∧ D'.req = D.req ∧
    (D.going = true → D'.going = true) ∧ (D.passed = true → D'.passed = true) ∧ (D.spoiled = true → D'.spoiled = true) := by
  by_cases k : b = c
  · subst k
    obtain rfl : B = D := by simpa [h] using hD
    exact ⟨B', List.getElem?_set_self (List.getElem?_eq_some_iff.1 h).1, e⟩
  · exact ⟨D, by rwa [List.getElem?_set_ne k], rfl, id, id, id⟩
theorem Next.keeps (h : Next Γ C cap E T st st') : Keeps st st' where
  batch {c D} hD := by
    cases h with
    | name r => exact ⟨D, by simp [List.getElem?_append_left (List.getElem?_eq_some_iff.1 hD).1, hD], rfl, id, id, id⟩
    | go b B z h => exact batch_set h.1 hD ⟨rfl, fun _ => rfl, id, id⟩
    | spoil b r z h => exact batch_set h hD ⟨rfl, id, id, fun _ => rfl⟩
    | verdict i b B pass h => exact batch_set h hD ⟨rfl, id, fun e => by simp [e], id⟩
    | _ => exact ⟨D, hD, rfl, id, id, id⟩
  approves {j m} hm := by
    have := h.move j
    generalize st'.party j = p at this
    cases this with
    | approve => exact List.mem_cons_of_mem _ hm
    | act => rwa [act_approves]
    | _ => exact hm
  runs hx := (h.move _).runs hx
  joined {j b} hb := by
    have := h.move j
    generalize st'.party j = p at this
    cases this with
    | join c => by_cases e : b = c <;> simp [joinAt, e, hb]
    | verdict c => by_cases e : b = c <;> simp [Local.verdict, e, hb]
    | act => rwa [act_joined]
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
    | act => rwa [act_joined]
    | restart => simp [restartAt, hb]
    | _ => exact hb
  settled {a m} ha := by
    cases h with
    | fire => simp [settleAll, put, ha]
    | approved => simp [settleAll, put, ha]
    | _ => exact ha
  errors {a s δ} ha := by
    cases h with
    | shift r v b side =>
      by_cases e : a = r.attempts.getD b default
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
    | approved i n r v l z _ _ _ s => exact (s m).2 (.inl hm)
    | _ => exact hm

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
theorem «from» {x prep online} : st.From x prep online → st'.From x prep online := fun ⟨_, h, e⟩ =>
  let ⟨B', h', k⟩ := g.batch h; ⟨B', h', k.1 ▸ e⟩
theorem names_back {b k x r} (h : reqOf st b = some r) : Names st' b k x → Names st b k x := fun ⟨_, h', e⟩ =>
  ⟨r, h, by rw [g.req h] at h'; cases h'; exact e⟩
theorem partOf_back {k} {a x : Name} {r} (h : reqOf st a.1 = some r) : PartOf st' k a x → PartOf st k a x := fun ⟨_, h', e⟩ =>
  ⟨r, h, by rw [g.req h] at h'; cases h'; exact e⟩
theorem mem_runs {j x} (h : x ∈ (st.party j).runs) : ∃ x' ∈ (st'.party j).runs, Extends x x' := by
  obtain ⟨n, h⟩ := List.getElem?_of_mem h
  obtain ⟨x', h', e⟩ := g.runs h
  exact ⟨x', List.mem_of_getElem? h', e⟩
theorem started {P r} (h : Started Γ C st P r) : Started Γ C st' P r := fun j hj hc =>
  let ⟨_, hx, e⟩ := h j hj hc; let ⟨x', h', k⟩ := g.mem_runs hx; ⟨x', h', k.1.trans e⟩
theorem sent {r v} (h : Sent Γ C st r v) : Sent Γ C st' r v := fun j hj hc =>
  let ⟨_, hx, e⟩ := h j hj hc; let ⟨x', h', k⟩ := g.mem_runs hx; ⟨x', h', k.1.trans e.1, k.2.1 e.2.1, e.2.2.trans k.2.2.1⟩
end Keeps
theorem from_iff {x prep online} : st.From x prep online ↔ ∃ r, reqOf st x.1 = some r ∧ r.prep = prep ∧ r.online = online :=
  ⟨fun ⟨B, h, e⟩ => ⟨B.req, reqOf_eq h, e⟩, fun ⟨_, h, e⟩ => by
    obtain ⟨B, hB, rfl⟩ := Option.map_eq_some_iff.1 h; exact ⟨B, hB, e⟩⟩
theorem Sent.take {r : RunReq Γ.N} {u v} (h : Sent Γ C st r v) (e : u <+: v) : Sent Γ C st r u := fun j hj hc =>
  let ⟨x, hx, k⟩ := h j hj hc; ⟨x, hx, k.1, k.2.1, e.trans k.2.2⟩
end ExactSeeds.Proof
