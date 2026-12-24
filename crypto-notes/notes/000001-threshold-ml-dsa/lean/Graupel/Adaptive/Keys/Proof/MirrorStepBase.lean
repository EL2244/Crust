import Graupel.Adaptive.Keys.Proof.MirrorPlan
import Graupel.Adaptive.Whole.Proof.MirrorBatchBase
import Graupel.Adaptive.Whole.Proof.MirrorSignBase
/-! # One step on both sides, for any shares and with the record under the opening key -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Setting Memory At Live Content Fixed Seeds Handle handle Grows)
variable {E : Evaluator}
namespace World
variable (G : World E)
/-- The entries of a move, read under the opening key. -/
abbrev marks := After.entries G.F G.T G.N Tamper.Release.Opens (Tamper.above G.κ.1)
/-- The state of the real game after a step, with these entries. -/
def recorded (s : Real G.F G.T G.N) (i : Party) (run : ℕ) (x₀ : Command types ⊕ Input) (x : Input) (z : Seed) : Real G.F G.T G.N :=
  let r := G.after s i run x₀ x z
  ⟨r.2.g, r.2.hashed, G.marks s.g (.step i run x₀) (some (r.1, notes r.1)) ++ s.entries, r.2.strings⟩
section
variable {G} {s : Real G.F G.T G.N} {i run x₀ x z}
theorem fields_of {r : Real G.F G.T G.N} {a b c d} (e : r = ⟨a, b, c, d⟩) : r.g = a ∧ r.hashed = b ∧ r.entries = c ∧ r.strings = d := e ▸ ⟨rfl, rfl, rfl, rfl⟩
theorem recorded_g : (G.recorded s i run x₀ x z).g = (G.after s i run x₀ x z).2.g := (fields_of rfl).1
theorem recorded_entries : (G.recorded s i run x₀ x z).entries =
    G.marks s.g (.step i run x₀) (some ((G.after s i run x₀ x z).1, notes (G.after s i run x₀ x z).1)) ++ s.entries := (fields_of rfl).2.2.1
theorem recorded_strings : (G.recorded s i run x₀ x z).strings = (G.after s i run x₀ x z).2.strings := (fields_of rfl).2.2.2
theorem recorded_hashed : (G.recorded s i run x₀ x z).hashed = (G.after s i run x₀ x z).2.hashed := (fields_of rfl).2.1
end
/-- The facts at the start of a step. They say nothing of the shares. -/
structure Begins (s : Real G.F G.T G.N) (h : Holding G.F G.T G.N) (m : Memory E) (γ : Gate.Record) (i : Party) (run : ℕ)
    (x₀ : Command types ⊕ Input) (x : Input) (z : Seed) : Prop where
  (keeps : Keeps) (rel : G.Rel s h m γ) (steps : Steps G.F G.T G.N h.log i run x₀) (input : input (h.state i).secrets x₀ = some x)
  (apart : Apart G.F (G.after s i run x₀ x z).2.hashed) (fresh : (G.after s i run x₀ x z).2.strings.Nodup)
/-- Both sides give the same output, and the relation holds again. -/
def Stops (s : Real G.F G.T G.N) (h : Holding G.F G.T G.N) (m : Memory E) (γ : Gate.Record) (i : Party) (run : ℕ)
    (x₀ : Command types ⊕ Input) (x : Input) (z : Seed) : Prop :=
  let r := go G.below (thin G.P (h.state i) (noting h.notes i run x z) run x z) (m, γ)
  r.1.1 = (G.after s i run x₀ x z).1 ∧ G.Rel (G.recorded s i run x₀ x z)
    ⟨h.log.add (.step i run x₀ r.1.1 (notes r.1.1)), update h.state i r.1.2.1, r.1.2.2⟩ r.2.1 r.2.2
end World
/-- The steps that which names are simulated. -/
def Followed (which : ∀ {E : Evaluator}, Run E → Input → Prop) : Prop := ∀ (E : Evaluator) (G : World E) s h m γ i run x₀ x z,
  G.Begins s h m γ i run x₀ x z → which ((h.state i).run run) x → G.Stops s h m γ i run x₀ x z
namespace World
variable {G : World E} {m m' : Memory E} {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N} {γ γ' : Gate.Record} {i run x₀ x z}
theorem Begins.free (S : G.Begins s h m γ i run x₀ x z) : m.Free i := ⟨S.rel.calm, fun c => S.steps.1 ((S.rel.marked i).1 c)⟩
theorem Begins.link (S : G.Begins s h m γ i run x₀ x z) : G.Link h.log s.hashed m i (h.state i) (h.notes.fixed i) := S.rel.link i S.steps.1
theorem Begins.id (S : G.Begins s h m γ i run x₀ x z) : (h.state i).secrets.id = i := by rw [S.rel.open']; rfl
theorem Begins.low (S : G.Begins s h m γ i run x₀ x z) : G.Low (hashed' s i run x₀ x z) (attempts' h i run x₀) m γ :=
  S.rel.low.mono hashed_sub (attempts_mono (List.subset_cons_self ..))
/-- The relation after a step, from what is new at party i. -/
theorem Begins.ends (S : G.Begins s h m γ i run x₀ x z) {out : Output} {s' : State E} {g' : Notes E}
    (runs : go G.below (thin G.P (h.state i) (noting h.notes i run x z) run x z) (m, γ) = ((out, s', g'), m', γ'))
    (real : eval (G.code i) (stepWith (G.fill i (h.state i)) run x z) = (out, G.fill i s')) (same : s'.secrets = (h.state i).secrets)
    (low : G.Low (hashed' s i run x₀ x z) (attempts' h i run x₀) m' γ') (tidy : Tidy m') (only : Only i m m')
    (past : g'.past = (noting h.notes i run x z).past) (fixed : ∀ j, j ≠ i → g'.fixed j = h.notes.fixed j)
    (tries : h.notes.tries ⊆ g'.tries ∧ ∀ B a, (m'.tries i B a).fixed.isSome → (i, B, a) ∈ g'.tries)
    (views : h.notes.views ⊆ g'.views ∧ ∀ B a, ∀ W ∈ took m' i B a, W ∈ g'.views)
    (next : m'.next = m.next ∨ ∃ t, x = .start t ∧ m'.next = m.next + t.extra + 1)
    (strings : ∀ y, (m'.slot i y).isSome → (m.slot i y).isSome ∨
      y = z ∧ (h.state i).run run = .idle ∧ ∃ t d o c, s'.run run = .coinCommitted t z d o c)
    (noted : ∀ d u v, out = .openers d u v → ∃ q, x₀ = .inl (.sign q) ∧ i ∈ q.signers)
    (link : G.Link (h.log.add (.step i run x₀ out (notes out))) (hashed' s i run x₀ x z) m' i s' (g'.fixed i))
    (asked : ∀ B a, ∀ y ∈ (m'.tries i B a).asked, y ∈ (m.tries i B a).asked ∨
      (m'.tries i B a).sent ∧ G.Began (h.log.add (.step i run x₀ out (notes out))) i run y.1 y.2)
    (closed : ∀ B a, ∀ v ∈ (m'.tries i B a).closed, v ∈ (m.tries i B a).closed ∨ ∀ y ∈ m'.live i B a, ∃ msg,
      (m'.tries i B a).asked = some (y.W, msg) ∧ G.Began h.log i run y.W msg ∧
      (∃ u, .step i run (.inr (.openers y.o)) (.valueShares u) [] ∈ h.log.events) ∧ x₀ = .inr (.values v.1) ∧ (∃ u, out = .responseShares u) ∧
      (Wide.frees G.P G.κ y v.2 → (i, run, (y.onLock G.P v.1 v.2).context G.P, (y.onResponse G.P v.1).context G.P) ∈
        G.marks s.g (.step i run x₀) (some (out, notes out)))) : G.Stops s h m γ i run x₀ x z := by
  have r := S.rel
  have st := r.state i
  have o : (G.after s i run x₀ x z).1 = out := by simp only [after, st, real]
  have sub : h.log.events ⊆ (h.log.add (.step i run x₀ out (notes out))).events := List.subset_cons_self ..
  have bad (j) : (h.log.add (.step i run x₀ out (notes out))).Corrupt j ↔ h.log.Corrupt j := by simp [Log.Corrupt, Log.add]
  unfold Stops; rw [runs]
  refine ⟨o.symm, ?_, r.pub, attempts_add .. ▸ low, tidy, only.falling.trans r.calm, fun j => by rw [only.marked, bad, r.marked],
    fun j => ?_, fun j => ?_, fun j => ?_, ?_, attempts_add .. ▸ S.steps.2.1.2, fun j y u => ?_, fun j B a u => ?_, fun j B a W u => ?_,
    fun j u => ?_, fun j B a y u => ?_, fun j B a v u y q => ?_, fun j n y o' k u d q => ?_, fun j n t t' ⟨o1, n1, a⟩ ⟨o2, n2, b⟩ => ?_⟩
  all_goals try rewrite [recorded_g]
  all_goals try rewrite [recorded_strings]
  all_goals try rewrite [recorded_entries]
  all_goals try rewrite [recorded_hashed]
  · simp only [after, st, real, r.log]
  · by_cases c : j = i
    · subst c; rw [after_self, st, real]; simp only [update_self]
    · rw [after_ne c]; simp only [update_of_ne c]; exact r.state j
  · by_cases c : j = i
    · subst c; simp only [update_self, same]; exact r.open' j
    · simp only [update_of_ne c]; exact r.open' j
  · rw [past]
    by_cases c : j = i
    · subst c
      rw [after_self]
      simp only [noting, update_self, history, eval_bind, eval_map, redo_eq, ← r.past j]
      rfl
    · rw [after_ne c]; simp only [noting, update_of_ne c]; exact r.past j
  · have := r.next
    rcases next with e | ⟨t, rfl, e⟩
    · simp only [Adaptive.blocks, Log.add, List.map_cons, List.sum_cons] at this ⊢; omega
    · have q : x₀ = .inl (.other (.inl t)) := by
        have := S.input; unfold Graupel.input at this; split at this <;> first | (split_ifs at this <;> cases this) | cases this
        · rfl
        · rename_i a _; exact (a _ rfl).elim
      subst q
      simp only [Adaptive.blocks, Log.add, List.map_cons, List.sum_cons] at this ⊢; omega
  · rw [past]
    by_cases c : j = i
    · subst c
      rcases strings y u with u | ⟨rfl, e, t, d, o', c', e'⟩
      · obtain ⟨a, p, b, e⟩ := r.strings j y u
        exact ⟨List.mem_append_right _ a, p, by simp [noting, b], e⟩
      · refine ⟨List.mem_append_left _ ?_, (run, x, y), by simp [noting], rfl⟩
        have a1 : (s.g.state j).1.run run = .idle := by rw [st]; simp only [fill, e, fillRun]
        have a2 : ((G.after s j run x₀ x y).2.g.state j).1.run run = .coinCommitted t y d (G.D.opC j y d) c' := by
          rw [after_self, st, real]; simp only [fill, e', fillRun]
        show y ∈ drawn G.F G.T G.N s.g (G.after s j run x₀ x y).2.g (.step j run x₀)
        simp only [drawn, a1, a2, List.mem_singleton]
    · obtain ⟨a, p, b, e⟩ := r.strings j y ((only.rest j c).1 ▸ u)
      exact ⟨List.mem_append_right _ a, p, by simpa [noting, update_of_ne c] using b, e⟩
  · by_cases c : j = i
    · subst c; exact tries.2 B a u
    · exact tries.1 (r.tries j B a ((only.rest j c).2.2 ▸ u))
  · by_cases c : j = i
    · subst c; exact views.2 B a W u
    · exact views.1 (r.views j B a W (by rw [took, ← (only.rest j c).2.2]; exact u))
  · by_cases c : j = i
    · subst c; simpa only [update_self] using link
    · obtain ⟨a, b, d⟩ := only.rest j c
      simp only [update_of_ne c, fixed j c]
      exact (r.link j fun e => u ((bad j).2 e)).frame sub hashed_sub a b d
  · have old (u : y ∈ (m.tries j B a).asked) := (r.logged.asked j B a y u).imp (only.grows.tries ..).sent (Exists.imp fun _ e => e.mono sub)
    by_cases c : j = i
    · subst c; exact (asked B a y u).elim old fun e => ⟨e.1, run, e.2⟩
    · exact old ((only.rest j c).2.2 ▸ u)
  · have old (u : v ∈ (m.tries j B a).closed) : ∃ n msg, (m'.tries j B a).asked = some (y.W, msg) ∧ G.Began (h.log.add (.step i run x₀ out (notes out))) j n y.W msg ∧
          (∃ u, .step j n (.inr (.openers y.o)) (.valueShares u) [] ∈ (h.log.add (.step i run x₀ out (notes out))).events) ∧
          (∃ u, .step j n (.inr (.values v.1)) (.responseShares u) [] ∈ (h.log.add (.step i run x₀ out (notes out))).events) ∧
          (Wide.frees G.P G.κ y v.2 → (j, n, (y.onLock G.P v.1 v.2).context G.P, (y.onResponse G.P v.1).context G.P) ∈
            (G.recorded s i run x₀ x z).entries) := by
      obtain ⟨n, msg, e1, e2, ⟨x1, e3⟩, ⟨x2, e4⟩, e5⟩ := r.logged.closed j B a v u y
        (Wide.live_back r.low.good.chain only.grows (r.low.good.chain.closed u).1 q)
      exact ⟨n, msg, (only.grows.tries ..).asked _ e1, e2.mono sub, ⟨x1, sub e3⟩, ⟨x2, sub e4⟩, fun f => List.mem_append_right _ (e5 f)⟩
    by_cases c : j = i
    · subst c
      refine (closed B a v u).elim old fun e => ?_
      obtain ⟨msg, e1, e2, ⟨x1, e3⟩, rfl, ⟨x2, rfl⟩, e5⟩ := e y q
      refine ⟨run, msg, e1, e2.mono sub, ⟨x1, sub e3⟩, ⟨x2, List.mem_cons_self⟩, fun f => List.mem_append_left _ ?_⟩
      simpa only [o] using e5 f
    · exact old ((only.rest j c).2.2 ▸ u)
  · rcases List.mem_cons.1 u with e | u
    · cases e
      cases out <;> simp only [notes, List.not_mem_nil, List.mem_singleton] at q
      obtain ⟨p, a, b⟩ := noted _ _ _ rfl
      exact ⟨p, _, a, b, q⟩
    · exact r.logged.noted j n y o' k u d q
  · rcases List.mem_cons.1 a with a' | a' <;> rcases List.mem_cons.1 b with b' | b'
    · cases a'; cases b'; rfl
    · cases a'; exact (S.steps.2.2 rfl t' ⟨_, _, b'⟩).elim
    · cases b'; exact (S.steps.2.2 rfl t ⟨_, _, a'⟩).elim
    · exact r.logged.once j n t t' ⟨_, _, a'⟩ ⟨_, _, b'⟩
theorem Begins.sub (_ : G.Begins s h m γ i run x₀ x z) (o n) : h.log.events ⊆ (h.log.add (.step i run x₀ o n)).events :=
  List.subset_cons_self ..
theorem Begins.hashed (S : G.Begins s h m γ i run x₀ x z) {y} (u : y ∈ hashes (G.code i) (stepWith (G.fill i (h.state i)) run x z)) :
    y ∈ hashed' s i run x₀ x z := List.mem_append_left _ (S.rel.state i ▸ u)
/-- A step that changes no attempt and no note. -/
theorem Begins.quiet (S : G.Begins s h m γ i run x₀ x z) {out : Output} {s' : State E}
    (runs : go G.below (thin G.P (h.state i) (noting h.notes i run x z) run x z) (m, γ) = ((out, s', noting h.notes i run x z), m', γ'))
    (real : eval (G.code i) (stepWith (G.fill i (h.state i)) run x z) = (out, G.fill i s')) (same : s'.secrets = (h.state i).secrets)
    (low : G.Low (hashed' s i run x₀ x z) (attempts' h i run x₀) m' γ') (only : Only i m m') (tries : m'.tries = m.tries)
    (settled : m'.settled = m.settled) (next : m'.next = m.next ∨ ∃ t, x = .start t ∧ m'.next = m.next + t.extra + 1)
    (strings : ∀ y, (m'.slot i y).isSome → (m.slot i y).isSome ∨
      y = z ∧ (h.state i).run run = .idle ∧ ∃ t d o c, s'.run run = .coinCommitted t z d o c)
    (noted : ∀ d u v, out ≠ .openers d u v)
    (link : G.Link (h.log.add (.step i run x₀ out (notes out))) (hashed' s i run x₀ x z) m' i s' (h.notes.fixed i)) :
    G.Stops s h m γ i run x₀ x z :=
  S.ends runs real same low (S.rel.tidy.keep S.rel.low.good only.grows only.marked settled fun _ _ _ => by rw [took, tries]) only rfl
    (fun _ _ => rfl) ⟨List.Subset.refl _, fun B a u => S.rel.tries i B a (tries ▸ u)⟩
    ⟨List.Subset.refl _, fun B a W u => S.rel.views i B a W (by rw [took, ← tries]; exact u)⟩ next strings
    (fun d u v e => (noted d u v e).elim) link (fun _ _ _ u => .inl (tries ▸ u)) fun _ _ _ u => .inl (tries ▸ u)
/-- A refusal. -/
theorem Begins.refuse (S : G.Begins s h m γ i run x₀ x z)
    (runs : thin G.P (h.state i) (noting h.notes i run x z) run x z = pure (.refused, h.state i, noting h.notes i run x z))
    (real : stepWith (G.fill i (h.state i)) run x z = pure (.refused, G.fill i (h.state i))) : G.Stops s h m γ i run x₀ x z :=
  S.quiet (out := .refused) (s' := h.state i) (by rw [runs]; rfl) (by rw [real]; rfl) rfl S.low (.refl ..) rfl rfl (.inl rfl) (fun _ => .inl) nofun
    (S.link.frame (S.sub ..) hashed_sub rfl rfl rfl)
/-- The run stops, and the memory changes at most at the slot of its string. -/
theorem Begins.stop (S : G.Begins s h m γ i run x₀ x z)
    (runs : go G.below (thin G.P (h.state i) (noting h.notes i run x z) run x z) (m, γ) =
      ((.dropped, (h.state i).put run .idle, noting h.notes i run x z), m', γ'))
    (real : eval (G.code i) (stepWith (G.fill i (h.state i)) run x z) = (.dropped, (G.fill i (h.state i)).put run .idle))
    (low : G.Low (hashed' s i run x₀ x z) (attempts' h i run x₀) m' γ') (only : Only i m m') (tries : m'.tries = m.tries)
    (settled : m'.settled = m.settled) (bound : m'.bound = m.bound) (next : m'.next = m.next) {y} (own : y ∈ runString ((h.state i).run run))
    (slot : ∀ y', y' ≠ y → m'.slot i y' = m.slot i y') : G.Stops s h m γ i run x₀ x z := by
  refine S.quiet runs (real.trans (congrArg _ (fill_put i _ run .idle))) rfl low only tries settled (.inl next) (fun y' u => .inl ?_) nofun
    (S.link.change (run := run) (S.sub ..) hashed_sub only.grows (fun _ => put_ne _ _) (by rw [put_self]; trivial)
      (fun r n y' u => ⟨slot y' (S.link.other own n u), by rw [put_self]; nofun⟩) (by rw [put_self]; nofun) (by rw [put_self]; nofun)
      (fun _ _ => ⟨by rw [tries], rfl⟩) (bound ▸ S.link.bound) (fun _ _ _ => .inl) fun _ _ _ _ _ => .inl)
  by_cases c : y' = y
  exacts [c ▸ S.link.slot own, slot y' c ▸ u]
variable {B : Fixed E} {K : Attempt → Prop}
/-- A refusal. -/
theorem Begins.refuses (S : G.Begins s h m γ i run x₀ x z)
    (runs : go G.below (thin G.P (h.state i) (noting h.notes i run x z) run x z) (m, γ) =
      ((.refused, h.state i, noting h.notes i run x z), m, γ))
    (real : eval (G.code i) (stepWith (G.fill i (h.state i)) run x z) = (.refused, G.fill i (h.state i))) : G.Stops s h m γ i run x₀ x z :=
  S.ends runs real rfl S.low S.rel.tidy (.refl i m) rfl (fun _ _ => rfl) ⟨List.Subset.refl _, S.rel.tries i⟩
    ⟨List.Subset.refl _, S.rel.views i⟩ (.inl rfl) (fun _ => .inl) nofun
    (S.link.frame (List.subset_cons_self ..) hashed_sub rfl rfl rfl) (fun _ _ _ => .inl) fun _ _ _ => .inl
/-- A step W2 or W3, which changes the records of attempts that the run uses. -/
theorem Begins.later (S : G.Begins s h m γ i run x₀ x z) {out : Output} {s' : State E} {ρ}
    (runs : go G.below (thin G.P (h.state i) (noting h.notes i run x z) run x z) (m, γ) = ((out, s', noting h.notes i run x z), m', γ'))
    (real : eval (G.code i) (stepWith (G.fill i (h.state i)) run x z) = (out, G.fill i s')) (same : s'.secrets = (h.state i).secrets)
    (low : G.Low (hashed' s i run x₀ x z) (attempts' h i run x₀) m' γ') (g : Later i B K m m')
    (own : ∀ a, K a → Uses ((h.state i).run run) (B.rid G.P) a) (new : s'.run = update (h.state i).run run ρ)
    (batch : ∀ rid, s'.batch rid = some .dropped ∨ s'.batch rid = (h.state i).batch rid) (quiet : ∀ d u v, out ≠ .openers d u v)
    (next : ρ = .idle ∨ ∃ t rid view live, ρ = .told t rid view live ∧ (∀ a, (live a).isSome → Uses ((h.state i).run run) rid a) ∧
      ∃ (W : Content E) (msg : Bytes) (o : Seeds), W.toFixed ∈ h.notes.fixed i rid ∧ (m'.bound i W.toFixed).isSome ∧ rid = W.rid G.P ∧
      t = W.t ∧ view = W.told G.P o ∧ .openers (W.view G.P) o ∈ hashed' s i run x₀ x z ∧ G.Began h.log i run W msg ∧
      x₀ = .inr (.openers o) ∧ (∃ u, out = .valueShares u) ∧ ∀ a, ∀ k ∈ live a, ∃ y ∈ m'.live i W.toFixed a,
        y.W = W ∧ y.o = o ∧ k = (⟨y.s, y.b, 0, 0⟩, y.pick) ∧ (m'.tries i W.toFixed a).asked = some (W, msg) ∧
        (m'.tries i W.toFixed a).told ∧ (m'.tries i W.toFixed a).closed = none)
    (closed : ∀ B a, ∀ v ∈ (m'.tries i B a).closed, v ∈ (m.tries i B a).closed ∨ ∀ y ∈ m'.live i B a, ∃ msg,
      (m'.tries i B a).asked = some (y.W, msg) ∧ G.Began h.log i run y.W msg ∧
      (∃ u, .step i run (.inr (.openers y.o)) (.valueShares u) [] ∈ h.log.events) ∧ x₀ = .inr (.values v.1) ∧ (∃ u, out = .responseShares u) ∧
      (Wide.frees G.P G.κ y v.2 → (i, run, (y.onLock G.P v.1 v.2).context G.P, (y.onResponse G.P v.1).context G.P) ∈
        G.marks s.g (.step i run x₀) (some (out, notes out)))) : G.Stops s h m γ i run x₀ x z := by
  have other {d a} (u : Uses ((h.state i).run run) d a) (r) (n : r ≠ run) (v : Uses ((h.state i).run r) d a) : False :=
    n (S.link.uses _ _ _ _ v u)
  refine S.ends runs real same low (S.rel.tidy.keep S.rel.low.good g.only.grows g.only.marked g.settled g.took) g.only rfl (fun _ _ => rfl)
    ⟨List.Subset.refl _, fun B a u => S.rel.tries i B a (g.fixed .. ▸ u)⟩ ⟨List.Subset.refl _, fun B a W u => S.rel.views i B a W (g.took .. ▸ u)⟩
    (.inl g.next) (fun _ u => .inl (g.slot ▸ u)) (fun d u v e => (quiet d u v e).elim)
    (S.link.signing (List.subset_cons_self ..) hashed_sub g.toWithin new (fun a k => other (own a k)) (fun d a u => ?_) ?_
      (fun rid => (batch rid).imp_right fun e => .inl ⟨e, fun _ _ => g.asked ..⟩) (fun t rid view μ y kept e => ?_) fun t rid view live e => ?_)
    (fun B a y u => .inl (g.asked .. ▸ u)) closed
  · rcases next with rfl | ⟨t, rid, view, live, rfl, a1, -⟩
    · exact u.elim
    · obtain ⟨rfl, u⟩ := u; exact other (a1 a u)
  · rcases next with rfl | ⟨t, rid, view, live, rfl, -⟩ <;> rfl
  · rcases next with rfl | ⟨t, rid, view, live, rfl, -⟩ <;> cases e
  · rcases next with rfl | ⟨t, rid, view, live, rfl, -, W, msg, o, a1, a2, a3, a4, a5, a6, a7, rfl, ⟨u, rfl⟩, a8⟩ <;> cases e
    exact ⟨W, msg, o, a1, a2, a3, a4, a5, a6, a7.mono (List.subset_cons_self ..), ⟨u, List.mem_cons_self⟩, a8⟩
end World
end Graupel.Falls.Mirror
