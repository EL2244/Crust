import Graupel.Adaptive.Whole.Proof.MirrorInv
/-! # Rules for runs of requests, and what a step of one party leaves as it is -/
noncomputable section
namespace Graupel.Falls.Mirror
open Classical Finset Function Common Common.Hop Common.Threshold Graupel.Adaptive Graupel.Proof
open Graupel.Falls.Wide (Setting Memory At Live Content Fixed Seeds Handle handle Grows)
variable {E : Evaluator} {Q α β σ ι : Type} {R : Q → Type}

/-! ## Programs under a host with no draw -/
section
variable (h : (x : Q) → σ → R x × σ)
@[simp] theorem go_pure (a : α) (s : σ) : go h (pure a) s = (a, s) := rfl
@[simp] theorem go_call (x : Q) (s : σ) : go h (call x) s = h x s := rfl
@[simp] theorem go_bind (p : Prog Q R α) (f : α → Prog Q R β) (s : σ) : go h (p >>= f) s = go h (f (go h p s).1) (go h p s).2 := by
  show go h (p.bind f) s = _
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact ih ..
  | ask z k ih => exact ih ..
@[simp] theorem go_map (f : α → β) (p : Prog Q R α) (s : σ) : go h (f <$> p) s = (f (go h p s).1, (go h p s).2) := go_bind h p _ s
theorem go_ite (c : Prop) [Decidable c] (p q : Prog Q R α) (s : σ) : go h (if c then p else q) s = if c then go h p s else go h q s := by
  split_ifs <;> rfl
theorem lawWith_go {p : Prog Q R α} (n : NoDraw p) (s : σ) : lawWith (fun x t => .pure (h x t)) p s = .pure (go h p s) := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact n.elim
  | ask x k ih => exact (PMF.pure_bind ..).trans (ih _ (n _) _)
/-- A loop whose round i gives v i and keeps I, which reads the number of rounds that are done. -/
theorem go_each : ∀ {n : ℕ} {f : Fin n → Prog Q R α} {v : Fin n → α} (I : ℕ → σ → Prop) {s : σ}, I 0 s →
    (∀ (i : Fin n) t, I i t → (go h (f i) t).1 = v i ∧ I (i + 1) (go h (f i) t).2) → (go h (each n f) s).1 = v ∧ I n (go h (each n f) s).2
  | 0, _, _, _, _, a, _ => ⟨funext fun i => i.elim0, a⟩
  | n + 1, f, v, I, s, a, b => by
    obtain ⟨c, d⟩ := b 0 s a
    obtain ⟨e, g⟩ := go_each (f := fun i => f i.succ) (v := fun i => v i.succ) (fun k => I (k + 1)) d fun i t u => b i.succ t u
    simp only [each, go_bind, go_pure, c, e]
    exact ⟨Fin.cons_self_tail v, g⟩
/-- A loop over a list that keeps I, which reads the entries that are left. -/
theorem go_forM {f : ι → Prog Q R Unit} (I : List ι → σ → Prop) (step : ∀ x l t, I (x :: l) t → I l (go h (f x) t).2) :
    ∀ (l : List ι) {s : σ}, I l s → I [] (go h (l.forM f) s).2
  | [], _, a => a
  | x :: l, s, a => by
    rw [show (x :: l).forM f = f x >>= fun _ => l.forM f from rfl, go_bind]
    exact go_forM I step l (step x l s a)
end
theorem noDraw_forM {f : ι → Prog Q R Unit} (h : ∀ x, NoDraw (f x)) : ∀ l : List ι, NoDraw (l.forM f)
  | [] => trivial
  | x :: l => noDraw_bind (p := f x) (h x) fun _ => noDraw_forM h l

namespace World
variable (G : World E)
/-- The answers below front. -/
abbrev below := reply G.F G.T G.N G.rel G.D G.κ
@[simp] theorem go_wide (x : Wide.Call E) (m γ) : go G.below (wide x) (m, γ) = G.ask m γ x := reply_eq ..
/-- The output and the state of the real game after a step of party i on the input x, with the string z. -/
def after (s : Real G.F G.T G.N) (i : Party) (run : ℕ) (x₀ : Command types ⊕ Input) (x : Input) (z : Seed) : Output × Real G.F G.T G.N :=
  let p := stepWith (s.g.state i).1 run x z; let y := eval (G.code i) p
  let g : Config (Adaptive.scheme G.F G.T G.N) :=
    ⟨s.g.log.add (.step i run x₀ y.1 (notes y.1)), update s.g.state i (y.2, (s.g.state i).1 :: (s.g.state i).2), ()⟩
  (y.1, ⟨g, hashes (G.code i) p ++ s.hashed, Adaptive.entries G.F G.T G.N s.g (.step i run x₀) (some (y.1, notes y.1)) ++ s.entries,
    drawn G.F G.T G.N s.g g (.step i run x₀) ++ s.strings⟩)
/-- The notes with the new input. -/
def noting (g : Notes E) (i : Party) (run : ℕ) (x : Input) (z : Seed) : Notes E := { g with past := update g.past i ((run, x, z) :: g.past i) }
/-- The facts at the start of a step. -/
structure Starts (s : Real G.F G.T G.N) (h : Holding G.F G.T G.N) (m : Memory E) (γ : Gate.Record) (i : Party) (run : ℕ)
    (x₀ : Command types ⊕ Input) (x : Input) (z : Seed) : Prop where
  (keeps : Keeps) (fits : G.Fits) (rel : G.Rel s h m γ) (steps : Steps G.F G.T G.N h.log i run x₀) (input : input (h.state i).secrets x₀ = some x)
  (apart : Apart G.F (G.after s i run x₀ x z).2.hashed) (fresh : (G.after s i run x₀ x z).2.strings.Nodup)
/-- Both sides give the same output, and the relation holds again. -/
def Ends (s : Real G.F G.T G.N) (h : Holding G.F G.T G.N) (m : Memory E) (γ : Gate.Record) (i : Party) (run : ℕ)
    (x₀ : Command types ⊕ Input) (x : Input) (z : Seed) : Prop :=
  let r := go G.below (thin G.P (h.state i) (noting h.notes i run x z) run x z) (m, γ)
  r.1.1 = (G.after s i run x₀ x z).1 ∧ G.Rel (G.after s i run x₀ x z).2
    ⟨h.log.add (.step i run x₀ r.1.1 (notes r.1.1)), update h.state i r.1.2.1, r.1.2.2⟩ r.2.1 r.2.2
end World
/-- The steps that which names are simulated. -/
def Stepped (which : ∀ {E : Evaluator}, Run E → Input → Prop) : Prop := ∀ (E : Evaluator) (G : World E) s h m γ i run x₀ x z,
  G.Starts s h m γ i run x₀ x z → which ((h.state i).run run) x → G.Ends s h m γ i run x₀ x z
/-- The three steps of signing. -/
def Signing {E : Evaluator} : Run E → Input → Prop
  | .idle, .sign .. | .opened .., .openers _ | .told .., .values _ => True
  | _, _ => False

/-! ## Frames -/
/-- The memory changes at party i alone, as far as batches and attempts go, and nobody is corrupted. -/
structure Only (i : Party) (m m' : Memory E) : Prop where
  (grows : Grows m m') (marked : m'.book.marked = m.book.marked) (falling : m'.falling = m.falling)
  rest : ∀ j, j ≠ i → m'.slot j = m.slot j ∧ m'.bound j = m.bound j ∧ m'.tries j = m.tries j
theorem Only.refl (i : Party) (m : Memory E) : Only i m m := ⟨.refl m, rfl, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩⟩
theorem grows_trans {m m' m'' : Memory E} (g : Grows m m') (g' : Grows m' m'') : Grows m m'' :=
  ⟨fun j s y h => by
    obtain ⟨y', h', a, b, c, d, e⟩ := g.slot j s y h
    obtain ⟨y'', h'', a', b', c', d', e'⟩ := g'.slot j s y' h'
    exact ⟨y'', h'', a'.trans a, b'.trans b, c'.trans c, fun L u => d' L (d L u), fun B u => e' B (e B u)⟩,
  fun _ _ _ h => g'.bound _ _ _ (g.bound _ _ _ h), fun j B a => have u := g.tries j B a; have v := g'.tries j B a
    ⟨fun _ h => v.1 _ (u.1 _ h), fun _ h => v.2 _ (u.2 _ h), v.3 ∘ u.3, fun _ h => v.4 _ (u.4 _ h), v.5 ∘ u.5, fun _ h => v.6 _ (u.6 _ h)⟩,
  fun _ _ _ h => g'.settled _ _ _ (g.settled _ _ _ h), fun _ h => g'.opened _ (g.opened _ h), g.book.trans g'.book,
  List.Subset.trans g.tasks g'.tasks, List.Subset.trans g.listed g'.listed, List.Subset.trans g.mus g'.mus,
  List.Subset.trans g.freed g'.freed, g'.bad ∘ g.bad, g.next.trans g'.next⟩
theorem Only.trans {i : Party} {m m' m'' : Memory E} (g : Only i m m') (g' : Only i m' m'') : Only i m m'' :=
  ⟨grows_trans g.1 g'.1, g'.2.trans g.2, g'.3.trans g.3, fun j n => let ⟨a, b, c⟩ := g.4 j n; let ⟨a', b', c'⟩ := g'.4 j n
    ⟨a'.trans a, b'.trans b, c'.trans c⟩⟩
theorem at_congr {m m' : Memory E} {j} (a : m'.slot j = m.slot j) (b : m'.bound j = m.bound j) (c : m'.tries j = m.tries j) (B x) :
    m'.at' j B x = m.at' j B x ∧ m'.live j B x = m.live j B x := by
  have : m'.at' j B x = m.at' j B x := by simp only [Memory.at', a, b, c]
  exact ⟨this, by simp only [Memory.live, this, c]⟩
namespace World
variable {G : World E} {l l' : List (HashInput E)} {w w' : G.Log'} {m m' : Memory E}
theorem Began.mono {j r W msg} (h : G.Began w j r W msg) (s : w.events ⊆ w'.events) : G.Began w' j r W msg :=
  let ⟨u, v, e⟩ := h; ⟨u, v, s e⟩
theorem Link.frame {j s fx} (h : G.Link w l m j s fx) (sw : w.events ⊆ w'.events) (sl : l ⊆ l') (a : m'.slot j = m.slot j)
    (b : m'.bound j = m.bound j) (c : m'.tries j = m.tries j) : G.Link w' l' m' j s fx := by
  refine ⟨a ▸ h.coin, a ▸ h.listed, h.strings, b ▸ h.bound, b ▸ c ▸ h.committed, fun rid t view x kept e => ?_,
    fun r t rid view μ x kept e => ?_, fun r t rid view live e => ?_, h.uses⟩
  · obtain ⟨B, u, z, v, e1, e2, e3, e4, e5⟩ := h.ready rid t view x kept e
    exact ⟨B, u, z, b ▸ v, e1, e2, e3, sl e4, c ▸ e5⟩
  · obtain ⟨W, msg, u, z, v, e1, e2, e3, e4, e5, e6, e7⟩ := h.opened r t rid view μ x kept e
    exact ⟨W, msg, u, z, b ▸ v, e1, e2, e3, e4, e5, e6.mono sw, c ▸ e7⟩
  · obtain ⟨W, msg, o, u, v, e1, e2, e3, e4, e5, ⟨x, e6⟩, e7⟩ := h.told r t rid view live e
    exact ⟨W, msg, o, u, b ▸ v, e1, e2, e3, sl e4, e5.mono sw, ⟨x, sw e6⟩, fun y k q => by
      rw [(at_congr a b c ..).2, c]; exact e7 y k q⟩
/-- Requests that take no attempt, fix no w and corrupt nobody keep the views tidy. -/
theorem Tidy.keep (h : Tidy m) (good : Wide.Good G.P m) (g : Grows m m') (marked : m'.book.marked = m.book.marked)
    (settled : m'.settled = m.settled) (asked : ∀ j B a, took m' j B a = took m j B a) : Tidy m' := by
  refine ⟨fun W n ⟨j, a, e⟩ c a' u => settled ▸ h.1 W n ⟨j, a, asked .. ▸ e⟩ (fun k q b v => asked .. ▸ c k (marked ▸ q) b v) a' u,
    fun B a H e k q _ u v => g.opened _ ?_⟩
  rw [settled] at e
  obtain ⟨-, -, -, -, W, -, -, t⟩ := good.pads.settled e
  obtain ⟨y, t, -⟩ := Option.map_eq_some_iff.1 (t k q)
  obtain ⟨-, -, -, ⟨u', e', -⟩, -⟩ := good.chain.asked t
  obtain rfl : u' = u := Option.some.inj ((g.at' e').symm.trans v)
  exact h.2 B a H e k q id u' e'
variable {s : Real G.F G.T G.N} {h : Holding G.F G.T G.N} {γ γ' : Gate.Record} {i run x₀ x z}
theorem attempts_finite (w : G.Log') : (Adaptive.attempts G.F G.T G.N w).Finite := Set.toFinite _
theorem attempts_mono (s : w.events ⊆ w'.events) : Adaptive.attempts G.F G.T G.N w ⊆ Adaptive.attempts G.F G.T G.N w' :=
  fun _ ⟨i, r, q, I, ⟨o, n, e⟩, a⟩ => ⟨i, r, q, I, ⟨o, n, s e⟩, a⟩
/-- The attempts and the blocks of the log do not read outputs. -/
theorem attempts_add (w : G.Log') (o n o' n') : Adaptive.attempts G.F G.T G.N (w.add (.step i run x₀ o n)) =
    Adaptive.attempts G.F G.T G.N (w.add (.step i run x₀ o' n')) := by
  have one (o n o' n') : Adaptive.attempts G.F G.T G.N (w.add (.step i run x₀ o n)) ⊆
      Adaptive.attempts G.F G.T G.N (w.add (.step i run x₀ o' n')) := fun _ ⟨j, r, q, I, ⟨u, v, e⟩, a⟩ => by
    rcases List.mem_cons.1 e with e | e
    · cases e; exact ⟨_, _, q, I, ⟨o', n', List.mem_cons_self⟩, a⟩
    · exact ⟨j, r, q, I, ⟨u, v, List.mem_cons_of_mem _ e⟩, a⟩
  exact (one ..).antisymm (one ..)
theorem Starts.free (S : G.Starts s h m γ i run x₀ x z) : m.Free i := ⟨S.rel.calm, fun c => S.steps.1 ((S.rel.marked i).1 c)⟩
theorem Starts.link (S : G.Starts s h m γ i run x₀ x z) : G.Link h.log s.hashed m i (h.state i) (h.notes.fixed i) := S.rel.link i S.steps.1
theorem Starts.id (S : G.Starts s h m γ i run x₀ x z) : (h.state i).secrets.id = i := by rw [S.rel.open']; rfl
/-- The list of hashed inputs and the set of attempts after the step. -/
abbrev hashed' (s : Real G.F G.T G.N) (i run x₀ x z) := (G.after s i run x₀ x z).2.hashed
abbrev attempts' (h : Holding G.F G.T G.N) (i run x₀) := Adaptive.attempts G.F G.T G.N (h.log.add (.step i run x₀ Output.refused []))
theorem hashed_sub : s.hashed ⊆ hashed' s i run x₀ x z := List.subset_append_right ..
theorem Starts.low (S : G.Starts s h m γ i run x₀ x z) : G.Low (hashed' s i run x₀ x z) (attempts' h i run x₀) m γ :=
  S.rel.low.mono hashed_sub (attempts_mono (List.subset_cons_self ..))
theorem after_self : (G.after s i run x₀ x z).2.g.state i =
    ((eval (G.code i) (stepWith (s.g.state i).1 run x z)).2, (s.g.state i).1 :: (s.g.state i).2) := update_self ..
theorem after_ne {j} (c : j ≠ i) : (G.after s i run x₀ x z).2.g.state j = s.g.state j := update_of_ne c ..
/-- The relation after a step, from what is new at party i. -/
theorem Starts.ends (S : G.Starts s h m γ i run x₀ x z) {out : Output} {s' : State E} {g' : Notes E}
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
        Adaptive.entries G.F G.T G.N s.g (.step i run x₀) (some (out, notes out)))) : G.Ends s h m γ i run x₀ x z := by
  have r := S.rel
  have st := r.state i
  have o : (G.after s i run x₀ x z).1 = out := by simp only [after, st, real]
  have sub : h.log.events ⊆ (h.log.add (.step i run x₀ out (notes out))).events := List.subset_cons_self ..
  have bad (j) : (h.log.add (.step i run x₀ out (notes out))).Corrupt j ↔ h.log.Corrupt j := by simp [Log.Corrupt, Log.add]
  unfold Ends; rw [runs]
  refine ⟨o.symm, ?_, r.pub, attempts_add .. ▸ low, tidy, only.falling.trans r.calm, fun j => by rw [only.marked, bad, r.marked],
    fun j => ?_, fun j => ?_, fun j => ?_, ?_, attempts_add .. ▸ S.steps.2.1.2, fun j y u => ?_, fun j B a u => ?_, fun j B a W u => ?_,
    fun j u => ?_, fun j B a y u => ?_, fun j B a v u y q => ?_, fun j n y o' k u d q => ?_, fun j n t t' ⟨o1, n1, a⟩ ⟨o2, n2, b⟩ => ?_⟩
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
            (G.after s i run x₀ x z).2.entries) := by
      obtain ⟨n, msg, e1, e2, ⟨x1, e3⟩, ⟨x2, e4⟩, e5⟩ := r.logged.closed j B a v u y
        (Wide.live_back r.low.good.chain only.grows (r.low.good.chain.closed u).1 q)
      exact ⟨n, msg, (only.grows.tries ..).asked _ e1, e2.mono sub, ⟨x1, sub e3⟩, ⟨x2, sub e4⟩, fun f => List.mem_append_right _ (e5 f)⟩
    by_cases c : j = i
    · subst c
      refine (closed B a v u).elim old fun e => ?_
      obtain ⟨msg, e1, e2, ⟨x1, e3⟩, rfl, ⟨x2, rfl⟩, e5⟩ := e y q
      refine ⟨run, msg, e1, e2.mono sub, ⟨x1, sub e3⟩, ⟨x2, List.mem_cons_self⟩, fun f => List.mem_append_left _ ?_⟩
      simpa only [st, real] using e5 f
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
end World
end Graupel.Falls.Mirror
