import Refine.Yedoma.Statement.Rounds
import Refine.Yedoma.Proof.Net
import Refine.Yedoma.Proof.Profile
/-! # A small logic for the steps of a run -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Sign
open Aeneas Aeneas.Std Rust yedoma Function
open _root_.seed_engine.program (Wire Public Ring Check)
open Script
variable [X : Engine] {E : Sight} {α β γ : Type} {s s' s'' : Script} {n n' n'' : Net}

/-- The program shows n, with a size of at most 2^14 for each call. -/
def Sees (E : Sight) (p : X.Program) (n : Net) : Prop := ∃ z ≤ 2 ^ 14 * n.calls, E.Sees p n z
/-- On a program that shows n, the step returns in a state whose program shows a net in which Q holds. -/
def Runs (E : Sight) (s : Script) (n : Net) (x : Grows α) (Q : α → Script → Net → Prop) : Prop :=
  Sees E s.program n → ∃ a s' n', x s = some (a, s') ∧ Sees E s'.program n' ∧ Q a s' n'
theorem Runs.bind {x : Grows α} {f : α → Grows β} {P Q} (h : Runs E s n x P) (k : ∀ a s' n', P a s' n' → Runs E s' n' (f a) Q) :
    Runs E s n (x >>= f) Q := fun e => by
  obtain ⟨a, s', n', h1, h2, h3⟩ := h e
  obtain ⟨b, s'', n'', h4, h5, h6⟩ := k a s' n' h3 h2
  exact ⟨b, s'', n'', run_bind.2 ⟨a, s', h1, h4⟩, h5, h6⟩
theorem Runs.mono {x : Grows α} {P Q} (h : Runs E s n x P) (k : ∀ a s' n', P a s' n' → Q a s' n') : Runs E s n x Q := fun e => by
  obtain ⟨a, s', n', h1, h2, h3⟩ := h e
  exact ⟨a, s', n', h1, h2, k _ _ _ h3⟩
theorem Runs.pure {a : α} {Q} (h : Q a s n) : Runs E s n (pure a) Q := fun e => ⟨a, s, n, rfl, e, h⟩
/-- A step that reads the state alone. -/
theorem Runs.read {x : Grows α} {f : α → Grows β} {a Q} (e : x s = some (a, s)) (k : Runs E s n (f a) Q) : Runs E s n (x >>= f) Q :=
  Runs.bind (P := fun b t m => b = a ∧ t = s ∧ m = n) (fun h => ⟨a, s, n, e, h, rfl, rfl, rfl⟩) (by rintro _ _ _ ⟨rfl, rfl, rfl⟩; exact k)
theorem Runs.get {f : Script → Grows β} {Q} (k : Runs E s n (f s) Q) : Runs E s n (get >>= f) Q := Runs.read rfl k
theorem Runs.need {p : Prop} {f : Unit → Grows β} {Q} (h : p) (k : Runs E s n (f ()) Q) : Runs E s n (need p >>= f) Q :=
  Runs.read (run_need.2 ⟨h, rfl⟩) k
theorem Runs.entry [Inhabited γ] {l : List γ} {i} {f : γ → Grows β} {Q} (h : i < l.length) (k : Runs E s n (f l[i]!) Q) :
    Runs E s n (entry l i >>= f) Q := Runs.read (run_entry.2 ⟨h, by simp [h]⟩) k
theorem Runs.reply {o : Option γ} {a} {f : γ → Grows β} {Q} (h : o = some a) (k : Runs E s n (f a) Q) : Runs E s n (reply o >>= f) Q :=
  Runs.read (by simp [Script.reply, h]) k
theorem Runs.attempt {a} {f : Try → Grows β} {Q} (h : a < s.tries.length) (k : Runs E s n (f s.tries[a]!) Q) :
    Runs E s n (attempt a >>= f) Q := Runs.read (by simp [Script.attempt, h, MonadState.get, getThe, MonadStateOf.get, StateT.get]) k
theorem Runs.places {a part} {f : Places → Grows β} {Q} (h : a < s.tries.length) (h' : part < s.tries[a]!.parts.length)
    (k : Runs E s n (f s.tries[a]!.parts[part]!) Q) : Runs E s n (places a part >>= f) Q := by
  unfold Script.places; rw [bind_assoc]; exact Runs.attempt h (Runs.entry h' k)
theorem Runs.modify {g : Script → Script} {Q} (e : (g s).program = s.program) (h : Q () (g s) n) : Runs E s n (modify g) Q :=
  fun k => ⟨(), g s, n, rfl, e ▸ k, h⟩
theorem Runs.set {t : Script} {Q} (e : t.program = s.program) (h : Q () t n) : Runs E s n (set t) Q := fun k => ⟨(), t, n, rfl, e ▸ k, h⟩
theorem Runs.ite {p : Prop} [Decidable p] {x y : Grows α} {Q} (h : p → Runs E s n x Q) (k : ¬ p → Runs E s n y Q) :
    Runs E s n (if p then x else y) Q := by split; exacts [h ‹_›, k ‹_›]
theorem Sees.makes {x : Build.Makes α} {post k j p} (e : Sees E p n) (h : E.Makes n k x post) (hc : n.calls + j < 2 ^ 16) (hk : 64 + k ≤ 2 ^ 14 * j)
    (hp : ∀ a n', post a n' → n.calls + j ≤ n'.calls) : ∃ a p' n', x p = some (a, p') ∧ Sees E p' n' ∧ post a n' := by
  obtain ⟨z, hz, e⟩ := e
  obtain ⟨a, q, n', h1, h2, h3⟩ := h _ z e (by unfold room; omega)
  exact ⟨a, q, n', h1, ⟨_, by have := hp a n' h3; omega, h2⟩, h3⟩
theorem Runs.many {x : Build.Makes α} {post k} (j) (h : E.Makes n k x post) (hc : n.calls + j < 2 ^ 16) (hk : 64 + k ≤ 2 ^ 14 * j)
    (hp : ∀ a n', post a n' → n.calls + j ≤ n'.calls) :
    Runs E s n (Script.on x) fun a s' n' => (∃ q, s' = { s with program := q }) ∧ post a n' := fun e => by
  obtain ⟨a, q, n', h1, h2, h3⟩ := e.makes h hc hk hp
  exact ⟨a, _, n', by simp [Script.on, h1], h2, ⟨q, rfl⟩, h3⟩
theorem Runs.on {x : Build.Makes α} {post k} (h : E.Makes n k x post) (hc : n.calls + 1 < 2 ^ 16) (hk : 64 + k ≤ 2 ^ 14 := by omega)
    (hp : ∀ a n', post a n' → n.calls + 1 ≤ n'.calls := by
      intro _ _ e; first | (rw [e]; exact le_rfl) | (rw [e.2]; exact le_rfl) | (rw [e.2.2]; exact le_rfl)) :
    Runs E s n (Script.on x) fun a s' n' => (∃ q, s' = { s with program := q }) ∧ post a n' := Runs.many 1 h hc hk hp
theorem Runs.foldlM {f : β → γ → Grows β} {l : List γ} {b : β} (J : ℕ → β → Script → Net → Prop) (h0 : J 0 b s n)
    (hs : ∀ i (h : i < l.length) b s n, J i b s n → Runs E s n (f b l[i]) (J (i + 1))) : Runs E s n (l.foldlM f b) (J l.length) := by
  induction l generalizing J b s n with
  | nil => exact Runs.pure h0
  | cons c l ih =>
    rw [List.foldlM_cons]
    exact (hs 0 (by simp) b s n h0).bind fun b s n h => ih (fun i => J (i + 1)) h fun i hi => hs (i + 1) (by simpa using hi)
theorem Runs.forM {f : γ → Grows Unit} {l : List γ} (J : ℕ → Script → Net → Prop) (h0 : J 0 s n)
    (hs : ∀ i (h : i < l.length) s n, J i s n → Runs E s n (f l[i]) fun _ => J (i + 1)) :
    Runs E s n (l.forM f) fun _ => J l.length := by
  induction l generalizing J s n with
  | nil => exact Runs.pure h0
  | cons c l ih =>
    show Runs E s n (f c >>= fun _ => l.forM f) _
    exact (hs 0 (by simp) s n h0).bind fun _ s n h => ih (fun i => J (i + 1)) h fun i hi => hs (i + 1) (by simpa using hi)
theorem Runs.mapM {f : γ → Grows β} {l : List γ} (J : List β → Script → Net → Prop) (h0 : J [] s n)
    (hs : ∀ i (h : i < l.length) m s n, m.length = i → J m s n → Runs E s n (f l[i]) fun b => J (m ++ [b])) :
    Runs E s n (l.mapM f) fun m s n => m.length = l.length ∧ J m s n := by
  rw [mapM_as_fold]
  refine Runs.foldlM (fun i m s n => m.length = i ∧ J m s n) ⟨rfl, h0⟩ fun i h m s n k => ?_
  rw [← bind_pure_comp]
  exact (hs i h m s n k.1 k.2).bind fun b s n j => Runs.pure ⟨by simp [k.1], j⟩

/-! ## Nets and states as they go on -/
/-- n' keeps all of n, after at most k calls. -/
structure Grown (k : ℕ) (n n' : Net) : Prop where
  fixed : n'.terms = n.terms ∧ n'.parties = n.parties ∧ n'.run = n.run
  node : ∀ {w x}, n.node w = some x → n'.node w = some x
  shown : ∀ {w x}, n.shown w = some x → n'.shown w = some x
  early : ∀ {w x}, n.early w = some x → n'.early w = some x
  check : ∀ {w x}, n.check w = some x → n'.check w = some x
  calls : n.calls ≤ n'.calls ∧ n'.calls ≤ n.calls + k
  refused : n.refused → n'.refused
  seals : n'.guards = n.guards ∧ n'.sealing = n.sealing ∧ n.forced ⊆ n'.forced
theorem Grown.refl (n : Net) : Grown 0 n n := ⟨⟨rfl, rfl, rfl⟩, id, id, id, id, ⟨le_rfl, le_rfl⟩, id, rfl, rfl, .refl _⟩
theorem Grown.trans {j k} (a : Grown j n n') (b : Grown k n' n'') : Grown (j + k) n n'' :=
  ⟨⟨b.1.1.trans a.1.1, b.1.2.1.trans a.1.2.1, b.1.2.2.trans a.1.2.2⟩, b.2 ∘ a.2, b.3 ∘ a.3, b.4 ∘ a.4, b.5 ∘ a.5, by
    have := a.calls; have := b.calls; omega, b.7 ∘ a.7, b.8.1.trans a.8.1, b.8.2.1.trans a.8.2.1, List.Subset.trans a.8.2.2 b.8.2.2⟩
theorem Grown.mono {j k} (a : Grown j n n') (h : j ≤ k) : Grown k n n' := ⟨a.1, a.2, a.3, a.4, a.5, by have := a.calls; omega, a.7, a.8⟩
theorem grown_tick (n : Net) : Grown 1 n n.tick := ⟨⟨rfl, rfl, rfl⟩, id, id, id, id, by simp [Net.tick], id, rfl, rfl, .refl _⟩
theorem forced_mono {p : Prop} [Decidable p] {u : Public × ℕ} {l} : l ⊆ if p then u :: l else l := by split <;> simp
theorem keep_update {ι δ : Type} [DecidableEq ι] {f : ι → Option δ} {i j : ι} {x y : δ} (h : f i = none) (e : f j = some y) :
    update f i (some x) j = some y := by
  have : j ≠ i := by rintro rfl; simp [h] at e
  simpa [this] using e
theorem grown_adds {r w x} (h : (n.sends r).Adds w x n') : Grown 1 n n' ∧ n'.last = max n.last r ∧ n'.node w = some x := by
  refine ⟨?_, by rw [h.2]; rfl, h.node⟩
  obtain ⟨h0, rfl⟩ := h
  exact ⟨⟨rfl, rfl, rfl⟩, fun e => keep_update h0 e, id, id, id, by simp [Net.tick, Net.sends], id, rfl, rfl, .refl _⟩
theorem grown_shows {r p y} (h : (n.sends r).Shows p y n') : Grown 1 n n' ∧ n'.last = max n.last r ∧ n'.shown p = some y := by
  refine ⟨?_, by rw [h.2]; rfl, h.shown⟩
  obtain ⟨h0, rfl⟩ := h
  exact ⟨⟨rfl, rfl, rfl⟩, id, fun e => keep_update h0 e, id, id, by simp [Net.tick, Net.sends], id, rfl, rfl, forced_mono⟩
theorem Grown.short {k w c r r'} (a : Grown k n n') (h : Short n w c r) (hr : r ≤ r') : Short n' w c r' := by
  obtain ⟨x, e, h1, h2, h3⟩ := h; exact ⟨x, a.node e, h1, h2, h3.trans hr⟩
theorem Grown.stands {k w g c r r'} (a : Grown k n n') (h : Stands n w g c r) (hr : r ≤ r') : Stands n' w g c r' := by
  obtain ⟨x, e, h1, h2, h3, h4⟩ := h; exact ⟨x, a.shown e, h1, h2, h3, h4.trans hr⟩
theorem Script.Laid.grown {k p y part x r e d e' d'} (h : Laid n p y part x r e d) (a : Grown k n n') (he : e ≤ e') (hd : d ≤ d') :
    Laid n' p y part x r e' d' := by
  refine ⟨⟨by have := h.small.1; nlinarith, h.small.2⟩, h.empty, fun hr => ⟨(h.fetch hr).1, fun i z m => ?_⟩,
    fun hr hf => ⟨(h.fetched hr hf).1, fun i w m => a.short ((h.fetched hr hf).2 i w m) (by omega)⟩,
    fun hr hf => ⟨(h.early hr hf).1, fun i v m z m' => ?_⟩,
    fun hr => ⟨(h.shift hr).1, fun i u m => a.stands ((h.shift hr).2 i u m) (by omega)⟩, fun hr => ?_⟩
  · obtain ⟨u, v, h1, h2, h3⟩ := (h.fetch hr).2 i z m
    exact ⟨u, v, a.short h1 he, a.short h2 he, h3⟩
  · obtain ⟨j, h1, h2⟩ := (h.early hr hf).2 i v m z m'
    exact ⟨j, by omega, a.early h2⟩
  · obtain ⟨u, h1, h2⟩ := h.mark hr
    exact ⟨u, h1, a.stands h2 (by omega)⟩
theorem Script.Laid.past {p y part x r r' e d} (h : Laid n p y part x r e d) (hr : 3 ≤ r) (hr' : 4 ≤ r') : Laid n p y part x r' e d :=
  ⟨h.small, by omega, fun _ => h.fetch (by omega), by omega, fun _ => h.early (by omega), by omega, by omega⟩

/-- What no step after the challenge changes. -/
structure Akin (s s' : Script) : Prop where
  fixed : s'.p = s.p ∧ s'.limits = s.limits ∧ s'.online = s.online ∧ s'.mu = s.mu ∧ s'.gates = s.gates ∧ s'.done = s.done
  len : s'.tries.length = s.tries.length
  tries : ∀ a : ℕ, s'.tries[a]!.facts = s.tries[a]!.facts ∧ s'.tries[a]!.top = s.tries[a]!.top ∧ s'.tries[a]!.w1 = s.tries[a]!.w1 ∧
    s'.tries[a]!.cTilde = s.tries[a]!.cTilde ∧ s'.tries[a]!.c = s.tries[a]!.c
/-- What the steps on the places of parts leave as it is. -/
structure Frame (s s' : Script) : Prop extends Akin s s' where
  alive : ∀ a : ℕ, s'.tries[a]!.alive = s.tries[a]!.alive
  rest : s'.check = s.check ∧ s'.stage = s.stage ∧ s'.current = s.current ∧ s'.begun = s.begun ∧ s'.pieces = s.pieces ∧ s'.v = s.v ∧
    s'.shifts = s.shifts ∧ s'.count = s.count ∧ s'.spend = s.spend ∧ s'.spendGate = s.spendGate
  wants : s.wants ≠ [] → s'.wants ≠ []
theorem Akin.refl (s : Script) : Akin s s := ⟨by simp, rfl, by simp⟩
theorem Akin.trans (a : Akin s s') (b : Akin s' s'') : Akin s s'' :=
  ⟨by have := a.1; have := b.1; simp_all, b.2.trans a.2, fun i => by have := a.3 i; have := b.3 i; simp_all⟩
theorem Frame.refl (s : Script) : Frame s s := ⟨.refl s, by simp, by simp, id⟩
theorem Frame.trans (a : Frame s s') (b : Frame s' s'') : Frame s s'' :=
  ⟨a.1.trans b.1, fun i => (b.2 i).trans (a.2 i), by have := a.3; have := b.3; simp_all, b.4 ∘ a.4⟩
theorem Frame.living (a : Frame s s') (k : ℕ) : s'.living k = s.living k := by simp only [Script.living, a.len, a.alive]
theorem Akin.single (a : Akin s s') : s'.single ↔ s.single := by simp only [Script.single, a.len]
theorem Akin.facts (a : Akin s s') : s'.tries.map (·.facts) = s.tries.map (·.facts) := by
  refine List.ext_getElem (by simp [a.len]) fun i h h' => ?_
  have := (a.tries i).1
  simp only [List.length_map] at h h'
  simpa [h, h'] using this

/-- What holds at each point of a round, where done is the round whose reply was taken last. -/
structure Basis (s : Script) (n : Net) : Prop where
  valid : s.p.Valid ∧ 0 < card s.online ∧ s.done ≤ 256
  sizes : 0 < s.tries.length ∧ s.tries.length ≤ 16 ∧ 0 < s.gates ∧ s.gates ≤ 16 ∧ s.begun ≤ s.gates ∧ s.current < s.tries.length
  spend : (s.spendGate → 0 < s.begun) ∧ ∀ a ∈ s.spend, a < s.tries.length
  net : (n.run ∧ n.guards = if s.p.Sealed then some (s.online, false) else none) ∧ n.terms.slots.val = s.p.slots ∧ n.last ≤ s.done + 1 ∧ ∀ c ∈ s.check, ∃ v ∈ n.check c, v ≤ s.done + 65
  wants : s.wants.length ≤ n.calls ∧ ∀ w ∈ s.wants, n.node w.1 = some ⟨w.2.ring, w.2.count s, s.done, .given, .free, 0#u32, false⟩
  tries : ∀ a < s.tries.length, s.tries[a]!.facts.Fits s.p ∧ s.tries[a]!.parts.length = 3 ∧ Residues 16 1536 s.tries[a]!.w1 ∧
    s.tries[a]!.cTilde.length = 64
/-- The steps, the round of the vectors and that of the replies, for each attempt and part. -/
abbrev Marks := ℕ → ℕ → Option (ℕ × ℕ × ℕ)
def Marks.set (R : Marks) (a part : ℕ) (z : Option (ℕ × ℕ × ℕ)) : Marks := fun b q => if b = a ∧ q = part then z else R b q
/-- After the challenge, in a round that ends in the stage st, with the parts as far as R says. -/
structure Inv (s : Script) (n : Net) (st : Stage) (R : Marks) : Prop extends Basis s n where
  ball : ∀ a < s.tries.length, Ball s.tries[a]!.c
  fair : ∀ w ∈ s.wants, w.2.Fair { s with stage := st }
  laid : ∀ a < s.tries.length, s.tries[a]!.alive → ∀ part < 3, ∀ z ∈ R a part,
    Laid n s.p s.tries[a]!.facts part s.tries[a]!.parts[part]! z.1 z.2.1 z.2.2
/-- The state after a step on places. -/
def After (k : ℕ) (s : Script) (n : Net) (st : Stage) (R : Marks) (s' : Script) (n' : Net) : Prop :=
  Inv s' n' st R ∧ Frame s s' ∧ Grown k n n'
variable {st : Stage} {R R' : Marks}
theorem After.trans {j k} (a : After j s n st R s' n') (b : After k s' n' st R' s'' n'') : After (j + k) s n st R' s'' n'' :=
  ⟨b.1, a.2.1.trans b.2.1, a.2.2.trans b.2.2⟩
theorem After.mono {j k} (a : After j s n st R s' n') (h : j ≤ k) : After k s n st R s' n' := ⟨a.1, a.2.1, a.2.2.mono h⟩
theorem Inv.after (h : Inv s n st R) : After 0 s n st R s n := ⟨h, .refl s, .refl n⟩
theorem Basis.grown {k q} (h : Basis s n) (a : Grown k n n') (hl : n'.last ≤ s.done + 1) : Basis { s with program := q } n' :=
  ⟨h.valid, h.sizes, h.spend, ⟨⟨a.fixed.2.2 ▸ h.net.1.1, a.seals.1.trans h.net.1.2⟩, a.fixed.1 ▸ h.net.2.1, hl, fun c m => by
    obtain ⟨v, e, hv⟩ := h.net.2.2.2 c m; exact ⟨v, a.check e, hv⟩⟩,
    ⟨h.wants.1.trans a.calls.1, fun w m => a.node (h.wants.2 w m)⟩, h.tries⟩
theorem Inv.grown {k q} (h : Inv s n st R) (a : Grown k n n') (hl : n'.last ≤ s.done + 1) :
    After k s n st R { s with program := q } n' :=
  ⟨⟨h.toBasis.grown a hl, h.ball, h.fair, fun b hb hl part hp z m => (h.laid b hb hl part hp z m).grown a le_rfl le_rfl⟩,
    ⟨⟨by simp, rfl, by simp⟩, by simp, by simp, id⟩, a⟩
theorem Inv.weaken (h : Inv s n st R) (k : ∀ a < s.tries.length, s.tries[a]!.alive → ∀ part < 3, ∀ z ∈ R' a part, z ∈ R a part ∨
    Laid n s.p s.tries[a]!.facts part s.tries[a]!.parts[part]! z.1 z.2.1 z.2.2) : Inv s n st R' :=
  ⟨h.toBasis, h.ball, h.fair, fun a ha hl part hp z m => (k a ha hl part hp z m).elim (h.laid a ha hl part hp z) id⟩
theorem Inv.put (h : Inv s n st R) {a part z} (k : ∀ y ∈ z, Laid n s.p s.tries[a]!.facts part s.tries[a]!.parts[part]! y.1 y.2.1 y.2.2) :
    Inv s n st (R.set a part z) := h.weaken fun b _ _ q _ y m => by
  unfold Marks.set at m; split at m
  · obtain ⟨rfl, rfl⟩ := ‹_ ∧ _›; exact .inr (k y m)
  · exact .inl m
theorem Inv.drop (h : Inv s n st R) (a part : ℕ) : Inv s n st (R.set a part none) := h.put (by simp)
theorem Marks.set_set (R : Marks) (a part z z') : (R.set a part z).set a part z' = R.set a part z' := by
  funext b q; simp only [Marks.set]; split <;> simp_all
theorem room_of {c : ℕ} (h : c + 1 < 2 ^ 16) : c + 1 < 2 ^ 16 := h
theorem Basis.slots (h : Basis s n) : 1 ≤ s.p.slots ∧ s.p.slots ≤ 11 := ⟨h.valid.1.slots.1, h.valid.1.slots.2.2⟩

/-- A call that adds nothing that a caller sees. -/
theorem Inv.tick {x : Build.Makes Unit} {k} (h : Inv s n st R) (hc : n.calls + 1 < 2 ^ 16) (law : E.Makes n k x fun _ n' => n' = n.tick)
    (hk : k ≤ 64 := by omega) :
    Runs E s n (Script.on x) fun _ s' n' => After 1 s n st R s' n' ∧ s'.tries = s.tries :=
  (Runs.on law (room_of hc)).mono (by rintro _ _ _ ⟨⟨q, rfl⟩, rfl⟩; exact ⟨h.grown (grown_tick n) h.net.2.2.1, rfl⟩)
theorem Basis.tick {x : Build.Makes Unit} {k} (h : Basis s n) (hc : n.calls + 1 < 2 ^ 16) (law : E.Makes n k x fun _ n' => n' = n.tick)
    (hk : k ≤ 64 := by omega) :
    Runs E s n (Script.on x) fun _ s' n' => (∃ q, s' = { s with program := q }) ∧ Basis s' n' ∧ Grown 1 n n' :=
  (Runs.on law (room_of hc)).mono (by rintro _ _ _ ⟨⟨q, rfl⟩, rfl⟩; exact ⟨⟨q, rfl⟩, h.grown (grown_tick n) h.net.2.2.1, grown_tick n⟩)

/-- want, on the core alone. -/
theorem Basis.want (B : Begins E) (h : Basis s n) (hc : n.calls + 1 < 2 ^ 16) {ring c what} (e : what.ring = ring ∧ what.count s = c) (hn : c < lanes) :
    Runs E s n (want ring c what) fun w s' n' => (∃ q, s' = { s with program := q, wants := s.wants ++ [(w, what)] }) ∧ Basis s' n' ∧
      Grown 1 n n' ∧ n'.node w = some ⟨ring, c, s.done, .given, .free, 0#u32, false⟩ := by
  unfold Script.want
  have hd := h.valid.2.2
  refine Runs.get ((Runs.on (B.given n ring c s.done hn (by unfold late; omega) (by
    rw [← e.1]; cases what <;> simp [Want.ring])) (room_of hc)).bind ?_)
  rintro w _ n' ⟨⟨q, rfl⟩, k⟩
  obtain ⟨g, hl, hw⟩ := grown_adds (r := 0) (by rwa [Net.sends_zero])
  have k := h.grown (q := q) g (by have := h.net.2.2.1; omega)
  have c1 : n'.calls = n.calls + 1 := by rw [‹n.Adds w _ n'›.2]; rfl
  refine Runs.get (Runs.need (by have := h.wants.1; show s.wants.length < lanes; unfold lanes; omega) (Runs.bind (P := fun _ t m => t =
    { s with program := q, wants := s.wants ++ [(w, what)] } ∧ m = n') (Runs.modify rfl ⟨rfl, rfl⟩) ?_))
  rintro _ _ _ ⟨rfl, rfl⟩
  refine Runs.pure ⟨⟨q, rfl⟩, ⟨k.valid, k.sizes, k.spend, k.net, ⟨by have := h.wants.1; simp; omega, fun x m => ?_⟩, k.tries⟩, g, hw⟩
  rcases List.mem_append.1 m with m | m
  · exact k.wants.2 x m
  · rw [List.mem_singleton.1 m]; exact e.1 ▸ e.2 ▸ hw
theorem Inv.want (B : Begins E) (h : Inv s n st R) (hc : n.calls + 1 < 2 ^ 16) {ring c what} (e : what.ring = ring ∧ what.count s = c)
    (hn : c < lanes) (hf : what.Fair { s with stage := st }) : Runs E s n (want ring c what) fun w s' n' => After 1 s n st R s' n' ∧
      s'.tries = s.tries ∧ n'.node w = some ⟨ring, c, s.done, .given, .free, 0#u32, false⟩ ∧ s'.wants ≠ [] :=
  (h.toBasis.want B hc e hn).mono (by
    rintro w _ n' ⟨⟨q, rfl⟩, k, g, hw⟩
    refine ⟨⟨⟨k, h.ball, fun x m => ?_, fun b hb hl part hp z m => (h.laid b hb hl part hp z m).grown g le_rfl le_rfl⟩,
      ⟨⟨by simp, rfl, by simp⟩, by simp, by simp, by simp⟩, g⟩, rfl, hw, by simp⟩
    rcases List.mem_append.1 m with m | m
    · exact h.fair x m
    · rw [List.mem_singleton.1 m]; exact hf)

theorem get_after_set {δ : Type} [Inhabited δ] {l : List δ} {a : ℕ} (h : a < l.length) (x : δ) (b : ℕ) : (l.set a x)[b]! = if b = a then x else l[b]! := by
  by_cases e : b = a
  · subst e; simp [h]
  · simp [e, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
/-- A want stays fair while the challenge, the sizes and the count stay. -/
theorem Want.Fair.keep {w : Want} (h : w.Fair s) (a : Akin s s') (e : s'.stage = s.stage ∧ s.begun ≤ s'.begun ∧ s'.count = s.count)
    (c : s'.current = s.current ∨ s.stage ≠ .low ∧ s.stage ≠ .release)
    (v : ∀ b part : ℕ, Residues 1021 (partShape part).slots s.tries[b]!.parts[part]!.v →
      Residues 1021 (partShape part).slots s'.tries[b]!.parts[part]!.v) : w.Fair s' := by
  have l := a.len
  have p := a.fixed.1
  cases w <;> simp only [Want.Fair, l, p, e.1, e.2.2, (a.tries _).2.2.1, (a.tries _).2.2.2.2] at h ⊢
  all_goals first | exact h | skip
  · exact ⟨h.1, h.2.1, h.2.2.1, v _ _ h.2.2.2⟩
  · exact ⟨h.1, by omega, c.elim (· ▸ h.2.2.1) fun k => absurd h.1 k.1, h.2.2.2⟩
  · exact ⟨by omega, h.2⟩
  · exact ⟨h.1, c.elim (· ▸ h.2.1) fun k => absurd h.1 k.2, h.2.2⟩
theorem Want.count_keep (w : Want) (a : Akin s s') : w.count s' = w.count s := by
  cases w <;> simp only [Want.count, a.fixed.1, (a.tries _).1]
/-- A change of one attempt that keeps what all know of it. -/
theorem Inv.setTry (h : Inv s n st R) {a} {t : Try} (ha : a < s.tries.length)
    (e : t.facts = s.tries[a]!.facts ∧ t.top = s.tries[a]!.top ∧ t.w1 = s.tries[a]!.w1 ∧ t.cTilde = s.tries[a]!.cTilde ∧ t.c = s.tries[a]!.c)
    (hp : t.parts.length = 3) (v : ∀ part : ℕ, Residues 1021 (partShape part).slots s.tries[a]!.parts[part]!.v →
      Residues 1021 (partShape part).slots t.parts[part]!.v)
    (k : t.alive → ∀ part < 3, ∀ z ∈ R a part, Laid n s.p t.facts part t.parts[part]! z.1 z.2.1 z.2.2) :
    Inv { s with tries := s.tries.set a t } n st R ∧ Akin s { s with tries := s.tries.set a t } := by
  have al : Akin s { s with tries := s.tries.set a t } := ⟨by simp, by simp, fun b => by
    simp only [get_after_set ha]; split <;> simp_all⟩
  refine ⟨⟨⟨h.valid, by simpa using h.sizes, by simpa using h.spend, h.net,
    ⟨h.wants.1, fun w m => by rw [w.2.count_keep al]; exact h.wants.2 w m⟩, fun b hb => ?_⟩, fun b hb => ?_, fun w m => ?_, fun b hb => ?_⟩, al⟩
  · have := h.tries b (by simpa using hb)
    simp only [get_after_set ha]; split <;> simp_all
  · rw [(al.tries b).2.2.2.2]; exact h.ball b (by simpa using hb)
  · refine (h.fair w m).keep ⟨al.1, al.2, al.3⟩ ⟨rfl, le_rfl, rfl⟩ (.inl rfl) fun b part => ?_
    simp only [get_after_set ha]; split
    · subst b; exact v part
    · exact id
  · simp only [get_after_set ha]; split
    · subst b; exact k
    · exact h.laid b (by simpa using hb)
/-- edit on a part that R leaves free. -/
theorem Inv.edit (h : Inv s n st R) {a part f} (ha : a < s.tries.length) (hp : part < 3) (hR : R a part = none)
    (small : let x := f s.tries[a]!.parts[part]!; x.fetch.length ≤ 32 ∧ x.fetched.length < 2 ^ 16 ∧ x.early.length ≤ 32 ∧ x.shift.length ≤ 32)
    (v : (f s.tries[a]!.parts[part]!).v = s.tries[a]!.parts[part]!.v ∨ Residues 1021 (partShape part).slots (f s.tries[a]!.parts[part]!).v) :
    Runs E s n (edit a part f) fun _ s' n' => n' = n ∧ After 0 s n st R s' n ∧ s'.tries[a]!.parts[part]! = f s.tries[a]!.parts[part]! := by
  have l := (h.tries a ha).2.1
  have hp' : part < s.tries[a]!.parts.length := l ▸ hp
  unfold Script.edit
  refine Runs.attempt ha (Runs.places ha hp' (Runs.need (by unfold lanes; omega) (Runs.modify rfl ?_)))
  obtain ⟨i, al⟩ := h.setTry (t := { s.tries[a]! with parts := s.tries[a]!.parts.set part (f s.tries[a]!.parts[part]!) }) ha
    (by simp) (by simpa using l) (fun q => by
      simp only [get_after_set hp']; split
      · subst q; exact fun k => v.elim (· ▸ k) id
      · exact id) (fun hl q hq z m => by
      simp only [get_after_set hp']; split
      · subst q; simp [hR] at m
      · exact h.laid a ha hl q hq z m)
  refine ⟨rfl, ⟨i, ⟨al, fun b => ?_, by simp, id⟩, .refl n⟩, by simp only [get_after_set ha, get_after_set hp', if_true]⟩
  simp only [get_after_set ha]; split <;> simp_all

end Refine.Yedoma.Sign
