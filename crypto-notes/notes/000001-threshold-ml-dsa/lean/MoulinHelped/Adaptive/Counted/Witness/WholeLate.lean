import MoulinHelped.Adaptive.Counted.Witness.Late
/-! # The state after the commit point stays within the bounds -/
noncomputable section
open MoulinMajority
namespace MoulinHelped.Adaptive.Counted.Witness
open Classical Finset Function Shared.Games Moulin.Proof Common Cost
open Cost.Data (code)
open Moulin.Proof.Box (X)
open Front
open MoulinHelped.Adaptive.Witness (leaves_bind leaves_map leaves_any leaves_mono real)
variable {G : Setup} {t : Task G} {N N' B : ℕ} {s : State G}

structure LateRun (N B : ℕ) (a : OnlineRun G) : Prop where
  participants : (participants a.transcript.task).length ≤ 256
  tries : a.transcript.task.attempts ≤ 32
  past : ∀ r ∈ a.transcript.past, Written r
  own : Outs a.own.2
  step : ∀ y ∈ a.log.head?, Stepped y.1.step
  wait : ∀ k ∈ a.wait, ∀ r l, FinePost a.transcript.task N B (fun _ => True) (k r l)
structure Late (N B : ℕ) (s : State G) : Prop where
  runs : ∀ a ∈ s.runs, LateRun N B a
  tags : ∀ τ ∈ s.tags, Front.Tagged τ
  stored : ∀ y ∈ s.stored, Short y.2.2 ∧ y.2.1.runNo < N ∧ y.2.1.keyNo < N
  sessions : ∀ e ∈ s.sessions, (code e.2.2.1).size ≤ B
  waits : ∀ y ∈ s.fast.waits, ∀ r l, Fast B (y.2 r l) fun _ => True
  marks : ∀ y ∈ s.fast.marks, Told y.1.2 ∧ Short y.2
theorem fine_more (h : N ≤ N') {β : Type} {P : β → Prop} : ∀ {p : PostCommit G β}, FinePost t N B P p → FinePost t N' B P p
  | .done _, u => u
  | .fail, _ => trivial
  | .send _ _, u => ⟨u.1, u.2.1, fun r l => fine_more h (u.2.2 r l)⟩
  | .ask x _, u => ⟨by cases x <;> first | exact u.1 | exact ⟨u.1.1, u.1.2.1.trans_le h, u.1.2.2.trans_le h⟩, fun y hy => fine_more h (u.2 y hy)⟩
theorem Late.more (u : Late N B s) (h : N ≤ N') : Late N' B s :=
  ⟨fun a m => { u.runs a m with wait := fun k e r l => fine_more h ((u.runs a m).wait k e r l) }, u.tags,
    fun y m => ⟨(u.stored y m).1, (u.stored y m).2.1.trans_le h, (u.stored y m).2.2.trans_le h⟩, u.sessions, u.waits, u.marks⟩
theorem Late.set (u : Late N B s) (c) {a : OnlineRun G} (h : LateRun N B a) : Late N B { s with runs := s.runs.set c a } :=
  { u with runs := fun b m => (List.mem_or_eq_of_mem_set m).elim (u.runs b) (· ▸ h) }
theorem Late.add (u : Late N B s) {a : OnlineRun G} (h : LateRun N B a) : Late N B { s with runs := s.runs ++ [a] } :=
  { u with runs := fun b m => (List.mem_append.1 m).elim (u.runs b) fun e => List.mem_singleton.1 e ▸ h }
theorem tags_send {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {f b k} {tags : List (Tag G)} (h : ∀ τ ∈ tags, Front.Tagged τ)
    (hp : ∀ r ∈ a.transcript.past, Written r) (hb : Said a.transcript.task (.sent b)) : ∀ τ ∈ (a.send f b k tags).2, Front.Tagged τ := fun τ m => by
  simp only [Run.send] at m
  split_ifs at m
  exacts [(List.mem_cons.1 m).elim (· ▸ ⟨hp, fun j => (hb.2.2.1 j).1, hb.2.2.2.1⟩) (h τ), h τ m]
theorem Outs.add {o o' : OutputShares} (h : Outs o) (h' : Outs o') : Outs (o + o') := fun x =>
  ⟨(h x).1.add (h' x).1, fun u => by rw [Pi.add_apply, (h x).2 u, (h' x).2 u, add_zero]⟩
theorem Outs.update {o : OutputShares} (h : Outs o) {x : Output} {v : Vals} (hv : Short v) (hx : x ∈ outputs := by simp [outputs]) : Outs (update o x v) := fun y => by
  by_cases e : y = x
  · subst e; rw [update_self]; exact ⟨hv, fun u => absurd hx u⟩
  · rw [update_of_ne e]; exact h y
theorem outs_zero : Outs 0 := fun _ => ⟨past_zero, fun _ => rfl⟩
theorem signers_le (hs : (participants t).length ≤ 256) : #t.signers ≤ 256 := by
  have : t.signers ⊆ t.parties := by cases t <;> first | exact filter_subset .. | exact empty_subset _
  rw [participants, List.length_append, length_sort] at hs
  exact (card_le_card this).trans (by omega)
theorem LateRun.ready {a : OnlineRun G} (v : LateRun N B a) (b) : LateRun N B (a.ready b) := { v with
  own := by
    have := v.tries; have := Nat.mul_le_mul (show 8 + 8 * #a.transcript.task.signers ≤ 2056 by have := signers_le v.participants; omega) this
    cases b
    exacts [v.own, v.own.update (past_cut _ (by dsimp only; omega) (by dsimp only; omega))] }
theorem late_serve {a : OnlineRun G} {x : Ask} (hx : Asks N B x) (u : Late N B s) :
    Leaves (fun r => Served x r.1 ∧ Late N B r.2 ∧ r.2.runs = s.runs) (s.serve a x) := by
  cases x with
  | store key sh => exact ⟨trivial, { u with stored := fun y hy => (List.mem_cons.1 hy).elim (· ▸ ⟨hx.1 _, hx.2⟩) (u.stored y) }, rfl⟩
  | report key => exact ⟨trivial, { u with }, rfl⟩
  | spend key A m =>
    exact leaves_map (fun _ _ => ⟨trivial, { u with sessions := fun y hy => (List.mem_cons.1 hy).elim (· ▸ hx) (u.sessions y) }, rfl⟩) (leaves_any _)
  | offsets => exact leaves_map (fun _ _ => ⟨fun τ hτ => dif_neg (not_lt.2 hτ), u, rfl⟩) (leaves_any _)
  | _ => exact leaves_map (fun _ _ => ⟨trivial, u, rfl⟩) (leaves_any _)

theorem late_settle [Bad] (c : ℕ) (p : PostCommit G (Option ReadyBatch)) (hp : FinePost t N B (fun _ => True) p) (u : Late N B s)
    (ht : ∀ a ∈ s.runs[c]?, a.transcript.task = t) :
    Leaves (fun r => Said t r.1 ∧ Late N B r.2 ∧ r.2.runs.length = s.runs.length) (State.settle realHooks c p s) := by
  induction p generalizing s with
  | done b =>
    refine ⟨?_, { u with runs := fun a ha => ?_ }, List.length_modify ..⟩
    · cases ha : s.runs[c]? with
      | none => trivial
      | some a =>
        have v := u.runs a (List.mem_of_getElem? ha)
        simp only [Option.elim_some, OnlineRun.deposit]
        split_ifs
        exacts [said_plain (ht a ha ▸ v.participants) ((v.ready b).own _).1 past_zero past_zero fun _ _ => rfl, trivial]
    obtain ⟨i, hi⟩ := List.getElem?_of_mem ha
    rw [List.getElem?_modify] at hi
    obtain ⟨a', hb, e⟩ := Option.map_eq_some_iff.1 hi
    have := u.runs a' (List.mem_of_getElem? hb)
    split at e
    exacts [e ▸ this.ready b, e ▸ this]
  | fail => exact ⟨trivial, u, rfl⟩
  | send f k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => exact ⟨trivial, u, rfl⟩
    | some a =>
      have v := u.runs a (List.mem_of_getElem? ha)
      obtain rfl := ht a ha
      have w := hp.1 _ v.own
      simp only [Option.elim_some, realHooks, pure_bind, ha, Option.getD_some]
      exact ⟨w, { u.set c (a := (a.send f _ k s.tags).1) { v with step := fun _ e => Option.some.inj e ▸ hp.2.1, wait := fun _ e => Option.some.inj e ▸ hp.2.2 } with
        tags := tags_send (k := k) u.tags v.past w }, List.length_set⟩
  | ask x k ih =>
    simp only [State.settle]
    cases ha : s.runs[c]? with
    | none => exact ⟨trivial, u, rfl⟩
    | some a =>
      exact leaves_bind (fun r h => h.2.2 ▸ ih _ (hp.2 _ h.1) h.2.1 (h.2.2 ▸ ht)) (late_serve hp.1 u)
/-- A new run with the steps p. -/
theorem late_new [Bad] {p : PostCommit G (Option ReadyBatch)} {j d o} (hp : FinePost d.task N B (fun _ => True) p) (u : Late N B s)
    (hs : (participants d.task).length ≤ 256) (hK : d.task.attempts ≤ 32) (hd : ∀ r ∈ d.past, Written r) (ho : Outs o.2) {c} (hc : c = s.runs.length) :
    Leaves (fun r => Said d.task r.1 ∧ Late N B r.2 ∧ r.2.runs.length = s.runs.length + 1)
      (State.settle realHooks c p { s with runs := s.runs ++ [⟨j, d, o, [], none, none⟩] }) :=
  leaves_mono (fun _ h => ⟨h.1, h.2.1, h.2.2.trans List.length_append⟩)
    (late_settle _ _ hp (u.add ⟨hs, hK, hd, ho, nofun, nofun⟩) fun a e => by simp only [hc, List.getElem?_concat_length] at e; exact Option.some.inj e ▸ rfl)

theorem Late.share (u : Late N B s) (t : Task G) (j) : Short ((s.share t j).getD 0) := by
  have (key : KeyInfo) : Short (((s.stored.find? fun y => y.1 = j ∧ y.2.1 = key).map (·.2.2)).getD 0) := by
    cases e : s.stored.find? fun y => y.1 = j ∧ y.2.1 = key
    exacts [past_zero, (u.stored _ (List.mem_of_find?_eq_some e)).1]
  cases t <;> simp only [State.share] <;> first | exact past_zero | (split_ifs; exacts [this _, past_zero])
/-- The results of p from the state s. -/
def On {β : Type} (s : State G) (p : StateT (State G) X β) (P : β → State G → Prop) : Prop := Leaves (fun r => P r.1 r.2) (p s)
theorem late_enter [Bad] (e : Entry G) (u : Late N B s) (hs : (participants e.transcript.task).length ≤ 256) (hK : e.transcript.task.attempts ≤ 32)
    (hd : ∀ r ∈ e.transcript.past, Written r) (ho : Outs e.out) (h : e.runNo < N) (h' : e.keyNo < N) (hk : ∀ S key ρ, e.transcript.task = .reshare S key ρ → key.keyNo < N) :
    On s ((real (G := G)).enter e) fun y s' => Said e.transcript.task y ∧ Late N B s' ∧ s'.runs.length = s.runs.length + 1 := by
  simp only [On, mode, State.enter]
  split
  · refine leaves_bind (P := fun y : OutputShares × _ => Outs y.1 ∧ FinePost e.transcript.task N B (fun _ => True) y.2) (fun y v => late_new v.2 u hs hK hd v.1 rfl)
      (leaves_map (P := Short) (fun w hw => ⟨ho.add (outs_zero.update (x := .wideMask) hw), (fine_keygenFinish hs _ _ h h').map fun _ _ => trivial⟩)
        (leaves_map (fun v _ k hk => ?_) (leaves_any _)))
    simp only [past_nth v (by norm_num) k hk, Int.cast_zero]
  · exact late_new ((fine_openMaskedKey hs ..).map fun _ _ => trivial) u hs hK hd (ho.update (x := .key) (past_cut _ (by norm_num) (by norm_num))) rfl
  · refine late_new ((fine_resharing hs _ _ h (hk _ _ _ ‹_›)).map fun _ _ => trivial) u hs hK hd (fun x => ?_) rfl
    dsimp only
    split <;> first | exact outs_zero _ | refine ⟨?_, by simp [outputs]⟩
    exacts [u.share _ _, past_cut _ (by norm_num) (by norm_num), past_cut _ (by norm_num) (by norm_num), (ho _).1.skip _, (ho _).1]
theorem take_fine {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} [Bad] {tags apart r p y} (h : a.take tags apart r p = some y) :
    (∀ x, y = .inl x → Said t x) ∧ ∀ q, y = .inr q → ∃ k ∈ a.wait, ∃ l, q = k r l := by
  simp only [Run.take, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨k, hk, _, -, rfl⟩ := h
  generalize Finset.min (α := Party G) _ = o
  split_ifs <;> cases o <;> exact ⟨fun _ e => by cases e <;> trivial, fun _ e => by cases e <;> exact ⟨k, hk, _, rfl⟩⟩
theorem late_next [Bad] (c) {r : Broadcast G} (p) (hr : Written r) (u : Late N B s) : Leaves (fun y => s.runs[c]?.elim (y.1 = .quiet)
    (fun a => Said a.transcript.task y.1) ∧ Late N B y.2 ∧ y.2.runs.length = s.runs.length) (State.answer realHooks (.next c r p) s) := by
  simp only [State.answer]
  cases ha : s.runs[c]? with
  | none => exact ⟨rfl, u, rfl⟩
  | some a =>
    have v := u.runs a (List.mem_of_getElem? ha)
    have w := u.set c (a := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ })
      { v with past := fun y m => (List.mem_cons.1 m).elim (· ▸ hr) (v.past y), wait := nofun }
    dsimp only
    split
    · rename_i y hy
      cases y with
      | inl y => exact ⟨(take_fine hy).1 _ rfl, w, List.length_set⟩
      | inr y =>
        obtain ⟨k, hk, l, rfl⟩ := (take_fine (t := a.transcript.task) hy).2 _ rfl
        refine leaves_mono (fun _ h => ⟨h.1, h.2.1, h.2.2.trans List.length_set⟩) (late_settle _ _ (v.wait k hk r l) w fun b e => ?_)
        rw [List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1] at e
        exact Option.some.inj e ▸ rfl
    · exact ⟨trivial, u, rfl⟩
theorem written_request {ts : List ℕ} (m : Bytes) (h : ts.length ≤ 32 ∧ ∀ τ ∈ ts, τ < 32) (b : Bool) : Written ({ request := (ts, m), fast := b } : Broadcast G) :=
  ⟨_, ⟨[], [], [], [], 0, [], 0, [], (ts, m), b, []⟩, ⟨Nat.zero_le _, Nat.zero_le _, ⟨Nat.zero_le _, nofun⟩, ⟨Nat.zero_le _, nofun⟩, ⟨Nat.zero_le _, nofun⟩,
    Nat.zero_le _, Nat.zero_le _, h, le_max_left _ _, le_max_right _ _⟩, rfl⟩
theorem late_open [Bad] (c) {ts : List ℕ} {m : Bytes} (h : ts.length ≤ 32 ∧ ∀ τ ∈ ts, τ < 32) (hm : (code m).size ≤ B) (u : Late N B s) :
    Leaves (fun y => s.runs[c]?.elim (y.1.1 = .quiet) (fun a => Said a.transcript.task y.1.1) ∧ Late N B y.2 ∧ y.2.runs.length ≤ s.runs.length + 1)
      (State.open realHooks c ts m s) := by
  simp only [State.open]
  cases ha : s.runs[c]? with
  | none => exact ⟨rfl, u, Nat.le_succ _⟩
  | some a =>
    have v := u.runs a (List.mem_of_getElem? ha)
    dsimp only
    split
    · split
      · refine leaves_map ?_ (late_new (d := ⟨a.transcript.task, { request := (ts, m) } :: a.transcript.past⟩)
          ((fine_signing v.participants _ _ h.1 h.2 hm).map fun _ _ => trivial) (u.set c (by exact { v with })) v.participants v.tries
          (fun y e => (List.mem_cons.1 e).elim (· ▸ written_request m h _) (v.past y)) v.own List.length_set.symm)
        exact fun _ h => ⟨h.1, h.2.1, by simpa using h.2.2.le⟩
      · exact ⟨trivial, u, Nat.le_succ _⟩
    · exact ⟨trivial, u, Nat.le_succ _⟩
end MoulinHelped.Adaptive.Counted.Witness
