import MoulinHelped.Proof.Approvals.CoreEarly
import MoulinHelped.Sealed.Party
/-! # Stored shares of the ideal game have their form, and lie in the committee of their key -/
noncomputable section
namespace Refine.MoulinHelpedSealed.Stores
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinHelped MoulinHelped.Linking.Mch MoulinHelped.Approvals MoulinHelped.Approvals.Core
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {β γ : Type} {j : Party G}

def Allowed (j : Party G) : Ask → Prop
  | .store key share => (∀ o, share o = cut (5912, 2608) (share o)) ∧ G.committee j = key.committee
  | _ => True
/-- The steps store cut shares of keys of the party's committee alone. -/
def Keeps (j : Party G) (fin : β → Prop) : PostCommit G β → Prop
  | .done a => fin a
  | .fail => True
  | .send _ k => ∀ r l, Keeps j fin (k r l)
  | .ask x k => Allowed j x ∧ ∀ y, Keeps j fin (k y)
theorem Keeps.bind {p : PostCommit G γ} {f : γ → PostCommit G β} {fin' : γ → Prop} {fin : β → Prop} (h : Keeps j fin' p)
    (h' : ∀ a, fin' a → Keeps j fin (f a)) : Keeps j fin (p >>= f) := by
  show Keeps j fin (p.bind f)
  induction p with
  | done a => exact h' a h
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (h r l)
  | ask x k ih => exact ⟨h.1, fun y => ih y (h.2 y)⟩
structure Safe (j : Party G) (p : PostCommit G β) : Prop where out : Keeps j (fun _ => True) p
theorem Safe.then {p : PostCommit G γ} {f : γ → PostCommit G β} (h : Safe j p) (h' : ∀ a, Safe j (f a)) : Safe j (p >>= f) :=
  ⟨Keeps.bind h.out fun a _ => (h' a).out⟩
theorem Safe.map {p : PostCommit G γ} (f : γ → β) (h : Safe j p) : Safe j (f <$> p) := ⟨Keeps.bind h.out fun _ _ => trivial⟩
theorem ends (a : β) : Safe j (pure a) := ⟨trivial⟩
theorem flight (m : Outgoing G OutputShares) : Safe j (exchange m) := ⟨fun _ _ => trivial⟩
theorem needs {p : Prop} {f : Unit → PostCommit G β} (h : p → ∀ a, Safe j (f a)) : Safe j (require p >>= f) := by
  unfold require; split_ifs with c; exacts [h c (), ⟨trivial⟩]
theorem fits (s : Finset (Party G)) (f : ℕ) (l) : Safe j (fitted s f l) := by unfold fitted; cases fit G.point s f l <;> exact ⟨trivial⟩
theorem lists (i : Party G) (s e : Finset (Party G)) (x : OutputShares → Vals) (st) : Safe j (listing i s e x st) := ⟨fun _ _ => trivial⟩
theorem opened (t : Task G) (i x st) : Safe j (openChecked t i x st) := (lists ..).then fun _ => (fits ..).then fun _ => ends _
theorem spread (t : Task G) (i n x y st) : Safe j (openBatched t i n x y st) :=
  (flight _).then fun _ => (fits ..).then fun _ => (lists ..).then fun _ => (fits ..).then fun _ => ends _
theorem asks (x : Ask) (h : Allowed j x := by trivial) : Safe j (MoulinHelped.ask (G := G) x) := ⟨⟨h, fun _ => trivial⟩⟩
theorem cut_cut (n : ℕ × ℕ) (v : Vals) : cut n v = cut n (cut n v) := by funext k; simp only [cut]; split_ifs <;> rfl
theorem stores (s : Finset (Party G)) {key : KeyInfo} (x : OutputShares → Vals) (h : G.committee j = key.committee) :
    Safe j (storing s key fun o => cut (5912, 2608) (x o)) :=
  (asks (.store _ _) ⟨fun _ => cut_cut .., h⟩).then fun _ => (flight _).then fun _ => asks (.report _)
theorem tested (t : Task G) (i of n x s more) : Safe j (tagTest t i of n x s more) := by
  have list (k y) : Safe j (do pure ((← fitted t.testers (t.degree true) (← listing i t.testers t.testers y (.tag k of x s))) 0) : PostCommit G Vals) :=
    (lists ..).then fun _ => (fits ..).then fun _ => ends _
  unfold tagTest
  exact (list ..).then fun _ => (list ..).then fun _ => (list ..).then fun _ => (list ..).then fun _ => by unfold require; split_ifs <;> exact ⟨trivial⟩
theorem keying {ρ sid no of} (h : G.committee j = ρ) : Safe j (keygenFinish (.keygen ρ) j sid no of) := by
  unfold keygenFinish
  exact (flight _).then fun _ => (opened ..).then fun _ => (asks (.matrix _)).then fun _ => (asks (.weights ..)).then fun _ =>
    (spread ..).then fun _ => needs fun _ _ => needs fun _ _ => (tested ..).then fun _ => stores _ _ h
theorem handing {S key ρ no} : Safe j (resharing (.reshare S key ρ) j key ρ no) := by
  unfold resharing
  exact (flight _).then fun _ => needs fun u _ => (tested ..).then fun _ => stores _ _ (mem_filter.1 u).2
theorem loading (t : Task G) (key word told) : Safe j (openMaskedKey t j key word told) :=
  (spread ..).then fun _ => (asks (.matrix _)).then fun _ => ends _
theorem signs (t : Task G) (i p ts m) : Safe j (signing t i p ts m) := by
  unfold signing
  exact (asks (.spend ..)).then fun _ => (flight _).then fun _ => (spread ..).then fun _ => (asks (.offsets ..)).then fun _ => needs fun _ _ =>
    (opened ..).then fun _ => (opened ..).then fun _ => needs fun _ _ => ⟨fun _ _ => trivial⟩
theorem sums (l n x st own holds) : Safe j (summed (G := G) l n x st own holds) := (flight _).map _
theorem quick (t : Task G) (i p ts m) : Safe j (fastSigning t i p ts m) := by
  unfold fastSigning
  exact (asks (.spend ..)).then fun _ => (sums ..).then fun _ => (asks (.offsets ..)).then fun _ => needs fun _ _ =>
    (sums ..).then fun _ => (sums ..).then fun _ => (sums ..).then fun _ => ⟨trivial⟩

variable (o : Oracles)
/-- What a stored share meets. -/
def Fine (y : Party G × KeyInfo × Vals) : Prop := y.2.2 = cut (5912, 2608) y.2.2 ∧ G.committee y.1 = y.2.1.committee
def Waits (a : OnlineRun G) : Prop := ∀ k ∈ a.wait, ∀ r l, Safe a.party (k r l)
def Late (s : State G) : Prop := (∀ a ∈ s.runs, Waits a) ∧ (∀ y ∈ s.stored, Fine y) ∧ ∀ x ∈ s.fast.waits, ∀ j r l, Safe j (x.2 r l)
theorem late_set {s : State G} (h : Late s) (c) {a : OnlineRun G} (u : Waits a) : ∀ b ∈ s.runs.set c a, Waits b :=
  fun b m => (List.mem_or_eq_of_mem_set m).elim (h.1 b) fun e => e ▸ u
theorem late_add {l : List (OnlineRun G)} (h : ∀ a ∈ l, Waits a) {a : OnlineRun G} (u : a.wait = none) : ∀ b ∈ l ++ [a], Waits b := fun b m => by
  rcases List.mem_append.1 m with m | m
  · exact h b m
  · rw [List.mem_singleton.1 m]; intro k v; rw [u] at v; cases v
theorem served {s : State G} {a : OnlineRun G} {x : Ask} (ok : Late s) (g : Allowed a.party x) :
    At o (fun r => r.2.runs = s.runs ∧ Late r.2) (s.serve a x) := by
  cases x with
  | store key share => exact at_pure ⟨rfl, ok.1, fun y m => (List.mem_cons.1 m).elim (fun e => e ▸ ⟨g.1 _, g.2⟩) (ok.2.1 y), ok.2.2⟩
  | report key => exact at_pure ⟨rfl, ok⟩
  | _ => exact at_map (at_any fun _ => ⟨rfl, ok⟩)
theorem fastSettle {c : ℕ} {x} {p : PostCommit G Unit} {s : State G} (ok : Late s) (g : ∀ j, Safe j p) :
    At o (fun r => Late r.2) (State.fastSettle realHooks c x p s) := by
  induction p generalizing s with
  | done x => exact at_pure ok
  | fail => exact at_pure ok
  | send m k ih =>
    rcases h : s.runs[c]? with _ | a
    · simp only [State.fastSettle, h, Option.elim]; exact at_pure ok
    simp only [State.fastSettle, h, Option.elim]
    have fin {s' : State G} (e : s'.runs = s.runs) (e' : s'.stored = s.stored) (e'' : s'.fast.waits = s.fast.waits) (v : Vals) : Late { s' with
        runs := s'.runs.set c { a with log := (m, { sum := v }) :: a.log }, fast.waits := (c, k) :: s'.fast.waits } :=
      ⟨e ▸ late_set ok c (ok.1 a (List.mem_of_getElem? h)), e' ▸ ok.2.1, fun y u => (List.mem_cons.1 u).elim
        (fun e j r l => e ▸ ⟨(g j).out r l⟩) fun u => ok.2.2 y (e'' ▸ u)⟩
    refine at_map (U := fun r : Response G × State G => Late r.2) ?_
    show At o _ (State.padded a m x s)
    unfold State.padded
    dsimp only
    split_ifs
    · exact at_bind (at_any (P := fun _ => True) fun _ => trivial) fun v _ => at_pure (fin rfl rfl rfl _)
    · exact at_pure (fin rfl rfl rfl _)
  | ask z k ih =>
    rcases h : s.runs[c]? with _ | a
    · simp only [State.fastSettle, h, Option.elim]; exact at_pure ok
    have e : State.fastSettle realHooks c x (.ask z k) s = s.serve a z >>= fun r => State.fastSettle realHooks c x (k r.1) r.2 := by
      simp only [State.fastSettle, h, Option.elim, realHooks, id]
    rw [e]
    exact at_bind (served o ok (g a.party).out.1) fun r u => ih r.1 u.2 fun j => ⟨(g j).out.2 r.1⟩
theorem settle {c : ℕ} {p : PostCommit G (Option ReadyBatch)} {s : State G} {a : OnlineRun G} (h : s.runs[c]? = some a) (ok : Late s)
    (g : Safe a.party p) : At o (fun r => Late r.2) (State.settle realHooks c p s) := by
  induction p generalizing s with
  | done x =>
    refine at_pure ⟨fun a' m => ?_, ok.2⟩
    rw [List.modify_eq_set_getElem? , h] at m
    exact late_set ok c (a := a.ready x) (ok.1 a (List.mem_of_getElem? h)) a' m
  | fail => exact at_pure ok
  | send m k ih =>
    have e : State.settle realHooks c (.send m k) s = pure (.sent (m.body a.own.2), { s with
        runs := s.runs.set c (a.send m (m.body a.own.2) k s.tags).1, tags := (a.send m (m.body a.own.2) k s.tags).2 }) := by
      simp only [State.settle, h, Option.elim, realHooks, pure_bind, Option.getD]
    rw [e]
    exact at_pure ⟨late_set ok c fun k' u r l => by cases u; exact ⟨g.out r l⟩, ok.2⟩
  | ask x k ih =>
    have e : State.settle realHooks c (.ask x k) s = s.serve a x >>= fun r => State.settle realHooks c (k r.1) r.2 := by
      simp only [State.settle, h, Option.elim, realHooks, id]
    rw [e]
    exact at_bind (served o ok g.out.1) fun r u => ih r.1 (u.1 ▸ h) u.2 ⟨g.out.2 r.1⟩
theorem fresh {p : PostCommit G (Option ReadyBatch)} {s : State G} {d own} (ok : Late s) (g : Safe j p) :
    At o (fun r => Late r.2) (State.settle realHooks s.runs.length p { s with runs := s.runs ++ [⟨j, d, own, [], none, none⟩] }) :=
  settle o (a := ⟨j, d, own, [], none, none⟩) (by simp) ⟨late_add ok.1 rfl, ok.2⟩ g
theorem enter (e : Entry G) {s : State G} (ok : Late s) (n : ∀ ρ, e.transcript.task = .keygen ρ → G.committee e.party = ρ) :
    At o (fun r => Late r.2) (State.enter realHooks e s) := by
  obtain ⟨j, ⟨t, past⟩, no, of, told, out⟩ := e
  unfold State.enter
  cases t with
  | keygen ρ =>
    exact at_bind (at_map (U := fun r : OutputShares × PostCommit G (Option ReadyBatch) => Safe j r.2)
      (at_any fun _ => (keying (n ρ rfl)).map _)) fun r u => fresh o (d := ⟨_, past⟩) ok u
  | batch S key K => exact at_bind (at_pure (P := (· = _)) rfl) fun _ u => u ▸ fresh o (d := ⟨_, past⟩) ok ((loading ..).map _)
  | reshare S key ρ => exact at_bind (at_pure (P := (· = _)) rfl) fun _ u => u ▸ fresh o (d := ⟨_, past⟩) ok (handing.map _)
theorem online (x : OnlineMove G) {s : State G} (ok : Late s) : At o (fun r => Late r.2) (State.answer realHooks x s) := by
  cases x with
  | ora z => exact at_map (at_any fun _ => ok)
  | look => exact at_pure ok
  | next e r p =>
    rcases ha : s.runs[e]? with _ | a
    · simp only [State.answer, ha]; exact at_pure ok
    rcases hy : a.take s.tags (fun _ => False) r p with _ | y
    · simp only [State.answer, ha, hy]; exact at_pure ok
    simp only [State.answer, ha, hy]
    obtain ⟨k, m, b, hk, hm, u⟩ := take_some hy
    let a' : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
    have ok' : ∀ b ∈ s.runs.set e a', Waits b := late_set ok e nofun
    rcases u with ⟨x, rfl, -⟩ | ⟨rfl, -⟩
    · exact at_pure ⟨ok', ok.2⟩
    have l : e < s.runs.length := (List.getElem?_eq_some_iff.1 ha).1
    exact settle o (a := a') (s := { s with runs := s.runs.set e a' }) (by simp [l]) ⟨ok', ok.2⟩ (ok.1 a (List.mem_of_getElem? ha) k hk r _)
  | sign e ts m =>
    rcases ha : s.runs[e]? with _ | a
    · simp only [State.answer, ha]; exact at_pure ok
    rcases hp : a.result with _ | _ | pool
    · simp only [State.answer, ha, hp]; exact at_pure ok
    · simp only [State.answer, ha, hp]; exact at_pure ok
    simp only [State.answer, ha, hp]
    generalize (s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
    split_ifs with c
    swap; · exact at_pure ok
    refine settle o (a := ⟨a.party, ⟨a.transcript.task, { request := (ts, m) } :: a.transcript.past⟩, a.own, [], none, none⟩) ?_
      ⟨late_add (late_set ok e ?_) rfl, ok.2⟩ ((signs ..).map _)
    · rw [List.getElem?_append_right (by simp)]; simp
    · exact fun k u => ok.1 a (List.mem_of_getElem? ha) k u
  | fastSign e ts m x =>
    rcases ha : s.runs[e]? with _ | a
    · simp only [State.answer, ha]; exact at_pure ok
    rcases hp : a.result with _ | _ | pool
    · simp only [State.answer, ha, hp]; exact at_pure ok
    · simp only [State.answer, ha, hp]; exact at_pure ok
    simp only [State.answer, ha, hp]
    generalize (s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
    split_ifs with c
    swap; · exact at_pure ok
    refine fastSettle o ⟨late_add (late_set ok e ?_) rfl, ok.2⟩ fun _ => quick ..
    exact fun k u => ok.1 a (List.mem_of_getElem? ha) k u
  | fastNext e r x =>
    rcases ha : s.runs[e]? with _ | a
    · simp only [State.answer, ha]; exact at_pure ok
    rcases hk : s.fast.waits.lookup e with _ | k
    · simp only [State.answer, ha, hk]; exact at_pure ok
    simp only [State.answer, ha, hk]
    obtain ⟨l₁, l₂, e₁, -⟩ := List.lookup_eq_some_iff.1 hk
    exact fastSettle o ⟨late_set ok e (ok.1 a (List.mem_of_getElem? ha)), ok.2.1, fun y u => ok.2.2 y (List.mem_of_mem_filter u)⟩
      fun j => ok.2.2 (e, k) (by rw [e₁]; simp) j r 0
  | peek e r =>
    simp only [State.answer]
    split
    exacts [at_map (at_any fun _ => ok), at_pure ok]
theorem probed (x : OnlineMove G) {s : State G} (ok : Late s) : At o (fun r => Late r.2) (State.answerProbed realHooks x s) := by
  cases x with
  | peek e r =>
    simp only [State.answerProbed]
    split
    exacts [at_map (at_any fun _ => ok), at_pure ok]
  | _ => exact online o _ ok
abbrev μ₁ : Mode G (StateT (State G) X) := modeProbed realHooks fun _ _ _ => pure 0

def Home (a : PrepRun G) : Prop := ∀ ρ, a.transcript.task = .keygen ρ → G.committee a.party = ρ
theorem home_set {w : World G} (h : ∀ a ∈ w.runs, Home a) (c) {a : PrepRun G} (u : Home a) : ∀ b ∈ w.runs.set c a, Home b :=
  fun b m => (List.mem_or_eq_of_mem_set m).elim (h b) fun e => e ▸ u
theorem early {w : World G} {s : State G} {c} {a : PrepRun G} {q} (ok : ∀ a ∈ w.runs, Home a) (ok' : Late s) (g : Home a) :
    At o (fun y => (∀ a ∈ y.1.2.runs, Home a) ∧ Late y.2) (w.settle μ₁ c a q s) := by
  cases q with
  | ask x _ => exact x.elim
  | fail => exact at_pure ⟨home_set ok c g, ok'⟩
  | send m k => exact at_pure ⟨home_set ok c g, ok'⟩
  | done κ =>
    rw [settle_done]
    rcases hI : ({ a with result := some κ } : PrepRun G).transcript.sid with _ | I
    · rw [pass_none (h := hI)]; exact at_pure ⟨home_set ok c g, ok'⟩
    rw [pass_eq (h := hI)]
    refine at_then o (P := fun y => y.1.runs = w.runs.set c { a with result := some κ } ∧ y.2 = s) ?_ fun w' s' u => ?_
    · unfold World.firstAt; split_ifs
      exacts [at_pure ⟨rfl, rfl⟩, at_map (at_map (at_pure ⟨rfl, rfl⟩))]
    · obtain ⟨e₁, rfl⟩ := u
      refine at_map ((enter o (w'.entryAt I { a with result := some κ } κ) ok' fun ρ e => g ρ ?_).mono fun y u => ⟨e₁ ▸ home_set ok c g, u⟩)
      have e : a.transcript.afterCommit.task = .keygen ρ := e
      rw [Transcript.after_t] at e
      unfold Task.afterCommit at e
      split at e
      · cases e
      · exact e
theorem moves (x : Move G) {w : World G} {s : State G} (ok : ∀ a ∈ w.runs, Home a) (ok' : Late s) :
    At o (fun y => (∀ a ∈ y.1.2.runs, Home a) ∧ Late y.2) (MoulinHelped.answer Task.plan μ₁ x w s) := by
  cases x with
  | look => exact at_pure ⟨ok, ok'⟩
  | online x => exact at_map ((probed o x ok').mono fun _ u => ⟨ok, u⟩)
  | abort e =>
    rw [answer_stop]
    rcases ha : w.runs[e]? with _ | a
    exacts [at_pure ⟨ok, ok'⟩, at_pure ⟨home_set ok e (ok a (List.mem_of_getElem? ha)), ok'⟩]
  | start j t =>
    rw [answer_start]
    refine at_then o (at_pure (P := (· = ((s.share t j).isSome, s))) rfl) fun b s' u => ?_
    cases u
    split_ifs with c
    swap; · exact at_pure ⟨ok, ok'⟩
    refine at_pure ⟨fun a m => ?_, ok'⟩
    rcases List.mem_append.1 m with m | m
    · exact ok a m
    · rw [List.mem_singleton.1 m]
      rintro ρ (rfl : t = _)
      simpa [Task.parties, Task.receivers, Setup.members] using (mem_sdiff.1 c.2.1).1
  | reply e r p =>
    rcases hh : w.hears e r p with _ | y
    · rw [answer_reply_none _ _ _ hh]; exact at_pure ⟨ok, ok'⟩
    obtain ⟨a, ha, ⟨x, rfl, n⟩ | ⟨k, m, b, l, hk, hm, rfl, t4⟩⟩ := hears_some hh
    · rw [answer_reply_word _ _ _ ha hh]; exact at_pure ⟨home_set ok e (ok a (List.mem_of_getElem? ha)), ok'⟩
    rw [answer_reply _ _ _ ha hh]
    refine at_then o (P := fun y => y.1.runs = w.runs ∧ y.2 = s) ?_ fun w₁ s₁ u => ?_
    · unfold World.drawn
      rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
      · exact at_pure ⟨rfl, rfl⟩
      · dsimp only; split_ifs
        exacts [at_pure ⟨rfl, rfl⟩, at_map (at_map (at_any fun _ => ⟨rfl, rfl⟩))]
    obtain ⟨e₁, rfl⟩ := u
    refine at_then o (P := fun y => y.2 = s₁) ?_ fun v s₂ u => ?_
    · split_ifs
      exacts [at_map (at_any fun _ => rfl), at_pure rfl]
    obtain rfl : s₂ = s₁ := u
    exact early o (a := heard a r p v) (e₁ ▸ ok) ok' (ok a (List.mem_of_getElem? ha))
/-- After any set-up each stored share is fine. -/
theorem driven (p : Sessions.Moves G β) : ∀ z : GameState G, (∀ a ∈ z.1.runs, Home a) → Late z.2 →
    At o (fun r => ∀ y ∈ r.2.2.stored, Fine y) (p.serve Sessions.core z) := by
  induction p with
  | ret a => exact fun z _ u => at_pure u.2.1
  | draw q k ih => exact fun z u v => at_draw fun b => ih b z u v
  | ask x k ih => exact fun z u v => at_bind (P := fun r => (∀ a ∈ r.2.1.runs, Home a) ∧ Late r.2.2) (at_map (moves o x u v)) fun r h => ih r.1 r.2 h.1 h.2
end Refine.MoulinHelpedSealed.Stores
