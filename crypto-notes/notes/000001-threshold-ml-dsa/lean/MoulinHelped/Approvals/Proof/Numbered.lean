import MoulinHelped.Approvals.Proof.Session
noncomputable section
namespace MoulinHelped.Approvals.Exact
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Approvals.Core MoulinMajority
open MoulinHelped.Linking.Keep (rid_cons)
open Common.Hop (leaves_bind leaves_map leaves_true)
open MoulinHelped.ByteMove.Tie MoulinHelped.ByteBlame.Road MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Linking.Keep.Core
variable {G : Setup} {β γ : Type} {o : Oracles} {h : Bytes → Dig} {z z' : GameState G} {P : KeyInfo → Prop}

variable (P) in
/-- Each share that the steps store has a public part with P. -/
def Numbered : PostCommit G β → Prop
  | .send _ k => ∀ r l, Numbered (k r l)
  | .ask x k => (∀ key v, x = .store key v → P key) ∧ ∀ y, Numbered (k y)
  | _ => True
theorem num_bind {p : PostCommit G γ} {f : γ → PostCommit G β} (u : Numbered P p) (v : ∀ a, Numbered P (f a)) : Numbered P (p >>= f) := by
  induction p with
  | done a => exact v a
  | fail => trivial
  | send m k ih => exact fun r l => ih r l (u r l)
  | ask x k ih => exact ⟨u.1, fun y => ih y (u.2 y)⟩
theorem num_all (u : ∀ key, P key) (p : PostCommit G β) : Numbered P p := by
  induction p with
  | done a => trivial
  | fail => trivial
  | send m k ih => exact ih
  | ask x k ih => exact ⟨fun key _ _ => u key, ih⟩
theorem num_require {p : Prop} : Numbered P (require p : PostCommit G Unit) := by unfold require; split_ifs <;> trivial
theorem num_fitted {s f l} : Numbered P (fitted s f l : PostCommit G _) := by unfold fitted; cases fit G.point s f l <;> trivial
theorem num_ask {x : Ask} (u : isStore x = false) : Numbered P (ask x : PostCommit G _) := ⟨fun _ _ e => by subst e; exact absurd u (by simp [isStore]), fun _ => trivial⟩
theorem num_storing {s key v} (u : P key) : Numbered P (storing s key v : PostCommit G _) :=
  ⟨fun _ _ e => by cases e; exact u, fun _ _ _ => ⟨nofun, fun _ => trivial⟩⟩
/-- The public part of a share that run number no stores, where of keys came before. -/
def Seals (t : Task G) (no of : ℕ) (key : KeyInfo) : Prop := match t with
  | .keygen ρ => key.runNo = no ∧ key.keyNo = of ∧ key.committee = ρ
  | .reshare _ old ρ => key = { old with runNo := no, committee := ρ }
  | _ => False
theorem num_keying {ρ i x no of} : Numbered (Seals (.keygen ρ : Task G) no of) (keygenFinish (.keygen ρ : Task G) i x no of) := by
  unfold keygenFinish openChecked openBatched
  (repeat' first | exact num_storing (by first | rfl | exact ⟨rfl, rfl, rfl⟩) | exact num_require | exact num_fitted | exact num_ask rfl | exact trivial | exact fun _ _ => trivial | refine num_bind ?_ ?_ | rintro ⟨_, _⟩ | intro _ | split | dsimp only)
theorem num_handing {S key ρ i no of} : Numbered (Seals (.reshare S key ρ : Task G) no of) (resharing (.reshare S key ρ : Task G) i key ρ no) := by
  unfold resharing
  (repeat' first | exact num_storing (by first | rfl | exact ⟨rfl, rfl, rfl⟩) | exact num_require | exact num_fitted | exact num_ask rfl | exact trivial | exact fun _ _ => trivial | refine num_bind ?_ ?_ | rintro ⟨_, _⟩ | intro _ | split | dsimp only)
def made (w : World G) (no : ℕ) : ℕ := (w.committed.take no).countP (·.1.1 matches .keygen _)
/-- A run of a key generation or resharing holds the number of its session. -/
def Knows (w : World G) (a : OnlineRun G) : Prop := a.transcript.task.attempts = 0 →
  (∃ I ∈ a.transcript.sid, I ∈ w.committed.map (·.1) ∧ a.own.1 = (w.committed.map (·.1)).idxOf I) ∧
  ∀ k ∈ a.wait, ∀ r l, Numbered (Seals a.transcript.task a.own.1 (made w a.own.1)) (k r l)
def Known (z : GameState G) : Prop := ∀ a ∈ z.2.runs, Knows z.1 a
theorem made_mono {w w' : World G} {no} (u : w.committed <+: w'.committed) (l : no ≤ w.committed.length) : made w' no = made w no := by
  obtain ⟨t, e⟩ := u; rw [made, made, ← e, List.take_append_of_le_length l]
theorem idx_le {w : World G} (I) : (w.committed.map (·.1)).idxOf I ≤ w.committed.length := by simpa using List.idxOf_le_length (a := I) (l := w.committed.map (·.1))
theorem Knows.mono {w w' : World G} {a} (u : Knows w a) (v : w.committed <+: w'.committed) : Knows w' a := fun tz => by
  obtain ⟨⟨I, m, a₁, a₂⟩, b⟩ := u tz
  rw [made_mono v (a₂ ▸ idx_le I)]
  obtain ⟨t, e⟩ := v
  exact ⟨⟨I, m, by rw [← e, List.map_append]; exact List.mem_append_left _ a₁, by rw [← e, List.map_append, List.idxOf_append_of_mem a₁]; exact a₂⟩, b⟩
theorem settle_num (wide) {c : ℕ} {p : PostCommit G (Option ReadyBatch)} {s : State G} {a : OnlineRun G} (m : s.runs[c]? = some a) (w : a.wait = none)
    (u : Numbered P p) : Leaves (fun r => (∃ a', r.2.runs = s.runs.set c a' ∧ a'.own.1 = a.own.1 ∧ a'.transcript = a.transcript ∧
      ∀ k ∈ a'.wait, ∀ r l, Numbered P (k r l)) ∧ ∀ y ∈ keys r.2, y ∈ keys s ∨ P y.2) (State.settle (hooks wide) c p s) := by
  induction p generalizing s with
  | done x =>
    refine ⟨⟨a.ready x, ?_, rfl, rfl, fun k e => by rw [show a.wait = some k from e] at w; cases w⟩, fun _ => .inl⟩
    show s.runs.modify c _ = _
    rw [List.modify_eq_set_getElem?, m]; rfl
  | fail =>
    refine ⟨⟨a, ?_, rfl, rfl, fun k e => by rw [show a.wait = some k from e] at w; cases w⟩, fun _ => .inl⟩
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 m
    exact (List.set_getElem_self lt).symm
  | send f k ih =>
    simp only [State.settle, m, Option.elim, pure_bind, Option.getD_some]
    exact ⟨⟨_, rfl, rfl, rfl, fun k' e => by cases e; exact u⟩, fun _ => .inl⟩
  | ask x k ih =>
    simp only [State.settle, m, Option.elim]
    refine leaves_bind (p := s.serve a x) (serve_leaves s a x) fun r v => leaves_mono (ih r.1 (v.1 ▸ m) (u.2 r.1)) fun r' u' =>
      ⟨v.1 ▸ u'.1, fun y my => (u'.2 y my).elim (fun my => ?_) .inr⟩
    have e := v.2.2.2
    rw [e] at my
    cases x with
    | store key share => exact (List.mem_cons.1 my).elim (fun e => .inr (e ▸ u.1 _ _ rfl)) .inl
    | _ => exact .inl my
theorem next_num {e r p y} (i : Known z) (sn : Sane z) (d : Does o (.online (.next e r p)) z y z') : Known z' ∧ ∀ y ∈ keys z'.2, y ∈ keys z.2 ∨
    ∀ a ∈ z'.2.runs[e]?, a.transcript.task.attempts = 0 → Seals a.transcript.task a.own.1 (made z.1 a.own.1) y.2 := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Known x.2 ∧ ∀ y ∈ keys x.2.2, y ∈ keys z.2 ∨
    ∀ a ∈ x.2.2.runs[e]?, a.transcript.task.attempts = 0 → Seals a.transcript.task a.own.1 (made z.1 a.own.1) y.2) ?_ _ d
  obtain ⟨w, s⟩ := z
  show Leaves _ (_ <$> ((State.answer realHooks (.next e r p) s) >>= fun x => pure ((x.1, w), x.2)))
  refine leaves_map' (P := fun x : (Response G × World G) × State G => Known (x.1.2, x.2) ∧ ∀ y ∈ keys x.2, y ∈ keys s ∨
    ∀ a ∈ x.2.runs[e]?, a.transcript.task.attempts = 0 → Seals a.transcript.task a.own.1 (made w a.own.1) y.2)
    (leaves_bind (P := fun x : Response G × State G => Known (w, x.2) ∧ ∀ y ∈ keys x.2, y ∈ keys s ∨
    ∀ a ∈ x.2.runs[e]?, a.transcript.task.attempts = 0 → Seals a.transcript.task a.own.1 (made w a.own.1) y.2) ?_ fun _ u => u) fun _ u => u
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact ⟨i, fun _ => .inl⟩
  rcases hu : a.take s.tags (fun _ => False) r p with _ | u <;> simp only [State.answer, ha, hu]
  · exact ⟨i, fun _ => .inl⟩
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨-, -, -, I, hI, -⟩ := sn.late a (List.mem_of_getElem? ha)
  have put {a' : OnlineRun G} (e₁ : a'.own.1 = a.own.1) (e₂ : a'.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) (e₃ : a.transcript.task.attempts = 0 →
      ∀ k ∈ a'.wait, ∀ r l, Numbered (Seals a.transcript.task a.own.1 (made w a.own.1)) (k r l)) : ∀ b ∈ s.runs.set e a', Knows w b := fun b m => by
    rcases List.mem_or_eq_of_mem_set m with m | rfl
    · exact i b m
    unfold Knows; rw [e₁, e₂, (rid_cons hI).trans (Option.mem_def.1 hI).symm]
    exact fun tz => ⟨(i a (List.mem_of_getElem? ha) tz).1, e₃ tz⟩
  rcases u with x | q
  · exact ⟨put rfl rfl fun _ => nofun, fun _ => .inl⟩
  obtain ⟨k, m, b, hk, hm, -⟩ := take_some hu
  obtain ⟨rfl, -⟩ := take_open hk hm hu
  refine leaves_mono (settle_num (P := fun key => a.transcript.task.attempts = 0 → Seals a.transcript.task a.own.1 (made w a.own.1) key) _
    (List.getElem?_set_self lt) rfl ?_) fun y ⟨⟨a', e₀, e₁, e₂, v⟩, v'⟩ => ?_
  · by_cases tz : a.transcript.task.attempts = 0
    · simpa only [tz, true_implies] using (i a (List.mem_of_getElem? ha) tz).2 k hk r _
    · exact num_all (fun _ c => (tz c).elim) _
  replace e₀ : y.2.runs = s.runs.set e a' := e₀.trans (List.set_set ..)
  refine ⟨fun b m => put e₁ e₂ (fun tz => by simpa only [tz, true_implies] using v) b (e₀ ▸ m), fun x m => (v' x m).imp_right fun u b mb => ?_⟩
  rw [e₀, Option.mem_def, List.getElem?_set_self lt] at mb; cases mb
  rw [e₁, e₂]; exact u
theorem enter_num (w : World G) (wide) (e : Entry G) (s : State G) (ok : e.transcript.task.Ok) (of : e.keyNo = made w e.runNo) :
    Leaves (fun r => ∃ a', r.2.runs = s.runs ++ [a'] ∧ a'.own.1 = e.runNo ∧ a'.transcript = e.transcript ∧ (e.transcript.task.attempts = 0 →
      ∀ k ∈ a'.wait, ∀ r l, Numbered (Seals e.transcript.task e.runNo (made w e.runNo)) (k r l))) (State.enter (hooks wide) e s) := by
  obtain ⟨j, ⟨t, past⟩, no, of', told, out⟩ := e
  obtain rfl : of' = made w no := of
  have go {P} {p : PostCommit G (Option ReadyBatch)} {own} (u : Numbered P p) : Leaves (fun r => ∃ a', r.2.runs = s.runs ++ [a'] ∧ a'.own.1 = no ∧
      a'.transcript = ⟨t, past⟩ ∧ ∀ k ∈ a'.wait, ∀ r l, Numbered P (k r l))
      (State.settle (hooks wide) s.runs.length p { s with runs := s.runs ++ [⟨j, ⟨t, past⟩, (no, own), [], none, none⟩] }) :=
    leaves_mono (settle_num wide (a := ⟨j, ⟨t, past⟩, (no, own), [], none, none⟩) (by simp) rfl u) fun r ⟨⟨a', e₀, e₁, e₂, v⟩, _⟩ =>
      ⟨a', by rw [e₀]; simp, e₁, e₂, v⟩
  unfold State.enter
  cases t with
  | keygen ρ =>
    exact leaves_bind (P := fun r : OutputShares × PostCommit G (Option ReadyBatch) => Numbered (Seals (.keygen ρ : Task G) no (made w no)) r.2)
      (leaves_map _ fun _ => num_bind num_keying fun _ => trivial) fun r u => leaves_mono (go u) fun _ ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun _ => e⟩
  | batch S key K =>
    exact leaves_mono (go (num_all (P := fun _ => True) (fun _ => trivial) _)) fun _ ⟨a, b, c, d, _⟩ => ⟨a, b, c, d, fun tz => by
      have : 4 ≤ K.attempts := ok.2.2.2.1
      have : K.attempts = 0 := tz
      omega⟩
  | reshare S key ρ => exact leaves_mono (go (num_bind num_handing fun _ => trivial)) fun _ ⟨a, b, c, d, e⟩ => ⟨a, b, c, d, fun _ => e⟩
theorem reply_num (hG : G.Ok) {e r p y} (i : Known z) (sn : Sane z) (d : Does o (.reply e r p) z y z') : Known z' := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Known x.2) ?_ _ d
  obtain ⟨w, s⟩ := z
  refine leaves_map' (P := fun x : (Response G × World G) × State G => Known (x.1.2, x.2)) ?_ fun _ u => u
  rcases hh : w.hears e r p with _ | q
  · rw [answer_reply_none _ _ _ hh]; exact i
  obtain ⟨a, ha⟩ : ∃ a, w.runs[e]? = some a := (hears_some hh).imp fun _ u => u.1
  rcases q with x | q
  · rw [answer_reply_word _ _ _ ha hh]; exact i
  rw [answer_reply _ _ _ ha hh]
  refine leaves_bind (P := fun y : World G × State G => ∃ T, y = ({ w with tables := T }, s)) (p := w.drawn μ₀ _ s) ?_ ?_
  · unfold World.drawn
    rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · exact ⟨_, rfl⟩
    · dsimp only; split_ifs
      exacts [⟨_, rfl⟩, fun _ => ⟨_, rfl⟩]
  rintro _ ⟨tb, rfl⟩
  refine leaves_bind (P := fun y : (ℕ → Pair) × State G => y.2 = s) (p := (if Draws a then μ₀.dither _ (took a r) else pure a.own.2) s) ?_ ?_
  · split_ifs
    exacts [leaves_map _ fun _ => rfl, rfl]
  rintro ⟨v, s'⟩ es
  obtain rfl : s = s' := es.symm
  cases q with
  | ask x _ => exact x.elim
  | fail => exact i
  | send => exact i
  | done κ =>
    let b : PrepRun G := { heard a r p v with result := some κ }
    let w₁ : World G := { w with runs := w.runs.set e b, tables := tb }
    obtain ⟨I, hI⟩ : ∃ I, b.transcript.sid = some I := by
      unfold Transcript.sid; rw [show b.transcript.past = r :: a.transcript.past from rfl, List.getLast?_eq_some_getLast (List.cons_ne_nil r a.transcript.past)]; exact ⟨_, rfl⟩
    obtain ⟨-, -, p3, p4, -⟩ := passedAt_spec w₁ I
    have ok : b.transcript.task.Ok := (sn.early a (List.mem_of_getElem? ha)).2.1
    show Leaves _ ((w₁.commit μ₀ b κ).run _)
    rw [pass_run _ _ _ _ hI]
    refine leaves_bind (enter_num (passedAt w₁ I) _ (entryOf (passedAt w₁ I) I b κ) _ (b.transcript.after_t ▸ Task.Ok.after hG ok) rfl)
      fun x ⟨a', e₀, e₁, e₂, u⟩ c m => ?_
    rcases List.mem_append.1 (e₀ ▸ m) with m | m
    · exact (i c m).mono p3
    obtain rfl := List.mem_singleton.1 m
    unfold Knows; rw [e₁, e₂]
    refine fun tz => ⟨⟨I, ?_, p4, rfl⟩, u tz⟩
    show b.transcript.afterCommit.sid = _
    rw [Transcript.after_plain (Task.plain_of_tries ok (by rwa [show (entryOf _ I b κ).transcript = b.transcript.afterCommit from rfl, Transcript.after_t,
      Task.after_tries] at tz)), hI]
theorem wave_num {e ts m y} (i : Known z) (sn : Sane z) (d : Does o (.online (.sign e ts m)) z y z') : Known z' := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Known x.2) ?_ _ d
  obtain ⟨w, s⟩ := z
  show Leaves _ (_ <$> ((State.answer realHooks (.sign e ts m) s) >>= fun x => pure ((x.1, w), x.2)))
  refine leaves_map' (P := fun x : (Response G × World G) × State G => Known (x.1.2, x.2)) (leaves_bind (P := fun x : Response G × State G => Known (w, x.2))
    (leaves_mono (wave_leaves s (fun a m => (sn.late a m).1) e ts m) fun x u => ?_) fun _ u => u) fun _ u => u
  rcases u with u | ⟨a, a', S, key, K, ha, ht, -, e₂, u⟩
  · rw [u]; exact i
  have n : a.transcript.task.attempts ≠ 0 := fun c => by
    have ok := (sn.late a (List.mem_of_getElem? ha)).2.1
    rw [ht] at ok c
    have : 4 ≤ K.attempts := ok.2.2.2.1
    have : K.attempts = 0 := c
    omega
  obtain ⟨b, e₀, -, e₁, -⟩ : ∃ b, x.2.runs = s.runs.set e a' ++ [b] ∧ _ := by first | exact u.2.runs | exact u.2.2.runs
  intro c mc
  rcases List.mem_append.1 (e₀ ▸ mc) with mc | mc
  · exact (List.mem_or_eq_of_mem_set mc).elim (i c) fun v tz => (n (e₂ ▸ v ▸ tz)).elim
  · exact fun tz => (n (by rwa [List.mem_singleton.1 mc, e₁] at tz)).elim
theorem brief_num {e ts m v y} (i : Known z) (sn : Sane z) (d : Does o (.online (.fastSign e ts m v)) z y z') : Known z' ∧ z'.1 = z.1 := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Known x.2 ∧ x.2.1 = z.1) ?_ _ d
  obtain ⟨w, s⟩ := z
  show Leaves _ (_ <$> ((State.answer realHooks (.fastSign e ts m v) s) >>= fun x => pure ((x.1, w), x.2)))
  refine leaves_map' (P := fun x : (Response G × World G) × State G => Known (x.1.2, x.2) ∧ x.1.2 = w)
    (leaves_bind (P := fun x : Response G × State G => Known (w, x.2)) ?_ fun _ u => ⟨u, rfl⟩) fun _ u => u
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact i
  rcases hp : a.result with _ | _ | pool <;> simp only [State.answer, ha, hp]
  · exact i
  · exact i
  generalize (s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
  split_ifs with c
  swap; · exact i
  obtain ⟨A, ok, -⟩ := sn.late a (List.mem_of_getElem? ha)
  obtain ⟨S, K, ht⟩ := A.ok.kept pool hp
  have n : a.transcript.task.attempts ≠ 0 := by
    rw [ht] at ok ⊢
    have : 4 ≤ K.attempts := ok.2.2.2.1
    show K.attempts ≠ 0; omega
  refine leaves_mono (brief_real (a := ⟨a.party, ⟨a.transcript.task, { request := (ts, m), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩)
    (by simp) storeless_short) fun x u b mb => ?_
  obtain ⟨log, r⟩ := u.runs
  rcases List.mem_or_eq_of_mem_set (r ▸ mb) with mb | rfl
  swap; · exact fun tz => (n tz).elim
  rcases List.mem_append.1 mb with mb | mb
  exacts [(List.mem_or_eq_of_mem_set mb).elim (i b) fun e tz => (n (by rwa [e] at tz)).elim, fun tz => (n (by rwa [List.mem_singleton.1 mb] at tz)).elim]
theorem onward_num {e r v y} (i : Known z) (sn : Sane z) (d : Does o (.online (.fastNext e r v)) z y z') : Known z' ∧ z'.1 = z.1 := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Known x.2 ∧ x.2.1 = z.1) ?_ _ d
  obtain ⟨w, s⟩ := z
  show Leaves _ (_ <$> ((State.answer realHooks (.fastNext e r v) s) >>= fun x => pure ((x.1, w), x.2)))
  refine leaves_map' (P := fun x : (Response G × World G) × State G => Known (x.1.2, x.2) ∧ x.1.2 = w)
    (leaves_bind (P := fun x : Response G × State G => Known (w, x.2)) ?_ fun _ u => ⟨u, rfl⟩) fun _ u => u
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact i
  rcases hk : s.fast.waits.lookup e with _ | k <;> simp only [State.answer, ha, hk]
  · exact i
  obtain ⟨l₁, l₂, ek, -⟩ := List.lookup_eq_some_iff.1 hk
  obtain ⟨st, b, mb, wn, n⟩ := sn.side (e, k) (by simp [ek])
  cases ha.symm.trans mb
  refine leaves_mono (brief_real (a := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ })
    (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) (st r 0)) fun x u b mb => ?_
  obtain ⟨log, e₀⟩ := u.runs
  rw [show x.2.runs = _ from e₀.trans (List.set_set ..)] at mb
  exact (List.mem_or_eq_of_mem_set mb).elim (i b) fun e tz => (n (by rwa [e] at tz)).elim
/-- What a step keeps of the facts on sessions. -/
structure Stays (z z' : GameState G) : Prop where
  (lasts : Lasts z z') (known : Known z → Known z')
theorem Stays.refl (i : Sane z) : Stays z z := ⟨.refl i, id⟩
theorem acts_stays {I} (C : Wire.Steps o I) (hG : G.Ok) (i : I z) (sn : Sane z) {x y} (a : Acts o h x z y z') (n : ∀ l r p, x ≠ .step l r p) :
    I z' ∧ Stays z z' ∧ ∀ b ∈ early z', b.2.past ≠ [] → b ∈ early z := by
  have u := acts_lasts hG sn a n
  have same (e : z' = z) : I z' ∧ Stays z z' ∧ ∀ b ∈ early z', b.2.past ≠ [] → b ∈ early z := by rw [e]; exact ⟨i, .refl sn, fun _ m _ => m⟩
  have late (e : z'.2 = z.2) (k : Known z) : Known z' := fun a m => (k a (e ▸ m)).mono u.passed
  cases x with
  | ora => exact same a.2
  | count => exact same a.2
  | look => exact same a.2.2
  | start =>
    obtain ⟨i', v₁, v⟩ := C _ _ _ _ i a
    refine ⟨i', ⟨u, late v₁⟩, fun b m c => ?_⟩
    rcases v with ⟨-, v⟩ | ⟨-, v, -⟩ <;> rw [v] at m
    exacts [m, (List.mem_append.1 m).resolve_right fun m => c (by rw [List.mem_singleton.1 m])]
  | sign => exact let ⟨i', v, _⟩ := C _ _ _ _ i a; ⟨i', ⟨u, fun k => wave_num k sn a⟩, fun _ m _ => v ▸ m⟩
  | step => exact (n _ _ _ rfl).elim
  | abort => exact a.elim same fun ⟨_, _, a⟩ => let ⟨i', v, w⟩ := C _ _ _ _ i a; ⟨i', ⟨u, late w⟩, fun _ m _ => v ▸ m⟩
  | audit => exact same a
  | sec => exact same a.2
  | fastSign => exact let ⟨_, a⟩ := a; let ⟨i', v, _⟩ := C _ _ _ _ i a; ⟨i', ⟨u, fun k => (brief_num k sn a).1⟩, fun _ m _ => v ▸ m⟩
  | peek => exact same a
  | owed => exact same a
theorem path_stays {I} (C : Wire.Steps o I) (hG : G.Ok) {p : Prog (Vault G) Vault.Reply β} {b} (w : Stepless p) (d : Path (Acts o h) p z b z') (i : I z)
    (sn : Sane z) : Stays z z' ∧ ∀ b ∈ early z', b.2.past ≠ [] → b ∈ early z := by
  induction p generalizing z with
  | ret a => rw [d.2]; exact ⟨.refl sn, fun _ m _ => m⟩
  | draw p f ih => obtain ⟨a, d⟩ := d; exact ih a (w a) d i sn
  | ask x f ih =>
    obtain ⟨y, z₁, a, d⟩ := d
    obtain ⟨i', u, v⟩ := acts_stays C hG i sn a w.1
    obtain ⟨u', v'⟩ := ih y (w.2 y) d i' u.lasts.sane
    exact ⟨⟨u.lasts.trans u'.lasts, u'.known ∘ u.known⟩, fun b m c => v b (v' b m c) c⟩
theorem world_same {l : Link G} {r p y e} (u : l.runBelow = .inr e) (a : Acts o h (.step l r p) z y z') : z'.1 = z.1 := by
  have a' := Wire.acts_step a
  rw [u] at a'
  exact a'.elim (fun ⟨_, a⟩ => (does_after (U := fun _ => True) a fun _ _ => trivial).1) fun a => (does_after (U := fun _ => True) a fun _ _ => trivial).1
theorem step_num {I} (C : Wire.Steps o I) (hG : G.Ok) (i : I z) (sn : Sane z) (k : Known z) {l : Link G} {r p y D} (a : Acts o h (.step l r p) z y z')
    (run : Wire.runAt z l.runBelow = some D) : Known z' ∧ (∀ b ∈ early z', b ∈ early z ∨ D ∈ early z ∧ b = (D.1, ⟨D.2.task, r :: D.2.past⟩)) ∧
    ∀ y ∈ keys z'.2, y ∈ keys z.2 ∨ ∀ e, l.runBelow = .inr e → ∀ a ∈ z'.2.runs[e]?, a.transcript.task.attempts = 0 →
      Seals a.transcript.task a.own.1 (made z.1 a.own.1) y.2 := by
  have a' := Wire.acts_step a
  rcases e : l.runBelow with e' | e' <;> rw [e] at a' run
  · obtain ⟨_, a'⟩ := a'
    refine ⟨reply_num hG k sn a', fun b m => ?_, fun _ _ => .inr nofun⟩
    rcases (C _ _ _ _ i a').2 with ⟨-, v, -⟩ | ⟨j, d, u, v, -⟩
    · exact .inl (v ▸ m)
    · obtain rfl := Option.some.inj (u.symm.trans run)
      exact (List.mem_or_eq_of_mem_set (v ▸ m)).imp_right fun w => ⟨List.mem_of_getElem? u, w⟩
  rcases a' with ⟨_, a'⟩ | a'
  · exact ⟨(onward_num k sn a').1, fun b m => .inl ((C _ _ _ _ i a').2.1 ▸ m), fun y m => .inl ((show keys z'.2 = keys z.2 from (C _ _ _ _ i a').2.2.1) ▸ m)⟩
  · exact ⟨(next_num k sn a').1, fun b m => .inl ((C _ _ _ _ i a').2.1 ▸ m), fun y m => ((next_num k sn a').2 y m).imp_right fun u _ v => by cases v; exact u⟩
end MoulinHelped.Approvals.Exact
