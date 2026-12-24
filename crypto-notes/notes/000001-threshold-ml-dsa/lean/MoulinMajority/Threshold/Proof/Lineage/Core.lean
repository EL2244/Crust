import MoulinMajority.Proof.Approvals.CoreAll
import MoulinMajority.Threshold.Proof.Lineage.Flow
open MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.Lineage
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.Approvals.Core MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Linking.Keep.Core MoulinMajority.ByteMove.Tie
open MoulinMajority.Approvals (honest Does Moved early late pubs Flew)
open MoulinMajority.Linking.Keep (Numbers rid_cons)
open Common.Hop (leaves_bind leaves_map)
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {z z' : GameState G}

def Quiet : Move G → Prop | .reply _ r _ | .online (.next _ r _) => r.request.1 = [] | _ => True
def place : Move G → Option ℕ | .online (.next e _ _) => some e | _ => none
theorem take_open {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {tags apart r p m b f q} (w : a.wait = some f)
    (h : a.log.head? = some (m, b)) (u : a.take tags apart r p = some (.inr q)) (s : m.spread = false) :
    (m.lists = true → r.list a.party = b.entry a.party) ∧
      ∀ j ∈ m.echo.erase a.party, j ∉ G.corrupt → ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = r.list j := by
  simp only [Run.take, w, h, s, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, Bool.false_eq_true,
    if_false] at u
  split_ifs at u with c
  refine ⟨fun l => by_contra fun n => c ⟨l, n⟩, fun j mj n => by_contra fun v => ?_⟩
  obtain ⟨y, e⟩ := Finset.min_of_mem (mem_filter.2 ⟨mj, .inr ⟨n, .inr fun τ mτ x => v ⟨τ, mτ, x⟩⟩⟩ : j ∈ (m.echo.erase a.party).filter
    fun j => j ∈ p.spoiled ∨ j ∉ G.corrupt ∧ (apart j ∨ ∀ τ ∈ tags, ¬ (τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = r.list j)))
  rw [show Finset.min _ = (y : WithTop (Party G)) by convert e] at u; cases u
structure Next (e : Option ℕ) (z z' : GameState G) : Prop where
  (lasts : Lasts z z') (sound : Sound z'.1 z'.2)
  new : keys z'.2 = keys z.2 ∨ ∃ c ∈ e, ∃ a key, z'.2.runs[c]? = some a ∧ keys z'.2 = (a.party, key) :: keys z.2 ∧
    Stored z'.2.tags a.party a.transcript key ∧ Numbers z'.1 a.transcript key
theorem Next.refl {e} (i : Sane z) (n : Sound z.1 z.2) : Next e z z := ⟨.refl i, n, .inl rfl⟩
theorem next_leaves {w : World G} {s : State G} {e r p} (i : Sane (w, s)) (n : Sound w s) (pl : r.request.1 = []) :
    Leaves (fun y => Next (some e) (w, s) (w, y.2)) (State.answer realHooks (.next e r p) s) := by
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact .refl i n
  rcases hu : a.take s.tags (fun _ => False) r p with _ | u <;> simp only [State.answer, ha, hu]
  · exact .refl i n
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨A, ok, hon, I, hI, -⟩ := i.late a (List.mem_of_getElem? ha)
  let a₁ : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
  have rid : a₁.transcript.sid = a.transcript.sid := (rid_cons hI).trans (Option.mem_def.1 hI).symm
  have n₁ : Sound w { s with runs := s.runs.set e a₁ } := fun b m => (List.mem_or_eq_of_mem_set m).elim (n b) fun c => c ▸ nofun
  rcases u with x | q
  · exact ⟨⟨i.set (a' := a₁) ha rfl rfl rid (Nat.le_succ _) ⟨⟨nofun, A.ok.kept⟩, nofun⟩ (.inl rfl) (.inl rfl) (plain_cons pl),
      List.Subset.refl _, List.prefix_rfl⟩, n₁, .inl rfl⟩
  obtain ⟨k, m, b, hk, hm, ⟨_, ⟨⟩, -⟩ | ⟨⟨⟩, -⟩⟩ := take_some hu
  obtain ⟨m', b', hm', gd⟩ := A.ok.wait k hk
  rw [hm] at hm'; cases hm'
  obtain ⟨m', b', hm', ls, tg⟩ := A.more k hk
  rw [hm] at hm'; cases hm'
  have nm : Names (Numbers w a₁.transcript) (k r (if m.spread then p.received false else r.list)) :=
    (n a (List.mem_of_getElem? ha) k hk r _).mono fun _ ⟨I', u, v⟩ => ⟨I', rid ▸ u, v⟩
  refine leaves_mono (leaves_both (settle_leaves _ (a := a₁) (s := { s with runs := s.runs.set e a₁ }) (List.getElem?_set_self lt)
    ⟨nofun, A.ok.kept⟩ rfl (gd r _ fun c => by simp [c]) (ls.2 r _ fun c => by simp [c]))
    (settle_names _ (a := a₁) (List.getElem?_set_self lt) n₁ nm)) fun y ⟨u, v⟩ => ?_
  obtain ⟨a', e₀, e₁, e₂, wt⟩ := u.runs
  replace e₀ : y.2.runs = s.runs.set e a' := e₀.trans (List.set_set ..)
  refine ⟨⟨i.set ha e₀ e₁ (e₂ ▸ rid) (e₂ ▸ Nat.le_succ _) wt (e₁ ▸ e₂ ▸ u.tags) (.inr (e₂ ▸ Nat.lt_succ_self _))
    (e₂ ▸ plain_cons pl), u.tags.sub, List.prefix_rfl⟩, v.1, u.keys.imp_right fun ⟨_, key, e₃, put⟩ => ?_⟩
  obtain ⟨l, el, num⟩ := v.2
  obtain rfl : l = [(a.party, key)] := List.append_cancel_right (el.symm.trans e₃)
  refine ⟨e, rfl, a', key, by simp [e₀, lt], e₁ ▸ e₃, ?_, e₂ ▸ num _ List.mem_cons_self⟩
  have last : a.transcript.past.length + 1 = lastAt a.transcript.task := stores_last put.1
  obtain ⟨l₁, l₂, l₃, -⟩ := ls.1 last
  obtain ⟨own, t4⟩ := take_open hk hm hu l₃
  rw [e₁, e₂]
  refine ⟨ok, hon, put, plain_cons pl (i.plain.2 a (List.mem_of_getElem? ha) (stores_tries put.1)), r, a.transcript.past, rfl, last, fun j mj => ?_⟩
  by_cases c : j = a.party
  · exact ⟨_, u.tags.sub (tg (l₁ ▸ (mem_sdiff.1 hon).1)), c.symm, rfl, c ▸ (own l₂).symm⟩
  · obtain ⟨τ, mτ, v⟩ := t4 j (mem_erase.2 ⟨c, l₁ ▸ (mem_sdiff.1 mj).1⟩) (mem_sdiff.1 mj).2
    exact ⟨τ, u.tags.sub mτ, v⟩
theorem wave_names {w : World G} {s : State G} (n : Sound w s) (e ts m) :
    Leaves (fun y => Sound w y.2) (State.answer realHooks (.sign e ts m) s) := by
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact n
  rcases hp : a.result with _ | _ | pool <;> simp only [State.answer, ha, hp]
  · exact n
  · exact n
  generalize (s.attemptsSpent + if a.transcript.task.IsLeader a.party then ts.length else 0) = met
  split_ifs
  swap; · exact n
  refine leaves_mono (settle_names (fun _ => drawWideMask) (a := ⟨a.party, ⟨a.transcript.task, { request := (ts, m) } :: a.transcript.past⟩, a.own, [], none, none⟩)
    (by rw [← List.length_set (as := s.runs) (i := e)]; exact List.getElem?_concat_length) (fun b u => ?_) (names_map names_signing))
    fun _ u => u.1
  rcases List.mem_append.1 u with u | u
  · exact (List.mem_or_eq_of_mem_set u).elim (n b) fun c => c ▸ n a (List.mem_of_getElem? ha)
  · rw [List.mem_singleton.1 u]; nofun
theorem hears_own {w : World G} {c r p a q} (ha : w.runs[c]? = some a) (h : w.hears c r p = some (.inr q)) (n : a.transcript.past = []) :
    r.nonces a.party = .inl c := by
  rcases hy : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
  · simp [World.hears, ha, hy] at h
  simp only [World.hears, ha, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
  by_contra u
  rw [if_pos ⟨by rw [n]; rfl, fun v => u v.1⟩] at h; cases h
theorem reply_leaves (hG : G.Ok) {w : World G} {s : State G} {e r p} (i : Sane (w, s)) (n : Sound w s) (pl : r.request.1 = []) :
    Leaves (fun y => Next none (w, s) (y.1.2, y.2)) (answer Task.plan μ₀ (.reply e r p) w s) := by
  rcases hh : w.hears e r p with _ | y
  · rw [answer_reply_none _ _ _ hh]; exact .refl i n
  obtain ⟨a, ha, ⟨x, rfl, -⟩ | ⟨k, m, b, l, hk, hm, rfl, -⟩⟩ := hears_some hh
  · rw [answer_reply_word _ _ _ ha hh]
    exact ⟨⟨i.early' ha rfl rfl rfl nofun (fun _ => rfl) (i.own e a ha) id, List.Subset.refl _, List.prefix_rfl⟩, n, .inl rfl⟩
  rw [answer_reply _ _ _ ha hh]
  obtain ⟨E, ok, hon⟩ := i.early a (List.mem_of_getElem? ha)
  obtain ⟨m', b', hm', T⟩ := E k hk
  rw [hm] at hm'; cases hm'
  have T' := T.2.2 r l
  have mine : ∀ I ∈ (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid, I.2.1 a.party = some (.inl e) := by
    rcases hI : a.transcript.sid with _ | I
    · have c : a.transcript.past = [] := by simpa [Transcript.sid] using hI
      intro I u; rw [c] at u; cases u
      exact (if_pos (mem_sdiff.1 hon).1).trans (congrArg some (hears_own ha hh c))
    · intro I' u; cases (rid_cons hI).symm.trans u; exact i.own e a ha I hI
  refine leaves_bind (P := fun y : World G × State G => (∃ T, y.1 = { w with tables := T }) ∧ y.2 = s) ?_ ?_
  · unfold World.drawn
    rcases (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid with _ | I
    · exact ⟨⟨_, rfl⟩, rfl⟩
    · dsimp only; split_ifs
      exacts [⟨⟨_, rfl⟩, rfl⟩, fun _ => ⟨⟨_, rfl⟩, rfl⟩]
  rintro ⟨_, s₁⟩ ⟨⟨T₁, rfl⟩, e₁⟩
  obtain rfl : s = s₁ := e₁.symm
  refine leaves_bind (P := fun y : (ℕ → Pair) × State G => y.2 = s) ?_ ?_
  · split_ifs
    exacts [fun _ => rfl, rfl]
  rintro ⟨v, s₁⟩ e₁
  obtain rfl : s = s₁ := e₁.symm
  have step (a' : PrepRun G) (w' : World G) (e₀ : w'.runs = w.runs.set e a') (e₁ : a'.party = a.party)
      (e₂ : a'.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) (u : EarlyOk a') : Sane (w', s) :=
    i.early' ha e₀ e₁ (by rw [e₂]) u (fun c => by rw [hk] at c; cases c) (e₁ ▸ e₂ ▸ mine) (e₂ ▸ plain_cons pl)
  generalize k r l = q at T'
  cases q with
  | ask x _ => exact x.elim
  | fail => exact ⟨⟨step _ _ rfl rfl rfl nofun, List.Subset.refl _, List.prefix_rfl⟩, n, .inl rfl⟩
  | send m' f' =>
    exact ⟨⟨step _ _ rfl rfl rfl fun k' u => (by cases u; exact ⟨m', _, rfl, T'⟩), List.Subset.refl _, List.prefix_rfl⟩, n, .inl rfl⟩
  | done κ =>
    let b : PrepRun G := { heard a r p v with result := some κ }
    let w₁ : World G := { w with tables := T₁, runs := w.runs.set e b }
    obtain ⟨I, hI⟩ : ∃ I, b.transcript.sid = some I := by
      unfold Transcript.sid; rw [show b.transcript.past = r :: a.transcript.past from rfl, List.getLast?_eq_some_getLast (List.cons_ne_nil r a.transcript.past)]
      exact ⟨_, rfl⟩
    obtain ⟨p1, -, p3, p4, -⟩ := passedAt_spec w₁ I
    have hi : a.party ∈ b.transcript.afterCommit.task.parties ∪ b.transcript.afterCommit.task.receivers := by
      have u := T'.2; have v := (mem_sdiff.1 hon).1
      rw [Transcript.after_t, Task.after_old, Task.after_new]
      simp only [Helper, mem_sdiff, mem_union] at u v ⊢; tauto
    obtain ⟨I₁, hI₁, eI⟩ := rid_after hI hi
    have same (z : b.transcript.afterCommit.task.attempts = 0) : b.transcript.afterCommit = b.transcript :=
      Transcript.after_plain (Task.plain_of_tries ok (by rwa [Transcript.after_t, Task.after_tries] at z))
    show Leaves _ ((w₁.commit (mode (hooks fun _ => drawWideMask) fun _ _ _ => pure 0) b κ).run s)
    rw [pass_run _ _ _ _ hI]
    refine leaves_bind (leaves_both (enter_leaves _ (entryOf (passedAt w₁ I) I b κ) s hi (after_pass T'.1))
      (enter_names _ b κ s (n.mono p3) hI p4)) fun x ⟨u, v⟩ => ?_
    refine ⟨⟨(step b _ p1 rfl rfl nofun).add (d := b.transcript.afterCommit) u (b.transcript.after_t ▸ Task.Ok.after hG ok) (mem_sdiff.2 ⟨hi, (mem_sdiff.1 hon).2⟩)
      ⟨I₁, hI₁, e, b, eI.trans (mine I hI), ?_, rfl⟩ (fun z b' mb e₁ e₂ => ?_)
      fun z => (same z).symm ▸ plain_cons pl (i.plain.1 a (List.mem_of_getElem? ha)), u.tags.sub, p3⟩, v, .inl u.keys⟩
    · rw [p1]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1
    · obtain ⟨-, -, -, I', hI', e', a', v₁, v₂, v₃⟩ := i.late b' mb
      rw [same z] at e₂
      cases hI.symm.trans (e₂.symm.trans hI')
      cases (mine I hI).symm.trans (e₁ ▸ v₁)
      cases ha.symm.trans v₂
      rw [hk] at v₃; cases v₃
theorem host_leaves (hG : G.Ok) (x : Move G) (q : Quiet x) (i : Sane z) (n : Sound z.1 z.2) (o) {y} (d : Does o x z y z') :
    Next (place x) z z' := by
  obtain ⟨w, s⟩ := z
  let g : Keep.Fix' := fun | .inl z => o z | .inr z => ((Cell.law z).support_nonempty).some
  have same (u : Lasts (w, s) z' ∧ keys z'.2 = keys s) (v : Sound z'.1 z'.2) : Next none (w, s) z' := ⟨u.1, v, .inl u.2⟩
  cases x with
  | look => have := does_at (U := fun r => r.1.2 = w ∧ r.2 = s) d (Mch.at_pure ⟨rfl, rfl⟩)
            obtain ⟨w', s'⟩ := z'; obtain ⟨rfl, rfl⟩ := this; exact .refl i n
  | abort e =>
    have u := stop_moves (g := g) (e := e) (y := y) i d
    have v := (does_at d (at_stop o (fun a m => (i.early a m).1) e)).2.1
    exact same u (v ▸ n.mono u.1.passed)
  | start j t =>
    have u := start_moves (g := g) hG (j := j) (t := t) (y := y) i d
    have v := (does_at d (at_start o hG (fun a m => (i.early a m).1) j t)).2.1
    exact same u (v ▸ n.mono u.1.passed)
  | reply e r p => exact does_at (U := fun y => Next none (w, s) (y.1.2, y.2)) d (of_leaves o (reply_leaves hG i n q))
  | online x =>
    obtain ⟨w', s'⟩ := z'
    cases x with
    | ora z => have := does_at (U := fun r => r.1.2 = w ∧ r.2 = s) d (Mch.at_map (Mch.at_map (Mch.at_any fun _ => ⟨rfl, rfl⟩)))
               obtain ⟨rfl, rfl⟩ := this; exact .refl i n
    | look => have := does_at (U := fun r => r.1.2 = w ∧ r.2 = s) d (Mch.at_map (Mch.at_pure ⟨rfl, rfl⟩))
              obtain ⟨rfl, rfl⟩ := this; exact .refl i n
    | next e r p =>
      obtain ⟨rfl, u⟩ := does_after (U := fun y => Next (some e) (w, s) (w, y.2)) d (of_leaves o (next_leaves i n q))
      exact u
    | sign e ts m =>
      have u := wave_moves (g := g) (e := e) (ts := ts) (msg := m) (y := y) i d
      obtain ⟨rfl, v⟩ := does_after (U := fun y => Sound w y.2) d (of_leaves o (wave_names n e ts m))
      exact same u v

def Made (z : GameState G) (key : KeyInfo) : Prop := ∃ j d ρ, d.task = .keygen ρ ∧ Stored z.2.tags j d key ∧ Numbers z.1 d key
theorem Made.mono {key} (h : Made z key) (u : Lasts z z') : Made z' key :=
  let ⟨j, d, ρ, a, b, c⟩ := h; ⟨j, d, ρ, a, b.mono u.tags, numbers_mono c u.passed⟩
theorem count_lt {A : Type} {p : A → Bool} {l : List A} {a b : ℕ} (h : a < b) (ha : a < l.length) (u : p l[a]) :
    (l.take a).countP p < (l.take b).countP p := by
  have : (l.take (a + 1)).countP p = (l.take a).countP p + 1 := by
    rw [List.take_add_one, List.getElem?_eq_getElem ha, List.countP_append]; simp [u]
  exact (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) this.symm).trans_le ((List.take_sublist_take_left h).countP_le)
theorem made_at {w : World G} {d : Transcript G} {key ρ} (e : d.task = .keygen ρ) (h : Numbers w d key) :
    ∃ lt : key.runNo < w.committed.length, w.committed[key.runNo].1.1 matches .keygen _ := by
  obtain ⟨I, a, m, n, -⟩ := h
  have lt : key.runNo < (w.committed.map (·.1)).length := n ▸ List.idxOf_lt_length_iff.2 m
  refine ⟨by simpa using lt, ?_⟩
  have : (w.committed[key.runNo]'(by simpa using lt)).1 = I := by
    have := List.getElem_idxOf (xs := w.committed.map (·.1)) (x := I) (n ▸ lt)
    simpa [← n] using this
  obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 a
  rw [this, e]
theorem fit_congr {s : Finset (Party G)} {f} {l l' : Party G → Vals} (h : ∀ j ∈ s, l j = l' j) : fit G.point s f l = fit G.point s f l' := by
  have : (fun c => ∀ j ∈ s, l j = curve f c (G.point j)) = fun c => ∀ j ∈ s, l' j = curve f c (G.point j) :=
    funext fun c => propext (forall₂_congr fun j m => by rw [h j m])
  let F (p : (ℕ → Vals) → Prop) : Option (ℕ → Vals) := if h : ∃ c, p c then some h.choose else none
  exact congrArg F this
theorem made_same (hG : G.Ok) (i : Sane z) {key key'} (h : Made z key) (h' : Made z key') (e : key.keyNo = key'.keyNo) : key = key' := by
  obtain ⟨j, d, ρ, a, b, c⟩ := h
  obtain ⟨j', d', ρ', a', b', c'⟩ := h'
  have no : key.runNo = key'.runNo := by
    obtain ⟨l, u⟩ := made_at a c; obtain ⟨l', u'⟩ := made_at a' c'
    obtain ⟨-, -, -, -, n⟩ := c; obtain ⟨-, -, -, -, n'⟩ := c'
    rw [a] at n; rw [a'] at n'
    rcases lt_trichotomy key.runNo key'.runNo with v | v | v
    · exact absurd (n.1.symm.trans (e.trans n'.1)) (count_lt v l u).ne
    · exact v
    · exact absurd (n'.1.symm.trans (e.symm.trans n.1)) (count_lt v l' u').ne
  obtain ⟨I, u, u'⟩ := numbers_rid c c' no
  obtain ⟨t, r, r', past, rfl, rfl, l, v⟩ := stored_same hG i b b' u u'
  obtain rfl : t = .keygen ρ := a
  obtain ⟨_, _, ⟨⟩, q⟩ := b.puts.2.1
  obtain ⟨_, _, ⟨⟩, q'⟩ := b'.puts.2.1
  obtain ⟨-, -, -, -, n⟩ := c
  obtain ⟨-, -, -, -, n'⟩ := c'
  have co : coeffs (.keygen ρ : Task G) r.list = coeffs (.keygen ρ) r'.list :=
    congrArg (Option.getD · 0) (fit_congr fun j m => v j (mem_union_left _ m))
  cases key; cases key'
  obtain rfl := no
  obtain rfl := e
  obtain rfl := n.2.trans n'.2.symm
  obtain rfl := q.1.trans q'.1.symm
  obtain rfl := q.2.trans ((by rw [co]) : _ = _) |>.trans q'.2.symm
  rfl

structure Inv (z : GameState G) : Prop where
  (duty : Core.Inv z) (sane : Sane z) (sound : Sound z.1 z.2)
  handed : ∀ a ∈ early z, ∀ S key ρ, a.2.task = .reshare S key ρ → a.1 ∈ S → (a.1, key) ∈ pubs z
theorem inv_init : Inv (.init : GameState G) := ⟨⟨nofun, nofun, nofun, nofun, nofun, nofun, nofun⟩, sane_init, nofun, nofun⟩
theorem step (hG : G.Ok) (o) (x : Move G) (q : Quiet x) {y} (i : Inv z) (d : Does o x z y z') : Inv z' ∧ Approvals.Moved x z y z' ∧
    Next (place x) z z' ∧ pubs z ⊆ pubs z' := by
  obtain ⟨i', mv⟩ := Core.step hG x z y z' i.duty d
  have nx := host_leaves hG x q i.sane i.sound o d
  have eq {u v : GameState G} (h : pubs v = pubs u) : pubs u ⊆ pubs v := h ▸ List.Subset.refl _
  have eq' {u v : GameState G} (h : v.2 = u.2) : pubs u ⊆ pubs v := eq (by unfold pubs; rw [h])
  have sub : pubs z ⊆ pubs z' := by
    cases x with
    | look => exact eq (congrArg pubs mv)
    | abort e => exact eq' mv.2
    | start j t => exact eq' mv.1
    | reply e r p =>
      rcases mv with u | ⟨j, d, -, -, u | u⟩
      exacts [eq' u.2.2, eq' u.1, eq u.2.2.2.1]
    | online x =>
      cases x with
      | ora _ => exact eq (congrArg pubs mv)
      | look => exact eq (congrArg pubs mv)
      | sign e ts m => exact eq mv.2.1
      | next e r p =>
        rcases mv.2 with u | ⟨j, d, -, -, -, u⟩
        · exact eq (congrArg pubs u.2)
        · split_ifs at u
          · obtain ⟨key, e, -⟩ := u; exact e ▸ List.subset_cons_self _ _
          · exact eq u
  refine ⟨⟨i', nx.lasts.sane, nx.sound, fun a m S key ρ e h => ?_⟩, mv, nx, sub⟩
  have old (u : early z' = early z) := sub (i.handed a (u ▸ m) S key ρ e h)
  cases x with
  | look => exact old (by rw [show z' = z from mv])
  | abort e => exact old mv.1
  | start j t =>
    rcases (does_at d (at_start o hG i.duty.waits j t)).2.2.2 with u | u
    · exact old u.2
    rcases List.mem_append.1 (show a ∈ early z ++ [(j, ⟨t, []⟩)] from u.2.1 ▸ m) with m | m
    · exact sub (i.handed a m S key ρ e h)
    obtain rfl := List.mem_singleton.1 m
    obtain rfl : t = _ := e
    have c := u.2.2.2.2
    simp only [State.share, if_pos (show j ∈ (Task.reshare S key ρ : Task G).parties from h), Option.isSome_map, List.find?_isSome,
      decide_eq_true_eq] at c
    obtain ⟨y, my, e₁, e₂⟩ := c
    exact sub (List.mem_map.2 ⟨y, my, Prod.ext e₁ e₂⟩)
  | reply c r p =>
    rcases mv with u | ⟨j, d, u, v, -⟩
    · exact old u.2.1
    rcases List.mem_or_eq_of_mem_set (v ▸ m) with m | rfl
    · exact sub (i.handed a m S key ρ e h)
    · exact sub (i.handed (j, d) (List.mem_of_getElem? u) S key ρ e h)
  | online x => cases x with
    | ora z => exact old (by rw [show z' = _ from mv])
    | look => exact old (by rw [show z' = z from mv])
    | sign e ts m => exact old mv.1
    | next e r p => exact old mv.1
end MoulinMajority.Lineage
