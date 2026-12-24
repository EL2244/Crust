import MoulinHelped.Approvals.Proof.Wire
import MoulinHelped.Proof.RealNWalk
noncomputable section
namespace MoulinHelped.Approvals.Exact
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals.Core MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Linking.Keep.Core MoulinMajority
open MoulinHelped.Approvals (honest)
open MoulinHelped.Linking.Keep (Fix' heard_open rid_cons)
open Common.Hop (leaves_bind leaves_map leaves_true)
open MoulinHelped.ByteMove.Tie MoulinHelped.ByteBlame.Road MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Linking.Keep.Core
variable {G : Setup} {β : Type} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {z z' : GameState G}

def fix (o : Oracles) : Fix' | .inl x => o x | .inr c => (Cell.law c).support_nonempty.choose
theorem take_open {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {tags apart m b f r p q} (w : a.wait = some f) (h : a.log.head? = some (m, b))
    (u : a.take tags apart r p = some (.inr q)) : let l := if m.spread then p.received false else r.list
    q = f r l ∧ (m.lists → l a.party = b.entry a.party) ∧
      ∀ j ∈ m.echo.erase a.party, j ∉ G.corrupt → ∃ τ ∈ tags, τ.1 = j ∧ τ.2.1 = a.transcript ∧ τ.2.2 a.party = l j := by
  simp only [Run.take, w, h, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at u
  generalize (if m.spread then p.received false else r.list) = l at u ⊢
  split_ifs at u with c
  generalize hs : Finset.min (α := Party G) _ = mn at u
  rcases mn with _ | j
  swap; · cases u
  refine ⟨(Sum.inr.inj u).symm, fun v => by_contra fun v' => c ⟨v, v'⟩, fun j mj hj => by_contra fun v => ?_⟩
  exact (filter_eq_empty_iff.1 (Finset.min_eq_top.1 hs)) mj (.inr ⟨hj, .inr fun τ mτ x => v ⟨τ, mτ, x⟩⟩)
theorem hears_open {w : World G} {e a r p q} (ha : w.runs[e]? = some a) (hh : w.hears e r p = some (.inr q)) :
    a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p = some (.inr q) ∧ (a.transcript.past = [] → r.nonces a.party = .inl e) := by
  rcases hy : a.take w.tags (fun j => a.transcript.past.length = 2 ∧ w.KeysDiffer a j) r p with _ | y
  · simp [World.hears, ha, hy] at hh
  simp only [World.hears, ha, hy, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hh
  split_ifs at hh with c
  exact ⟨by rw [hh], fun n => by_contra fun v => c ⟨by rw [n]; rfl, fun u => v u.1⟩⟩
theorem next_does {e : ℕ} {r : Broadcast G} {p y} (i : Sane z) (pl : r.request.1 = [])
    (h : Does o (.online (.next e r p)) z y z') : Lasts z z' ∧ (keys z'.2 = keys z.2 ∨ z'.2.runs.length = z.2.runs.length ∧
      ∃ (a : OnlineRun G) (key : KeyInfo), z'.2.runs[e]? = some a ∧ keys z'.2 = (a.party, key) :: keys z.2 ∧ Stored z'.2.tags a.party a.transcript key) := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Lasts z x.2 ∧ (keys x.2.2 = keys z.2 ∨ x.2.2.runs.length = z.2.runs.length ∧
    ∃ (a : OnlineRun G) (key : KeyInfo), x.2.2.runs[e]? = some a ∧ keys x.2.2 = (a.party, key) :: keys z.2 ∧ Stored x.2.2.tags a.party a.transcript key)) ?_ _ h
  obtain ⟨w, s⟩ := z
  show Leaves _ (_ <$> ((State.answer realHooks (.next e r p) s) >>= fun x => pure ((x.1, w), x.2)))
  refine leaves_map' (P := fun x : (Response G × World G) × State G => x.1.2 = w ∧ Lasts (w, s) (w, x.2) ∧ (keys x.2 = keys s ∨ x.2.runs.length = s.runs.length ∧
    ∃ (a : OnlineRun G) (key : KeyInfo), x.2.runs[e]? = some a ∧ keys x.2 = (a.party, key) :: keys s ∧ Stored x.2.tags a.party a.transcript key))
    (leaves_bind (P := fun x : Response G × State G => Lasts (w, s) (w, x.2) ∧ (keys x.2 = keys s ∨ x.2.runs.length = s.runs.length ∧
    ∃ (a : OnlineRun G) (key : KeyInfo), x.2.runs[e]? = some a ∧ keys x.2 = (a.party, key) :: keys s ∧ Stored x.2.tags a.party a.transcript key)) ?_ fun x u => ⟨rfl, u⟩) fun x u => by
      obtain ⟨⟨y, w'⟩, s'⟩ := x; obtain ⟨rfl, u⟩ := u; exact u
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact ⟨.refl i, .inl rfl⟩
  rcases hu : a.take s.tags (fun _ => False) r p with _ | u <;> simp only [State.answer, ha, hu]
  · exact ⟨.refl i, .inl rfl⟩
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨A, ok, hon, I, hI, -⟩ := i.late a (List.mem_of_getElem? ha)
  let a₁ : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
  have rid : a₁.transcript.sid = a.transcript.sid := (rid_cons hI).trans (Option.mem_def.1 hI).symm
  rcases u with x | q
  · exact ⟨⟨i.set (a' := a₁) ha rfl rfl rid (Nat.le_succ _) ⟨⟨nofun, A.ok.kept⟩, nofun⟩ (.inl rfl) (.inl rfl) (plain_cons pl) (fun _ => rfl) fun _ => .inl,
      List.Subset.refl _, List.prefix_rfl⟩, .inl rfl⟩
  obtain ⟨k, m, b, hk, hm, -⟩ := take_some hu
  obtain ⟨rfl, mine, lg⟩ := take_open hk hm hu
  obtain ⟨m', b', hm', gd⟩ := A.ok.wait k hk
  rw [hm] at hm'; cases hm'
  obtain ⟨m', b', hm', ls, tg⟩ := A.more k hk
  rw [hm] at hm'; cases hm'
  refine leaves_mono (settle_leaves _ (a := a₁) (s := { s with runs := s.runs.set e a₁ }) (List.getElem?_set_self lt) ⟨nofun, A.ok.kept⟩ rfl
    (gd r _ fun c => by simp [c]) (ls.2 r _ fun c => by simp [c])) fun y u => ?_
  obtain ⟨a', e₀, e₁, e₂, wt⟩ := u.runs
  replace e₀ : y.2.runs = s.runs.set e a' := e₀.trans (List.set_set ..)
  refine ⟨⟨i.set ha e₀ e₁ (e₂ ▸ rid) (e₂ ▸ Nat.le_succ _) wt (e₁ ▸ e₂ ▸ u.tags) (.inr (e₂ ▸ Nat.lt_succ_self _))
    (e₂ ▸ plain_cons pl) (fun c => by rw [hk] at c; cases c) fun _ m => .inl (u.side ▸ m), u.tags.sub, List.prefix_rfl⟩, u.keys.imp_right fun ⟨_, key, e₃, put⟩ => ⟨by simp [e₀], a', key, by simp [e₀, lt], e₁ ▸ e₃, ?_⟩⟩
  have last : a.transcript.past.length + 1 = lastAt a.transcript.task := stores_last put.1
  obtain ⟨l₁, l₂, l₃, -⟩ := ls.1 last
  rw [e₁, e₂]
  refine ⟨ok, mem_sdiff.2 ⟨put.2.1, (mem_sdiff.1 hon).2⟩, put, plain_cons pl (i.plain.2 a (List.mem_of_getElem? ha) (stores_tries put.1)), r, a.transcript.past, rfl, last, fun j mj => ?_⟩
  by_cases c : j = a.party
  · exact ⟨_, u.tags.sub (tg (l₁ ▸ put.2.1)), c.symm, rfl, by rw [c]; simpa [l₃] using (mine l₂).symm⟩
  · have mj' : j ∈ m.echo.erase a.party := mem_erase.2 ⟨c, l₁ ▸ (mem_sdiff.1 mj).1⟩
    obtain ⟨τ, mτ, v⟩ := lg j mj' (mem_sdiff.1 mj).2
    exact ⟨τ, u.tags.sub mτ, v.1, v.2.1, by simpa [l₃] using v.2.2⟩
theorem reply_does (hG : G.Ok) {e : ℕ} {r : Broadcast G} {p y} (i : Sane z) (pl : r.request.1 = [])
    (h : Does o (.reply e r p) z y z') : Lasts z z' ∧ keys z'.2 = keys z.2 := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Lasts z x.2 ∧ keys x.2.2 = keys z.2) ?_ _ h
  obtain ⟨w, s⟩ := z
  refine leaves_map' (P := fun x : (Response G × World G) × State G => Lasts (w, s) (x.1.2, x.2) ∧ keys x.2 = keys s) ?_ fun _ u => u
  rcases hh : w.hears e r p with _ | q
  · rw [answer_reply_none _ _ _ hh]; exact ⟨.refl i, rfl⟩
  obtain ⟨a, ha⟩ : ∃ a, w.runs[e]? = some a := (hears_some hh).imp fun _ u => u.1
  rcases q with x | q
  · rw [answer_reply_word _ _ _ ha hh]
    exact ⟨⟨i.early' ha rfl rfl rfl nofun (fun _ => rfl) (i.own e a ha) id, List.Subset.refl _, List.prefix_rfl⟩, rfl⟩
  obtain ⟨hu, own⟩ := hears_open ha hh
  obtain ⟨k, m, b, hk, hm, -⟩ := take_some hu
  obtain ⟨rfl, -⟩ := take_open hk hm hu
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
  obtain ⟨E, ok, hon⟩ := i.early a (List.mem_of_getElem? ha)
  obtain ⟨m', b', hm', T⟩ := E k hk
  rw [hm] at hm'; cases hm'
  have T' := T.2.2 r (if m.spread then p.received false else r.list)
  have mine : ∀ I ∈ (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid, I.2.1 a.party = some (.inl e) := by
    rcases hI : a.transcript.sid with _ | I
    · have n : a.transcript.past = [] := by simpa [Transcript.sid] using hI
      intro I u; rw [n] at u; cases u
      exact (if_pos (mem_sdiff.1 hon).1).trans (congrArg some (own n))
    · intro I' u; cases (rid_cons hI).symm.trans u; exact i.own e a ha I hI
  have step (a' : PrepRun G) (w' : World G) (e₀ : w'.runs = w.runs.set e a') (e₁ : a'.party = a.party)
      (e₂ : a'.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) (u : EarlyOk a') : Sane (w', s) :=
    i.early' ha e₀ e₁ (by rw [e₂]) u (fun c => by rw [hk] at c; cases c) (e₁ ▸ e₂ ▸ mine) (e₂ ▸ plain_cons pl)
  generalize k r _ = q at T'
  unfold heard
  dsimp only
  generalize ((⟨_, _, ∅⟩ : Private G), v) = o
  cases q with
  | ask x _ => exact x.elim
  | fail => exact ⟨⟨step _ _ rfl rfl rfl nofun, List.Subset.refl _, List.prefix_rfl⟩, rfl⟩
  | send m' f' =>
    exact ⟨⟨step _ _ rfl rfl rfl fun k' u => (by cases u; exact ⟨m', _, rfl, T'⟩), List.Subset.refl _, List.prefix_rfl⟩, rfl⟩
  | done κ =>
    let b : PrepRun G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none, own := o, result := some κ }
    let w₁ : World G := { w with runs := w.runs.set e b, tables := tb }
    obtain ⟨I, hI⟩ : ∃ I, b.transcript.sid = some I := by
      unfold Transcript.sid; rw [List.getLast?_eq_some_getLast (List.cons_ne_nil r a.transcript.past)]; exact ⟨_, rfl⟩
    obtain ⟨p1, -, p3, -⟩ := passedAt_spec w₁ I
    have hi : a.party ∈ b.transcript.afterCommit.task.parties ∪ b.transcript.afterCommit.task.receivers := by
      have u := T'.2; have v := (mem_sdiff.1 hon).1
      rw [Transcript.after_t, Task.after_old, Task.after_new]
      simp only [Leaver, mem_sdiff, mem_union] at u v ⊢; tauto
    obtain ⟨I₁, hI₁, eI⟩ := rid_after hI hi
    have same (z : b.transcript.afterCommit.task.attempts = 0) : b.transcript.afterCommit = b.transcript :=
      Transcript.after_plain (Task.plain_of_tries ok (by rwa [Transcript.after_t, Task.after_tries] at z))
    show Leaves _ ((w₁.commit μ₀ b κ).run _)
    rw [pass_run _ _ _ _ hI]
    refine leaves_bind (enter_leaves _ (entryOf (passedAt w₁ I) I b κ) _ hi (after_pass T'.1)) fun x u => ?_
    refine ⟨⟨(step b _ p1 rfl rfl nofun).add (d := b.transcript.afterCommit) u (b.transcript.after_t ▸ Task.Ok.after hG ok) (mem_sdiff.2 ⟨hi, (mem_sdiff.1 hon).2⟩)
      ⟨I₁, hI₁, e, b, eI.trans (mine I hI), ?_, rfl⟩ (fun z b' mb e₁ e₂ => ?_)
      fun z => (same z).symm ▸ plain_cons pl (i.plain.1 a (List.mem_of_getElem? ha)), u.tags.sub, p3⟩, u.keys⟩
    · rw [p1]; exact List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1
    · obtain ⟨-, -, -, I', hI', e', a', v₁, v₂, v₃⟩ := i.late b' mb
      rw [same z] at e₂
      cases hI.symm.trans (e₂.symm.trans hI')
      cases (mine I hI).symm.trans (e₁ ▸ v₁)
      cases ha.symm.trans v₂
      rw [hk] at v₃; cases v₃
theorem brief_real {c : ℕ} {x : Vals} {p : PostCommit G Unit} {s : State G} {a : OnlineRun G} (h : s.runs[c]? = some a) (g : Storeless p) :
    Leaves (fun r => ByteMove.Tie.Briefs s c a r.2) (State.fastSettle realHooks c x p s) := by
  have same : ByteMove.Tie.Briefs s c a s := ⟨⟨a.log, by
    obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h; exact (List.set_getElem_self lt).symm⟩, rfl, rfl, fun _ => .inl⟩
  induction p generalizing s with
  | done => exact same
  | fail => exact same
  | send m k _ =>
    simp only [State.fastSettle, h, Option.elim]
    refine leaves_map' (P := fun r : Vals × State G => r.2.runs = s.runs ∧ r.2.tags = s.tags ∧ keys r.2 = keys s ∧ r.2.fast.waits = s.fast.waits) ?_
      fun ⟨v, s'⟩ u => ⟨⟨_, congrArg (List.set · c _) u.1⟩, u.2.1, u.2.2.1, fun y m => (List.mem_cons.1 m).symm.imp (u.2.2.2 ▸ id) fun e => by rw [e]; exact ⟨rfl, g⟩⟩
    show Leaves _ (State.padded a m x s)
    unfold State.padded; dsimp only; split_ifs
    exacts [leaves_bind (leaves_true _) fun _ _ => ⟨rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩]
  | ask z k ih =>
    simp only [State.fastSettle, h, Option.elim]
    refine leaves_bind (p := s.serve a z) (serve_leaves s a z) fun r ⟨e₁, e₂, e₄, e₃⟩ => ?_
    have h' : r.2.runs[c]? = some a := e₁ ▸ h
    refine leaves_mono (ih r.1 h' (g.2 r.1) ⟨⟨a.log, by
      obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 h'; exact (List.set_getElem_self lt).symm⟩, rfl, rfl, fun _ => .inl⟩)
      fun r' u => ⟨e₁ ▸ u.runs, u.tags.trans e₂, u.keys.trans ?_, e₄ ▸ u.side⟩
    have := g.1
    cases z <;> first | exact e₃ | cases this
theorem brief_does {e ts msg v y} (i : Sane z) (h : Does o (.online (.fastSign e ts msg v)) z y z') : Lasts z z' ∧ keys z'.2 = keys z.2 := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Lasts z x.2 ∧ keys x.2.2 = keys z.2) ?_ _ h
  obtain ⟨w, s⟩ := z
  show Leaves _ (_ <$> ((State.answer realHooks (.fastSign e ts msg v) s) >>= fun x => pure ((x.1, w), x.2)))
  refine leaves_map' (P := fun x : (Response G × World G) × State G => Lasts (w, s) (x.1.2, x.2) ∧ keys x.2 = keys s)
    (leaves_bind (P := fun x : Response G × State G => Lasts (w, s) (w, x.2) ∧ keys x.2 = keys s) ?_ fun _ u => u) fun _ u => u
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact ⟨.refl i, rfl⟩
  rcases hp : a.result with _ | _ | pool <;> simp only [State.answer, ha, hp]
  · exact ⟨.refl i, rfl⟩
  · exact ⟨.refl i, rfl⟩
  generalize (s.attemptsSpent + if a.transcript.task.IsSpender a.party then ts.length else 0) = met
  split_ifs with c
  swap; · exact ⟨.refl i, rfl⟩
  obtain ⟨A, ok, hon, I, hI, sp⟩ := i.late a (List.mem_of_getElem? ha)
  obtain ⟨S, K, ht⟩ := A.ok.kept pool hp
  have n : a.transcript.task.attempts ≠ 0 := by
    rw [ht] at ok ⊢
    have : 4 ≤ K.attempts := ok.2.2.2.1
    show K.attempts ≠ 0; omega
  generalize hl : ({ pool with image := fun τ => if τ ∈ ts then none else pool.image τ } : ReadyBatch) = left
  let a' : OnlineRun G := { a with result := some (some left) }
  let b : OnlineRun G := ⟨a.party, ⟨a.transcript.task, { request := (ts, msg), fast := true } :: a.transcript.past⟩, a.own, [], none, none⟩
  have i₁ : Sane (w, { s with attemptsSpent := met, runs := s.runs.set e a' }) := i.set (a' := a') ha rfl rfl rfl le_rfl
    ⟨⟨A.ok.wait, fun _ u => by cases u; exact ⟨S, K, hl ▸ ht⟩⟩, A.more⟩ (.inl rfl) (.inl rfl) id id fun _ => .inl
  have i₂ : Sane (w, { s with attemptsSpent := met, runs := s.runs.set e a' ++ [b] }) := i₁.add (j := a.party) (d := b.transcript)
    ⟨⟨b, rfl, rfl, rfl, ⟨nofun, nofun⟩, nofun⟩, .inl rfl, rfl, rfl⟩ ok hon ⟨I, rid_cons hI, sp⟩ (fun c => (n c).elim) fun c => (n c).elim
  have hb : (s.runs.set e a' ++ [b])[s.runs.length]? = some b := by simp
  refine leaves_mono (brief_real (a := b) hb storeless_short) fun x u => ?_
  obtain ⟨log, r⟩ := u.runs
  exact ⟨⟨i₂.set hb r rfl rfl le_rfl ⟨⟨nofun, nofun⟩, nofun⟩ (.inl u.tags) (.inl u.tags) id id
    fun y m => (u.side y m).imp_right fun v => ⟨v.1, v.2, rfl, n⟩, u.tags ▸ List.Subset.refl _, List.prefix_rfl⟩, u.keys⟩
theorem onward_does {e r v y} (i : Sane z) (pl : r.request.1 = []) (h : Does o (.online (.fastNext e r v)) z y z') :
    Lasts z z' ∧ keys z'.2 = keys z.2 := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Lasts z x.2 ∧ keys x.2.2 = keys z.2) ?_ _ h
  obtain ⟨w, s⟩ := z
  show Leaves _ (_ <$> ((State.answer realHooks (.fastNext e r v) s) >>= fun x => pure ((x.1, w), x.2)))
  refine leaves_map' (P := fun x : (Response G × World G) × State G => Lasts (w, s) (x.1.2, x.2) ∧ keys x.2 = keys s)
    (leaves_bind (P := fun x : Response G × State G => Lasts (w, s) (w, x.2) ∧ keys x.2 = keys s) ?_ fun _ u => u) fun _ u => u
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact ⟨.refl i, rfl⟩
  rcases hk : s.fast.waits.lookup e with _ | k <;> simp only [State.answer, ha, hk]
  · exact ⟨.refl i, rfl⟩
  obtain ⟨l₁, l₂, ek, -⟩ := List.lookup_eq_some_iff.1 hk
  obtain ⟨st, b, mb, wn, n⟩ := i.side (e, k) (by simp [ek])
  cases ha.symm.trans mb
  obtain ⟨A, -, -, I, hI, -⟩ := i.late a (List.mem_of_getElem? ha)
  have no (k') (u : k' ∈ a.wait) : False := by rw [wn] at u; cases u
  refine leaves_mono (brief_real (a := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ })
    (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) (st r 0)) fun x u => ?_
  obtain ⟨log, e₀⟩ := u.runs
  exact ⟨⟨i.set ha (e₀.trans (List.set_set ..)) rfl ((rid_cons hI).trans (Option.mem_def.1 hI).symm) (Nat.le_succ _)
    ⟨⟨fun k' u => (no k' u).elim, A.ok.kept⟩, fun k' u => (no k' u).elim⟩ (.inl u.tags) (.inl u.tags) (plain_cons pl) id
    fun y m => (u.side y m).imp List.mem_of_mem_filter fun v => ⟨v.1, v.2, wn, n⟩, u.tags ▸ List.Subset.refl _, List.prefix_rfl⟩, u.keys⟩
theorem acts_lasts (hG : G.Ok) (i : Sane z) {x y} (a : Acts o h x z y z') (n : ∀ l r p, x ≠ .step l r p) : Lasts z z' := by
  have same (e : z' = z) : Lasts z z' := by rw [e]; exact .refl i
  cases x with
  | ora => exact same a.2
  | count => exact same a.2
  | look => exact same a.2.2
  | start => exact (start_moves (g := fix o) hG i a).1
  | sign => exact (wave_moves (g := fix o) i a).1
  | step => exact (n _ _ _ rfl).elim
  | abort => exact a.elim same fun ⟨_, _, a⟩ => (stop_moves (g := fix o) i a).1
  | audit => exact same a
  | sec => exact same a.2
  | fastSign => exact let ⟨_, a⟩ := a; (brief_does i a).1
  | peek => exact same a
  | owed => exact same a
theorem step_lasts (hG : G.Ok) (i : Sane z) {l : Link G} {r p y} (a : Acts o h (.step l r p) z y z') (pl : r.request.1 = []) :
    Lasts z z' ∧ (keys z'.2 = keys z.2 ∨ ∃ (e : ℕ) (a : OnlineRun G) (key : KeyInfo), l.runBelow = .inr e ∧ z'.2.runs[e]? = some a ∧
      keys z'.2 = (a.party, key) :: keys z.2 ∧ Stored z'.2.tags a.party a.transcript key) := by
  have a' := Wire.acts_step a
  rcases e : l.runBelow with e' | e' <;> rw [e] at a'
  · exact let ⟨_, a⟩ := a'; (reply_does hG i pl a).imp_right .inl
  exact a'.elim (fun ⟨_, a⟩ => (onward_does i pl a).imp_right .inl) fun a => (next_does i pl a).imp_right fun v => v.imp_right fun ⟨_, a, key, u⟩ => ⟨e', a, key, rfl, u⟩
abbrev Stepless (p : Prog (Vault G) Vault.Reply β) : Prop := Walk (fun x => ∀ l r q, x ≠ .step l r q) (fun _ => True) p
theorem stepless_of {P} {p : Prog (Vault G) Vault.Reply β} (w : Walk (fun v => ∀ a, touch v a → False) P p) : Stepless p := by
  induction p with
  | ret a => trivial
  | draw q f ih => exact fun a => ih a (w a)
  | ask x f ih => exact ⟨by rintro l r q rfl; exact w.1 _ rfl, fun y => ih y (w.2 y)⟩
theorem path_lasts (hG : G.Ok) {p : Prog (Vault G) Vault.Reply β} {b} (w : Stepless p) (d : Path (Acts o h) p z b z') (i : Sane z) : Lasts z z' := by
  induction p generalizing z with
  | ret a => rw [d.2]; exact .refl i
  | draw p f ih => obtain ⟨a, d⟩ := d; exact ih a (w a) d i
  | ask x f ih => obtain ⟨y, z₁, a, d⟩ := d; have u := acts_lasts hG i a w.1; exact u.trans (ih y (w.2 y) d u.sane)
def Sl (p : W G β) : Prop := ∀ s, Stepless (p s)
theorem sl_bind {α : Type} {p : W G α} {f : α → W G β} (u : Sl p) (v : ∀ a, Sl (f a)) : Sl (p >>= f) := fun s => (u s).bind fun ⟨a, s'⟩ _ => by
  cases a
  exacts [trivial, v _ s']
theorem sl_pres {p : W G β} {R} (u : Pres (fun _ => False) (fun _ => True) p R) : Sl p := fun s => stepless_of (u s trivial)
theorem sl_down {x : Vault G} (n : ∀ l r q, x ≠ .step l r q) : Sl (down x) := fun _ => ⟨n, fun _ => trivial⟩
theorem answer_stepless {s : Wires G} (x : ByteMove G) (nr : ∀ c a b, x ≠ .reply c a b) (i : Quiet s s) : Stepless (s.answer k x) := by
  have put (l : Link G) (c x) : Sl (l.put c x) := sl_pres (pres_put (fun _ _ _ => trivial) x)
  have fail : Sl (failure : W G Bytes) := fun _ => trivial
  by_cases hx : (∃ c, x = .abort c) ∨ ∃ c a, x = .sign c a
  swap; · exact stepless_of (answer_quiet x nr i fun u => (hx u).elim)
  rcases hx with ⟨c, rfl⟩ | ⟨c, data, rfl⟩
  · show Walk _ _ ((match s.links[c]? with
      | some l => need' l.isOpen >>= fun _ => modify (fun s => { s with links := s.links.set c { l with isOpen := false } }) >>= fun _ =>
          down (.abort l) >>= fun y => match y with | some y => pure y | _ => failure
      | _ => failure : W G Bytes) s)
    rcases s.links[c]? with _ | l
    · trivial
    refine sl_bind (sl_pres pres_need) (fun _ => sl_bind (sl_pres (pres_modify fun _ _ => trivial)) fun _ => sl_bind (sl_down fun _ _ _ e => by cases e) fun y => ?_) s
    cases y
    exacts [fail, sl_pres pres_ret]
  · rw [Wires.answer, MoulinHelped.act]
    refine (show ∀ f : Wires G → W G Bytes, Sl (f s) → Stepless ((get >>= f) s) from fun _ h => h s) _ ?_
    split
    swap; · exact fail
    split
    swap; · exact fail
    refine sl_bind (sl_pres pres_need) fun _ => sl_bind (sl_down fun _ _ _ e => by cases e) fun _ => ?_
    refine sl_bind (sl_pres pres_hash) fun _ => ?_
    split_ifs <;> refine sl_bind (sl_down fun _ _ _ e => by cases e) fun y => ?_ <;> dsimp only <;> split
    all_goals first | exact sl_bind (sl_pres (pres_set trivial)) fun _ => put _ _ _ | exact fail
end MoulinHelped.Approvals.Exact
