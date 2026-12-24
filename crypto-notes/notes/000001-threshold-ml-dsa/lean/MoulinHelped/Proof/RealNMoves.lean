import MoulinHelped.Proof.LinkActWave
import MoulinHelped.Proof.LinkKeepAfter
import MoulinHelped.Proof.RealNSane
open MoulinHelped.Approvals
noncomputable section
namespace MoulinHelped.ByteMove.Tie
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped MoulinHelped.Approvals.Core MoulinHelped.Linking MoulinHelped.Linking.Core MoulinHelped.Linking.Keep.Core
open MoulinHelped.Approvals (honest)
open MoulinHelped.Linking.Keep (Fix' heard_open rid_cons)
open Common.Hop (leaves_bind leaves_map leaves_true)
variable {G : Setup} {g : Fix'} {z z' : GameState G}

structure Stored (tags : List (Tag G)) (j : Party G) (d : Transcript G) (key : KeyInfo) : Prop where
  (ok : d.task.Ok) (seat : j ∈ d.task.testers \ G.corrupt) (puts : Puts j d key) (plain : Plain d)
  heard : ∃ r past, d.past = r :: past ∧ past.length + 1 = lastAt d.task ∧
    ∀ h ∈ d.task.testers \ G.corrupt, ∃ τ ∈ tags, τ.1 = h ∧ τ.2.1 = ⟨d.task, past⟩ ∧ τ.2.2 j = r.list h
theorem Stored.mono {tags tags' : List (Tag G)} {j d key} (h : Stored tags j d key) (u : tags ⊆ tags') : Stored tags' j d key :=
  ⟨h.ok, h.seat, h.puts, h.plain, let ⟨r, past, e, l, v⟩ := h.heard; ⟨r, past, e, l, fun i m => let ⟨τ, m', x⟩ := v i m; ⟨τ, u m', x⟩⟩⟩
structure Lasts (z z' : GameState G) : Prop where
  (sane : Sane z') (tags : z.2.tags ⊆ z'.2.tags) (passed : z.1.committed <+: z'.1.committed)
theorem Lasts.refl (i : Sane z) : Lasts z z := ⟨i, List.Subset.refl _, List.prefix_rfl⟩
theorem heard_own {H O Q β : Type} {R : Q → Type} {a : Run G H O Q R β} {m b f r p q} (w : a.wait = some f)
    (h : a.log.head? = some (m, b)) (u : a.heard r p = some (.inr q)) (l : m.lists = true) (s : m.spread = false) :
    r.list a.party = b.entry a.party := by
  by_contra n
  simp [Run.heard, Run.take, w, h, l, s, n] at u
theorem stores_last {t : Task G} {j n} (h : Approvals.Stores t j n) : n + 1 = lastAt t := by
  cases t
  exacts [by rw [show n = 30 from h]; rfl, h.elim, by rw [h.2]; rfl]
theorem stores_tries {t : Task G} {j n} (h : Approvals.Stores t j n) : t.attempts = 0 := by
  cases t
  exacts [rfl, h.elim, rfl]
theorem plain_cons {d : Transcript G} {r : Broadcast G} (n : r.request.1 = []) (h : Plain d) : Plain ⟨d.task, r :: d.past⟩ :=
  List.forall_mem_cons.2 ⟨n, h⟩
theorem next_moves {e : ℕ} {r : Broadcast G} {p y} (i : Sane z) (pl : r.request.1 = []) (lg : ∀ a ∈ z.2.runs[e]?, Logged a z.2.tags (fun _ => True) r p)
    (h : Keep.Moves g (.next e r p) z y z') : Lasts z z' ∧ (keys z'.2 = keys z.2 ∨ z'.2.runs.length = z.2.runs.length ∧
      ∃ (a : OnlineRun G) (key : KeyInfo), z'.2.runs[e]? = some a ∧ keys z'.2 = (a.party, key) :: keys z.2 ∧ Stored z'.2.tags a.party a.transcript key) := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Lasts z x.2 ∧ (keys x.2.2 = keys z.2 ∨ x.2.2.runs.length = z.2.runs.length ∧
    ∃ (a : OnlineRun G) (key : KeyInfo), x.2.2.runs[e]? = some a ∧ keys x.2.2 = (a.party, key) :: keys z.2 ∧ Stored x.2.2.tags a.party a.transcript key)) ?_ _ h
  obtain ⟨w, s⟩ := z
  rcases ha : s.runs[e]? with _ | a
  · simp only [StepCall.answer, ha]; exact ⟨.refl i, .inl rfl⟩
  rcases hu : a.heard r p with _ | u <;> simp only [StepCall.answer, ha, hu]
  · exact ⟨.refl i, .inl rfl⟩
  have lt := (List.getElem?_eq_some_iff.1 ha).1
  obtain ⟨A, ok, hon, I, hI, -⟩ := i.late a (List.mem_of_getElem? ha)
  let a₁ : OnlineRun G := { a with wait := none, transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ }
  have rid : a₁.transcript.sid = a.transcript.sid := (rid_cons hI).trans (Option.mem_def.1 hI).symm
  rcases u with x | q
  · exact ⟨⟨i.set (a' := a₁) ha rfl rfl rid (Nat.le_succ _) ⟨⟨nofun, A.ok.kept⟩, nofun⟩ (.inl rfl) (.inl rfl) (plain_cons pl) (fun _ => rfl) fun _ => .inl,
      List.Subset.refl _, List.prefix_rfl⟩, .inl rfl⟩
  obtain ⟨k, m, b, hk, hm, -⟩ := take_some hu
  obtain ⟨rfl, bad⟩ := (heard_open hk hm).2 q hu
  obtain ⟨m', b', hm', gd⟩ := A.ok.wait k hk
  rw [hm] at hm'; cases hm'
  obtain ⟨m', b', hm', ls, tg⟩ := A.more k hk
  rw [hm] at hm'; cases hm'
  refine leaves_map' (settle_leaves _ (a := a₁) (s := { s with runs := s.runs.set e a₁ }) (List.getElem?_set_self lt) ⟨nofun, A.ok.kept⟩ rfl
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
  · exact ⟨_, u.tags.sub (tg (l₁ ▸ put.2.1)), c.symm, rfl, c ▸ (heard_own hk hm hu l₂ l₃).symm⟩
  · have mj' : j ∈ m.echo.erase a.party := mem_erase.2 ⟨c, l₁ ▸ (mem_sdiff.1 mj).1⟩
    obtain ⟨-, τ, mτ, v⟩ := lg a ha _ hm j mj' (bad j mj') (mem_sdiff.1 mj).2
    exact ⟨τ, u.tags.sub mτ, v.1, v.2.1, by simpa [l₃] using v.2.2⟩
theorem rid_after {d : Transcript G} {I j} (h : d.sid = some I) (m : j ∈ d.afterCommit.task.parties ∪ d.afterCommit.task.receivers) :
    ∃ I' ∈ d.afterCommit.sid, I'.2.1 j = I.2.1 j := by
  by_cases c : d.task.slots = 0
  · rw [Transcript.after_plain c]; exact ⟨I, h, rfl⟩
  obtain ⟨r, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have e' : d.afterCommit.past.getLast? = some r := by
    rw [← List.head?_reverse] at e
    simp only [Transcript.afterCommit, if_neg c, List.getLast?_reverse]
    generalize d.past.reverse = L at e ⊢
    cases L
    · cases e
    · exact e
  refine ⟨_, by rw [Transcript.sid, e']; rfl, (if_pos m).trans (if_pos ?_).symm⟩
  rw [Transcript.after_t, Task.after_old, Task.after_new] at m
  exact union_subset_union d.task.holders_subset subset_rfl m
theorem reply_moves (hG : G.Ok) {e : ℕ} {r : Broadcast G} {p d v y} (i : Sane z) (pl : r.request.1 = []) (own : ∀ a ∈ z.1.runs[e]?, a.transcript.past = [] → r.nonces a.party = .inl e)
    (h : Keep.Moves g (.reply e r p d v) z y z') : Lasts z z' ∧ keys z'.2 = keys z.2 := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Lasts z x.2 ∧ keys x.2.2 = keys z.2) ?_ _ h
  obtain ⟨w, s⟩ := z
  rcases ha : w.runs[e]? with _ | a
  · simp only [StepCall.answer, ha]; exact ⟨.refl i, rfl⟩
  have shut : Lasts (w, s) ({ w with runs := w.runs.set e { a with wait := none } }, s) :=
    ⟨i.early' ha rfl rfl rfl nofun (fun _ => rfl) (i.own e a ha) id, List.Subset.refl _, List.prefix_rfl⟩
  rcases hu : a.heard r p with _ | x | q <;> simp only [StepCall.answer, ha, hu]
  · exact ⟨shut, rfl⟩
  · exact ⟨shut, rfl⟩
  obtain ⟨k, m, b, hk, hm, -⟩ := take_some hu
  obtain ⟨rfl, -⟩ := (heard_open hk hm).2 q hu
  obtain ⟨E, ok, hon⟩ := i.early a (List.mem_of_getElem? ha)
  obtain ⟨m', b', hm', T⟩ := E k hk
  rw [hm] at hm'; cases hm'
  have T' := T.2.2 r (if m.spread then p.received false else r.list)
  have mine : ∀ I ∈ (⟨a.transcript.task, r :: a.transcript.past⟩ : Transcript G).sid, I.2.1 a.party = some (.inl e) := by
    rcases hI : a.transcript.sid with _ | I
    · have n : a.transcript.past = [] := by simpa [Transcript.sid] using hI
      intro I u; rw [n] at u; cases u
      exact (if_pos (mem_sdiff.1 hon).1).trans (congrArg some (own a ha n))
    · intro I' u; cases (rid_cons hI).symm.trans u; exact i.own e a ha I hI
  have step (a' : PrepRun G) (w' : World G) (e₀ : w'.runs = w.runs.set e a') (e₁ : a'.party = a.party)
      (e₂ : a'.transcript = ⟨a.transcript.task, r :: a.transcript.past⟩) (u : EarlyOk a') : Sane (w', s) :=
    i.early' ha e₀ e₁ (by rw [e₂]) u (fun c => by rw [hk] at c; cases c) (e₁ ▸ e₂ ▸ mine) (e₂ ▸ plain_cons pl)
  generalize k r _ = q at T'
  generalize ((⟨if a.transcript.past.length = 0 then p.named else a.own.1.named, a.transcript.task.receives a.transcript.past.length a.own.1.received p.received, ∅⟩ :
    Private G), if a.transcript.past.length = 1 then d else a.own.2) = o
  cases q with
  | ask x _ => exact x.elim
  | fail => exact ⟨⟨step _ _ rfl rfl rfl nofun, List.Subset.refl _, List.prefix_rfl⟩, rfl⟩
  | send m' f' =>
    exact ⟨⟨step _ _ rfl rfl rfl fun k' u => (by cases u; exact ⟨m', _, rfl, T'⟩), List.Subset.refl _, List.prefix_rfl⟩, rfl⟩
  | done κ =>
    let b : PrepRun G := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩, wait := none, own := o, result := some κ }
    let w₁ : World G := { w with runs := w.runs.set e b }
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
    show Leaves _ (_ <$> (w₁.commit (mode (hooks fun _ => pure v) fun _ _ _ => pure 0) b κ).run s)
    rw [pass_run _ _ _ _ hI]
    refine leaves_map' (P := fun x : (Response G × World G) × State G => Lasts (w, s) (x.1.2, x.2) ∧ keys x.2 = keys s)
      (leaves_bind (enter_leaves _ (entryOf (passedAt w₁ I) I b κ) s hi (after_pass T'.1)) fun x u => ?_) fun _ u => u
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
theorem wave_moves {e ts msg y} (i : Sane z) (h : Keep.Moves g (.move (.online (.sign e ts msg))) z y z') : Lasts z z' ∧ keys z'.2 = keys z.2 := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Lasts z x.2 ∧ keys x.2.2 = keys z.2) ?_ _ h
  obtain ⟨w, s⟩ := z
  show Leaves _ (_ <$> ((State.answer realHooks (.sign e ts msg) s) >>= fun x => pure ((x.1, w), x.2)))
  refine leaves_map' (P := fun x : (Response G × World G) × State G => Lasts (w, s) (x.1.2, x.2) ∧ keys x.2 = keys s)
    (leaves_bind (wave_leaves s (fun a m => (i.late a m).1) e ts msg) fun x u => ?_) fun _ u => u
  rcases u with u | ⟨a, a', S, key, K, ha, ht, e₁, e₂, e₃, wt, u⟩
  · obtain ⟨y, s'⟩ := x
    obtain rfl : s' = s := u
    exact ⟨.refl i, rfl⟩
  obtain ⟨-, ok, hon, I, hI, sp⟩ := i.late a (List.mem_of_getElem? ha)
  have i₁ : Sane (w, { s with runs := s.runs.set e a' }) := i.set ha rfl e₁ (by rw [e₂]) (by rw [e₂]) wt (.inl rfl) (.inl rfl) (e₂ ▸ id)
    (e₃ ▸ id) fun _ => .inl
  suffices n : a.transcript.task.attempts ≠ 0 from
    ⟨⟨i₁.add u ok hon ⟨I, rid_cons hI, sp⟩ (fun c => (n c).elim) fun c => (n c).elim, u.tags.sub, List.prefix_rfl⟩, u.keys⟩
  intro c
  rw [ht] at ok c
  have : 4 ≤ K.attempts := ok.2.2.2.1
  have : K.attempts = 0 := c
  omega
theorem brief_moves {e ts msg v y} (i : Sane z) (h : Keep.Moves g (.fastSign e ts msg v) z y z') : Lasts z z' ∧ keys z'.2 = keys z.2 := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Lasts z x.2 ∧ keys x.2.2 = keys z.2) ?_ _ h
  obtain ⟨w, s⟩ := z
  refine leaves_map' (P := fun x : Response G × State G => Lasts (w, s) (w, x.2) ∧ keys x.2 = keys s) ?_ fun _ u => u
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
  refine leaves_mono (brief_leaves (a := b) hb storeless_short) fun x u => ?_
  obtain ⟨log, r⟩ := u.runs
  exact ⟨⟨i₂.set hb r rfl rfl le_rfl ⟨⟨nofun, nofun⟩, nofun⟩ (.inl u.tags) (.inl u.tags) id id
    fun y m => (u.side y m).imp_right fun v => ⟨v.1, v.2, rfl, n⟩, u.tags ▸ List.Subset.refl _, List.prefix_rfl⟩, u.keys⟩
theorem onward_moves {e r v y} (i : Sane z) (pl : r.request.1 = []) (h : Keep.Moves g (.fastNext e r v) z y z') :
    Lasts z z' ∧ keys z'.2 = keys z.2 := by
  refine of_leaves _ (P := fun x : Response G × GameState G => Lasts z x.2 ∧ keys x.2.2 = keys z.2) ?_ _ h
  obtain ⟨w, s⟩ := z
  refine leaves_map' (P := fun x : Response G × State G => Lasts (w, s) (w, x.2) ∧ keys x.2 = keys s) ?_ fun _ u => u
  rcases ha : s.runs[e]? with _ | a
  · simp only [State.answer, ha]; exact ⟨.refl i, rfl⟩
  rcases hk : s.fast.waits.lookup e with _ | k <;> simp only [State.answer, ha, hk]
  · exact ⟨.refl i, rfl⟩
  obtain ⟨l₁, l₂, ek, -⟩ := List.lookup_eq_some_iff.1 hk
  obtain ⟨st, b, mb, wn, n⟩ := i.side (e, k) (by simp [ek])
  cases ha.symm.trans mb
  obtain ⟨A, -, -, I, hI, -⟩ := i.late a (List.mem_of_getElem? ha)
  have no (k') (u : k' ∈ a.wait) : False := by rw [wn] at u; cases u
  refine leaves_mono (brief_leaves (a := { a with transcript := ⟨a.transcript.task, r :: a.transcript.past⟩ })
    (List.getElem?_set_self (List.getElem?_eq_some_iff.1 ha).1) (st r 0)) fun x u => ?_
  obtain ⟨log, e₀⟩ := u.runs
  exact ⟨⟨i.set ha (e₀.trans (List.set_set ..)) rfl ((rid_cons hI).trans (Option.mem_def.1 hI).symm) (Nat.le_succ _)
    ⟨⟨fun k' u => (no k' u).elim, A.ok.kept⟩, fun k' u => (no k' u).elim⟩ (.inl u.tags) (.inl u.tags) (plain_cons pl) id
    fun y m => (u.side y m).imp List.mem_of_mem_filter fun v => ⟨v.1, v.2, wn, n⟩, u.tags ▸ List.Subset.refl _, List.prefix_rfl⟩, u.keys⟩
theorem stop_moves {e y} (i : Sane z) (h : Keep.Moves g (.move (.abort e)) z y z') : Lasts z z' ∧ keys z'.2 = keys z.2 := by
  rcases ha : z.1.runs[e]? with _ | a
  · obtain ⟨-, rfl⟩ := Keep.Act.moves_pure (x := .abort e) (y₀ := Response.quiet) (w₀ := z.1) (by simp only [StepCall.answer, host, answer_stop, ha]; rfl) h
    exact ⟨.refl i, rfl⟩
  obtain ⟨rfl, -⟩ := Keep.Act.moves_stop ha h
  exact ⟨⟨Sane.early' (w := z.1) (s := z.2) i ha rfl rfl rfl nofun (fun _ => rfl) (i.own e a ha) id, List.Subset.refl _,
    List.prefix_rfl⟩, rfl⟩
theorem start_moves (hG : G.Ok) {j t y} (i : Sane z) (h : Keep.Moves g (.move (.start j t)) z y z') : Lasts z z' ∧ keys z'.2 = keys z.2 := by
  obtain ⟨w, s⟩ := z
  refine of_leaves _ (P := fun x : Response G × GameState G => Lasts (w, s) x.2 ∧ keys x.2.2 = keys s) ?_ _ h
  show Leaves _ (_ <$> StateT.run (if _ then _ else _) s)
  split_ifs with c
  swap; · exact ⟨.refl i, rfl⟩
  refine ⟨⟨i.begin (a := ⟨j, ⟨t, []⟩, (⟨fun _ => none, 0, ∅⟩, 0), [({}, {})], (t.plan.party t j).cont, none⟩) (by simp only [Run.send]; exact Keep.Act.set_last ..)
    ⟨fun k u => ?_, c.1, c.2.1⟩ rfl, by simp, List.prefix_rfl⟩, rfl⟩
  cases u
  exact ⟨{}, {}, rfl, timed_member hG c.1 (mem_sdiff.1 c.2.1).1⟩
end MoulinHelped.ByteMove.Tie
