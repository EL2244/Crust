import MoulinMajority.WithoutKeyFile.Approvals.Proof.Wire
import MoulinMajority.WithoutKeyFile.Proof.RealNWalk
noncomputable section
namespace MoulinMajority.WithoutKeyFile.Approvals.Exact
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinMajority MoulinMajority.WithoutKeyFile.Approvals.Core MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Linking.Keep.Core
open MoulinMajority.WithoutKeyFile.Approvals (honest)
open MoulinMajority.Linking.Keep (Fix' heard_open rid_cons)
open Common.Hop (leaves_bind leaves_map leaves_true)
open MoulinMajority.ByteMove.Tie MoulinMajority.WithoutKeyFile.ByteMove.Tie MoulinMajority.ByteBlame.Road MoulinMajority.Linking MoulinMajority.Linking.Core MoulinMajority.Linking.Keep.Core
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
  · exact ⟨⟨i.set (a' := a₁) ha rfl rfl rid (Nat.le_succ _) ⟨⟨nofun, A.ok.kept⟩, nofun⟩ (.inl rfl) (.inl rfl) (plain_cons pl),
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
    (e₂ ▸ plain_cons pl), u.tags.sub, List.prefix_rfl⟩, u.keys.imp_right fun ⟨_, key, e₃, put⟩ => ⟨by simp [e₀], a', key, by simp [e₀, lt], e₁ ▸ e₃, ?_⟩⟩
  have last : a.transcript.past.length + 1 = lastAt a.transcript.task := stores_last put.1
  obtain ⟨l₁, l₂, l₃, -⟩ := ls.1 last
  rw [e₁, e₂]
  refine ⟨ok, hon, put, plain_cons pl (i.plain.2 a (List.mem_of_getElem? ha) (stores_tries put.1)), r, a.transcript.past, rfl, last, fun j mj => ?_⟩
  by_cases c : j = a.party
  · exact ⟨_, u.tags.sub (tg (l₁ ▸ (mem_sdiff.1 hon).1)), c.symm, rfl, by rw [c]; simpa [l₃] using (mine l₂).symm⟩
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
      simp only [Helper, mem_sdiff, mem_union] at u v ⊢; tauto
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
theorem step_lasts (hG : G.Ok) (i : Sane z) {l : Link G} {r p y} (a : Acts o h (.step l r p) z y z') (pl : r.request.1 = []) :
    Lasts z z' ∧ (keys z'.2 = keys z.2 ∨ ∃ (e : ℕ) (a : OnlineRun G) (key : KeyInfo), l.runBelow = .inr e ∧ z'.2.runs[e]? = some a ∧
      keys z'.2 = (a.party, key) :: keys z.2 ∧ Stored z'.2.tags a.party a.transcript key) := by
  have a' : l.runBelow.elim (fun e => ∃ p', Does o (.reply e r p') z y z') fun e => Does o (.online (.next e r p)) z y z' := a
  rcases e : l.runBelow with e' | e' <;> rw [e] at a'
  exacts [let ⟨_, a⟩ := a'; (reply_does hG i pl a).imp_right .inl,
    (next_does i pl a').imp_right fun v => v.imp_right fun ⟨_, a, key, u⟩ => ⟨e', a, key, rfl, u⟩]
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
  · rw [Wires.answer, MoulinMajority.act]
    refine (show ∀ f : Wires G → W G Bytes, Sl (f s) → Stepless ((get >>= f) s) from fun _ h => h s) _ ?_
    split
    swap; · exact fail
    split
    swap; · exact fail
    refine sl_bind (sl_pres pres_need) fun _ => sl_bind (sl_down fun _ _ _ e => by cases e) fun _ => ?_
    refine sl_bind (sl_down fun _ _ _ e => by cases e) fun y => ?_
    split
    exacts [sl_bind (sl_pres pres_hash) fun _ => sl_bind (sl_pres (pres_set trivial)) fun _ => put _ _ _, fail]
end MoulinMajority.WithoutKeyFile.Approvals.Exact
