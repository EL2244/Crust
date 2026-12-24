import MoulinHelped.Approvals.Proof.Step
noncomputable section
namespace MoulinHelped.Approvals.Exact
open Classical Finset Function Shared.Games Moulin.Proof Common MoulinHelped.Byte MoulinMajority
open MoulinHelped.Approvals.Wire (runAt Steps ridOf reply_old reply_new stores_late turned)
variable {G : Setup} {k : Kit G} {o : Oracles} {h : Bytes → Dig} {d d' : Hosts G} {z z' : St G} {f : ℕ → ℕ} {I : GameState G → Prop}

theorem stores_at {t : Task G} {j n} (u : Stores t j n) : storesAt t = n + 1 := by
  cases t
  exacts [by rw [show n = 30 from u]; rfl, u.elim, by rw [u.2]; rfl]
theorem next_name (τ : Trace G) (common private') : (τ.next h common private').r.name = τ.r.name := by
  simp only [Trace.next]; split_ifs <;> rfl
theorem get_set {α : Type} {L : List α} {a b : α} {c c' : ℕ} (u : (L.set c a)[c']? = some b) : c' ≠ c ∧ L[c']? = some b ∨ c' = c ∧ b = a := by
  rw [List.getElem?_set] at u
  split_ifs at u with w
  exacts [.inr ⟨w.symm, (Option.some.inj u).symm⟩, .inl ⟨fun v => w v.symm, u⟩]
variable (ok : k.Ok) (C : Steps o I) (w : WireFacts o h z) (i : Wire.Tied o h I z.1 z.2) (g : Good k o h d z) (m : Sharp h d z f)
include ok C w i g m
theorem reply_sharp (bk : Backs z.2) (c common private') : Wp k o h (act k (.reply c common private')) d z fun _ d' z' =>
    ¬ Clash h d'.seen → Good k o h d' z' → Sharp h d' z' f := by
  rcases e : d.traces[c]? with _ | τ
  · simp only [act, respond, wp_bind, wp_get, e, wp_failure]; exact fun _ _ => m
  have lt := (List.getElem?_eq_some_iff.1 e).1
  have nτ := m.names τ (List.mem_of_getElem? e)
  have names (τ' : Trace G) (u : τ'.joins → τ'.r.name = τ'.parts.getD 5 []) : ∀ x ∈ d.traces.set c τ', x.joins → x.r.name = x.parts.getD 5 [] :=
    fun x a => (List.mem_or_eq_of_mem_set a).elim (m.names x) (· ▸ u)
  by_cases lv : τ.live
  swap; · simp only [act, respond, wp_bind, wp_get, e, wp_need]; exact ⟨fun u => (lv u).elim, fun _ _ _ => m⟩
  by_cases free : τ.stores → d.read k (k.host τ.party) τ.new = none
  swap
  · simp only [act, respond, wp_bind, wp_get, e, wp_need]
    refine ⟨fun _ => ?_, fun u => (u lv).elim⟩
    rw [wp_ite]
    refine ⟨fun _ => ?_, fun u => (u (Classical.not_imp.1 free)).elim⟩
    simp only [wp_bind, wp_set, wp_failure]
    have s : Grows d { d with traces := d.traces.set c { τ with live := false } } := ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, fun _ => id⟩
    refine fun _ _ => m.keep s rfl m.found .refl rfl (names _ nτ) (fun c' τ' l a b n => ?_) m.apart
    rcases get_set a with ⟨-, a⟩ | ⟨rfl, rfl⟩
    exacts [(m.lines c' τ' l a b n).mono s (by exact List.prefix_rfl) .refl rfl τ'.live l.isOpen id,
      (m.lines c' τ l e b n).mono s (by exact List.prefix_rfl) .refl rfl false l.isOpen id]
  refine (respond_iff e lv free).2 fun y z' mk nc g' => ?_
  obtain ⟨-, -, -, u⟩ := (wire_step ok C i mk).2
  have told : Told o h z.1 z.2 c common y z'.1 z'.2 := told_reply C i c common private' _ _ _ mk
  have x : Goes z.2 z'.2 := ⟨path_extends C mk i.core, fun sn => told.elim (fun v => by rw [v.2.2]; exact .refl sn) fun ⟨_, _, _, _, _, v⟩ =>
    let ⟨_, _, q, a⟩ := v.acts; ⟨(step_lasts ok.1 sn a v.plain).1, fun kn => (step_num C ok.1 i.core sn kn a (q ▸ v.run)).1⟩⟩
  obtain ⟨l, hl, T⟩ := g.link e
  have rd := w.links l (List.mem_of_getElem? hl)
  set τ' := τ.next h common private'
  -- all that follows from the shape of the new link
  have rest {d' : Hosts G} {L : Link G} (s : Grows d d') (sp : d'.spent = d.spent) (t : d'.traces = d.traces.set c τ') (t' : z'.1.links = z.1.links.set c L)
      (st : z.1.stored ⊆ z'.1.stored) (e2 : L.parts = l.parts) (e3 : L.task = l.task ∨ l.task.slots ≠ 0 ∧ L.task = l.task.afterCommit)
      (r : L.task = l.task → l.task.attempts = 0 → L.isOpen → L.n ≠ 0 → τ'.digest = L.digest ∧ ∃ D, runAt z'.2 L.runBelow = some (L.party, D) ∧ Rode h d' D L.n L.digest) :
      (∀ (c : ℕ) τ l, d'.traces[c]? = some τ → z'.1.links[c]? = some l → l.task.attempts = 0 → Line h d' z' f c τ l) ∧
      (∀ (c c' : ℕ) l l', z'.1.links[c]? = some l → z'.1.links[c']? = some l' → l.task.attempts = 0 → l'.task.attempts = 0 → f c = f c' → c = c') ∧
      (∀ τ ∈ d'.traces, τ.joins → τ.r.name = τ.parts.getD 5 []) ∧ Quiet z'.1 z'.1 := by
    have tt (n : L.task.attempts = 0) : L.task = l.task ∧ l.task.attempts = 0 := by
      rcases e3 with v | v
      · exact ⟨v, v ▸ n⟩
      · rw [v.2, Task.after_tries] at n; exact (v.1 (Task.plain_of_tries rd.1 n)).elim
    have old {c₁ : ℕ} {l₁} (b : z'.1.links[c₁]? = some l₁) (n : l₁.task.attempts = 0) : ∃ l₀, z.1.links[c₁]? = some l₀ ∧ l₀.task.attempts = 0 := by
      rcases get_set (t' ▸ b) with ⟨-, b⟩ | ⟨rfl, rfl⟩
      exacts [⟨_, b, n⟩, ⟨l, hl, (tt n).2⟩]
    refine ⟨fun c₁ τ₁ l₁ a b n => ?_, fun c₁ c₂ l₁ l₂ a b n n' => ?_, t ▸ names τ' fun j => (next_name ..).trans (nτ j), rfl, fun l₁ b S key ρ v => ?_, List.prefix_rfl⟩
    · rcases get_set (t' ▸ b) with ⟨ne, b⟩ | ⟨rfl, rfl⟩
      · rw [t, List.getElem?_set_ne ne.symm] at a
        exact (m.lines c₁ τ₁ l₁ a b n).mono s (by rw [sp]) x rfl τ₁.live l₁.isOpen id
      rw [t, List.getElem?_set_self lt] at a; cases a
      obtain ⟨y, a₁, a₂, a₃⟩ := (m.lines c₁ τ l e hl (tt n).2).paid
      exact ⟨⟨y, sp ▸ a₁, a₂, (tt n).1 ▸ a₃.mono s⟩, r (tt n).1 (tt n).2⟩
    · obtain ⟨_, a, n⟩ := old a n; obtain ⟨_, b, n'⟩ := old b n'
      exact m.apart _ _ _ _ a b n n'
    · have (l₀) (b : l₀ ∈ z.1.links) (v : l₀.task = .reshare S key ρ) := (m.found.2.1 l₀ b S key ρ v).imp fun y u => And.intro (st u.1) u.2
      rcases List.mem_or_eq_of_mem_set (t' ▸ b) with b | rfl
      · exact this _ b v
      rw [e2]; exact this l (List.mem_of_getElem? hl) ((tt (v ▸ rfl)).1 ▸ v)
  have s₁ : Grows d { d.saw (τ.inputs h common) with traces := d.traces.set c τ' } :=
    ⟨fun _ => id, fun _ => id, fun _ => id, fun _ => id, List.subset_append_right ..⟩
  have calm {L : Link G} (pb : pubs z'.2 = pubs z.2) (t' : z'.1.links = z.1.links.set c L) (e2 : L.parts = l.parts)
      (e3 : L.task = l.task ∨ l.task.slots ≠ 0 ∧ L.task = l.task.afterCommit)
      (r : L.task = l.task → l.task.attempts = 0 → L.isOpen → L.n ≠ 0 → τ'.digest = L.digest ∧ ∃ D, runAt z'.2 L.runBelow = some (L.party, D) ∧
        Rode h { d.saw (τ.inputs h common) with traces := d.traces.set c τ' } D L.n L.digest)
      (fs : ∀ b ∈ early z'.2, b.2.task.attempts = 0 → b.2.past ≠ [] → Drawn h { d.saw (τ.inputs h common) with traces := d.traces.set c τ' } z'.1 b.2.task (b.2.reply 1)) :
      Sharp h { d.saw (τ.inputs h common) with traces := d.traces.set c τ' } z' f := by
    have st : z'.1.stored = z.1.stored := by
      rcases told with ⟨-, v, -⟩ | ⟨_, _, _, _, _, v⟩
      · exact v
      · obtain ⟨K, v⟩ := v.stored; rw [v, pb, if_neg (lt_irrefl _)]; rfl
    obtain ⟨a₁, a₂, a₃, a₄⟩ := rest s₁ rfl rfl t' (st ▸ fun _ => id) e2 e3 r
    exact ⟨a₁, a₂, a₃, a₄, by rw [st, pb, m.same], st ▸ m.lined, fun y v => (m.put y v).mono s₁ x m.sane (st ▸ fun _ => id) (pb ▸ fun _ => id),
      (x.2 m.sane).lasts.sane, (x.2 m.sane).known m.known, fs, st ▸ m.one, pb ▸ m.root⟩
  rcases u with ⟨rfl, u, v, cl⟩ | ⟨l₀, L, x₀, b, hl₀, op, ct, rfl, hl', e1, e2, e3, -, tr, er, ed, -, -, st⟩
  · have : z'.1.links = z.1.links.set c { l with isOpen := false } := by
      rcases v with v | ⟨l₁, a, v⟩
      · have := cl l (v ▸ hl); rw [v, ← this]
        obtain ⟨a, rfl⟩ := List.getElem?_eq_some_iff.1 hl
        exact (List.set_getElem_self a).symm
      · rw [hl] at a; cases a; exact v
    simp only [replied]; rw [if_neg (by simp)]
    refine calm (by rw [u]) this rfl (.inl rfl) (fun _ _ a => by simp at a) fun b mb tz n => (m.first b (u ▸ mb) tz n).mono s₁ ?_ ?_
    · rcases told with ⟨-, v, -⟩ | ⟨_, _, _, _, _, v⟩
      exacts [v ▸ fun _ => id, let ⟨_, v⟩ := v.stored; v ▸ List.subset_append_right ..]
    · rw [this]; exact marks_set List.prefix_rfl (.inl (by rw [List.getElem?_map, hl]; rfl))
  cases hl.symm.trans hl₀
  obtain ⟨l₁, L₁, D, r, y, tk⟩ := told.resolve_left fun v => by cases v.1
  cases hl.symm.trans tk.link
  obtain rfl : L = L₁ := by
    have := congrArg (·[c]?) (hl'.symm.trans tk.links)
    simpa [List.getElem?_set_self (g.traces.1 ▸ lt)] using this
  obtain ⟨D', a₁, a₂, a₃⟩ := (i.rides l (List.mem_of_getElem? hl)).run
  obtain rfl : D = D' := (Prod.mk.inj (Option.some.inj (tk.run.symm.trans a₁))).2
  have ride {d' : Hosts G} (s : Grows d d') (ins : τ.inputs h common ⊆ d'.seen) (tz : l.task.attempts = 0) (fl : Flew y) : τ'.digest = L.digest ∧
      runAt z'.2 L.runBelow = some (l.party, ⟨D.task, r :: D.past⟩) ∧ Rode h d' ⟨D.task, r :: D.past⟩ (l.n + 1) L.digest := by
    have n := T.count tz op; have len := a₃ op tz
    obtain ⟨fm, hm, ed⟩ := ed
    rw [hm (tr tz)] at ed
    replace ed : L.digest = hashOf h "view" [if l.n = 0 then L.sid else l.digest, common] := ed
    obtain ⟨D₁, b₁, -, b₃⟩ := tk.step.ride
    have k0 : D.task.slots = 0 := a₂ ▸ Task.plain_of_tries rd.1 tz
    have tn : turned z.2 z'.2 ⟨D.task, r :: D.past⟩ = ⟨D.task, r :: D.past⟩ := by
      unfold turned; split_ifs
      exacts [Transcript.after_plain k0, rfl]
    rw [b₃ fl, tn, ← tk.place] at b₁
    by_cases n0 : l.n = 0
    · have nil : D.past = [] := List.length_eq_zero_iff.1 (len.trans n0)
      rw [nil] at b₁ ⊢
      have sd : List.ofFn (sid (⟨D.task, [r]⟩ : Transcript G)) = L.sid := by
        have q : (ridOf h l common).length = 64 := by rw [ridOf, if_pos n0]; exact hashOf_length ..
        rw [er, show sid (⟨D.task, [r]⟩ : Transcript G) = r.sid from rfl, tk.sid]
        exact List.ext_getElem (by simpa [ridOf] using q.symm) fun n a b => by rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ b
      simp only [Trace.inputs, n, n0, if_true, T.parts] at ins
      rw [if_pos n0] at er ed
      refine ⟨by rw [ed, er]; simp only [τ', Trace.next, n, n0, if_true, T.parts], b₁, by omega, by simp [n0], [common], by simp [n0, tk.aux (tr tz)], ?_⟩
      rw [sd, ed]
      exact .view _ (.base _ (ins (by simp)) er) (ins (by simp [er]))
    · obtain ⟨c₁, D₂, c₂, -, -, cs, c₃, c₄⟩ := (m.lines c τ l e hl tz).rides op n0
      obtain rfl : D = D₂ := (Prod.mk.inj (Option.some.inj (tk.run.symm.trans c₂))).2
      simp only [Trace.inputs, n, n0, if_false, c₁] at ins
      rw [if_neg n0] at ed
      refine ⟨by rw [ed]; simp only [τ', Trace.next, n, n0, if_false, c₁], b₁, by omega, by simp [len], common :: cs, ?_, ?_⟩
      · simpa [len, tk.aux (tr tz)] using c₃
      · rw [ed, sid, reply_old (by omega)]
        exact .view _ (c₄.mono s.seen) (ins (by simp))
  have open' {d' : Hosts G} (s : Grows d d') (ins : τ.inputs h common ⊆ d'.seen) (v : L.task = l.task) (tz : l.task.attempts = 0) (op' : L.isOpen)
      (_ : L.n ≠ 0) : τ'.digest = L.digest ∧ ∃ D, runAt z'.2 L.runBelow = some (L.party, D) ∧ Rode h d' D L.n L.digest := by
    obtain ⟨b₁, b₂, b₃⟩ := ride s ins tz (tk.flew op')
    have : L.n = l.n + 1 := e3.elim And.right fun u => (u.1 (Task.plain_of_tries rd.1 tz)).elim
    exact ⟨b₁, _, e1 ▸ b₂, this ▸ b₃⟩
  have fs {d' : Hosts G} (s : Grows d d') (ins : τ.inputs h common ⊆ d'.seen) (b) (mb : b ∈ early z'.2) (tz : b.2.task.attempts = 0) (n : b.2.past ≠ []) :
      Drawn h d' z'.1 b.2.task (b.2.reply 1) := by
    have st : z.1.stored ⊆ z'.1.stored := let ⟨_, v⟩ := tk.stored; v ▸ List.subset_append_right ..
    have mk : z.1.links.map mark <+: z'.1.links.map mark := hl' ▸ marks_set List.prefix_rfl (.inl (by rw [List.getElem?_map, hl, tk.marked]; rfl))
    obtain ⟨_, _, q, a⟩ := tk.acts
    rcases (step_num C ok.1 i.core m.sane m.known a (q ▸ tk.run)).2.1 b mb with v | ⟨v, rfl⟩
    · exact (m.first b v tz n).mono s st mk
    by_cases nil : D.past = []
    swap; · rw [reply_old (by simpa [List.length_pos_iff] using nil)]; exact (m.first _ v tz nil).mono s st mk
    have tz : l.task.attempts = 0 := a₂ ▸ tz
    have n0 : l.n = 0 := by rw [← a₃ op tz, nil]; rfl
    obtain ⟨by', u₁, u₂⟩ := tk.drawn n0 (tr tz)
    simp only [Trace.inputs, T.count tz op, n0, if_true, T.parts] at ins
    rw [reply_new (by rw [nil]; rfl), show D.task = l.task from a₂]
    refine Drawn.mono (d := d') (s := z.1) ⟨l.parts, by', by rw [u₁]; exact ins (by simp), ?_, ?_, ?_, fun j => ?_⟩ grows_refl st mk
    · have q : (ridOf h l common).length = 64 := by rw [ridOf, if_pos n0]; exact hashOf_length ..
      rw [u₁, tk.sid, show hashOf h "rid" _ = ridOf h l common from (if_pos n0).symm]
      exact List.ext_getElem (by simpa using q.symm) fun n a b => by rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ b
    · rw [u₁]; exact fun p mp => (List.mem_append.1 mp).elim (rd.2.2.1 p) (pieces_short _ _ p)
    · have fd := m.found.2.1 l (List.mem_of_getElem? hl)
      obtain ⟨ok', -, -, v, K, ro, se, nm, rd⟩ := rd
      revert ok' tz fd rd
      cases l.task with
      | keygen => exact fun _ _ _ rd => ⟨_, _, _, _, rd.1, s.rosters (g.home.2 rd.2)⟩
      | batch => exact fun tz _ ok' _ => (batch_tries ok' ⟨_, _, _, rfl⟩ tz).elim
      | reshare => exact fun _ fd _ ⟨_, p, q, q', _⟩ => ⟨⟨_, _, _, _, _, _, _, p, s.rosters (g.home.2 q), s.rosters (g.home.2 q')⟩, fd⟩
    · rw [u₂ j]
      split
      · rename_i l₀ e₀
        refine ⟨fun _ v => ?_, nofun⟩
        split_ifs at e₀ with c
        exact ⟨c, mark l₀, by rw [Option.mem_def, List.find?_map]; exact congrArg (Option.map mark) e₀, Sum.inl.inj v⟩
      · exact ⟨nofun, fun _ v => (Sum.inr.inj v).symm⟩
  have e3' : L.task = l.task ∨ l.task.slots ≠ 0 ∧ L.task = l.task.afterCommit := e3.imp And.left fun u => ⟨u.1, u.2.1⟩
  by_cases sto : τ.stores ∧ ∃ b' ∈ some b, 1 < b'.length
  swap
  · simp only [replied, decide_eq_false sto, Bool.false_eq_true, if_false]
    rw [if_neg fun u => sto ⟨(T.stores rd op).2 u.1, b, rfl, u.2⟩] at st
    exact calm st hl' e2 e3' (open' s₁ (List.subset_append_left ..)) (fs s₁ (List.subset_append_left ..))
  simp only [replied, decide_eq_true sto, if_true] at g' nc ⊢
  set d₂ : Hosts G := { Hosts.saw _ _ with disk := _ }
  have s : Grows d d₂ := ⟨fun _ => id, List.subset_cons_self .., fun _ => id, fun _ => id, fun _ m => by simp [d₂, Hosts.saw, m]⟩
  have ins : τ.inputs h common ⊆ d₂.seen := fun _ m => by simp [d₂, Hosts.saw, m]
  have st' := (T.stores rd op).1 sto.1
  rw [if_pos ⟨st', by simpa using sto.2⟩] at st
  obtain ⟨key, pb, -⟩ := st
  have P := tk.step.pubs
  split_ifs at P with q
  swap; · rw [pb] at P; exact (List.cons_ne_self _ _ P).elim
  obtain ⟨key', pb', ky⟩ := P
  obtain rfl : key = key' := (Prod.mk.inj (List.cons.inj (pb.symm.trans pb')).1).2
  obtain ⟨K, sr⟩ := tk.stored
  rw [pb, if_pos (by exact Nat.lt_succ_self _)] at sr
  replace sr : z'.1.stored = (l.party, L.digest, key, K) :: z.1.stored := sr
  have grow : z.1.stored ⊆ z'.1.stored := sr ▸ List.subset_cons_self ..
  have tz := (stores_late st').1
  obtain ⟨b₁, b₂, b₃⟩ := ride s ins tz q.2.2
  obtain ⟨a₁', a₂', a₃', a₄'⟩ := rest s rfl rfl hl' grow e2 e3' (open' s ins)
  have pg : pubs z.2 ⊆ pubs z'.2 := pb ▸ List.subset_cons_self ..
  obtain ⟨p, hp⟩ := Sum.isRight_iff.1 q.1
  have pl : L.runBelow = .inr p := tk.place.trans ((tk.step.fresh.resolve_right fun u => by rw [hp] at u; cases u.1).trans hp)
  rw [pl] at b₂
  have len := a₃ op tz
  have dk := g'.disk
  rw [pb] at dk
  obtain ⟨⟨-, k₁, k₂⟩, -⟩ := List.forall₂_cons.1 dk
  obtain ⟨tw, -⟩ := T.toward rd sto.1.1
  have og : τ'.r.name = l.parts.getD 5 [] := (next_name ..).trans ((nτ sto.1.1).trans (by rw [T.parts]))
  have fd := m.found.2.1 l (List.mem_of_getElem? hl)
  have sa : storesAt D.task = l.n + 1 := a₂ ▸ stores_at st'
  have up : upTo ⟨D.task, r :: D.past⟩ = ⟨D.task, r :: D.past⟩ := by simp [upTo, sa, len]
  have nz : D.past ≠ [] := fun c => by have := (stores_late st').2; have := Linking.Keep.Core.passAt_pos l.task; rw [c] at len; simp at len; omega
  have ec : Echoed z' l.party ⟨D.task, r :: D.past⟩ key := by
    obtain ⟨l₂, q, v₁, v₂⟩ := tk.acts
    obtain ⟨p', a, key', w₁, w₂, w₄, w₃⟩ := (step_lasts ok.1 m.sane v₂ tk.plain).2.resolve_left fun u => List.cons_ne_self _ _ (pb.symm.trans u)
    obtain rfl : p' = p := Sum.inr.inj (w₁.symm.trans (v₁.trans hp))
    obtain rfl : key = key' := (Prod.mk.inj (List.cons.inj (pb.symm.trans w₄)).1).2
    have ea : (a.party, a.transcript) = (l.party, ⟨D.task, r :: D.past⟩) := by simpa [runAt, late, w₂] using b₂
    obtain ⟨cs, u₁, u₂⟩ := tk.parsed
    have by' : ByteMove.Tie.bytesOf r = common := by simp [ByteMove.Tie.bytesOf, tk.aux (tr tz), comp_def]
    have tz' : a.transcript.task.attempts = 0 := by rw [(Prod.mk.inj ea).2]; exact a₂ ▸ tz
    obtain ⟨I, hI, c₁, c₂⟩ := ((x.2 m.sane).known m.known a (List.mem_of_getElem? w₂) tz').1
    have sl := ((step_num C ok.1 i.core m.sane m.known v₂ (v₁ ▸ tk.run)).2.2 (l.party, key) (show _ ∈ pubs z'.2 from pb ▸ List.mem_cons_self)).resolve_left fun u => by
      obtain ⟨e, me, e₁, -⟩ := g.of_pub u
      exact read_none (free sto.1) e me ⟨by rw [e₁, T.seat], g.hash_of w (g.filed e me).home (by rw [e₁, ← T.seat]; exact tw)⟩
    have cm : z'.2.1 = z.2.1 := world_same (v₁.trans hp) v₂
    refine ⟨by rw [← (Prod.mk.inj ea).1, ← (Prod.mk.inj ea).2]; exact w₃, pb ▸ List.mem_cons_self, fun r' past e => ?_,
      ⟨I, (Prod.mk.inj ea).2 ▸ hI, c₁, by rw [← c₂, ← (Prod.mk.inj ea).2, cm]; exact sl _ w₁ a w₂ tz'⟩, fun ρ e => ?_⟩
    · cases e
      exact ⟨⟨_, tk.sid, cs, by rw [by', len, a₂, ← u₁, Link.fields, if_pos (tr tz)], a₂ ▸ u₂⟩, by rw [by', tk.aux (tr tz)]⟩
    · rcases D with ⟨t, past⟩
      obtain rfl : t = .keygen ρ := e
      have n : past.length = 30 := len.trans (by rw [← a₂] at st'; exact st')
      exact ⟨by rw [reply_old (D := ⟨.keygen ρ, past⟩) (by simp [n])]; exact ky.1, by rw [reply_old (D := ⟨.keygen ρ, past⟩) (by simp [n])]; exact ky.2⟩
  have one (y) (my : y ∈ z.1.stored) (v : L.digest = y.2.1) : key = y.2.2.1 := by
    obtain ⟨y₁, e', me, y₂, y₃⟩ := m.entry my
    obtain ⟨i', D', key', c₁, c₂, -, c₃⟩ := m.put e' me
    obtain rfl : key' = y.2.2.1 := pub_one g w c₃.pub (y₂ ▸ y₁)
    obtain ⟨-, -, _, -, t₁⟩ := b₃; obtain ⟨-, -, _, -, t₂⟩ := id c₂
    have sd := List.ofFn_injective (t₁.inj nc (by rw [v, ← y₃]; exact t₂.mono s.seen)).1
    have tr' : runAt z.2 (.inr p) = some (l.party, D) := hp ▸ tk.run
    have ss := same_session m g w (fun u => nc (u.mono s.seen)) bk (List.mem_of_getElem? tr') (List.mem_of_getElem? c₁) (a₂ ▸ tz)
      (ByteMove.Tie.stores_tries c₃.stored.puts.1) (by rw [← sd, sid, sid, reply_old (by simpa [List.length_pos_iff] using nz)])
    exact (same_key ok.1 (x.2 m.sane).lasts.sane ec (c₃.mono (x.2 m.sane).lasts pg)
      ((sid_later (D := D) (D' := ⟨D.task, r :: D.past⟩) rfl (List.suffix_cons ..) nz).trans (ss.trans c₂.up.symm))).1
  have made : Made d₂ z' ⟨D.task, r :: D.past⟩ (τ.party, ⟨τ.new, τ'.digest, τ'.r.rho, τ'.r.t, τ'.r.name⟩) := by
    have ky' := ec.keyed
    obtain ⟨-, hj, -, v, K', ro, se, nm, rd⟩ := rd
    rw [← a₂, ← T.seat] at st' hj; rw [← a₂] at rd fd
    unfold Made
    rcases D with ⟨t, past⟩
    cases t with
    | keygen ρ =>
      have hm : G.committee τ.party = ρ := by simpa [honest, Task.parties, Task.receivers, mem_on] using (Finset.mem_sdiff.1 hj).1
      exact ⟨hm ▸ s.rosters tw, og.trans (by rw [rd.1]; rfl), k₁.trans (ky' ρ rfl).1, k₂.trans (ky' ρ rfl).2⟩
    | batch => exact st'.elim
    | reshare S old ρ =>
      obtain ⟨y, y₁, y₂, y₃, -⟩ := fd S old ρ rfl
      exact ⟨st'.1, mem_on.1 st'.1 ▸ s.rosters tw, ⟨y, grow y₁, y₂.trans og.symm, y₃⟩, k₁.trans ky.1, k₂.trans ky.2⟩
  refine ⟨a₁', a₂', a₃', a₄', by rw [sr, pb, List.map_cons, m.same], sr ▸ .cons ⟨T.seat, b₁⟩ m.lined, fun y v => ?_, (x.2 m.sane).lasts.sane,
    (x.2 m.sane).known m.known, fs s ins, fun y₁ m₁ y₂ m₂ v => ?_, fun y v => ?_⟩
  · rcases List.mem_cons.1 v with rfl | v
    exacts [⟨p, _, key, T.seat ▸ b₂, by rw [sa, b₁]; exact b₃, made, by rw [up, T.seat]; exact ec⟩, (m.put y v).mono s x m.sane grow pg]
  · rcases List.mem_cons.1 (sr ▸ m₁) with rfl | m₁ <;> rcases List.mem_cons.1 (sr ▸ m₂) with e₂ | m₂
    exacts [by rw [e₂], one y₂ m₂ v, by rw [e₂] at v ⊢; exact (one y₁ m₁ v.symm).symm, m.one y₁ m₁ y₂ m₂ v]
  have old (y) (v : y ∈ pubs z.2) := (m.root y v).imp fun e u => And.intro (s.disk u.1) (u.2.imp_right fun u => u.imp fun _ u => u.imp_left (pg ·))
  rcases List.mem_cons.1 (pb ▸ v) with rfl | v
  swap; · exact old y v
  obtain ⟨I, -, -, sl⟩ := ec.seals
  rw [← a₂] at fd
  unfold Made at made
  rcases D with ⟨t, past⟩
  cases t with
  | keygen ρ => exact ⟨_, List.mem_cons_self, made.2.1, key, T.seat ▸ ec.pub, rfl, rfl, rfl⟩
  | batch => exact made.elim
  | reshare S old' ρ =>
    obtain ⟨y, y₁, -, rfl, -⟩ := fd S old' ρ rfl
    rw [show key = _ from sl]; exact old (y.1, y.2.2.1) (m.entry y₁).1
end MoulinHelped.Approvals.Exact
