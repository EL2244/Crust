import KeyMoves.Proof.StepsPlace

/-! # Where signatures, tags, wrapped keys and shown keys come from -/
namespace KeyMoves
open Finset Function Common
variable {T : Sorts} {D : Design T} {C : Picks T} {k : ℕ → T.V} {st st' : State T} {x : Act T} {p q n m : ℕ}

/-- The keys of a run depend on its role, leaves, name and task alone. -/
theorem Run.key_congr {r r' : Run T} (me : r'.me = r.me) (out : r'.out = r.out) (got : r'.got = r.got) (rid : r'.rid = r.rid) : r'.key D = r.key D := by
  funext l; simp only [Run.key, me, out, got, rid]
theorem Run.nodeKey_congr {r r' : Run T} (me : r'.me = r.me) (out : r'.out = r.out) (got : r'.got = r.got) (rid : r'.rid = r.rid) (task : r'.task = r.task)
    (y came n) : r'.nodeKey D y came n = r.nodeKey D y came n := by
  induction n with
  | zero => rfl
  | succ n ih => funext W; simp only [Run.nodeKey, Run.sets, Run.kappa, Run.key_congr me out got rid, me, rid, task, ih]; congr
theorem Run.partFor_congr {r r' : Run T} (me : r'.me = r.me) (out : r'.out = r.out) (got : r'.got = r.got) (rid : r'.rid = r.rid) (task : r'.task = r.task)
    (y l) : r'.partFor D y l = r.partFor D y l := by
  simp only [Run.partFor, Run.stream, Run.sets, Run.kappa, Run.nodeKey_congr me out got rid task, Run.key_congr me out got rid, me, rid, task]

/-- What a tag of the run `r` toward `l` under the label `s` covers, read on the form of the run just after it was sent. -/
def Run.Sent (D : Design T) (p : ℕ) (r : Run T) (s : ℕ) (l : Role) (x : Entry T) : Prop :=
  (s = 2 ∧ r.step = 3 ∧ ∃ K kind I, r.invite = .setup K kind I ∧ let y := D.forest K kind r.sets.1
    l.new = false ∧ x = .part ⟨r.stream D l.index r.me.index l.index,
      (y.part r.sets.1 r.me.index l.index).map (r.nodeKey D y (fun _ => .own 0) (y.nodes.length + 1))⟩) ∨
  (∃ old new, r.Rows old new ∧ (
    (s = 3 ∧ r.step = 4 ∧ l ∈ r.others ∧ if r.me.new then ∃ mine, r.seals = [(r.me.index, mine)] ∧ x = .seals mine else x = .empty) ∨
    (s = 6 ∧ r.step = 7 ∧ l ∈ r.others ∧ x = .empty) ∨
    (s = 7 ∧ r.step = 8 ∧ l ∈ r.others ∧ r.me.new = false ∧ x = .vec ((D.at p).spread (old.f + 1) (r.point - r.mask.1) l.index)) ∨
    (s = 8 ∧ r.step = 9 ∧ l ∈ r.others ∧ r.me.new = false ∧ x = .vec r.opening) ∨
    (s = 10 ∧ r.step = 10 ∧ l ∈ roles ∅ r.sets.2 ∧ r.me.new = false ∧ x = .vec r.offset)))

/-- The word that place `p` signs at an act. -/
inductive Signs (D : Design T) (st st' : State T) (p : Place) : Act T → Word T → Prop
  | leaf {r l a} (starts : st.Starts D p r) (run : (st'.place p).runs (st.place p).count = some r) (out : r.out l = some a) :
      Signs D st st' p (.invite p r.invite r.me.new) (.leaf r.invite (p, (st.place p).count) a)
  | dispute {n list leaf r r' y} (live : st.Live D p n r) (next : r.Next D st p n (.hear p n list leaf) r') (run : (st'.place p).runs n = some r')
      (fails : y ∈ r.fails D p list leaf) : Signs D st st' p (.hear p n list leaf) (.dispute r.invite y.2 (leaf y.1))
  | accept {n list r K kind I su} (live : st.Live D p n r) (step : r.step = 4) (invite : r.invite = .setup K kind I)
      (all : list.map Prod.fst = pairs r.sets.1) (own : ∀ l ∈ r.sets.1.erase r.me.index, r.entry D (D.forest K kind r.sets.1) l ∈ list)
      (name : su = D.H (.su r.rid list)) (wrote : st'.past.accepted su r.me.index = some (r.written D K kind)) (gone : (st'.place p).runs n = none) :
      Signs D st st' p (.accept p n list) (.claim K r.me.index .accept su)
  | vouch {R su c K j G s row} (member : st.Member D p K j G) (admits : st.Admits D p su s j) (source : (st.place p).rows.lookup R = some row)
      (kind : s.kind = .whole) (len : c.length = K.f + 1) :
      Signs D st st' p (.vouch p R su c) (.claim K j .loaded (D.H (.bare (D.H (.genesis G)) K R su (c.headD 0) (D.H (.rest c.tail)))))
  | pass {name sum K j l g own} (sits : st.Sits D p K j) (load : (st.place p).loads name = some l) (last : l.last = some (g, own)) (pass : sum + own = 0) :
      Signs D st st' p (.testVerdict p name sum) (.claim K j .loaded (D.H (.padded g)))
  | other {n body K j} (sits : st.Sits D p K j) : Signs D st st' p (.sign p n body) (.claim K j (.other n) body)
theorem mem_sign {ws y} {s : State T} (e : y ∈ (s.sign D p ws).logs.sigs) : y ∈ s.logs.sigs ∨ ∃ w ∈ ws, y = (p, D.H w) := by
  simpa [eq_comm] using e
theorem Did.sigs (h : Did D C k st x st') {y} (e : y ∈ st'.logs.sigs) : y ∈ st.logs.sigs ∨ ∃ w, y.2 = D.H w ∧ Signs D st st' y.1 x w := by
  cases h <;> first | exact .inl e | (rcases mem_sign e with e | ⟨w, hw, rfl⟩ <;> first | exact .inl e | refine .inr ⟨w, rfl, ?_⟩)
  case invite p v new j point r a b c d f g run =>
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hw
    subst run
    exact .leaf (r := (st.place p).fresh D p v ⟨new, j⟩ point) (l := l) ⟨a, b, fun | false => c | true => d, f, g, rfl⟩ (by simp) (if_pos hl)
  case hear => obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hw; exact .dispute ‹_› ‹_› (by simp) hy
  case accept => cases List.mem_singleton.1 hw; exact .accept ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› (by simp) (by simp)
  case vouch => cases List.mem_singleton.1 hw; exact .vouch ‹_› ‹_› ‹_› ‹_› ‹_›
  case testPass => cases List.mem_singleton.1 hw; exact .pass ‹_› ‹_› ‹_› ‹_›
  case sign => cases List.mem_singleton.1 hw; exact .other ‹_›

/-- The keys that an act shows. -/
inductive Shows (D : Design T) (st st' : State T) : Act T → Key T → Prop
  | coins {p n l r a} (live : st.Live D p n r) (step : r.step ≤ 1) (out : r.out l = some a)
      (signed : st.Signed D (r.invite.side l.new) l.index (.dispute r.invite (p, n) a))
      (run : (st'.place p).runs n = some { r with opened := (r.invite.side l.new, l.index) :: r.opened }) : Shows D st st' (.openCoins p n l) a.ct.secret
  | early {p n K j r key} (sits : st.Sits D p K j) (run : (st.place p).runs n = some r) (low : 2 ≤ r.step) (high : r.step < 7)
      (mem : key ∈ r.early D p n K j) (gone : (st'.place p).runs n = none) (opened : r.rid ∈ st'.past.opened) : Shows D st st' (.disclose p n) key
  | half {p n K j r l a} (sits : st.Sits D p K j) (run : (st.place p).runs n = some r) (low : 2 ≤ r.step) (high : r.step < 7) (cast : l ∈ r.cast)
      (out : r.out l = some a) (gone : (st'.place p).runs n = none) (opened : r.rid ∈ st'.past.opened) : Shows D st st' (.disclose p n) a.half
  | tagKey {p n l r a} (live : st.Live D p n r) (out : r.out l = some a) (me : r.me.new = false) (cast : l ∈ r.cast) (waits : r.Waits)
      (gone : (st'.place p).runs n = none) (opened : r.rid ∈ st'.past.opened) : Shows D st st' (.complain p n l) a.tagKey
  | unwrap {w key} (sent : w ∈ st.logs.wraps) (knows : st.Knows D w.stream) (mem : key ∈ w.keys) : Shows D st st' (.unwrap w) key
  | seed {p su U s j} (admits : st.Admits D p su s j) (family : U ∈ (D.forest s.K s.kind s.L).family) (out : j ∉ U) (bad : ¬ s.K.bad D ∩ s.L ⊆ U) :
      Shows D st st' (.showSeed p su U) (s.node U)
theorem Did.shown (h : Did D C k st x st') {key} (e : key ∈ st'.logs.shown) : key ∈ st.logs.shown ∨ Shows D st st' x key := by
  cases h <;> first | exact .inl e | (rcases List.mem_append.1 e with e | e <;> first | exact .inl e | refine .inr ?_)
  case openCoins live next out _ =>
    cases List.mem_singleton.1 e
    cases next with | openCoins step out' signed => cases out.symm.trans out'; exact .coins live step out signed (by simp)
  case disclose =>
    rcases List.mem_append.1 e with e | e
    · exact .early ‹_› ‹_› ‹_› ‹_› e (by simp) (by simp)
    · obtain ⟨l, hl, e⟩ := List.mem_filterMap.1 e
      obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 e
      exact .half ‹_› ‹_› ‹_› ‹_› hl ha (by simp) (by simp)
  case complain => cases List.mem_singleton.1 e; exact .tagKey ‹_› ‹_› ‹_› ‹_› ‹_› (by simp) (by simp)
  case unwrap => exact .unwrap ‹_› ‹_› e
  case showSeed => cases List.mem_singleton.1 e; exact .seed ‹_› ‹_› ‹_› ‹_›

/-- The keys under a stream that an act sends. -/
inductive Wraps (D : Design T) (st st' : State T) : Act T → Wrap T → Prop
  | part {p n r K kind I l} (live : st.Live D p n r) (step : r.step = 2) (invite : r.invite = .setup K kind I) (taker : l ∈ r.takers (D.forest K kind r.sets.1))
      (run : (st'.place p).runs n = some { r with step := 3 }) : Wraps D st st' (.send p n) (r.partFor D (D.forest K kind r.sets.1) l)
  | salt {p q j G ct name v row s} (member : st.Member D p q.K j G) (toward : ct = (st.place p).toward p q.K q.asker) (sends : q.Sends q.K j)
      (named : name ∈ q.names) (held : (name, ⟨v, some (row, s)⟩) ∈ (st.place p).rows) :
      Wraps D st st' (.answer p q) ⟨.prf ct.secret (D.H (.saltPad q p name ct)), [saltOf D p s.rid q.K q.asker]⟩
theorem Did.wraps (h : Did D C k st x st') {w} (e : w ∈ st'.logs.wraps) : w ∈ st.logs.wraps ∨ Wraps D st st' x w := by
  cases h <;> first | exact .inl e | (rcases List.mem_append.1 e with e | e <;> first | exact .inl e | refine .inr ?_)
  case send forest _ =>
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 e
    subst forest; cases ‹Run.Next ..›; exact .part ‹_› ‹_› ‹_› hl (by simp)
  case answer cells _ =>
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 e
    obtain ⟨a, b, v, row, s, c, e⟩ := cells y hy
    rw [e]; exact .salt ‹_› ‹_› a b c

/-- The key and the word of a tag that an act sends. -/
inductive Tags (D : Design T) (st st' : State T) (x : Act T) : Key T → Word T → Prop
  | run {p n r s l e a b} (was : (st'.place p).runs n = some r ∨ (st.place p).runs n = some r) (sent : r.Sent D p s l e) (out : r.out l = some a)
      (got : r.got l = some b) : Tags D st st' x b.tagKey (.tag s r.me l r.th a.ct e)
  | answer {p q o a} (act : x = .answer p q) (tags : st'.logs.tags = st.logs.tags ++ [(q.ct.open p, D.H (.answer q o a))]) :
      Tags D st st' x (q.ct.open p) (.answer q o a)
theorem mem_tag {ts y} {s : State T} (e : y ∈ (s.tag D ts).logs.tags) : y ∈ s.logs.tags ∨ ∃ z ∈ ts, y = (z.1, D.H z.2) := by
  simpa only [State.tag_tags, List.mem_append, List.mem_map, eq_comm] using e
theorem Tags.of_tags {r : Run T} {s xs z} (was : (st'.place p).runs n = some r ∨ (st.place p).runs n = some r) (hz : z ∈ r.tags s xs)
    (sent : ∀ l e, (l, e) ∈ xs → r.Sent D p s l e) : Tags D st st' x z.1 z.2 := by
  obtain ⟨l, e, a, b, h, ha, hb, rfl⟩ := mem_tags.1 hz
  exact .run was (sent l e h) ha hb
theorem Did.tags (h : Did D C k st x st') (late : ∀ p n r, (st.place p).runs n = some r → 8 ≤ r.step → r.me.new = false) {y} (e : y ∈ st'.logs.tags) :
    y ∈ st.logs.tags ∨ ∃ w, y.2 = D.H w ∧ Tags D st st' x y.1 w := by
  cases h <;> first | exact .inl e | (rcases mem_tag e with e | ⟨z, hz, rfl⟩ <;> first | exact .inl e | refine .inr ⟨z.2, rfl, ?_⟩)
  case send p n r r' K kind I y live next invite forest =>
    cases next
    refine .of_tags (p := p) (n := n) (r := { r with step := 3 }) (.inl (by simp)) hz fun l e h => ?_
    obtain ⟨i, -, ⟨⟩⟩ := List.mem_map.1 h
    subst forest; exact .inl ⟨rfl, rfl, K, kind, I, invite, rfl, congrArg _ (Run.partFor_congr (r' := r) (r := { r with step := 3 }) rfl rfl rfl rfl rfl _ _)⟩
  case bindNew p n seeds got r r' old new live next rows me =>
    refine .of_tags (p := p) (n := n) (r := r') (.inl (by simp)) hz fun l e h => ?_
    obtain ⟨i, hi, ⟨⟩⟩ := List.mem_map.1 h
    cases next with
    | bindOld _ _ me' => rw [me] at me'; cases me'
    | bindNew _ rows' =>
      cases (rows.unique rows').2
      refine .inr ⟨old, new, rows, .inl ⟨rfl, rfl, List.mem_filter.2 ⟨hi, ?_⟩, (if_pos me).mpr ⟨_, rfl, rfl⟩⟩⟩
      have := mem_roles.1 hi
      simp only [decide_eq_true_eq]; rintro rfl; simp [me] at this
  case bindOld p n seeds got r r' live next me =>
    refine .of_tags (p := p) (n := n) (r := r') (.inl (by simp)) hz fun l e h => ?_
    obtain ⟨i, hi, ⟨⟩⟩ := List.mem_map.1 h
    cases next with
    | bindNew _ _ me' => rw [me] at me'; cases me'
    | bindOld _ rows => exact .inr ⟨_, _, rows, .inl ⟨rfl, rfl, hi, (if_neg (by simp [me])).mpr rfl⟩⟩
  case commit p n c row r r' live next =>
    refine .of_tags (p := p) (n := n) (r := r') (.inl (by simp)) hz fun l e h => ?_
    obtain ⟨i, hi, ⟨⟩⟩ := List.mem_map.1 h
    cases next with | commit _ rows => exact .inr ⟨_, _, rows, .inr (.inl ⟨rfl, rfl, hi, rfl⟩)⟩
  case openShare p n r r' old new live next rows =>
    cases next with | openShare _ _ me =>
    refine .of_tags (p := p) (n := n) (r := { r with step := 8 }) (.inl (by simp)) hz fun l e h => ?_
    obtain ⟨i, hi, ⟨⟩⟩ := List.mem_map.1 h
    exact .inr ⟨_, _, rows, .inr (.inr (.inl ⟨rfl, rfl, hi, me, rfl⟩))⟩
  case echoShare p n c r r' live next =>
    cases next with | echoShare step rows =>
    refine .of_tags (p := p) (n := n) (r := { r with step := 9, opening := c.headD 0 }) (.inl (by simp)) hz fun l e h => ?_
    obtain ⟨i, hi, ⟨⟩⟩ := List.mem_map.1 h
    exact .inr ⟨_, _, rows, .inr (.inr (.inr (.inl ⟨rfl, rfl, hi, late _ _ r live.run (by omega), rfl⟩)))⟩
  case confirm p n r old new live step rows =>
    refine .of_tags (.inr live.run) hz fun l e h => ?_
    obtain ⟨i, hi, ⟨⟩⟩ := List.mem_map.1 h
    exact .inr ⟨_, _, rows, .inr (.inr (.inr (.inr ⟨rfl, step, hi, late _ _ r live.run (by omega), rfl⟩)))⟩
  case answer => cases List.mem_singleton.1 hz; exact .answer rfl rfl

theorem Did.accepted (h : Did D C k st x st') {su j s} (e : st'.past.accepted su j = some s) : st.past.accepted su j = some s ∨
    ∃ p n list r K kind I, x = .accept p n list ∧ st.Live D p n r ∧ r.step = 4 ∧ r.invite = .setup K kind I ∧ su = D.H (.su r.rid list) ∧
      j = r.me.index ∧ s = r.written D K kind ∧ (st'.place p).runs n = none := by
  cases h <;> first | exact .inl e | skip
  rename_i p n list r K kind I su' _ _ _ _ _ _
  by_cases a : su = su'
  · subst a
    rcases update_some ((congrFun (update_self ..) j).symm.trans e) with ⟨rfl, ⟨⟩⟩ | ⟨-, e⟩
    · exact .inr ⟨_, _, _, _, _, _, _, rfl, ‹_›, ‹_›, ‹_›, ‹_›, rfl, rfl, by simp⟩
    · exact .inl e
  · exact .inl ((congrFun (update_of_ne a ..) j).symm.trans e)
theorem Did.admitted (h : Did D C k st x st') {su} (e : su ∈ st'.past.admitted) : su ∈ st.past.admitted ∨
    ∃ p kind L heard list K j s, x = .admit p kind L heard list ∧ st.Sits D p K j ∧ su = suOf D K kind L heard list ∧ (st.place p).setups su = some s ∧
      ∀ l ∈ L, st.Signed D K l (.claim K l .accept su) := by
  cases h <;> first | exact .inl e | skip
  rcases List.mem_cons.1 e with rfl | e
  · exact .inr ⟨_, _, _, _, _, _, _, _, rfl, ‹_›, ‹_›, ‹_›, ‹_›⟩
  · exact .inl e
theorem Did.opened (h : Did D C k st x st') {rid} (e : rid ∈ st'.past.opened) : rid ∈ st.past.opened ∨
    ∃ p n r, st.Live D p n r ∧ rid = r.rid ∧ (st'.place p).runs n = none ∧
      ((x = .disclose p n ∧ 2 ≤ r.step ∧ r.step < 7) ∨ ∃ l, x = .complain p n l ∧ r.me.new = false ∧ r.Waits) := by
  cases h <;> first | exact .inl e | (rcases List.mem_cons.1 e with rfl | e <;> first | exact .inl e | refine .inr ?_)
  case disclose => exact ⟨_, _, _, ⟨⟨_, _, ‹_›⟩, ‹_›⟩, rfl, by simp, .inl ⟨rfl, ‹_›, ‹_›⟩⟩
  case complain => exact ⟨_, _, _, ‹_›, rfl, by simp, .inr ⟨_, rfl, ‹_›, ‹_›⟩⟩

end KeyMoves
