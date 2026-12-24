import KeyMoves.Bytes.Proof.KeysSign

/-! # Bytes and symbols: round 1 -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open Case hiding str bits value run Key Word Run Setup Stored Work Load Local Named own secret
variable {T : Sorts} {F : Frame T}
section
variable {X : Case F} {S : Term T → Prop} [Easy S] {u : Store F} {b : Book F} {p n : ℕ} {r r' : Run (On T)} {nc nc' : Nonce} {l : Role} {x x' : Leaf (On T)}
theorem halves_gives {v v' : Invite (On T)} {i j : Role} {c c' : Ct (On T)} {k s} (hv : X.Stays u.book (·.invite X.G v) v') (hn : X.Stays u.book (·.nonce X.G nc) nc')
    (hc : X.Stays u.book (·.ct X.G c) c') (base : X.Stays u.book (·.base X.G k) (some s)) (aim : X.G.recv (v'.side j.new) j.index c' = k) :
    let h := KeyMoves.halves X.G.D k v' nc' i j c'
    X.Gives S u (halves (.own s) v nc i j c) (X.own h.1, X.own h.2) fun b => b.Has (.key h.1) ∧ b.Has (.key h.2) :=
  (prf_gives (w' := .half v' nc' i j c') (fun b le g => by simp only [Book.word, hv b le g, hn b le g, hc b le g]) (under_base base (by simp [Scene.aim, aim]))).bind
    fun u₁ n₁ q₁ => (prf_gives (w' := .tagKey v' nc' i j c') (fun b le g => by have le := n₁.le.trans le; simp only [Book.word, hv b le g, hn b le g, hc b le g])
      (under_base (base.up n₁.le) (by simp [Scene.aim, aim]))).bind fun _ n₂ q₂ => .pure ⟨q₁.1.up n₂.le, q₂.1⟩
/-- The leaf with the half and the tag key that the place computes. -/
def opened (X : Case F) (p : ℕ) (r' : Run (On T)) (nc' : Nonce) (l : Role) (x x' : Leaf (On T)) : Leaf (On T) :=
  let h := KeyMoves.halves X.G.D (x'.ct.open p) r'.invite nc' l r'.me x'.ct; { x with half := X.own h.1, tagKey := X.own h.2 }
/-- The terms that the test of a leaf names. -/
def Tried (X : Case F) (p : ℕ) (r' : Run (On T)) (nc' : Nonce) (l : Role) (x x' : Leaf (On T)) (b : Book F) : Prop :=
  let h := KeyMoves.halves X.G.D (x'.ct.open p) r'.invite nc' l r'.me x'.ct
  (b.Has (.key h.1) ∧ b.Has (.key h.2)) ∧ b.Has (.half false h.1 nc' x.src x.dst) ∧ b.Has (.half true h.2 nc' x.src x.dst)
theorem Tried.up : Up (Tried X p r' nc' l x x') := fun _ _ le h => ⟨⟨h.1.1.up le, h.1.2.up le⟩, h.2.1.up le, h.2.2.up le⟩
theorem try_gives (F' : X.Fields u.book r r') (fine : r'.Fine X.G.D p n) (hn : X.Stays u.book (·.nonce X.G nc) nc') (hc : X.Stays u.book (·.ct X.G x.ct) x'.ct)
    (wire : x.ct.target = 0 ∧ x.ct.secret = .own (bits x.ct.secret)) (ok : ∀ q K j n, x'.ct.secret = .kept q K j n → K.Ok X.G.D ∧ (K.line j).isSome) {A : Type} (y : A) :
    let h := KeyMoves.halves X.G.D (x'.ct.open p) r'.invite nc' l r'.me x'.ct
    X.Gives S u (do let h ← halves (← decaps p x.ct) r.invite nc l r.me x.ct; let b := { x with half := h.1, tagKey := h.2 }
                    pure (y, b, decide ((← sentLeaf r.invite nc b) = x)))
      (y, opened X p r' nc' l x x', decide (X.sentOf r.invite nc' (opened X p r' nc' l x x') h.1 h.2 = x)) (Tried X p r' nc' l x x') := .intro fun _ f => by
  have e : x.ct = ⟨0, .own (bits x.ct.secret)⟩ := by rw [← wire.1, ← wire.2]
  have hc' : X.Stays u.book (·.ct X.G ⟨0, .own (bits x.ct.secret)⟩) x'.ct := e ▸ hc
  have base := stays_open hc' f (fine_lt fine)
  have aim := X.G.recv_line (c := x'.ct) fine.line (fine_lt fine)
  rw [← F'.me]
  refine (e ▸ decaps_gives (fine_lt fine) hc' ok).bind fun u₁ n₁ _ =>
    (halves_gives (F'.invite.up n₁.le) (hn.up n₁.le) (hc.up n₁.le) (base.up n₁.le) aim).bind fun u₃ n₃ q₃ => ?_
  exact (sentLeaf_gives (hn.up (n₁.trans n₃).le) (key_of q₃.1 n₃.wf.fit) (key_of q₃.2 n₃.wf.fit)).bind fun u₄ n₄ q₄ => .pure ⟨⟨q₃.1.up n₄.le, q₃.2.up n₄.le⟩, q₄⟩
/-- The leaf passes on bytes just if it passes on symbols, and then the place holds it. -/
theorem tried_iff (f : X.Fine b) (F' : X.Fields b r r') (fine : r'.Fine X.G.D p n) (hx : X.Stays b (·.leaf X.G (r.invite.side x.dst.new) nc' x) x')
    (dst : x.dst = r.me) (ek : x.ek = X.G.P.ek p) (t : Tried X p r' nc' l x x' b) : let h := KeyMoves.halves X.G.D (x'.ct.open p) r'.invite nc' l r'.me x'.ct
    (X.sentOf r.invite nc' (opened X p r' nc' l x x') h.1 h.2 = x ↔ (x'.half, x'.tagKey) = h) ∧
      ((x'.half, x'.tagKey) = h → X.Stays b (·.came X.G (opened X p r' nc' l x x')) x') := by
  intro h
  have hc : X.Stays b (·.ct X.G x.ct) x'.ct := fun c le g => congrArg Leaf.ct (hx c le g)
  have line : (r.invite.side x.dst.new).line x.dst.index = some (X.G.P.ek p, X.G.P.vk p) := by
    rw [dst, ← X.G.line_iff (fine_lt fine), ← F'.side, ← F'.me]; exact fine.line
  have e : x' = ⟨x.src, x.dst, X.G.ekIn (r.invite.side x.dst.new) (X.G.P.ek p), x'.ct, x'.half, x'.tagKey⟩ := by rw [← hx b le_rfl f, ← ek]; rfl
  refine ⟨?_, fun c b' le g => ?_⟩
  · rw [Stays.iff (φ := fun c => c.leaf X.G (r.invite.side x.dst.new) nc') (stays_sent (a := opened X p r' nc' l x x') t.2 hc) hx f (f.leaf_inj _ _), e]
    simp only [opened, line, Option.getD_some, Leaf.mk.injEq, true_and, Prod.ext_iff, eq_comm, h]
  · rw [e, X.G.ekIn_ek (fine_lt fine) (Scene.mem_of_line line), show x'.half = h.1 from congrArg Prod.fst c, show x'.tagKey = h.2 from congrArg Prod.snd c]
    simp only [Book.came, opened, ek, X.G.ekOf_ek (fine_lt fine), hc b' le g]
    exact congrArg₂ _ (key_of t.1.1 f.toFit b' le g) (key_of t.1.2 f.toFit b' le g)
end
theorem rel_cases {α β : Type} {R : α → β → Prop} {x : Option α} {y : Option β} (h : Option.Rel R x y) :
    (x = none ∧ y = none) ∨ ∃ a c, x = some a ∧ y = some c ∧ R a c := by
  cases h
  exacts [.inr ⟨_, _, rfl, rfl, ‹_›⟩, .inl ⟨rfl, rfl⟩]
theorem Case.Done.cast' {X : Case F} {α β : Type} {S₀} {S : β → Term T → Prop} {u} {c : Code F α} {o o' : Option β} {R} (h : X.Done S₀ S u c o R) (e : o = o') :
    X.Done S₀ S u c o' R := e ▸ h
variable (X : Case F) (C : Picks (On T)) (i : Bool)
theorem step_hear' (p n list leaf) : X.StepOk C i (.hear p n list leaf) := .heeding rfl fun k u s s' tr b₀ ev st => by
  let nc (y : Role × Nonce) : Role × Nonce := (y.1, b₀.nonce X.G y.2)
  let lf (r : Run (On T)) (l : Role) := b₀.leaf X.G (r.invite.side (leaf l).dst.new) (b₀.nonce X.G ((list.lookup l).getD (0, 0))) (leaf l)
  have act {b r r'} (e : (s'.place p).runs n = some r') (F' : X.Fields b r r') : b₀.act X.G s'.veil (.hear p n list leaf) = .hear p n (list.map nc) (lf r) := by
    simp only [Book.act, veil_runs, e, Option.map_some, Run.veil, F'.side, X.G.back_com]; rfl
  have fst : (list.map nc).map Prod.fst = list.map Prod.fst := by rw [List.map_map]; rfl
  have filt (L : List Role) : (list.map nc).filter (·.1 ∈ L) = (list.filter (·.1 ∈ L)).map nc := by rw [List.filter_map]; rfl
  have hn {y} (m : y ∈ list) : X.Stays u.book (·.nonce X.G y.2) (nc y).2 :=
    (st.kept.mono (by simpa [Act.strings] using ⟨y.1, y.2.1, y.2.2, m, .inl rfl⟩)).nonce
  have hx (nd : (list.map Prod.fst).Nodup) (r) {y} (m : y ∈ list) : X.Stays u.book (·.leaf X.G (r.invite.side (leaf y.1).dst.new) (nc y).2 (leaf y.1)) (lf r y.1) := by
    simp only [lf, lookup_of_nodup nd m, Option.getD_some]
    exact (st.kept.mono fun a e => List.mem_flatMap.2 ⟨y, m, List.mem_cons_of_mem _ e⟩).leaf
  have f := st.base.fine
  refine ⟨?_, ?_, fun u₁ b le m pr => ?_⟩
  · rcases rel_cases ((st.base.rel.place p).runs n) with ⟨e, e'⟩ | ⟨r, r', e, e', rel⟩
    · simp only [heeds, Book.act, veil_runs, e, e']; exact .nil
    have F' := rel.fields f
    simp only [act e' F', heeds, veil_runs, e, e', Option.map_some, Option.elim_some, fst, Run.veil, F'.peers, F'.me, filt]
    split
    swap; · exact .nil
    simp only [List.map_map, List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun y m => ⟨F'.side _, rfl, (leaf_word F'.invite (hn (List.mem_of_mem_filter m)) (hx ‹_› _ (List.mem_of_mem_filter m))).1, rfl⟩
  · have : list.length ≤ (Act.hear p n list leaf : Act (On T)).strings.length := by
      simp only [Act.strings, List.length_flatMap]
      exact (List.length_map _).symm.trans_le (List.length_le_sum_of_one_le _ (by simp; omega))
    simp only [heeds, Book.act]
    rcases (s'.veil.place p).runs n with _ | r
    · exact Nat.zero_le _
    · simp only [Option.elim_some]
      split
      · exact (List.length_map _).trans_le ((List.length_filter_le ..).trans ((List.length_map _).trans_le (this.trans (Nat.le_add_left ..))))
      · exact Nat.zero_le _
  have f₁ := b.fine
  refine ⟨fun _ _ => False, ?_⟩
  rcases rel_cases ((b.rel.place p).runs n) with ⟨e, e'⟩ | ⟨r, r', e, e', rel⟩
  · have : ∀ l y, val X.t (KeyMoves.hear X.G.D s' p n l y) = none := fun l y => by simp [KeyMoves.hear, State.run, e']
    simp only [Book.act, step, KeyMoves.step, hear, this, ite_self]
    exact (Done.bind (g := fun _ => none) (run_sim b.rel f₁) fun _ _ _ _ _ lv => nomatch e.symm.trans lv.1.run).cast' (by simp)
  have F' := rel.fields f₁
  have fine := b.trace.fine (Was.head e')
  simp only [act e' F', heeds, veil_runs, e', Option.map_some, Option.elim_some, fst, Run.veil, F'.peers, F'.me, F'.side, filt] at pr ⊢
  simp only [Tr.Capped, not_false_eq_true, and_true, step, KeyMoves.step, hear, KeyMoves.hear, val_bind, val_guard, val_pure, ite_bind']
  refine .bind (run_sim b.rel f₁) fun u₂ r₁ r₂ _ n₂ ⟨lv, h0⟩ => ?_
  obtain rfl : r = r₁ := Option.some.inj (e.symm.trans lv.run)
  obtain rfl : r' = r₂ := Option.some.inj (e'.symm.trans lv.run')
  refine .given (nonce_gives (fine_lt fine)) fun u₃ n₃ q₃ => ?_
  have n₃ := n₂.trans n₃
  simp only [fst, F'.peers, F'.me, F'.invited, F'.side, filt]
  generalize hf : list.filter (fun y => decide (y.1 ∈ r.invite.peers r.me)) = from_ at pr ⊢
  have sub {y} (m : y ∈ from_) : y ∈ list := List.mem_of_mem_filter (hf ▸ m)
  have me : (r.me, (0, X.str (.nonce p n))) ∈ list ↔ (r.me, (p, n)) ∈ list.map nc := by
    simp only [List.mem_map, nc, Prod.mk.injEq]
    refine ⟨fun m => ⟨_, m, rfl, ((hn m).up (le.trans n₃.le)).unique (stays_nonce q₃ n₃.wf.fit) n₃.fine⟩, fun ⟨y, m, a, c⟩ => ?_⟩
    rwa [← a, ← (Stays.iff (φ := fun c => c.nonce X.G) ((hn m).up (le.trans n₃.le)) (stays_nonce q₃ n₃.wf.fit) n₃.fine n₃.fine.nonce_inj).2 c]
  have ek {l} (d : (leaf l).dst = r.me) : (lf r l).ek = p ↔ (leaf l).ek = X.G.P.ek p := by
    have line : (r.invite.side r.me.new).line r.me.index = some (X.G.P.ek p, X.G.P.vk p) := by
      rw [← X.G.line_iff (fine_lt fine), ← F'.side, ← F'.me]; exact fine.line
    simp only [lf, Book.leaf, d]
    exact ⟨fun c => X.G.ekIn_inj (c.trans (X.G.ekIn_ek (fine_lt fine) (Scene.mem_of_line line)).symm), fun c => c ▸ X.G.ekIn_ek (fine_lt fine) (Scene.mem_of_line line)⟩
  refine .check (Sim.guard Iff.rfl) (fun no => ?_) fun ⟨nd, inv, own, ok⟩ u₄ n₄ => ?_
  · refine Option.bind_eq_none_iff.2 fun _ c => (no ?_).elim
    obtain ⟨a₁, a₂, a₃, a₄⟩ := (Option.ite_none_right_eq_some.1 c).1
    refine ⟨a₁, fun y m => a₂ (nc y) (List.mem_map_of_mem m), me.2 a₃, fun y m => ?_⟩
    obtain ⟨c₁, c₂, c₃, -⟩ := a₄ (nc y) (List.mem_map_of_mem m)
    exact ⟨c₁, c₂, (ek c₂).1 c₃⟩
  have n₄ := n₃.trans n₄
  simp only [if_pos nd, List.map_map, List.forall_mem_map] at pr ⊢
  refine .check (Sim.all (p := fun y => X.Pass u₁.signed ev (.sig (X.G.com (r.invite.side y.1.new)) y.1.index (.leaf r'.invite (nc y).2 (lf r y.1)))) fun u' n' y m => ?_)
    (fun no => Option.bind_eq_none_iff.2 fun _ _ => if_neg (by exact no)) fun yes u₅ n₅ => ?_
  · have le := le.trans (n₄.trans n').le
    obtain ⟨o, sim, pass, -⟩ := signed_sim (X := X) (S := X.Calm s' tr) (u := u') (K := r.invite.side y.1.new) (j := y.1.index) (ev := ev)
      (leaf_word (F'.invite.up (n₄.trans n').le) ((hn (sub m)).up le) ((hx nd r (sub m)).up le)).1 (Easy.of _ rfl)
    exact ⟨o, sim.mono fun _ _ _ _ _ c => c.1, (n₄.trans n').signed ▸ pass⟩
  have n₅ := n₄.trans n₅
  rw [if_pos ⟨nd, inv, me.1 own, fun y m =>
    ⟨(ok y m).1, (ok y m).2.1, (ek (ok y m).2.1).2 (ok y m).2.2, pr yes y m⟩⟩]
  rw [Option.bind_some, if_pos (by exact yes)]
  have hc {y} (m : y ∈ from_) : X.Stays u₁.book (·.ct X.G (leaf y.1).ct) (lf r y.1).ct := fun c l g => congrArg Leaf.ct (hx nd r (sub m) c (le.trans l) g)
  refine .given (Gives.mapM (fun _ => Tried.up) fun u' n' y m => try_gives (l := y.1) ((rel.up (n₅.trans n').le).fields n'.fine) fine
    ((hn (sub m)).up (le.trans (n₅.trans n').le)) ((hc m).up (n₅.trans n').le) (st.wire y.1).1
    (fun q K j a c => let h := b.sound _ (has_cap (hc m) f₁ c).1 q K j a c; ⟨h.2.1, h.2.2.2⟩) y) fun u₆ n₆ q₆ => ?_
  have n₆ := n₅.trans n₆
  have F₆ := (rel.up n₆.le).fields n₆.fine
  let good (y : Role × Nonce) : Prop := ((lf r y.1).half, (lf r y.1).tagKey) = KeyMoves.halves X.G.D ((lf r y.1).ct.open p) r'.invite (nc y).2 y.1 r.me (lf r y.1).ct
  have tried {y} (m : y ∈ from_) := tried_iff (l := y.1) n₆.fine F₆ fine ((hx nd r (sub m)).up (le.trans n₆.le)) (ok y m).2.1 (ok y m).2.2 (q₆ y m)
  have isGood {y} : _ ↔ good y := iff_of_eq (congrArg (fun z => ((lf r y.1).half, (lf r y.1).tagKey) =
    KeyMoves.halves X.G.D ((lf r y.1).ct.open p) r'.invite (nc y).2 y.1 z (lf r y.1).ct) F'.me)
  rw [List.map_congr_left (g := fun y => (y, opened X p r' (nc y).2 y.1 (leaf y.1) (lf r y.1), decide (good y))) fun y m => by
    exact Prod.ext rfl (Prod.ext rfl (decide_eq_decide.2 ((tried m).1.trans isGood)))]
  simp only [List.filter_map, List.map_map, Function.comp_def, List.map_id', decide_not, ne_eq]
  generalize hb : from_.filter (fun y => !decide (good y)) = fails
  have bad {y} : y ∈ fails ↔ y ∈ from_ ∧ ¬ good y := by simp [← hb]
  refine .sure ((Ends.signing (w := fun y => .dispute r'.invite (nc y).2 (lf r y.1)) (j := fun _ σ => σ) (Q := fun y c => c.Has (.hash (.dispute r'.invite (nc y).2 (lf r y.1))))
    (fun _ => .has _) fun u' l y m => (sign_ends (leaf_word (F₆.invite.up l) ((hn (sub (bad.1 m).1)).up ((le.trans n₆.le).trans l))
      ((hx nd r (sub (bad.1 m).1)).up ((le.trans n₆.le).trans l))).2).mono fun _ a _ _ _ _ _ c => ⟨a, rfl, c⟩).after fun v a w fv g ⟨ea, es, q⟩ => .pure ?_)
  have lv := n₆.le.trans g.le
  have R := rel.up lv
  refine .tags (t := []) (l := fails.map fun y => (p, X.G.H (.dispute r'.invite (nc y).2 (lf r y.1)))) rfl b w fv lv rfl
    (Rel.logs (s' := s'.putRun p n (some _)) (Rel.putRun (b.rel.up fv lv) (.some ?_)) _) rfl (by simp) nofun
      (by rw [State.sign_sigs, List.map_map]; rfl) ?_ (n₆.signed ▸ es) ?_
  · refine ⟨fun c l e => ?_, fun _ _ _ _ c => (by cases c), R.out⟩
    have got (l' : Role) : (((from_.filter fun y => decide (good y)).map fun y => (y.1, opened X p r' (nc y).2 y.1 (leaf y.1) (lf r y.1))).lookup l').map (c.came X.G) =
        if l' ∈ from_.map Prod.fst ∧ l' ∉ fails.map Prod.fst then some (lf r l') else none := by
      have nd' : (from_.map Prod.fst).Nodup := nd.sublist (hf ▸ List.filter_sublist.map _)
      split
      · next c' =>
        obtain ⟨y, m, rfl⟩ := List.mem_map.1 c'.1
        have gd : good y := by_contra fun no => c'.2 (List.mem_map_of_mem (bad.2 ⟨m, no⟩))
        rw [lookup_of_nodup (b := opened X p r' (nc y).2 y.1 (leaf y.1) (lf r y.1)) (by rw [List.map_map]; exact nd'.sublist (List.filter_sublist.map Prod.fst))
          (by exact List.mem_map.2 ⟨y, List.mem_filter.2 ⟨m, decide_eq_true gd⟩, rfl⟩)]
        exact congrArg some ((tried m).2 (isGood.2 gd) c (g.le.trans l) e)
      · next c' =>
        rw [List.lookup_eq_none_iff.2 fun z m => ?_]; · rfl
        obtain ⟨y, m₁, rfl⟩ := List.mem_map.1 m
        obtain ⟨m, gd⟩ := List.mem_filter.1 m₁
        refine bne_iff_ne.2 fun e' => c' ⟨e' ▸ List.mem_map_of_mem m, fun m' => ?_⟩
        obtain ⟨y', m', e''⟩ := List.mem_map.1 m'
        have : y' = y := List.inj_on_of_nodup_map nd' (bad.1 m').1 m (e''.trans e')
        exact (bad.1 m').2 (this ▸ of_decide_eq_true gd)
    have all := R.all c l e
    have hl : c.heard X.G list = list.map nc := List.map_congr_left fun y m => Prod.ext rfl (hn m c ((le.trans lv).trans l) e)
    simp only [Book.run, h0, Run.mk.injEq] at all ⊢
    obtain ⟨a₁, a₂, a₃, -, a₅, a₆, a₇, -, -, -, a₈⟩ := all
    exact ⟨a₁, trivial, a₃, funext got, a₅, a₆, a₇, trivial, hl, rfl, a₈⟩
  · rintro _ m; obtain ⟨y, m', rfl⟩ := List.mem_map.1 m; exact ⟨_, rfl, q y m'⟩
  · show a = _
    rw [ea, n₆.signed, List.map_nil, List.nil_append]
    exact List.ext_getElem (by simp [signs_length]) fun _ _ _ => by simp

end KeyMoves.Bytes
