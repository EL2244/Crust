import Gyre.Party.Proof.NamingOpen
/-! # Naming: tags are passed on -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

theorem Firm.range (h : Firm w.O d) (j) (hj : j ∈ d.members) : 1 ≤ j ∧ j ≤ 128 := h.sane.range j (h.members.2 j hj)
theorem World.Beside.noted {X : Lead} (h : w.Beside d X) {n : ℕ} {s : List (ℕ × Bytes)} {k : ℕ} (V : Bytes) (hs : Among (s.map (·.1)) d.members)
    (hl : ∀ y ∈ s, y.2.length = 64) : w.Beside d { X with vouched := (n, s, k), view := V } :=
  { h with form := { h.form with senders := hs.mono fun j hj => h.form.members.2 j (h.same ▸ hj) }, statements := hl }
theorem World.Beside.counts {X : Lead} (h : w.Beside d X) (set tried) : w.Beside d { X with set, tried } :=
  { h with toKeeps := { h.toKeeps with }, form := { h.form with } }
/-- What a member does with a message to the node at which it stands. -/
theorem take_node {i : ℕ} {y : Member} (hy : w.At d M i (bare y)) (hm : d.mode = .running) (hM : tagOf M ∈ [2, 3, 6, 8]) (coins) {kind : Fin 256}
    (hk : kind.val ∈ [5, 6, 7, 10]) (b) : w.take i coins y (kind :: b) = .error .outOfTurn ∨ w.Is d.batch i y ∧ ∃ r : Run, r.members = d.members ∧
      r.got.length = d.members.length ∧ r.vote = .none ∧ r.view = d.view ∧ r.plan = M.map (pt i) ∧ r.locked = d.locked ∧ r.shown = d.shown ∧
      w.take i coins y (kind :: b) = y.run w.O w.E w.Ends (some { w.me i with fresh := coins }) r kind.val b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  obtain ⟨hI, ⟨_, _, _, _, _, p⟩ | ⟨r, p, h1, h2, h3, ⟨s1, s2, s3⟩ | ⟨s1, s2⟩⟩⟩ := hy.running hm
  · exact .inl (take_objected p (by omega))
  · have : w.arrive d.view (M.map (pt i)) = (d.view, M.map (pt i)) := by cases M <;> first | rfl | simp [tagOf] at hM
    rw [this] at s1
    exact .inr ⟨hI, r, h1, h2, h3, congrArg Prod.fst s1, congrArg Prod.snd s1, s2, s3, take_run p h3⟩
  · refine .inl ((take_run p h3).trans ?_)
    rcases hk with e | e | e | e <;> simp [Member.run, e, s1, s2] <;> rfl
theorem run_echo {y : Member} {r : Run} {k} (h : r.plan = .echo k) (id b) : y.run w.O w.E w.Ends (some id) r 5 b =
    if y.Quorum w.O r (Member.echoKind r) b then .ok (y.enter w.O w.E w.Ends (some id) ⟨[], []⟩ { r with view := w.O.view r.view 5 [] } k)
    else .error .tooFew := by
  cases e : r.locked <;> simp [Member.run, h, e] <;> rfl
theorem run_show {y : Member} {r : Run} {v note k} (h : r.plan = .show v note k) (id b) : y.run w.O w.E w.Ends (some id) r 6 b =
    (y.opened w.O r (Member.showKind r) v b).elim (.error .tooFew) fun o =>
      .ok (y.enter w.O w.E w.Ends (some id) ⟨[], []⟩ { r with view := w.O.view r.view 6 (pack o) } (k o)) := by
  cases e : r.locked <;> simp [Member.run, h, e] <;> rfl
theorem quorum_signed {y : Member} {r : Run} {kind : ℕ} {g : List (ℕ × Bytes)} (hg : Among (g.map (·.1)) r.members) (hr : ∀ j ∈ r.members, 1 ≤ j ∧ j ≤ 128)
    (hT : y.task.who.T ≤ g.length) (h0 : 0 < g.length)
    (h : ∀ a ∈ g, a.2.length = sigBytes ∧ y.task.who.signed w.O a.1 "gyre/statement" (y.statement w.O r kind (zeros 64)) a.2) :
    y.Quorum w.O r kind (putParties (g.map (·.1)) ++ g.flatMap (·.2)) :=
  ⟨g, proofs_signed [] hg hr (List.length_pos_iff.1 h0) fun a ha => (h a ha).1, hT.trans (count_signed hg.nodup (fun _ => y.statement w.O r kind (zeros 64)) h)⟩
/-- The relay once the senders of other answers are named. -/
def passOn (O : Oracles) (c : Lead) (a : Answers) (kind : ℕ) (then' : Lead → Lead) (mode : Mode) : Event × Lead :=
  let g := a.filter fun x => c.Tags x.2
  if g.length < c.task.who.T then c.fail else
  (then' { c with vouched := (c.log.length, g.map fun x => (x.1, c.statement O (zeros 64)), 0) }).send [byte kind]
    (c.members.map (c.tagsFor g 1)) mode
theorem relay_moves {kind then' mode} (h : w.Takes d M a) (tags : ∀ y ∈ a, y.1 ∉ w.C → d.Tags y.2)
    (go : ∀ l, w.Takes (d.name l) M a → w.Moves (d.name l) M (passOn w.O (d.name l) a kind then' mode).2) :
    w.Moves d M (d.relay w.O a kind then' mode).2 := by
  have t := h.name (l := (a.filter fun x => ¬ d.Tags x.2).map (·.1)) fun j hj => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
    obtain ⟨h1, h2⟩ := List.mem_filter.1 hy
    exact ⟨h.sorted.ans.1.2 _ (List.mem_map_of_mem h1), by_contra fun hC => of_decide_eq_true h2 (tags y h1 hC)⟩
  exact (go _ t).named
theorem pass_echo (hw : w.Fine) {k} (h : w.Takes d (.echo k) a) (hm : d.mode = .running) : w.Moves d (.echo k)
    (passOn w.O d a 5 (fun d => { d with view := w.O.view d.view 5 [] }.enter w.H w.E (k.map Prod.snd)) .running).2 := by
  unfold passOn
  extract_lets g
  split
  · exact ⟨h.fair, .inl rfl⟩
  have n := h.node (.inl hm)
  have f := h.sorted.toFirm
  have sub : Among ((g.map fun x => (x.1, d.statement w.O (zeros 64))).map (·.1)) d.members := by
    rw [List.map_map]; exact h.sorted.ans.1.sub (List.filter_sublist.map _)
  have tg := n.gram.1
  refine tagged_moves hw (N := k) ((h.beside (by rw [hm]; nofun)).noted _ sub fun y hy => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact hw.whole.long.1 ..) rfl n.zero h.sorted.locked n.low n.gram.2
    (by split at tg <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at tg ⊢ <;> omega) rfl ⟨List.length_map _, fun _ _ => Nat.zero_le _⟩ 5
    fun i hi hC => ⟨fun tail y coins z hy ht => ?_, fun s s1 s2 s3 y coins err hy ht => ?_⟩
  · obtain e | ⟨hI, r, r1, r2, r3, r4, r5, r6, r7, e⟩ := take_node hy hm (by simp [tagOf]) coins (kind := 5) (by decide) tail
    · cases e.symm.trans ht
    · have ht := (run_echo r5 _ _).symm.trans (e.symm.trans ht)
      split at ht <;> cases ht
      exact ⟨hI, { r with view := w.O.view r.view 5 [] }, r1, r2, r3, r4 ▸ rfl, r6, r7, rfl⟩
  · obtain e | ⟨hI, r, r1, r2, r3, r4, r5, r6, r7, e⟩ := take_node hy hm (by simp [tagOf]) coins (kind := 5) (by decide)
      (putParties (s.map (·.1)) ++ s.flatMap (·.2))
    · cases e.symm.trans ht; exact ⟨nofun, nofun⟩
    · have ht := (run_echo r5 _ _).symm.trans (e.symm.trans ht)
      have et : y.task = w.x := hI.task
      have := f.big; rw [h.task] at this
      rw [if_pos (quorum_signed (r1 ▸ sub.sub s1) (r1 ▸ f.range) (et ▸ s2) (by omega) fun x hx => by
        obtain ⟨l, _, m, q⟩ := s3 x hx
        obtain ⟨_, -, e⟩ := List.mem_map.1 m
        refine ⟨l, ?_⟩
        rw [et, show y.statement w.O r _ _ = _ from Eq.trans ?_ (congrArg Prod.snd e)]
        · exact q
        · simp only [Member.statement, Lead.statement, Member.echoKind, hm, n.plan, Plan.map, r4, r6, show y.batch = d.batch from hI.batch]
          rfl)] at ht
      cases ht
theorem pass_votes (hw : w.Fine) (h : w.Takes d M a) (hm : d.mode = .votes) : w.Moves d M (passOn w.O d a 9 id .seeds).2 := by
  unfold passOn
  extract_lets g
  split
  · exact ⟨h.fair, .inl rfl⟩
  have f := h.sorted.toFirm
  have lk := h.free (by rw [hm]; nofun)
  have sub : Among ((g.map fun x => (x.1, d.statement w.O (zeros 64))).map (·.1)) d.members := by
    rw [List.map_map]; exact h.sorted.ans.1.sub (List.filter_sublist.map _)
  have b := (h.beside (by rw [hm]; nofun)).noted (n := d.log.length) (k := 0) d.view sub fun y hy => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact hw.whole.long.1 ..
  generalize hX : ({ d with vouched := _, view := d.view } : Lead) = X at b
  rw [id]
  have take {i y} (hy : w.At d M i (bare y)) (coins tail) : w.Is d.batch i y ∧ ∃ r : Run, r.members = d.members ∧ w.take i coins y (9 :: tail) =
      if y.Quorum w.O r 7 tail then .ok (6 :: y.seed, y.at' { r with vote := .disclosed }) else .error .tooFew := by
    unfold World.At at hy
    rw [hm] at hy
    obtain ⟨hI, r, p, r1, r2⟩ := hy
    refine ⟨{ hI with }, r, r1, ?_⟩
    unfold World.take Member.handle
    simp only [List.headD_cons, List.tail_cons, show y.phase = _ from p, r2]
    rfl
  have step (own) (i) (tail) : w.Step i (w.At d M i) (9 :: tail) (w.At (X.send [byte 9] own .seeds).2 M i) (w.Good (X.send [byte 9] own .seeds).2 M i)
      (w.Certifies (X.send [byte 9] own .seeds).2 M i) := fun y coins rep z hy ht => by
    obtain ⟨hI, r, -, e⟩ := take hy coins tail
    rw [e] at ht
    split at ht <;> cases ht
    exact ⟨trivial, fun _ _ => ⟨nofun, congrArg _ (hI.seed.trans (by rw [show (X.send _ _ _).2.batch = d.batch from b.batch]))⟩, fun _ => .inl⟩
  obtain ⟨-, -, m3, m4⟩ := msg_send (d := X) [byte 9] (d.members.map (d.tagsFor g 1)) .seeds 0
  have v : X.vouched = (d.log.length, g.map fun x => (x.1, d.statement w.O (zeros 64)), 0) := hX ▸ rfl
  refine ⟨b.fair, .inr ⟨M, { b.toKeeps with old := fun k hk i => (msg_old _ _ _ (b.length ▸ hk) i).trans (b.old k hk i) },
    .inl ⟨b.length ▸ m3, ⟨b.task, b.form.sends b.side b.noGifts b.tested nofun nofun (.inr (by simp [b.same]))
      (.inr ⟨by rw [v, b.length], by simp [b.same], fun _ _ => by rw [v]; exact Nat.zero_le _⟩) (fun q => nomatch q.1), nofun,
      fun q => q.elim nofun nofun, fun _ => b.locked.trans lk, nofun, b.statements, fun _ _ _ i hi hC e he => ?_,
      fun q => nomatch q.1⟩, fun i hi hC => ?_⟩⟩⟩
  · rw [m4] at he
    cases he
    rw [show (X.send _ _ _).2.vouched = _ from v, show (X.send _ _ _).2.task = w.x from b.task]
    refine ⟨fun tail => step _ i tail, fun s s1 s2 s3 y coins err hy ht => ?_⟩
    obtain ⟨hI, r, r1, e⟩ := take hy coins (putParties (s.map (·.1)) ++ s.flatMap (·.2))
    have et : y.task = w.x := hI.task
    have := f.big; rw [h.task] at this
    have ht := e.symm.trans ht
    rw [if_pos (quorum_signed (r1 ▸ sub.sub s1) (r1 ▸ f.range) (et ▸ s2) (by omega) fun x hx => by
      obtain ⟨l, _, m, q⟩ := s3 x hx
      obtain ⟨_, -, e⟩ := List.mem_map.1 m
      refine ⟨l, ?_⟩
      rw [et, show y.statement w.O r _ _ = _ from Eq.trans ?_ (congrArg Prod.snd e)]
      · exact q
      · simp [Member.statement, Lead.statement, hm, show y.batch = d.batch from hI.batch])] at ht
    cases ht
  · rw [← b.length, msg_new]; exact step _ i _
theorem votes_moves (hw : w.Fine) (h : w.Takes d M a) (hm : d.mode = .votes) : w.Moves d M (d.relay w.O a 9 id .seeds).2 :=
  relay_moves h (fun y hy hC => by have := (h.good y hy hC).2; rwa [hm] at this) fun _ t => pass_votes hw t hm
theorem opening_true (hw : w.Fine) {v note k} (h : w.Takes d (.show v note k) a) (hm : d.mode = .running) {o own X}
    (e : d.opening w.O w.dec a v.length = some (o, own, X)) : o = v.map (pt 0) ∧ w.Beside d X ∧ X.shown = d.shown ∧ ∀ set tried,
      tagOf (k o) ∈ [3, 4, 5, 7] → w.Moves d (.show v note k) (({ X with set, tried }.enter w.H w.E ((k o).map Prod.snd)).send [6] own .running).2 := by
  have n := h.node (.inl hm)
  have f := h.sorted.toFirm
  have low (x) (hx : x ∈ v) : x.1.natDegree ≤ d.batch.f := n.low.1 _ (List.mem_map_of_mem hx)
  unfold Lead.opening at e
  obtain ⟨⟨g, d'⟩, e1, e⟩ := Option.map_eq_some_iff.1 e
  obtain ⟨⟨l, rfl, hl⟩, g1, g2, g3⟩ := decoded_true hw f h.task h.sorted.ans low n.gram.1 5 (fun y hy hC => by
    have := (h.good y hy hC).2; rwa [hm] at this) e1
  dsimp only at e
  generalize hk : (a.filter fun x => x.1 ∈ g.map (·.1)) = kept at e
  have ks : Among (kept.map (·.1)) d.members := hk ▸ h.sorted.ans.1.sub (List.filter_sublist.map _)
  have ke : kept.map (·.1) = g.map (·.1) := eq_of_rises ks.1 (h.sorted.ans.1.1.sublist g2) fun j => ⟨fun hj => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj; rw [← hk] at hx; exact of_decide_eq_true (List.mem_filter.1 hx).2, fun hj => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (g2.subset hj); exact List.mem_map_of_mem (hk ▸ List.mem_filter.2 ⟨hx, decide_eq_true hj⟩)⟩
  have kt (x) (hx : x ∈ kept) : cut x.2 1 (packedLen v.length) = pack (v.map (pt x.1)) := by
    obtain ⟨y, hy, q⟩ := List.mem_map.1 (show x.1 ∈ g.map (·.1) from ke ▸ List.mem_map_of_mem hx)
    rw [← hk] at hx
    rw [((g3 y hy).2 x (List.mem_filter.1 hx).1 q.symm).2, (g3 y hy).1, q]
  have kl : kept.length = g.length := by simpa using congrArg List.length ke
  have eo : d.value g v.length = v.map (pt 0) := by
    have pts : Points ((g.take (d.batch.f + 1)).map (·.1)) := points_of_le ((ke ▸ ks.nodup).sublist ((List.take_sublist ..).map _)) fun j hj => by
      have := f.range j (ks.2 j (ke ▸ ((List.take_sublist ..).map _).subset hj)); omega
    rw [Lead.value, through_take, List.length_map, ← List.map_take, List.length_take, min_eq_left (by omega),
      List.map_congr_left (g := (fun j => v.map (pt j)) ∘ fun x : ℕ × List Fq => x.1) fun (x : ℕ × List Fq) hx => (g3 x (List.mem_of_mem_take hx)).1, ← List.map_map]
    exact through_pt pts (fun x hx => by have := low x hx; simp; omega) 0
  obtain ⟨rfl, rfl, rfl⟩ := e
  have b := ((h.name hl).beside (by rw [show (d.name l).mode = _ from hm]; nofun)).noted (n := d.log.length)
    (k := 1 + d.batch.f + d.batch.f * packedLen v.length) (w.O.view d.view 6 (pack (d.value g v.length)))
    (s := kept.map fun x => (x.1, d.statement w.O (w.O.digest 19 (cut x.2 1 (packedLen v.length))))) (by rw [List.map_map]; exact ks) fun y hy => by
      obtain ⟨_, -, rfl⟩ := List.mem_map.1 hy; exact hw.whole.long.1 ..
  have b : w.Beside d _ := { b with toKeeps := { b.toKeeps with } }
  refine ⟨eo, b, rfl, fun set tried tg => ?_⟩
  have base (i) : let B := (((kept.take (d.batch.f + 1)).filter (·.1 ≠ i)).take d.batch.f)
      Among (B.map (·.1)) d.members ∧ B.length = d.batch.f ∧ i ∉ B.map (·.1) ∧
      B.flatMap (cut ·.2 1 (packedLen v.length)) = (B.map (·.1)).flatMap fun j => pack (v.map (pt j)) := by
    intro B
    have sb : B.Sublist kept := (List.take_sublist ..).trans (List.filter_sublist.trans (List.take_sublist ..))
    refine ⟨ks.sub (sb.map _), ?_, fun m => ?_, by rw [List.flatMap_map]; exact List.flatMap_congr fun x hx => kt x (sb.subset hx)⟩
    · have := filter_ne_le (ks.nodup.sublist ((List.take_sublist (d.batch.f + 1) kept).map _)) i
      rw [List.filter_map, List.length_map, List.length_map, List.length_take] at this
      rw [List.length_take]; exact min_eq_left (Nat.le_of_succ_le_succ ((min_eq_left (by omega)).ge.trans this))
    · obtain ⟨x, hx, q⟩ := List.mem_map.1 m
      simpa [q] using (List.mem_filter.1 (List.mem_of_mem_take hx)).2
  have pre (i) : let B := ((((kept.take (d.batch.f + 1)).filter (·.1 ≠ i)).take d.batch.f).map (·.1))
      (putParties B ++ B.flatMap fun j => pack (v.map (pt j))).length = 1 + d.batch.f + d.batch.f * packedLen v.length := by
    intro B
    rw [List.length_append, length_putParties, length_flatMap_const _ (packedLen v.length) _ fun x _ => by simp [pack_length], List.length_map,
      (base i).2.1]; ring
  refine tagged_moves hw (b.counts set tried) rfl n.zero h.sorted.locked
    (n.low.2 _) (n.gram.2 _).2 tg rfl ⟨List.length_map _, fun x hx => ?_⟩ 6 fun i hi hC => ?_
  · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    rw [(base i).2.2.2, List.length_append, pre]; exact Nat.le_add_right ..
  obtain ⟨b1, b2, b3, b4⟩ := base i
  have pl := pre i
  rw [List.getD_eq_getElem _ _ (by simpa using List.idxOf_lt_length_of_mem hi), List.getElem_map, List.getElem_idxOf, b4]
  replace b2 := (List.length_map (·.1)).trans (b2.trans (f.f.trans (congrArg (·.who.f) h.task)))
  generalize ((((kept.take (d.batch.f + 1)).filter (·.1 ≠ i)).take d.batch.f).map (·.1)) = B at b1 b2 b3 pl
  dsimp only
  rw [List.take_left' pl]
  have key {y : Member} (hy : w.At d (.show v note k) i (bare y)) (coins tail) :
      w.take i coins y (6 :: (putParties B ++ B.flatMap fun j => pack (v.map (pt j))) ++ tail) = .error .outOfTurn ∨ w.Is d.batch i y ∧ ∃ r : Run,
      r.members = d.members ∧ r.got.length = d.members.length ∧ r.vote = .none ∧ r.view = d.view ∧ r.locked = d.locked ∧ r.shown = d.shown ∧
      w.take i coins y (6 :: (putParties B ++ B.flatMap fun j => pack (v.map (pt j))) ++ tail) =
        ((Member.proofs r ((putParties B ++ B.flatMap fun j => pack (v.map (pt j))) ++ tail) (putParties B ++ B.flatMap fun j => pack (v.map (pt j))).length).bind
          fun l => if 2 * y.task.who.f + 1 ≤ 1 + l.countP fun x => decide (y.Vouched w.O x.1 x.2 (y.statement w.O r (Member.showKind r)
            (w.O.digest 19 (pack (v.map (pt x.1)))))) then some (v.map (pt 0)) else none).elim (.error .tooFew) fun o =>
          .ok (y.enter w.O w.E w.Ends (some { w.me i with fresh := coins }) ⟨[], []⟩ { r with view := w.O.view r.view 6 (pack o) } ((k o).map (pt i))) := by
    refine (take_node hy hm (by simp [tagOf]) coins (kind := 6) (by decide) _).imp id fun ⟨hI, r, r1, r2, r3, r4, r5, r6, r7, e⟩ =>
      ⟨hI, r, r1, r2, r3, r4, r6, r7, e.trans ((run_show r5 _ _).trans ?_)⟩
    have me : y.me = i := hI.me
    have et : y.task = w.x := hI.task
    have := opened_eq (w := w) (y := y) (r := r) (v := v) (r1 ▸ b1) (r1 ▸ f.range) (by have := f.range i hi; omega) (et ▸ b2) (me ▸ b3)
      (fun x hx => by rw [et, ← h.task, ← f.f]; exact low x hx) (Member.showKind r) tail
    rw [me] at this
    exact congrArg (fun o : Option (List Fq) => o.elim _ _) this
  refine ⟨fun tail y coins z hy ht => ?_, fun s s1 s2 s3 y coins err hy ht => ?_⟩
  · obtain e | ⟨hI, r, r1, r2, r3, r4, r6, r7, e⟩ := key hy coins tail
    · cases e.symm.trans ht
    · rw [e] at ht
      cases q : Member.proofs r _ _ <;> rw [q] at ht
      · cases ht
      rw [Option.bind_some] at ht
      split at ht <;> cases ht
      exact ⟨hI, { r with view := w.O.view r.view 6 (pack (v.map (pt 0))) }, r1, r2, r3,
        show w.O.view r.view 6 _ = w.O.view d.view 6 _ by rw [r4, eo], r6, r7, by rw [eo]⟩
  · obtain e | ⟨hI, r, r1, r2, r3, r4, r6, r7, e⟩ := key hy coins (putParties (s.map (·.1)) ++ s.flatMap (·.2))
    · cases e.symm.trans ht; exact ⟨nofun, nofun⟩
    have et : y.task = w.x := hI.task
    have big := f.big
    rw [h.task, f.f, h.task] at big
    rw [List.map_map] at s1
    have am : Among (s.map (·.1)) r.members := r1 ▸ ks.sub s1
    rw [e, proofs_signed _ am (r1 ▸ f.range) (List.length_pos_iff.1 (by omega)) fun x hx => (s3 x hx).1, Option.bind_some, if_pos (by
      refine le_trans (by rw [et]; omega) (count_signed am.nodup (fun j => y.statement w.O r (Member.showKind r)
        (w.O.digest 19 (pack (v.map (pt j))))) fun x hx => ?_)
      obtain ⟨l, _, m, q⟩ := s3 x hx
      obtain ⟨u, hu, e⟩ := List.mem_map.1 m
      refine ⟨l, ?_⟩
      rw [et, show y.statement w.O r _ _ = _ from Eq.trans ?_ (congrArg Prod.snd e)]
      · exact q
      · rw [kt u hu, show u.1 = x.1 from (Prod.mk.inj e).1]
        simp only [Member.statement, Lead.statement, Member.showKind, hm, n.plan, Plan.map, r4, r6, r7, show y.batch = d.batch from hI.batch]
        rfl)] at ht
    cases ht
theorem shares_moves (hw : w.Fine) {v note k} (h : w.Takes d (.show v note k) a) (hm : d.mode = .running) :
    w.Moves d (.show v note k) (d.shares w.O w.H w.E w.dec (v.map Prod.snd) (fun o => (k o).map Prod.snd) a).2 := by
  have n := h.node (.inl hm)
  unfold Lead.shares
  rw [List.length_map]
  split
  · obtain ⟨l, e₀, hl⟩ := formed_true (v := v) (tags := 32 * (d.members.length - 1)) h.sorted.ans 5 fun y hy hC => by
      have := (h.good y hy hC).2; rwa [hm] at this
    rw [show d.formed a 5 v.length _ = _ from e₀]
    dsimp only
    split
    · exact ⟨(h.name hl).fair, .inl rfl⟩
    · exact (vote_moves hw ((h.name hl).beside (by rw [show (d.name l).mode = _ from hm]; nofun)) hm
        (show d.locked = false by simpa using ‹¬ d.locked = true›)).named
  rename_i o own X e
  obtain ⟨-, b, -, go⟩ := opening_true hw h hm e
  have tg := (n.gram.2 o).1
  dsimp only
  cases q : k o <;> rw [q] at go tg <;> dsimp only [Plan.map]
  case stop =>
    split
    · exact ⟨b.fair, .inl rfl⟩
    · exact vote_moves hw (b.counts _ X.tried) hm
        (by simpa using ‹¬ d.locked = true›)
  case lock K =>
    split
    · exact go _ X.tried (by simp [tagOf])
    · split
      · exact ⟨b.fair, .inl rfl⟩
      · exact go _ X.tried (by simp [tagOf])
  case «show» u note g => split <;> exact go _ _ (by simp [tagOf])
  case tell => exact go _ _ (by simp [tagOf])
  case store => exact go _ _ (by simp [tagOf])
  all_goals split at tg <;> simp [tagOf] at tg
end Gyre.Party.Naming
