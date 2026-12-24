import Gyre.Party.Proof.NamingDefs
/-! # Naming: small changes, and the call for votes -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

/-- `d'` differs from `d` within a handler, before a message goes out. -/
structure World.Beside (w : World) (d d' : Lead) : Prop extends World.Keeps d d' where
  (length : d'.log.length = d.log.length) (same : d'.members = d.members) (task : d'.task = w.x) (form : Firm w.O d') (noGifts : d'.gifts = [])
  (tested : Tested' d') (fair : d'.book.Fair w.C w.x) (statements : ∀ a ∈ d'.vouched.2.1, a.2.length = 64) (locked : d'.locked = d.locked)
theorem World.Takes.beside (h : w.Takes d M a) (hm : d.mode ≠ .dealing) : w.Beside d d :=
  ⟨⟨rfl, .refl _, rfl, rfl, rfl, rfl, h.sorted.side, fun _ _ _ => rfl⟩, rfl, rfl, h.task, h.sorted.toFirm, h.sorted.noGifts,
    h.sorted.toOpen.tested hm, h.fair, h.statements, rfl⟩
theorem Tidy.flags {O S A L A' L'} (h : Tidy O d S A L) (hA : ¬ A') (hL : ¬ L') : Tidy O d False A' L' :=
  ⟨h.toFirm, fun m => let ⟨a, b, c, d, _, _, _, g⟩ := h.live m; ⟨a, b, c, d, nofun, fun x => absurd x hA, fun x => absurd x hL, g⟩⟩
theorem msg_old (common own mode) {k : ℕ} (hk : k < d.log.length) (i) : msg (d.send common own mode).2 k i = msg d k i := by
  simp only [msg, Lead.send, List.getElem?_append_left hk]
theorem msg_new (common own mode) (i) : msg (d.send common own mode).2 d.log.length i = common ++ own.getD (d.members.idxOf i) [] := by
  simp only [msg, Lead.send, List.getElem?_concat_length, Option.elim_some]
/-- A message before the lock that passes on no tags. -/
theorem send_moves {d' : Lead} {M' common own mode} (h : w.Beside d d') (hl : d.locked = false) (ht : Tagged d') (hc : common ≠ [])
    (ho : own = [] ∨ own.length = d'.members.length) (hm : mode ≠ .dealing ∧ mode ≠ .over)
    (hn : mode = .running ∨ mode = .answers → w.Node (d'.send common own mode).2 M')
    (hs : ∀ i ∈ d.members, i ∉ w.C → w.Step i (w.At d M i) (common ++ own.getD (d.members.idxOf i) []) (w.At (d'.send common own mode).2 M' i)
      (w.Good (d'.send common own mode).2 M' i) (w.Certifies (d'.send common own mode).2 M' i)) : w.Moves d M (d'.send common own mode).2 := by
  have l : d'.locked = false := h.locked.trans hl
  have len : (d'.send common own mode).2.log.length = d'.log.length + 1 := by simp [Lead.send]
  have nl : ¬ (d'.send common own mode).2.locked = true := by rw [show (d'.send common own mode).2.locked = false from l]; nofun
  refine ⟨h.fair, .inr ⟨M', ⟨h.batch, h.members, h.seen, h.sent, h.away, h.behind, h.side, fun k hk i =>
    (msg_old _ _ _ (h.length ▸ hk) i).trans (h.old k hk i)⟩, .inl ⟨len.trans (by rw [h.length]), ⟨h.task,
      (h.form.sends (S := False) (A := False) (L := False) h.side h.noGifts h.tested hm.1 hc ho (.inl ht) nofun).flags (fun q => nl q.2.1) nl,
      hm.2, hn, fun _ => l, fun e => absurd e hm.1, h.statements, fun e => ?_, fun q => absurd q.2.1 nl⟩, fun i hi hC => ?_⟩⟩⟩
  · rw [len] at e
    have := h.tested.1
    rcases ht with q | ⟨_, q, -⟩
    · have : d'.vouched.1 + 1 = d'.log.length + 1 := e
      omega
    · have := (List.getElem?_eq_some_iff.1 q).1
      have : d'.vouched.1 + 1 = d'.log.length + 1 := e
      omega
  · rw [← h.length, msg_new, h.same]; exact hs i (h.same ▸ hi) hC
theorem World.Is.same {B i} {y z : Member} (h : w.Is B i (bare y)) (e : z.task = y.task ∧ z.me = y.me ∧ z.link = y.link ∧ z.seed = y.seed ∧
    z.batch = y.batch ∧ z.hedge = y.hedge ∧ z.spareSeed = y.spareSeed ∧ z.s1 = y.s1) : w.Is B i (bare z) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8⟩ := e
  exact ⟨⟨e1.trans h.task, e2.trans h.me, e3.trans h.link, e4.trans h.seed, e5.trans h.batch, e6.trans h.hedge⟩, e7.trans h.spare,
    h.key.trans (congrArg _ e7.symm), fun s t => (congrFun e8 t).trans (h.share s t)⟩
/-- The place of a member at a node before the lock, by cases. -/
theorem World.At.cases {i} {y : Member} (h : w.At d M i (bare y)) (hm : d.mode = .running ∨ d.mode = .answers) (hl : d.locked = false) :
    w.Is d.batch i (bare y) ∧ (((d.log.length = 2 ∨ d.mode = .answers) ∧ d.shown = 0 ∧ w.Objecting d.members d.view M i (bare y)) ∨
      ∃ r, y.phase = .running r ∧ r.members = d.members ∧ r.got.length = d.members.length ∧ r.vote = .none ∧ r.locked = false ∧
        (w.Sync d M i r ∨ r.plan = .stop)) := by
  unfold World.At at h
  rcases hm with e | e <;> rw [e] at h <;> refine ⟨h.1, h.2.imp (by rw [e]; exact id) fun ⟨r, h1, h2, h3, h4, h5⟩ =>
    ⟨r, h1, h2, h3, h4, h5.elim (fun s => s.2.1.trans hl) (·.2), h5.imp id (·.1)⟩⟩
theorem take_run {i coins kind b} {y : Member} {r} (hp : y.phase = .running r) (hv : r.vote = .none) :
    w.take i coins y (kind :: b) = y.run w.O w.E w.Ends (some { w.me i with fresh := coins }) r kind.val b := by
  unfold World.take Member.handle
  simp only [List.headD_cons, List.tail_cons, hp, hv]
theorem take_objected {i coins} {kind : Fin 256} {b} {y : Member} {own got missing failed test} (hp : y.phase = .objected own got missing failed test)
    (h : kind.val ≠ 11 ∧ kind.val ≠ 12) : w.take i coins y (kind :: b) = .error .outOfTurn := by
  unfold World.take Member.handle
  simp only [List.headD_cons, List.tail_cons, hp]
  split <;> first | rfl | simp_all
theorem vote_moves (hw : w.Fine) {d' : Lead} (h : w.Beside d d') (hm : d.mode = .running) (hl : d.locked = false) : w.Moves d M d'.vote.2 := by
  refine send_moves (d' := { d' with vouched := (0, d'.vouched.2) }) (M' := M) { h with form := { h.form with } } hl (.inl rfl) nofun (.inl rfl)
    ⟨nofun, nofun⟩ nofun fun i hi hC y coins rep z hy e => ?_
  obtain ⟨is, ⟨-, -, _, _, _, _, _, p, -⟩ | ⟨r, p, h1, h2, h3, h4, -⟩⟩ := hy.cases (.inl hm) hl
  · cases (take_objected (y := y) (kind := 8) p (by decide)).symm.trans e
  rw [show ([8] ++ ([] : List Bytes).getD _ [] : Bytes) = [8] from rfl, take_run p h3] at e
  unfold Member.run at e
  simp only [h4, Bool.false_eq_true, false_and, if_false, show (8 : Fin 256).val = 8 from rfl] at e
  cases e
  exact ⟨⟨h.batch ▸ is.same ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, _, rfl, h1.trans h.same.symm, rfl⟩, fun _ _ => ⟨nofun,
    echo_tags (c := d') (r := { r with vote := .cast }) hw.whole.toSound h.form.members.nodup (by rw [show y.me = i from is.me, h.same]; exact hi)
      (h1.trans h.same.symm) (h.same ▸ h2) 7⟩, fun _ q => .inl q⟩
theorem Filed.msg {d' : Lead} (f : Filed d d') (k i) : msg d' k i = msg d k i := by
  have e : d'.members = d.members := by rw [f.rest]
  have := congrArg (·[k]?) f.log
  simp only [List.getElem?_map] at this
  unfold Naming.msg
  rw [e]
  cases h : d'.log[k]? <;> cases h' : d.log[k]? <;> simp_all
theorem Filed.at {d' : Lead} (f : Filed d d') : w.At d' M = w.At d M := by
  have l := f.length
  rw [f.rest]
  funext i z
  unfold World.At
  dsimp only
  rw [l]; rfl
/-- Objections change the book, the list of objections and the notes alone. -/
theorem World.Moves.filed {d' e : Lead} (h : w.Moves d' M e) (f : Filed d d') (_ : d.mode = .running) : w.Moves d M e := by
  unfold World.Moves at *
  rw [f.at, f.length] at h
  refine h.imp id (Or.imp id fun ⟨M', k, h⟩ => ⟨M', ⟨k.batch.trans (by rw [f.rest]), by have := k.members; rwa [f.rest] at this,
    k.seen.trans (by rw [f.rest]), k.sent.trans (by rw [f.rest]), k.away.trans (by rw [f.rest]), k.behind.trans (by rw [f.rest]), k.side,
    fun j hj i => (k.old j (f.length ▸ hj) i).trans (f.msg j i)⟩, h⟩)
theorem World.Moves.named {e : Lead} {l : List ℕ} (h : w.Moves (d.name l) M e) : w.Moves d M e :=
  h.imp id (Or.imp id fun ⟨M', k, h⟩ => ⟨M', ⟨k.batch, k.members, k.seen, k.sent, k.away, k.behind, k.side, k.old⟩, h⟩)
theorem fair_name (hf : Firm w.O d) (h : d.book.Fair w.C w.x) {l : List ℕ} (hl : ∀ j ∈ l, j ∈ d.members ∧ j ∈ w.C) :
    (d.name l).book.Fair w.C w.x :=
  ⟨⟨(marks_length ..).trans h.1.1, h.1.2⟩, fun i hi hC => (marks_other _ _ fun j hj e => by
    have := (hf.entry (hf.members.2 j (hl j hj).1)).1
    have := (mem_upTo.1 hi).1
    exact hC ((show j = i by omega) ▸ (hl j hj).2)).trans (h.2.1 i hi hC), h.2.2⟩
theorem World.Takes.name (h : w.Takes d M a) {l : List ℕ} (hl : ∀ j ∈ l, j ∈ d.members ∧ j ∈ w.C) : w.Takes (d.name l) M a :=
  { h with sorted := { h.sorted with toOpen := h.sorted.toOpen.name l }, fair := fair_name h.sorted.toFirm h.fair hl
           node := fun m => { h.node m with } }
/-- An honest party objects to corrupt dealers alone, so its objections stay within `f`. -/
theorem objections_few (hw : w.Fine) (hf : Firm w.O d) (h : d.book.Fair w.C w.x) {i : ℕ} (hi : i < 256) (hC : i ∉ w.C) {b l}
    (e : objections w.O d.task.who d.members b 1 = some l) (hl : ∀ y ∈ l, y.1 = i ∧ y.2 ∈ w.C) :
    d.book.objections.countP (·.head? = some (byte i)) + (l.filter (¬ d.book.Holds ·)).length ≤ w.x.who.f := by
  obtain ⟨e1, r1, -, -⟩ := objections_records e
  have rise : (l.map codeOf).Pairwise (· < ·) := by rw [e1, List.map_map]; exact List.pairwise_map.2 r1.2
  have fst (r) (hr : r ∈ d.book.objections.filter (·.head? = some (byte i))) : (pairOf r).1 = i := by
    have := of_decide_eq_true (List.mem_filter.1 hr).2
    obtain _ | ⟨x, r⟩ := r
    · cases this
    · cases this; exact val_byte hi
  refine le_trans ?_ ((List.Nodup.subperm (l₁ := (d.book.objections.filter (·.head? = some (byte i))).map (fun r => (pairOf r).2) ++
    (l.filter (¬ d.book.Holds ·)).map (·.2)) (l₂ := w.C) (List.nodup_append.2 ⟨?_, ?_, fun x hx y hy q => ?_⟩) fun x hx => ?_).length_le.trans hw.few)
  · simp [List.countP_eq_length_filter]
  · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {x y} hx hy q e => ?_) (hf.rising.2.sublist List.filter_sublist))
    unfold keyOf codeOf at q; rw [fst x hx, fst y hy, e] at q; omega
  · refine List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {x y} hx hy q e => ?_) ((List.pairwise_map.1 rise).sublist List.filter_sublist))
    unfold codeOf at q; rw [(hl x (List.mem_filter.1 hx).1).1, (hl y (List.mem_filter.1 hy).1).1, e] at q; omega
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hy
    exact (of_decide_eq_true (List.mem_filter.1 hz).2 : ¬ d.book.Holds z) ⟨r, (List.mem_filter.1 hr).1,
      Prod.ext ((fst r hr).trans (hl z (List.mem_filter.1 hz).1).1.symm) q⟩
  · rcases List.mem_append.1 hx with hx | hx
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hx
      exact (h.2.2 r (List.mem_filter.1 hr).1).resolve_left fun m => hC (fst r hr ▸ m)
    · obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hx
      exact (hl z (List.mem_filter.1 hz).1).2
theorem objectStep_fair (hw : w.Fine) (hf : Firm w.O d) (ht : d.task = w.x) (h : d.book.Fair w.C w.x) (hh : ∀ y ∈ d.objections, d.book.Holds y)
    {x : ℕ × Bytes} (hx : x.1 ∈ d.members) (hg : x.1 ∉ w.C → w.Objects d x.1 x.2) :
    (objectStep w.O d x).book.Fair w.C w.x ∧ (∀ y ∈ (objectStep w.O d x).objections, (objectStep w.O d x).book.Holds y) ∧
      (x.1 ∉ w.C ∨ d.objections ≠ [] → (objectStep w.O d x).objections ≠ []) := by
  have no (q : x.1 ∈ w.C) : (d.name [x.1]).book.Fair w.C w.x ∧ (∀ y ∈ (d.name [x.1]).objections, (d.name [x.1]).book.Holds y) ∧
      (x.1 ∉ w.C ∨ d.objections ≠ [] → (d.name [x.1]).objections ≠ []) :=
    ⟨fair_name hf h fun j hj => by rw [List.mem_singleton.1 hj]; exact ⟨hx, q⟩, hh, fun z => z.resolve_left (not_not.2 q)⟩
  unfold objectStep
  split
  swap
  · rename_i e
    exact no (by by_contra q; obtain ⟨-, -, l, hl, -⟩ := hg q; rw [e] at hl; cases hl)
  rename_i l e
  have ours (q : x.1 ∉ w.C) : l ≠ [] ∧ ∀ y ∈ l, y.1 = x.1 ∧ y ∉ d.batch.objections ∧ y.2 ∈ w.C := by
    obtain ⟨-, -, l', hl, h⟩ := hg q
    rwa [Option.some.inj (e.symm.trans hl)]
  split_ifs with c
  swap
  · refine no (by_contra fun q => c ⟨(ours q).1, fun y hy => ⟨((ours q).2 y hy).1, ((ours q).2 y hy).2.1⟩, ?_⟩)
    rw [hf.f, ht]
    exact objections_few hw hf h (by have := hf.entry (hf.members.2 _ hx); omega) q e fun y hy => ⟨((ours q).2 y hy).1, ((ours q).2 y hy).2.2⟩
  obtain ⟨e1, r1, -, -⟩ := objections_records e
  obtain ⟨u1, u2⟩ := r1.unheld hf.rising
  refine ⟨⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, rising_iff.1 u1⟩, h.2.1, fun r hr => ((u2 r).1 hr).elim (h.2.2 r) fun m => ?_⟩, fun y hy => ?_,
    fun _ => List.append_ne_nil_of_right_ne_nil _ c.1⟩
  · have m : pairOf r ∈ l := by rw [e1]; exact List.mem_map_of_mem (List.mem_filter.1 m).1
    by_cases q : x.1 ∈ w.C
    exacts [.inl ((c.2.1 _ m).1 ▸ q :), .inr ((ours q).2 _ m).2.2]
  · by_cases q : d.book.Holds y
    · obtain ⟨r, hr, q⟩ := q; exact ⟨r, (u2 r).2 (.inl hr), q⟩
    · rcases List.mem_append.1 hy with hy | hy
      · exact absurd (hh y hy) q
      · rw [e1] at hy
        obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
        exact ⟨r, (u2 r).2 (.inr (List.mem_filter.2 ⟨hr, decide_eq_true q⟩)), rfl⟩
theorem Filed.objects {d' : Lead} (f : Filed d d') {i b} (h : w.Objects d i b) : w.Objects d' i b := by
  have l := f.length
  rw [f.rest]; exact ⟨l.trans h.1, h.2⟩
theorem objects_fair (hw : w.Fine) {l : Answers} (hf : Firm w.O d) (ht : d.task = w.x) (h : d.book.Fair w.C w.x)
    (hh : ∀ y ∈ d.objections, d.book.Holds y) (rise : (l.map (·.1)).Pairwise (· < ·)) (low : ∀ y ∈ d.objections, ∀ x ∈ l, y.1 < x.1)
    (hg : ∀ x ∈ l, x.1 ∈ d.members ∧ (x.1 ∉ w.C → w.Objects d x.1 x.2)) :
    (l.foldl (objectStep w.O) d).book.Fair w.C w.x ∧ (∀ y ∈ (l.foldl (objectStep w.O) d).objections, (l.foldl (objectStep w.O) d).book.Holds y) ∧
      ((∃ x ∈ l, x.1 ∉ w.C) ∨ d.objections ≠ [] → (l.foldl (objectStep w.O) d).objections ≠ []) := by
  induction l generalizing d with
  | nil => exact ⟨h, hh, fun z => z.resolve_left nofun⟩
  | cons x l ih =>
    obtain ⟨h1, h2, h3⟩ := hf.objectStep fun y hy => low y hy x (List.mem_cons_self ..)
    obtain ⟨g1, g2, g3⟩ := objectStep_fair hw hf ht h hh (hg x (List.mem_cons_self ..)).1 (hg x (List.mem_cons_self ..)).2
    rw [List.map_cons, List.pairwise_cons] at rise
    obtain ⟨i1, i2, i3⟩ := ih h1 (by rw [h2.rest]; exact ht) g1 g2 rise.2 (fun y hy z hz => (h3 y hy).trans_lt (rise.1 _ (List.mem_map_of_mem hz)))
      fun z hz => ⟨by rw [h2.rest]; exact (hg z (List.mem_cons_of_mem _ hz)).1, fun q => h2.objects ((hg z (List.mem_cons_of_mem _ hz)).2 q)⟩
    refine ⟨i1, i2, fun q => i3 ?_⟩
    rcases q with ⟨z, hz, q⟩ | q
    · exact (List.mem_cons.1 hz).elim (fun e => .inr (g3 (.inl (e ▸ q)))) fun m => .inl ⟨z, m, q⟩
    · exact .inr (g3 (.inr q))
/-- The objections of an honest member are taken. -/
theorem objected_honest (hw : w.Fine) (h : w.Takes d M a) {x : ℕ × Bytes} (hx : x ∈ a) (hC : x.1 ∉ w.C) (ho : w.Objects d x.1 x.2)
    (all : ∀ y ∈ a, y.1 ∉ w.C → y.2.head? = some 11 → w.Objects d y.1 y.2) : (d.object w.O a).Objected := by
  refine ⟨(h.sorted.toFirm.object h.sorted.ans h.sorted.none).2.length.trans ho.1, ?_⟩
  have o0 := h.sorted.none ho.1.le
  rw [object_eq, if_neg (not_not.2 ho.1)]
  exact (objects_fair hw h.sorted.toFirm h.task h.fair (by rw [o0]; nofun) (h.sorted.ans.1.1.sublist (List.filter_sublist.map _))
    (by rw [o0]; nofun) fun y hy => ⟨h.sorted.ans.1.2 _ (List.mem_map_of_mem (List.mem_filter.1 hy).1), fun q =>
      all y (List.mem_filter.1 hy).1 q (of_decide_eq_true (List.mem_filter.1 hy).2)⟩).2.2
    (.inl ⟨x, List.mem_filter.2 ⟨hx, decide_eq_true ho.2.1⟩, hC⟩)
/-- After the objections are taken the book is fair and holds them. Without objections the handler goes on as before. -/
theorem object_takes (hw : w.Fine) (h : w.Takes d M a) (hm : d.mode = .running) (hM : tagOf M ∈ [0, 2]) :
    Filed d (d.object w.O a) ∧ w.Beside d (d.object w.O a) ∧ Tagged (d.object w.O a) ∧
      ((d.object w.O a).Objected → ∀ y ∈ (d.object w.O a).objections, (d.object w.O a).book.Holds y) ∧
      (¬ (d.object w.O a).Objected → w.Takes (d.object w.O a) M a) := by
  have f := (h.sorted.toFirm.object h.sorted.ans h.sorted.none).2
  have o := h.sorted.toOpen.object h.sorted.ans h.sorted.none
  have l := f.length
  have k : (d.object w.O a).book.Fair w.C w.x ∧ (d.log.length = 2 → ∀ y ∈ (d.object w.O a).objections, (d.object w.O a).book.Holds y) := by
    rw [object_eq]
    split_ifs with q
    · exact ⟨h.fair, fun e => absurd e q⟩
    have o0 := h.sorted.none (by omega)
    refine (objects_fair hw h.sorted.toFirm h.task h.fair (by rw [o0]; nofun) (h.sorted.ans.1.1.sublist (List.filter_sublist.map _))
      (by rw [o0]; nofun) fun x hx => ⟨h.sorted.ans.1.2 _ (List.mem_map_of_mem (List.mem_filter.1 hx).1), fun hC => ?_⟩).imp id fun h _ => h.1
    have g := (h.good x (List.mem_filter.1 hx).1 hC).2
    have e : x.2.head? = some 11 := of_decide_eq_true (List.mem_filter.1 hx).2
    rw [hm] at g
    cases M <;> simp [tagOf] at hM
    · rcases g with ⟨v, g, -⟩ | g | g
      · rw [g] at e; cases e
      · rw [g] at e; cases e
      · exact g
    · rcases g with g | g | g
      · rw [g.1] at e; cases e
      · rw [g.2] at e; cases e
      · exact g
  have md : (d.object w.O a).mode = d.mode := by rw [f.rest]
  have b : w.Beside d (d.object w.O a) := ⟨⟨by rw [f.rest], by rw [f.rest], by rw [f.rest], by rw [f.rest], by rw [f.rest], by rw [f.rest],
    o.side, fun j _ i => f.msg j i⟩, l, by rw [f.rest], by rw [f.rest]; exact h.task, o.toFirm, o.noGifts, o.tested (by rw [md, hm]; nofun), k.1,
    by rw [f.rest]; exact h.statements, by rw [f.rest]⟩
  refine ⟨f, b, o.tagged, fun q => k.2 (l ▸ q.1), fun q => ?_⟩
  generalize d.object w.O a = e at *
  have n := h.node (.inl hm)
  refine ⟨b.task, ⟨o, by rw [f.rest]; exact h.sorted.ans, fun c => by_contra fun ne => q ⟨le_antisymm c b.tested.1, ne⟩, nofun,
    by rw [l, f.rest]; exact h.sorted.asked, by rw [l, f.rest]; exact h.sorted.locked, by rw [md, hm]; nofun⟩, k.1,
    fun _ => ⟨by rw [f.rest]; exact n.plan, by rw [f.rest]; exact n.low, by rw [f.rest]; exact n.gram, by rw [f.rest]; exact n.sums,
      by rw [md, hm]; nofun, by rw [f.rest]; exact n.zero⟩, by rw [md, hm]; exact fun c => absurd rfl c, by rw [md, hm]; nofun, b.statements, fun y hy hC => ?_⟩
  have g := h.good y hy hC
  refine ⟨g.1, ?_⟩
  have g := g.2
  rw [md]; rw [hm] at g ⊢
  cases M <;> simp [tagOf] at hM
  · exact g.imp (by rw [f.rest]; exact id) (Or.imp id f.objects)
  · exact g.imp (by rw [f.rest]; exact id) (Or.imp (by rw [f.rest]; exact id) f.objects)
end Gyre.Party.Naming
