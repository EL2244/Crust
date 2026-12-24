import Refine.Gyre.Proof.LeadModel
/-! # The small steps of the specification's coordinator keep its form -/
noncomputable section
namespace Refine.Gyre
open Common Classical
open _root_.Gyre _root_.Gyre.Party
variable {O : Oracles} {d : Lead}

theorem Among.nodup {l w : List ℕ} (h : Among l w) : l.Nodup := h.1.imp Nat.ne_of_lt
theorem Among.sub {l l' w : List ℕ} (h : Among l w) (s : l'.Sublist l) : Among l' w := ⟨h.1.sublist s, fun i hi => h.2 i (s.subset hi)⟩
theorem Among.mono {l w w' : List ℕ} (h : Among l w) (s : ∀ i ∈ w, i ∈ w') : Among l w' := ⟨h.1, fun i hi => s i (h.2 i hi)⟩
theorem among_nil (w : List ℕ) : Among [] w := ⟨.nil, nofun⟩
theorem Among.self {l w : List ℕ} (h : Among l w) : Among l l := ⟨h.1, fun _ => id⟩
theorem Among.length_le {l w : List ℕ} (h : Among l w) : l.length ≤ w.length := (h.nodup.subperm h.2).length_le
theorem among_upTo (n : ℕ) : Among (upTo n) (upTo n) := ⟨List.pairwise_lt_range', fun _ => id⟩
theorem Firm.few (h : Firm O d) : d.batch.listed.length ≤ 128 := by
  have := (List.Nodup.subperm (h.sane.rising.imp Nat.ne_of_lt) fun i hi =>
    (List.mem_range'_1.2 ⟨(h.sane.range i hi).1, by have := (h.sane.range i hi).2; omega⟩ : i ∈ List.range' 1 128)).length_le
  simpa using this
theorem Firm.small (h : Firm O d) : d.members.length ≤ 128 := h.members.length_le.trans h.few
theorem Firm.big (h : Firm O d) : 1 ≤ d.batch.f ∧ 2 * d.batch.f + 1 ≤ d.task.who.T ∧ d.batch.f ≤ 64 ∧ d.task.who.keys.length ≤ 128 := by
  obtain ⟨⟨h1, h2, h3, h4, -⟩, -⟩ := h.valid
  have := h.f
  omega
theorem Firm.entry (h : Firm O d) {i : ℕ} (hi : i ∈ d.batch.listed) : 1 ≤ i ∧ i ≤ d.task.who.keys.length ∧ i ≤ 128 := by
  have := h.within i hi
  have := h.big
  simp only [Committee.all, upTo, List.mem_range'_1] at *
  omega
theorem Firm.place (_ : Firm O d) {i : ℕ} (hi : i ∈ d.batch.listed) : d.place i < d.batch.listed.length := List.idxOf_lt_length_of_mem hi
theorem Firm.some_log (h : Firm O d) : 1 ≤ d.log.length := by
  obtain ⟨e, he, -⟩ := h.start
  exact (List.getElem?_eq_some_iff.1 he).1
theorem marks_length (l : List ℕ) (b : List Bool) : (l.foldl (fun b i => b.set (i - 1) true) b).length = b.length := by
  induction l generalizing b with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, ih, List.length_set]
theorem marks_other (l : List ℕ) (b : List Bool) {i : ℕ} (h : ∀ j ∈ l, j - 1 ≠ i) :
    (l.foldl (fun b i => b.set (i - 1) true) b).getD i false = b.getD i false := by
  induction l generalizing b with
  | nil => rfl
  | cons j l ih =>
    rw [List.foldl_cons, ih _ fun k hk => h k (List.mem_cons_of_mem _ hk), List.getD_eq_getElem?_getD,
      List.getElem?_set_ne (h j (List.mem_cons_self ..)), ← List.getD_eq_getElem?_getD]
theorem name_append (d : Lead) (l l' : List ℕ) : (d.name l).name l' = d.name (l ++ l') := by simp [Lead.name]
theorem name_nil (d : Lead) : d.name [] = d := rfl
theorem Firm.name (h : Firm O d) (l : List ℕ) : Firm O (d.name l) :=
  { h with fits := ⟨(marks_length ..).trans h.fits.1, h.fits.2⟩ }
theorem Firm.hush (h : Firm O d) (i : ℕ) (v : Bool) : Firm O (d.hush i v) :=
  { h with fits := ⟨h.fits.1, List.length_set.trans h.fits.2.1, h.fits.2.2⟩ }
theorem Firm.missed (h : Firm O d) (a : Party.Answers) (i : ℕ) : Firm O (d.missed a i) := by
  unfold Lead.missed; split_ifs
  exacts [h.name _, h, h.hush _ _]
theorem Open.name (h : Open O d) (l : List ℕ) : Open O (d.name l) := { h with toFirm := h.toFirm.name l }
theorem Open.hush (h : Open O d) (i : ℕ) (v : Bool) : Open O (d.hush i v) := { h with toFirm := h.toFirm.hush i v }
theorem Open.missed (h : Open O d) (a : Party.Answers) (i : ℕ) : Open O (d.missed a i) := by
  unfold Lead.missed; split_ifs
  exacts [h.name _, h, h.hush _ _]
theorem Firm.present (h : Firm O d) : Among d.present d.members := h.members.self.sub List.filter_sublist
theorem Firm.steady (h : Firm O d) : Among d.steady d.members := h.present.sub List.filter_sublist
theorem Firm.served (h : Firm O d) : Among d.served d.batch.listed := by
  unfold Lead.served; split
  exacts [h.senders, h.members.sub List.filter_sublist]
theorem Firm.over (h : Firm O d) {S A L : Prop} : Tidy O { d with mode := .over } S A L := ⟨{ h with }, fun h => absurd rfl h⟩
theorem Firm.fail (h : Firm O d) {S A L : Prop} : Tidy O d.fail.2 S A L := h.over
theorem Firm.round (h : Firm O d) {P : Engine.Plan Fq} (hP : ∀ v k, P = .sum v k → v.length ≤ 2 ^ 23) : Firm O (d.round P) :=
  { h with
    active := h.steady, blocks := among_upTo _
    sums := by cases P <;> simp only [Lead.round, List.length_map, List.length_nil, Nat.zero_le]; exact hP _ _ rfl }
theorem Firm.send (h : Firm O d) {common : Bytes} {own : List Bytes} (mode : Mode) (hc : common ≠ [])
    (ho : own = [] ∨ own.length = d.members.length) : Firm O (d.send common own mode).2 :=
  { h with
    log := fun e he => by
      rcases List.mem_append.1 he with he | he
      · exact h.log e he
      · rw [List.mem_singleton.1 he]; exact ⟨hc, ho, List.length_map _⟩
    start := by
      obtain ⟨e, he, h'⟩ := h.start
      exact ⟨e, by rw [Option.mem_def, Lead.send, List.getElem?_append_left h.some_log]; exact he, h'⟩ }
/-- After the test, a message goes out. If tags were noted for it, each part has room before them. -/
theorem Firm.sends (h : Firm O d) {common : Bytes} {own : List Bytes} {mode : Mode} {S A L : Prop} (hs : d.side = .none) (hg : d.gifts = [])
    (ht : Tested' d) (hm : mode ≠ .dealing) (hc : common ≠ []) (ho : own = [] ∨ own.length = d.members.length)
    (hv : Tagged d ∨ d.vouched.1 = d.log.length ∧ own.length = d.members.length ∧ ∀ b ∈ own, d.vouched.2.2 ≤ b.length)
    (_ : S → 2 * d.batch.f < d.request.active.length) (hA : A → 3 ≤ d.log.length ∧ Tagged d) :
    Tidy O (d.send common own mode).2 S A L := by
  have hl : (d.send common own mode).2.log.length = d.log.length + 1 := by simp [Lead.send]
  have h2 := ht.1
  refine ⟨h.send mode hc ho, fun _ => ⟨hg, ?_, fun e => by omega, ?_, fun _ => hm, fun a => ⟨by have := (hA a).1; omega, ?_⟩, fun _ => by omega,
    fun e => absurd hs e⟩⟩
  · rcases hv with (e | ⟨e, he, h'⟩) | ⟨e, h'⟩
    · exact .inl e
    · exact .inr ⟨e, by rw [Option.mem_def, Lead.send, List.getElem?_append_left (List.getElem?_eq_some_iff.1 he).1]; exact he, h'⟩
    · exact .inr ⟨_, by rw [Option.mem_def, Lead.send]; dsimp only; rw [e, List.getElem?_concat_length], h'⟩
  · exact ⟨fun e => absurd e hm, fun _ => ⟨by omega, ht.2⟩⟩
  · rw [hl]
    show d.vouched.1 + 1 < _
    rcases (hA a).2 with e | ⟨e, he, -⟩
    · omega
    · have := (List.getElem?_eq_some_iff.1 he).1; omega
theorem Open.tested (h : Open O d) (hm : d.mode ≠ .dealing) : Tested' d := h.stage.2 hm
theorem Firm.vote (h : Firm O d) (hs : d.side = .none) (hg : d.gifts = []) (ht : Tested' d) : Tidy O d.vote.2 False False False :=
  Firm.sends (d := { d with vouched := (0, d.vouched.2) }) { h with } hs hg ht nofun nofun (.inl rfl) (.inl (.inl rfl)) nofun nofun

/-! ## Sorting the replies -/
def sortStep (O : Oracles) (s : Party.Answers × Lead) (x : ℕ × Option Bytes) : Party.Answers × Lead :=
  let a := s.1; let c := s.2; let i := x.1
  let b := x.2.getD []; let k := c.place i; let last := c.log.length - 1
  let c := if c.away.getD k false then c else { c with sent := c.sent.set k (last + 1) }
  if b = [] then (a, { c.hush i true with away := c.away.set k true })
  else if c.Ended b then (a, { c.leave i with behind := c.behind.set k true })
  else if c.away.getD k false then (a, c.back i b)
  else if b.length = 5 ∧ b.head? = some 13 then
    let c := c.back i b; let seen := c.seen.getD k 0
    if ¬ ∃ e ∈ c.log[seen]?, e.common.head? ∈ [some 5, some 6, some 9, some 7, some 10] then (a, c.name [i])
    else if seen = last then (a, { c with lacking := c.lacking ++ [i] }) else (a, { c with behind := c.behind.set k true })
  else
    let log := if last = 0 then c.log else c.log.modify last fun e => { e with replies := e.replies.set k (some (O.digest 24 b)) }
    (a ++ [(i, b)], { c with seen := c.seen.set k (last + 1), log })
theorem sort_eq (d : Lead) (r : List (ℕ × Option Bytes)) : d.sort O r = r.foldl (sortStep O) ([], { d with lacking := [] }) := rfl
/-- Only the notes on parties and the digests of replies have changed. -/
structure Noted (d d' : Lead) : Prop where
  (rest : d' = { d with book := { d.book with lied := d'.book.lied, silent := d'.book.silent, gone := d'.book.gone }, log := d'.log, seen := d'.seen, sent := d'.sent, away := d'.away, behind := d'.behind, lacking := d'.lacking })
  (log : d'.log.map (fun e => (e.common, e.own, e.replies.length)) = d.log.map fun e => (e.common, e.own, e.replies.length))
  (lengths : d'.book.lied.length = d.book.lied.length ∧ d'.book.silent.length = d.book.silent.length ∧ d'.seen.length = d.seen.length ∧
    d'.sent.length = d.sent.length ∧ d'.away.length = d.away.length ∧ d'.behind.length = d.behind.length ∧ d'.book.gone.length = d.book.gone.length)
theorem Noted.refl (d : Lead) : Noted d d := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem Noted.trans {a b c : Lead} (h : Noted a b) (h' : Noted b c) : Noted a c := by
  refine ⟨?_, h'.log.trans h.log, ?_⟩
  · rw [h'.rest, h.rest]
  · have := h.lengths; have := h'.lengths; omega
theorem Noted.length {d' : Lead} (h : Noted d d') : d'.log.length = d.log.length := by simpa using congrArg List.length h.log
theorem Noted.entry {d' : Lead} (h : Noted d d') {k : ℕ} {e'} (he : d'.log[k]? = some e') :
    ∃ e, d.log[k]? = some e ∧ e.common = e'.common ∧ e.own = e'.own ∧ e.replies.length = e'.replies.length := by
  have := congrArg (·[k]?) h.log
  simp only [List.getElem?_map, he, Option.map_some] at this
  obtain ⟨e, h1, h2⟩ := Option.map_eq_some_iff.1 this.symm
  simp only [Prod.mk.injEq] at h2
  exact ⟨e, h1, h2⟩
theorem Noted.entry' {d' : Lead} (h : Noted d d') {k : ℕ} {e} (he : d.log[k]? = some e) :
    ∃ e', d'.log[k]? = some e' ∧ e'.common = e.common ∧ e'.own = e.own := by
  have := congrArg (·[k]?) h.log
  simp only [List.getElem?_map, he, Option.map_some] at this
  obtain ⟨e, h1, h2⟩ := Option.map_eq_some_iff.1 this
  simp only [Prod.mk.injEq] at h2
  exact ⟨e, h1, h2.1, h2.2.1⟩
theorem Firm.noted {d' : Lead} (h : Firm O d) (n : Noted d d') (hl : Among d'.lacking d.members) : Firm O d' := by
  obtain ⟨l1, l2, l3, l4, l5, l6, l7⟩ := n.lengths
  rw [n.rest]
  exact { h with
    fits := ⟨l1.trans h.fits.1, l2.trans h.fits.2.1, l7.trans h.fits.2.2.1, h.fits.2.2.2⟩, seen := l3.trans h.seen, sent := l4.trans h.sent
    away := l5.trans h.away, behind := l6.trans h.behind, lacking := hl
    log := fun e' he => by
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
      obtain ⟨e, h1, h2, h3, h4⟩ := n.entry hk
      rw [← h2, ← h3, ← h4]; exact h.log e (List.mem_of_getElem? h1)
    start := by
      obtain ⟨e, he, h'⟩ := h.start
      obtain ⟨e', h1, h2, h3⟩ := n.entry' he
      exact ⟨e', h1, h2 ▸ h3 ▸ h'⟩ }
theorem Tagged.noted {d' : Lead} (h : Tagged d) (n : Noted d d') : Tagged d' := by
  have e1 : d'.vouched = d.vouched := by rw [n.rest]
  have e2 : d'.members = d.members := by rw [n.rest]
  unfold Tagged; rw [e1, e2]
  refine h.imp id fun ⟨e, he, h'⟩ => ?_
  obtain ⟨e', h1, -, h3⟩ := n.entry' he
  exact ⟨e', h1, h3 ▸ h'⟩
theorem noted_name (d : Lead) (l : List ℕ) : Noted d (d.name l) := ⟨rfl, rfl, marks_length .., rfl, rfl, rfl, rfl, rfl, rfl⟩
theorem noted_hush (d : Lead) (i v) : Noted d (d.hush i v) := ⟨rfl, rfl, rfl, List.length_set, rfl, rfl, rfl, rfl, rfl⟩
theorem noted_leave (d : Lead) (i) : Noted d (d.leave i) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.length_set⟩
theorem noted_back (d : Lead) (i b) : Noted d (d.back i b) := by
  unfold Lead.back
  split_ifs
  exacts [noted_name .., ⟨rfl, rfl, rfl, rfl, List.length_set, rfl, List.length_set, rfl, rfl⟩, .refl d]
theorem back_lacking (d : Lead) (i b) : (d.back i b).lacking = d.lacking := by unfold Lead.back; split_ifs <;> rfl
theorem modify_map {α β : Type} (l : List α) (k : ℕ) (f : α → α) (g : α → β) (h : ∀ a, g (f a) = g a) : (l.modify k f).map g = l.map g :=
  List.ext_getElem? fun i => by
    simp only [List.getElem?_map, List.getElem?_modify]
    cases l[i]? <;> simp only [Option.map_none, Option.map_some, Option.map_eq_map]
    split <;> simp [h]
/-- One reply is noted, and its sender joins the answers, or those that lack tags, or neither. -/
theorem sortStep_facts (a : Party.Answers) (c : Lead) (x : ℕ × Option Bytes) : Noted c (sortStep O (a, c) x).2 ∧
    (((sortStep O (a, c) x).1 = a ∧ ((sortStep O (a, c) x).2.lacking = c.lacking ∨ (sortStep O (a, c) x).2.lacking = c.lacking ++ [x.1] ∧
      ∃ e ∈ c.log[c.log.length - 1]?, e.common.head? ≠ some 1)) ∨
    ((sortStep O (a, c) x).1 = a ++ [(x.1, x.2.getD [])] ∧ x.2.getD [] ≠ [] ∧ (sortStep O (a, c) x).2.lacking = c.lacking)) := by
  unfold sortStep
  dsimp only
  generalize hc' : (if c.away.getD (c.place x.1) false = true then c else { c with sent := c.sent.set (c.place x.1) (c.log.length - 1 + 1) }) = c'
  have n : Noted c c' ∧ c'.lacking = c.lacking := by
    subst hc'; split
    exacts [⟨.refl c, rfl⟩, ⟨⟨rfl, rfl, rfl, rfl, rfl, List.length_set, rfl, rfl, rfl⟩, rfl⟩]
  have nb := n.1.trans (noted_back c' x.1 (x.2.getD []))
  have lb := (back_lacking c' x.1 (x.2.getD [])).trans n.2
  split_ifs with h1 h0 h2 h3 h4 h5 h6
  · exact ⟨n.1.trans ⟨rfl, rfl, rfl, List.length_set, rfl, rfl, List.length_set, rfl, rfl⟩, .inl ⟨rfl, .inl n.2⟩⟩
  · exact ⟨n.1.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.length_set, List.length_set⟩, .inl ⟨rfl, .inl n.2⟩⟩
  · exact ⟨nb, .inl ⟨rfl, .inl lb⟩⟩
  · refine ⟨nb.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inl ⟨rfl, .inr ⟨congrArg (· ++ _) lb, ?_⟩⟩⟩
    obtain ⟨e', he, hh⟩ := h4
    rw [h5] at he
    obtain ⟨e, h1, h2, -⟩ := nb.entry he
    exact ⟨e, h1, fun h => by rw [← h2, h] at hh; simp at hh⟩
  · exact ⟨nb.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, List.length_set, rfl⟩, .inl ⟨rfl, .inl lb⟩⟩
  · exact ⟨nb.trans (noted_name ..), .inl ⟨rfl, .inl lb⟩⟩
  · exact ⟨n.1.trans ⟨rfl, rfl, rfl, rfl, List.length_set, rfl, rfl, rfl, rfl⟩, .inr ⟨rfl, h1, n.2⟩⟩
  · exact ⟨n.1.trans ⟨rfl, modify_map _ _ _ _ fun _ => by simp, rfl, rfl, List.length_set, rfl, rfl, rfl, rfl⟩, .inr ⟨rfl, h1, n.2⟩⟩
/-- The replies so far are sorted. -/
structure SortedBy (d : Lead) (r : List (ℕ × Option Bytes)) (s : Party.Answers × Lead) : Prop where
  (noted : Noted d s.2) (answers : (s.1.map (·.1)).Sublist (r.map (·.1))) (lacking : s.2.lacking.Sublist (r.map (·.1)))
  (bodies : ∀ x ∈ s.1, x.2 ≠ [] ∧ ∃ y ∈ r, y.2.getD [] = x.2) (apart : (r.map (·.1)).Nodup → ∀ x ∈ s.1, x.1 ∉ s.2.lacking)
  (first : s.2.lacking ≠ [] → ∃ e ∈ d.log[d.log.length - 1]?, e.common.head? ≠ some 1)
theorem sorted_by (d : Lead) (r : List (ℕ × Option Bytes)) : SortedBy d r (d.sort O r) := by
  rw [sort_eq]
  induction r using List.reverseRecOn with
  | nil => exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .slnil, .slnil, nofun, nofun, fun h => absurd rfl h⟩
  | append_singleton r x ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl (sortStep O) _ r = s at ih
    obtain ⟨a, c⟩ := s
    obtain ⟨n, h⟩ := sortStep_facts (O := O) a c x
    generalize sortStep O (a, c) x = s at n h
    have s1 {l : List ℕ} (h : l.Sublist (r.map (·.1))) : l.Sublist ((r ++ [x]).map (·.1)) := by
      rw [List.map_append]; exact h.trans (List.sublist_append_left ..)
    have s2 {l : List ℕ} (h : l.Sublist (r.map (·.1))) : (l ++ [x.1]).Sublist ((r ++ [x]).map (·.1)) := by
      rw [List.map_append]; exact h.append (.refl _)
    have nd (h : ((r ++ [x]).map (·.1)).Nodup) : (r.map (·.1)).Nodup ∧ x.1 ∉ r.map (·.1) := by
      rw [List.map_append, List.nodup_append] at h
      exact ⟨h.1, fun m => h.2.2 _ m _ (List.mem_singleton.2 rfl) rfl⟩
    have bo (y) (hy : y ∈ a) : y.2 ≠ [] ∧ ∃ z ∈ r ++ [x], z.2.getD [] = y.2 :=
      (ih.bodies y hy).imp id fun ⟨z, hz, e⟩ => ⟨z, List.mem_append_left _ hz, e⟩
    rcases h with ⟨e1, e2 | ⟨e2, e, he, hh⟩⟩ | ⟨e1, hb, e2⟩
    · exact ⟨ih.noted.trans n, e1 ▸ s1 ih.answers, e2 ▸ s1 ih.lacking, e1 ▸ bo, fun h => e1 ▸ e2 ▸ ih.apart (nd h).1, e2 ▸ ih.first⟩
    · refine ⟨ih.noted.trans n, e1 ▸ s1 ih.answers, e2 ▸ s2 ih.lacking, e1 ▸ bo, fun h y hy m => ?_, fun _ => ?_⟩
      · rw [e1] at hy; rw [e2] at m
        rcases List.mem_append.1 m with m | m
        · exact ih.apart (nd h).1 y hy m
        · exact (nd h).2 (ih.answers.subset (List.mem_singleton.1 m ▸ List.mem_map_of_mem hy))
      · rw [show c.log.length = d.log.length from ih.noted.length] at he
        obtain ⟨e', h1, h2, -⟩ := ih.noted.entry he
        exact ⟨e', h1, h2 ▸ hh⟩
    · refine ⟨ih.noted.trans n, by rw [e1, List.map_append]; exact s2 ih.answers, e2 ▸ s1 ih.lacking, fun y hy => ?_, fun h y hy m => ?_,
        e2 ▸ ih.first⟩
      · rw [e1] at hy
        rcases List.mem_append.1 hy with hy | hy
        · exact bo y hy
        · rw [List.mem_singleton.1 hy]; exact ⟨hb, x, by simp, rfl⟩
      · rw [e1] at hy; rw [e2] at m
        rcases List.mem_append.1 hy with hy | hy
        · exact ih.apart (nd h).1 y hy m
        · rw [List.mem_singleton.1 hy] at m; exact (nd h).2 (ih.lacking.subset m)
end Refine.Gyre
