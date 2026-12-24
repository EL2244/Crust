import Gyre.Party.Proof.NamingAnswer
/-! # Naming: rounds of sums -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

variable {v : List Two} {k : List Fq → Plan Two} {d' : Lead}
/-- At a sum, a member that takes sums or a new request stands at the node. -/
theorem at_sum (h : w.Takes d (.sum v k) a) (hm : d.mode = .running) {i coins} {kind : Fin 256} {b x} {y : Member} (hk : kind.val = 3 ∨ kind.val = 4)
    (hy : w.At d (.sum v k) i (bare y)) (e : w.take i coins y (kind :: b) = .ok x) : w.Is d.batch i (bare y) ∧ ∃ r, y.phase = .running r ∧
      r.members = d.members ∧ r.got.length = d.members.length ∧ r.vote = .none ∧ r.locked = false ∧ r.view = d.view ∧ r.shown = d.shown ∧
      r.plan = .sum (v.map (pt i)) (fun o => (k o).map (pt i)) ∧ y.run w.O w.E w.Ends (some { w.me i with fresh := coins }) r kind.val b = .ok x := by
  obtain ⟨is, ⟨-, -, _, _, _, _, _, p, -⟩ | ⟨r, p, h1, h2, h3, h4, h5⟩⟩ := hy.cases (.inl hm) (h.node (.inl hm)).gram.1
  · cases (take_objected (y := y) p (by omega)).symm.trans e
  rw [take_run p h3] at e
  refine ⟨is, r, p, h1, h2, h3, h4, h5.elim (fun s => ⟨congrArg Prod.fst s.1, s.2.2, congrArg Prod.snd s.1, e⟩) fun s => ?_⟩
  unfold Member.run at e
  rcases hk with q | q <;> simp only [h4, Bool.false_eq_true, false_and, if_false, q, s] at e <;> cases e
theorem again_moves (h : w.Takes d (.sum v k) a) (hm : d.mode = .running) (hb : w.Beside d d') (ht : Tagged d')
    (e : d'.view = d.view ∧ d'.shown = d.shown ∧ d'.plan = d.plan ∧ d'.sums.length = d.sums.length) :
    w.Moves d (.sum v k) (d'.send (4 :: d'.request.bytes) [] .running).2 := by
  have n := h.node (.inl hm)
  have l : d.locked = false := n.gram.1
  have sl := e.2.2.2.trans (n.sums v k rfl)
  refine send_moves (M' := .sum v k) hb l ht nofun (.inl rfl) ⟨nofun, nofun⟩ (fun _ => ⟨e.2.2.1.trans n.plan, hb.batch ▸ n.low, hb.locked ▸ n.gram,
    fun v k q => e.2.2.2.trans (n.sums v k q), nofun, fun _ => e.2.1.trans (n.zero l)⟩) fun i hi hC y coins rep z hy q => ?_
  rw [List.getD_nil, List.append_nil] at q
  obtain ⟨is, r, p, h1, h2, h3, h4, h5, h6, h7, q⟩ := at_sum h hm (.inr rfl) hy q
  unfold Member.run at q
  simp only [h4, Bool.false_eq_true, false_and, if_false, show (4 : Fin 256).val = 4 from rfl, h7, bind, Except.bind] at q
  split at q
  · cases q
  rename_i req er
  obtain rfl : req = d'.request := by
    cases k : request _ _ r.members y.batch.f <;> rw [k] at er <;> cases er
    exact request_bytes hb.form [] (by rwa [hb.same, hb.batch, ← h1, ← show y.batch = d.batch from is.batch])
  cases q
  refine ⟨⟨hb.batch ▸ is, .inr ⟨r, p, h1.trans hb.same.symm, hb.same ▸ h2, h3, .inl ⟨Prod.ext (h5.trans e.1.symm) h7, h4.trans (hb.locked.trans l).symm,
    h6.trans e.2.1.symm⟩⟩⟩, fun q _ => ?_, fun _ q => .inl q⟩
  obtain ⟨u, e1, e2⟩ := parts_good (y := y) (r := r) hb.form ⟨is.me, is.batch.trans hb.batch.symm, h1.trans hb.same.symm,
    (List.length_map _).trans sl.symm⟩ q
  rw [e1]; exact ⟨nofun, .inl ⟨u, rfl, e2⟩⟩
/-- The sums go out with the request for the node `N`, at the view `V`. -/
theorem sums_moves (hw : w.Fine) (h : w.Takes d (.sum v k) a) (hm : d.mode = .running) (hb : w.Beside d d') (ht : Tagged d')
    (e : d'.view = d.view ∧ d'.shown = d.shown ∧ d'.sums.length = d.sums.length) {V N}
    (hN : Then w.O (w.O.view d.view 3 (pack d'.sums)) (k d'.sums) V N) (hT : tagOf N ∈ [0, 2]) :
    let c := { d' with view := V }.round (N.map Prod.snd)
    w.Moves d (.sum v k) (c.send (3 :: pack d'.sums ++ c.request.bytes) [] .running).2 := by
  intro c
  have n := h.node (.inl hm)
  have l : d.locked = false := n.gram.1
  have sl := e.2.2.trans (n.sums v k rfl)
  have fc : Firm w.O c := Firm.round (d := { d' with view := V }) { hb.form with } _
  have nn : w.Node (c.send (3 :: pack d'.sums ++ c.request.bytes) [] .running).2 N := by
    have g := (n.gram.2 d'.sums).2; have lo : ((k d'.sums).map Prod.fst).Low d.batch.f := n.low.2 d'.sums
    refine ⟨rfl, ?_, ?_, ?_, nofun, fun _ => e.2.1.trans (n.zero l)⟩
    · show (N.map Prod.fst).Low d'.batch.f
      rw [hb.batch]
      rcases hN with ⟨q, -⟩ | ⟨f, q, rfl, -⟩ <;> rw [q] at lo
      exacts [lo, lo _]
    · show Gram w.x d'.locked N
      rw [hb.locked]
      rcases hN with ⟨q, -⟩ | ⟨f, q, rfl, -⟩ <;> rw [q] at g
      exacts [g, (g.2 _).2]
    · rintro u g rfl; simp [Lead.send, c, Lead.round, Plan.map]
  refine send_moves (d' := c) { hb with form := fc } l ht nofun (.inl rfl) ⟨nofun, nofun⟩ (fun _ => nn) fun i hi hC y coins rep z hy q => ?_
  rw [List.getD_nil, List.append_nil, List.cons_append] at q
  obtain ⟨is, r, p, h1, h2, h3, h4, h5, h6, h7, q⟩ := at_sum h hm (.inl rfl) hy q
  have vl : (v.map (pt i)).length = d'.sums.length := (List.length_map _).trans sl.symm
  have up : unpack (pack d'.sums ++ c.request.bytes) 0 d'.sums.length = some d'.sums := unpack_pack [] _ _
  unfold Member.run at q
  simp only [h4, Bool.false_eq_true, false_and, if_false, show (3 : Fin 256).val = 3 from rfl, h7, bind, Except.bind, vl, up] at q
  split at q
  · cases q
  rename_i req er
  obtain rfl : req = c.request := by
    cases k : request _ _ r.members y.batch.f <;> rw [k] at er <;> cases er
    exact request_bytes fc _ (by
      rwa [pack_length, show c.members = r.members from hb.same.trans h1.symm, show c.batch = y.batch from hb.batch.trans is.batch.symm])
  have q := Except.ok.inj q
  have go {r' : Run} (q : y.enter w.O w.E w.Ends (some { w.me i with fresh := coins }) c.request r' (N.map (pt i)) = (rep, z))
      (hr : r'.members = r.members ∧ r'.got = r.got ∧ r'.vote = r.vote ∧ r'.locked = false ∧ r'.view = V ∧ r'.shown = r.shown) := enter_first
    (e := (c.send (3 :: pack d'.sums ++ c.request.bytes) [] .running).2) hw (fc.send _ nofun (.inl rfl)) rfl (hb.locked.trans l) nn.sums hT
    (show i ∈ d'.members from hb.same ▸ hi) (hb.batch ▸ is) ⟨hr.1.trans (h1.trans hb.same.symm), by rw [hr.2.1, h2]; exact congrArg _ hb.same.symm, hr.2.2.1.trans h3, hr.2.2.2.1,
      hr.2.2.2.2.1, hr.2.2.2.2.2.trans (h6.trans e.2.1.symm)⟩ (.inl rfl) q
  rw [h5] at q
  rcases hN with ⟨e1, rfl⟩ | ⟨f, e1, rfl, rfl⟩ <;> rw [e1] at q <;> obtain ⟨o1, o2, o3⟩ := go q ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
    exact ⟨o1, fun q _ => o2 q, fun _ q => .inl (o3 ▸ q)⟩
theorem either_moves {p : Prop} {_ : Decidable p} {x y : Event × Lead} (hx : p → w.Moves d M x.2) (hy : ¬ p → w.Moves d M y.2) :
    w.Moves d M (if p then x else y).2 := by
  split
  exacts [hx ‹_›, hy ‹_›]
theorem announce_moves (hw : w.Fine) (h : w.Takes d (.sum v k) a) (hm : d.mode = .running) (hb : w.Beside d d') (ht : Tagged d')
    (e : d'.view = d.view ∧ d'.shown = d.shown ∧ d'.sums.length = d.sums.length) :
    w.Moves d (.sum v k) (d'.announce w.O fun o => (k o).map Prod.snd).2 := by
  have n := h.node (.inl hm)
  have l : d.locked = false := n.gram.1
  have vote : w.Moves d (.sum v k) { d' with view := w.O.view d'.view 3 (pack d'.sums) }.vote.2 :=
    vote_moves (d' := { d' with view := w.O.view d'.view 3 (pack d'.sums) }) hw { hb with form := { hb.form with } } hm l
  obtain ⟨t, g⟩ := n.gram.2 d'.sums
  unfold Lead.announce
  have go := fun V N => sums_moves hw h hm hb ht e (V := V) (N := N)
  rw [← e.1] at go
  dsimp only
  generalize k d'.sums = P at t g go
  cases P <;> simp [tagOf] at t
  · exact go _ _ (.inl ⟨rfl, rfl⟩) (by simp [tagOf])
  · rename_i f
    have go := go _ _ (.inr ⟨f, rfl, rfl, rfl⟩)
    have t := (g.2 (w.O.challenge (w.O.view d'.view 3 (pack d'.sums)))).1
    simp only [Plan.map]
    refine either_moves (fun _ => vote) fun q => go ?_
    revert q t
    cases f (w.O.challenge (w.O.view d'.view 3 (pack d'.sums))) <;> simp [tagOf, Plan.map]
  · exact vote
theorem parts_moves (hw : w.Fine) (h : w.Takes d (.sum v k) a) (hm : d.mode = .running) :
    w.Moves d (.sum v k) (d.parts w.O (fun o => (k o).map Prod.snd) a).2 := by
  unfold Lead.parts
  extract_lets n m G size before owed got c whole missing add c' c''
  have t := h.name (l := (a.filter fun x => owed x = none ∧ x.2 ≠ [3] ∧ ¬ (d.log.length = 2 ∧ x.2.head? = some 11)).map (·.1)) fun j hj => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hj
    obtain ⟨x1, x2⟩ := List.mem_filter.1 hx
    rw [decide_eq_true_eq] at x2
    refine ⟨h.sorted.ans.1.2 _ (List.mem_map_of_mem x1), by_contra fun hC => ?_⟩
    have g := (h.good x x1 hC).2
    rw [hm] at g
    rcases g with ⟨u, g1, g2⟩ | g | g
    · have : owed x = some u := by
        have e : before x.1 256 = u.length := g2.symm
        simp only [owed]
        rw [e, g1, if_pos ⟨rfl, by rw [List.length_cons, pack_length]; omega⟩]
        simpa using unpack_pack [2] [] u
      rw [this] at x2; cases x2.1
    · exact x2.2.1 g
    · exact x2.2.2 ⟨g.1, g.2.1⟩
  obtain ⟨f, b, tg, hh, -⟩ := object_takes hw t hm (by simp [tagOf])
  change Filed _ c at f; change w.Beside _ c at b; change Tagged c at tg; change c.Objected → ∀ y ∈ c.objections, c.book.Holds y at hh
  have l : d.locked = false := (h.node (.inl hm)).gram.1
  have e : c.view = d.view ∧ c.shown = d.shown ∧ c.plan = d.plan ∧ c.sums.length = d.sums.length := by rw [f.rest]; exact ⟨rfl, rfl, rfl, rfl⟩
  have sl : c'.sums.length = d.sums.length := List.length_mapIdx.trans e.2.2.2
  have b' : w.Beside d c' := { b with form := { b.form with } }
  have sub : Among missing (upTo c.members.length) := b.form.blocks.sub List.filter_sublist
  split_ifs with q1 q2 q3 q4
  · exact vote_moves hw { b with } hm l
  · exact ⟨b.fair, .inl rfl⟩
  · exact ask_beside (d' := { c' with request := { c'.request with blocks := missing } }) h hm (by simp [tagOf])
      { b' with form := { b.form with blocks := sub } } tg q3 (hh q3) ⟨e.1, e.2.1, e.2.2.1, sl⟩
  · exact announce_moves hw h hm b' tg ⟨e.1, e.2.1, sl⟩
  · exact again_moves (d' := { c' with request := ⟨c'.steady, missing⟩ }) h hm
      { b' with form := { b.form with active := b'.form.steady, blocks := sub } } tg ⟨e.1, e.2.1, e.2.2.1, sl⟩
end Gyre.Party.Naming
