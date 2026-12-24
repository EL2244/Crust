import Gyre.Party.Proof.NamingTest
/-! # Naming: the list and the dealings -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

/-- The parties that a new batch may list. -/
def Lists (O : Oracles) (x : Task) (bk : Book) (hs : List (Option Bytes)) (i : ℕ) : Prop :=
  ¬ bk.lied.getD (i - 1) false ∧ ¬ bk.silent.getD (i - 1) false ∧ ¬ bk.gone.getD (i - 1) false ∧
    ∃ h ∈ hs.getD (i - 1) none, h.length = helloHead + sigBytes ∧ O.validKey (cut h 64 kemBytes) ∧
      x.who.signed O i "gyre/hello" (helloText O (x.name O) i (h.take helloHead)) (h.drop helloHead)
def opening (bk : Book) (hs : List (Option Bytes)) (l : List ℕ) : Bytes :=
  putParties l ++ l.flatMap (fun i => (hs.getD (i - 1) none).getD []) ++
    (bk.objections.filter fun r => (r.getD 0 0).val ∈ l ∧ (r.getD 1 0).val ∈ l).flatten
def blankLead (x : Task) (bk : Book) (B : Batch) (l : List ℕ) : Lead :=
  ⟨x, bk, B, l, [], [], [], [], l.map fun _ => 0, l.map fun _ => 0, l.map fun _ => false, l.map fun _ => false, zeros 64, .none, [], [],
    (0, [], 0), .dealing, .stop, false, 0, [], ⟨[], []⟩, [], 0, [], (zeros 64, .stop)⟩
theorem lead_some {O : Oracles} {x bk hs} (h : lead O x bk hs = some c) : x.Valid O ∧ ∃ l B, Among l x.who.all ∧ (∀ i ∈ l, Lists O x bk hs i) ∧
    batchOf O x (opening bk hs l) = some B ∧ c = ((blankLead x bk B l).send (1 :: opening bk hs l) [] .dealing).2 := by
  unfold lead at h
  dsimp only at h
  split at h
  · cases h
  rename_i g
  generalize hl : List.take (x.who.T + x.who.f) (List.filter _ x.who.all) = l at h
  obtain ⟨B, h1, h2⟩ := Option.bind_eq_some_iff.1 h
  refine ⟨(not_not.1 g).1, l, B, hl ▸ (among_upTo _).sub ((List.take_sublist ..).trans List.filter_sublist), fun i hi => ?_, h1,
    (Option.some.inj h2).symm⟩
  rw [← hl] at hi
  have := (List.mem_filter.1 (List.mem_of_mem_take hi)).2
  exact @of_decide_eq_true _ (_) this
theorem getD_const {α β : Type} (l : List α) (b : β) (k : ℕ) : (l.map fun _ => b).getD k b = b := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_map]; cases l[k]? <;> rfl
theorem deals (hc : c.task = w.x) (F : Fit w.O (w.cast c.batch)) {i} (hi : i ∈ c.batch.listed) {σ : Bytes} (hσ : σ.length = sigBytes)
    (hv : w.x.who.signed w.O i "gyre/header" (c.batch.named w.O 14 i ((w.cast c.batch).deal w.O i).header) σ) :
    c.Dealt w.O i (1 :: ((w.cast c.batch).deal w.O i).header ++ σ ++ ((w.cast c.batch).deal w.O i).parcels.flatten) ∧ ∃ σ' : Bytes,
      σ'.length = sigBytes ∧ 1 :: ((w.cast c.batch).deal w.O i).header ++ σ ++ ((w.cast c.batch).deal w.O i).parcels.flatten =
        1 :: ((w.cast c.batch).deal w.O i).header ++ σ' ++ ((w.cast c.batch).deal w.O i).parcels.flatten := by
  obtain ⟨d1, d2, d3, d4⟩ := F.dealing (c := c) rfl hi hσ
  refine ⟨⟨rfl, d3, ?_, fun l hl ne => ?_⟩, _, hσ, rfl⟩
  · rw [hc, show cut _ 1 c.batch.headerLen = _ from d1, show cut _ (1 + c.batch.headerLen) sigBytes = _ from d2]; exact hv
  · rw [show cut _ 1 c.batch.headerLen = _ from d1, show c.parcel i _ l = _ from d4 l hl]
    exact F.fits hi hl ne
/-- An honest party deals, and its dealing holds. -/
theorem start_step (hw : w.Fine) (hc : c.task = w.x) (hv : w.x.Valid w.O) (hm : c.mode = .dealing) {b} (hB : batchOf w.O w.x b = some c.batch) {i}
    (ho : ∀ j, (i, j) ∈ c.batch.objections → j ∈ w.C) :
    w.Step i (w.Joined c.batch i) (1 :: b) (w.At c M i) (w.Good c M i) (w.Certifies c M i) := by
  rintro y coins rep z ⟨held, y0, h0, hj, e, hs, hk⟩ ht
  have F := fit_of hw hv hB
  obtain ⟨g, hj⟩ := Option.ite_none_right_eq_some.1 hj
  cases hj
  have e1 : y.task = w.x := congrArg Member.task e
  have e2 : y.me = i := congrArg Member.me e
  have e3 : y.phase = .hello _ := congrArg Member.phase e
  have e4 : y.link = w.link i := congrArg Member.link e
  simp only [World.take, List.headD_cons, List.tail_cons, Member.handle, e3, Member.start, e1, hB, e2, e4] at ht
  change (if _ then _ else _) = _ at ht
  split at ht
  · cases ht
  rename_i q
  have hi : i ∈ c.batch.listed := by by_contra n; exact q (.inl n)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Except.ok.inj ht)
  refine ⟨?_, fun _ v => ⟨nofun, ?_⟩, fun s => .inl⟩
  · unfold World.At
    rw [hm]
    refine ⟨⟨⟨rfl, rfl, rfl, rfl, rfl, congrArg Member.hedge e⟩, congrArg Member.spareSeed e, ?_, fun hx t => ?_⟩, rfl, ho⟩
    · have s := hw.whole.long.2.2.2 (w.link i) (w.fresh i) (w.x.name w.O)
      show _ = w.O.kemKey y.spareSeed
      rw [hk, show y.spareSeed = w.O.spareSeed (w.link i) (w.fresh i) (w.x.name w.O) from congrArg Member.spareSeed e]
      exact cut_mid _ _ _ s.2.1.symm (hw.whole.kem _ s.2.2).2.symm
    · obtain ⟨s, es⟩ := Option.isSome_iff_exists.1 hx
      have := g.2.2.2.2
      rw [es] at this
      obtain ⟨u, rfl, -⟩ := this
      show y.s1 t = _
      rw [show y.s1 = (w.x.sharing.bind fun _ => some u).elim 0 (·.s1) from congrArg Member.s1 e, ← hs u rfl t, es]
      rfl
  · rw [hm]
    obtain ⟨-, -, ⟨m1, m2⟩, m3, -⟩ := batchOf_facts hv hB
    exact deals hc F hi (hw.whole.signature ..) (v coins "gyre/header" _ (1 :: ((w.cast c.batch).deal w.O i).header) (hw.whole.long.1 ..) (by decide)
      (.inr (.inr (.inr (.inr ⟨rfl, _, m1, m2, by rw [List.length_cons, F.header hi, ← m3]; exact (Nat.add_comm ..).trans (Nat.add_assoc ..).symm⟩)))) ⟨_, rfl⟩)
theorem start_shape (hw : w.Fine) {held : ℕ → Option Share} {book hellos} {xs : ℕ → Member} (h : lead w.O w.x book hellos = some c)
    (hb : book.Fair w.C w.x) (hs : ∀ i ∉ w.C, ∀ s ∈ held i, ∀ t, s.s1 t = (w.P t).eval (i : Fq))
    (hj : ∀ i ∈ w.x.who.all, i ∉ w.C → ∀ h ∈ hellos.getD (i - 1) none, join w.O (w.me i) w.x i (w.link i) (held i) (w.fresh i) = some (xs i, h)) :
    c.book = book ∧ w.Shape c .stop (w.Joined c.batch) ∧ c.log.length = 1 ∧ c.side = .none ∧ c.lacking = [] ∧ ∀ i ∈ c.members, i ∉ w.C →
      c.seen.getD (c.place i) 0 = 0 ∧ c.sent.getD (c.place i) 0 = 0 ∧ c.away.getD (c.place i) false = false ∧ (xs i).seen = 0 ∧
      w.Joined c.batch i (bare (xs i)) ∧ w.Step i (w.Joined c.batch i) (msg c 0 i) (w.At c .stop i) (w.Good c .stop i) (w.Certifies c .stop i) := by
  obtain ⟨hv, l, B, am, fit, hB, rfl⟩ := lead_some h
  obtain ⟨b1, b2, b3, b4, b5, b6, b7⟩ := batchOf_facts hv hB
  have few : w.x.who.keys.length ≤ 128 := hv.1.2.2.2.1
  have len := am.length_le
  rw [Committee.all, upTo, List.length_range'] at len
  obtain rfl : B.listed = l := by
    have := parties_putParties [] (l.flatMap (fun i => (hellos.getD (i - 1) none).getD []) ++
      (book.objections.filter fun r => (r.getD 0 0).val ∈ l ∧ (r.getD 1 0).val ∈ l).flatten) (within := w.x.who.all) (l := l) (by omega) am.1
      fun i hi => have := mem_upTo.1 (am.2 i hi); ⟨this.1, by omega, am.2 i hi⟩
    rw [List.nil_append, ← List.append_assoc] at this
    exact Option.some.inj (b1.symm.trans this)
  have hl (i) (hi : i ∈ B.listed) : ((hellos.getD (i - 1) none).getD []).length = helloHead + sigBytes := by
    obtain ⟨-, -, -, b, hb, e, -⟩ := fit i hi
    rw [Option.mem_def.1 hb]; exact e
  have objs (y) (hy : y ∈ B.objections) : y.1 ∈ w.C ∨ y.2 ∈ w.C := by
    generalize eR : (book.objections.filter fun r => (r.getD 0 0).val ∈ B.listed ∧ (r.getD 1 0).val ∈ B.listed) = R at *
    have hR (r) (hr : r ∈ R) : r ∈ book.objections := (List.mem_filter.1 (eR ▸ hr)).1
    have l0 : (putParties B.listed ++ B.listed.flatMap fun i => (hellos.getD (i - 1) none).getD []).length =
        1 + B.listed.length * (1 + (helloHead + sigBytes)) := by rw [List.length_append, length_putParties, length_flat hl]; ring
    have l1 : R.flatten.length = R.length * (2 + sigBytes) := by
      rw [← List.flatMap_id]; exact length_flat fun r hr => hb.1.2.2.2.1 r (hR r hr)
    unfold objections at b2
    dsimp only at b2
    split at b2
    swap; · cases b2
    rw [← Option.some.inj b2, opening, eR, List.length_append, l0, l1, Nat.add_sub_cancel_left, Nat.mul_div_cancel _ (by decide)] at hy
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hy
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hr
    have := cut_block id _ [] R (fun r hr => hb.1.2.2.2.1 r (hR r hr)) (List.mem_range.1 hk) (congrArg (· + k * (2 + sigBytes)) l0.symm)
    rw [List.append_nil, List.flatMap_id] at this
    rw [this]
    exact hb.2.2 _ (hR _ (List.getElem_mem _))
  refine ⟨rfl, ⟨rfl, ⟨⟨hv, b6, b4, am.2, b3, b5, hb.1, am.self, b3.1, List.length_map _, List.length_map _, List.length_map _, List.length_map _,
    fun e he => ?_, ⟨_, rfl, rfl, rfl, hB⟩, ⟨.nil, nofun⟩, among_nil _, among_nil _, among_nil _, among_nil _⟩, fun _ => ⟨rfl, .inl rfl, fun _ => rfl,
      ⟨fun _ => ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩, fun m => absurd rfl m⟩, nofun, fun m => Mode.noConfusion m.1, nofun, fun m => absurd rfl m⟩⟩,
    nofun, fun m => m.elim Mode.noConfusion Mode.noConfusion, fun _ => rfl, fun _ => rfl, nofun, fun _ _ m => absurd rfl m, fun m => Mode.noConfusion m.1⟩, rfl, rfl, rfl, fun i hi hC => ?_⟩
  · obtain rfl := List.mem_singleton.1 he
    exact ⟨nofun, .inl rfl, List.length_map _⟩
  obtain ⟨-, -, -, h0, hh, -⟩ := fit i hi
  have j := hj i (am.2 i hi) hC h0 hh
  refine ⟨getD_const .., getD_const .., getD_const .., ?_, ⟨_, _, _, j, rfl, hs i hC, ?_⟩, ?_⟩
  · rw [← (Prod.mk.inj (Option.some.inj (Option.ite_none_right_eq_some.1 j).2)).1]
  · have := cut_block (fun i => (hellos.getD (i - 1) none).getD []) (putParties B.listed)
      (book.objections.filter fun r => (r.getD 0 0).val ∈ B.listed ∧ (r.getD 1 0).val ∈ B.listed).flatten B.listed hl
      (List.idxOf_lt_length_of_mem hi) (i := 1 + B.listed.length + B.listed.idxOf i * (helloHead + sigBytes)) (by rw [length_putParties])
    rw [List.getElem_idxOf, Option.mem_def.1 hh] at this
    exact (b7 i hi).1.trans (congrArg (cut · 64 kemBytes) this)
  · rw [show msg _ 0 i = 1 :: opening book hellos B.listed from List.append_nil _]
    exact start_step hw rfl hv rfl hB fun j m => (objs _ m).resolve_left hC
theorem fair_blame {l : List ℕ} (h : d.book.Fair w.C w.x) (hl : ∀ j ∈ l, 1 ≤ j ∧ j ∈ w.C) : (d.name l).book.Fair w.C w.x :=
  ⟨⟨(marks_length ..).trans h.1.1, h.1.2⟩, fun i hi hC => (marks_other _ _ fun j hj e => hC (by
    have := (mem_upTo.1 hi).1; have := (hl j hj).1
    rw [show i = j by omega]; exact (hl j hj).2)).trans (h.2.1 i hi hC), h.2.2⟩
theorem cut_length {b : Bytes} {i n : ℕ} (h : i + n ≤ b.length) : (cut b i n).length = n := by simp [cut]; omega
theorem dealt_moves (hw : w.Fine) (h : w.Takes d M a) (hm : d.mode = .dealing) (hs : (d.dealt w.O w.H w.E a).2.Straight w.O w.C) :
    w.Moves d M (d.dealt w.O w.H w.E a).2 := by
  have f := h.sorted.toFirm
  obtain ⟨w1, w2, w3, w4, w5, -⟩ := h.sorted.stage.1 hm
  have good (y) (hy : y ∈ a) (hC : y.1 ∉ w.C) := by have := (h.good y hy hC).2; rw [hm] at this; exact this
  have lis (y) (hy : y ∈ a) : y.1 ∈ d.batch.listed := f.members.2 _ (h.sorted.ans.1.2 _ (List.mem_map_of_mem hy))
  have fair : (dealers w.O w.E d a).book.Fair w.C w.x := fair_blame h.fair fun j hj => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
    obtain ⟨y1, y2⟩ := List.mem_filter.1 hy
    exact ⟨(f.entry (lis y y1)).1, by_contra fun hC => of_decide_eq_true y2 (good y y1 hC).1⟩
  set g : Answers := a.filter fun x => d.Dealt w.O x.1 x.2 with eg
  set n := (d.batch.len - 16) * (g.length - d.batch.f) with en
  set P := d.task.program w.H w.E n 0 0
  set e := (dealers w.O w.E d a).round P
  set body := putParties (g.map (·.1)) ++ g.flatMap fun x => cut x.2 1 (d.batch.headerLen + sigBytes) with eb
  set own := g.map fun l => (g.flatMap fun x => d.parcel x.1 x.2 l.1) ++ e.request.bytes
  by_cases q : g.length < d.task.who.T ∨ (d.task.kind = .sign ∧ d.task.fit n = 0)
  · rw [show d.dealt w.O w.H w.E a = _ from if_pos q]; exact ⟨fair, .inl rfl⟩
  by_cases q' : e.request.active.length ≤ 2 * d.batch.f
  · rw [show d.dealt w.O w.H w.E a = _ from (if_neg q).trans (if_pos q')]; exact ⟨fair, .inl rfl⟩
  rw [show d.dealt w.O w.H w.E a = e.send (2 :: body) own .running from (if_neg q).trans (if_neg q')] at hs ⊢
  set c := (e.send (2 :: body) own .running).2
  rw [not_or, not_lt] at q
  have D : c.members = g.map (·.1) := rfl
  have lD : c.members.length = g.length := List.length_map _
  have td : Tidy w.O c False False False := h.sorted.dealt (common := 2 :: body) (own := own) hm (lD ▸ q.1) nofun
    ((List.length_map _).trans lD.symm)
  have fc := td.toFirm
  obtain ⟨e0, he0, -, o0, hB⟩ := f.start
  have lg : d.log = [e0] := by
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 w1
    rw [hu] at he0 ⊢; cases he0; rfl
  have F : Fit w.O (w.cast d.batch) := fit_of hw (h.task ▸ f.valid) (h.task ▸ hB)
  have gm (y) (hy : y ∈ g) : y ∈ a ∧ d.Dealt w.O y.1 y.2 := ⟨(List.mem_filter.1 hy).1, of_decide_eq_true (List.mem_filter.1 hy).2⟩
  have idx (k) (hk : k < c.members.length) : c.members.idxOf c.members[k] = k := fc.members.nodup.idxOf_getElem k hk
  have pl (y) (hy : y ∈ g) (i) (hi : i ∈ c.members) : (d.parcel y.1 y.2 i).length = d.batch.parcelLen y.1 i := by
    by_cases e : i = y.1
    · simp [Lead.parcel, Batch.parcelLen, e, cut]
    · exact ((gm y hy).2.2.2.2 i (fc.members.2 i hi) e).2.2.1
  have hl (y) (hy : y ∈ g) : (cut y.2 1 (d.batch.headerLen + sigBytes)).length = d.batch.headerLen + sigBytes :=
    cut_length (by rw [(gm y hy).2.2.1, Lead.parcelAt]; omega)
  have lb : body.length = 1 + g.length * (1 + d.batch.headerLen + sigBytes) := by
    rw [eb, List.length_append, length_putParties, length_flat hl, List.length_map]; ring
  have mine (i) (hi : i ∈ c.members) : own.getD (c.members.idxOf i) [] = (g.flatMap fun x => d.parcel x.1 x.2 i) ++ e.request.bytes := by
    have hk := List.idxOf_lt_length_of_mem hi
    rw [List.getD_eq_getElem _ _ (by simpa [own, lD] using hk), List.getElem_map]
    have : g[c.members.idxOf i].1 = i := (List.getElem_map (Prod.fst : ℕ × Bytes → ℕ) (l := g)).symm.trans (List.getElem_idxOf hk)
    rw [this]
  have sum (i) (hi : i ∈ c.members) (k) : ((g.take k).map fun x => (d.parcel x.1 x.2 i).length).sum =
      ((c.members.take k).map (d.batch.parcelLen · i)).sum := by
    rw [D, ← List.map_take, List.map_map]
    exact congrArg _ (List.map_congr_left fun y hy => pl y (List.mem_of_mem_take hy) i hi)
  have piece (pre : Bytes) (i) (hi : i ∈ c.members) (k) (hk : k < g.length) : cut (pre ++ ((g.flatMap fun x => d.parcel x.1 x.2 i) ++ e.request.bytes))
      (pre.length + ((c.members.take k).map (d.batch.parcelLen · i)).sum) (d.batch.parcelLen g[k].1 i) = d.parcel g[k].1 g[k].2 i := by
    rw [← List.append_assoc]
    exact cut_flatMap_at _ _ _ g hk (by rw [sum i hi]) (pl _ (List.getElem_mem _) i hi).symm
  have br (i) (hi : i ∈ c.members) (k) (hk : k < g.length) : c.brought g[k].1 i = d.parcel g[k].1 g[k].2 i := by
    have e1 : c.log[1]? = some ⟨2 :: body, own, d.batch.listed.map fun _ => none⟩ := by show (d.log ++ _)[1]? = _; rw [lg]; rfl
    have e2 : c.members.idxOf g[k].1 = k := by simpa [D] using idx k (lD ▸ hk)
    have := piece [] i hi k hk
    rw [List.nil_append, List.length_nil, zero_add] at this
    rw [Lead.brought, e1, Option.elim_some, mine i hi, e2]; exact this
  have head (x : Bytes) (k) (hk : k < g.length) : cut (body ++ x) (1 + g.length + k * (d.batch.headerLen + sigBytes)) (d.batch.headerLen + sigBytes) =
      cut g[k].2 1 (d.batch.headerLen + sigBytes) := cut_block _ _ _ g hl hk (by rw [length_putParties, List.length_map])
  have each {j} (hj : j ∈ c.members) : ∃ k, ∃ hk : k < g.length, j = g[k].1 := by
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hj
    exact ⟨k, lD ▸ hk, by simp [D]⟩
  have reads (i) (hi : i ∈ c.members) : Reads w c i (body ++ own.getD (c.members.idxOf i) []) := by
    rw [mine i hi]
    refine ⟨?_, ?_, fun y e1 e2 => ?_, fun y e1 e2 k hk => ?_, fun j hj hC ne => ?_, fun j hj ne => ?_⟩
    · rw [eb, List.append_assoc]
      exact parties_putParties [] _ (by have := fc.small; rw [D] at this; omega) fc.members.1 fun j hj =>
        have := fc.entry (fc.members.2 j hj); ⟨this.1, by omega, fc.members.2 j hj⟩
    · have hd (x : Bytes) : heads (body ++ x) (1 + g.length) g.length d.batch.headerLen (d.batch.headerLen + sigBytes) =
          (List.range g.length).flatMap fun k => cut (g.getD k (0, [])).2 1 d.batch.headerLen := List.flatMap_congr fun k hk => by
        have hk := List.mem_range.1 hk
        rw [← cut_cut _ _ (d.batch.headerLen + sigBytes) _ (by omega), head x k hk, cut_cut _ _ _ _ (by omega), List.getD_eq_getElem _ _ hk]
      have hd' := hd []
      rw [List.append_nil] at hd'
      show _ = d.task.firstView w.O w.E d.batch g.length body
      rw [lD, h.task, Task.firstView, Task.firstView, show c.batch = d.batch from rfl, hd, hd',
        List.take_append_of_le_length (by rw [lb]; nlinarith)]
    · have := request_read (body ++ g.flatMap fun x => d.parcel x.1 x.2 i) (f := d.batch.f) fc.active fc.blocks fc.small
        (fun j hj => have := fc.entry (fc.members.2 j hj); ⟨this.1, this.2.2⟩) (not_le.1 q')
      have s := sum i hi g.length
      rw [List.take_length] at s
      rw [List.length_append, lb, List.length_flatMap, s, List.append_assoc] at this
      rw [Member.parcelAt, e1, e2, lD]; exact this
    · have hk' : k < g.length := lD ▸ hk
      have ek : c.members[k] = g[k].1 := by simp [D]
      rw [idx k hk, ek, br i hi k hk', Member.parcel, Member.parcelAt, Member.signedHeader, e1, e2, List.getD_eq_getElem _ _ hk, ek, lD,
        show 1 + g.length * (1 + c.batch.headerLen + sigBytes) = body.length from lb.symm]
      refine ⟨piece body i hi k hk', ?_⟩
      rw [show c.batch = d.batch from rfl, head _ k hk', cut_cut _ _ _ _ (Nat.le_add_right ..)]
      show _ = (g.map (cut ·.2 1 d.batch.headerLen)).getD k []
      rw [List.getD_eq_getElem _ _ (by simpa using hk'), List.getElem_map]
    · obtain ⟨k, hk, rfl⟩ := each hj
      obtain ⟨-, σ, hσ, e⟩ := good _ (gm _ (List.getElem_mem hk)).1 hC
      rw [br i hi k hk, e]
      exact (F.dealing (c := d) rfl (fc.members.2 _ hj) hσ).2.2.2 i (fc.members.2 i hi)
    · obtain ⟨k, hk, rfl⟩ := each hj
      rw [br i hi k hk, pl _ (List.getElem_mem _) i hi, Batch.parcelLen, if_neg ne]
      split <;> simp only [sealBytes, parcelHead] <;> omega
  obtain ⟨Q, q0, q1, q2⟩ : ∃ Q : ℕ → ℕ → Fq[X], (∀ j ∈ c.members, ∀ t, (Q j t).natDegree ≤ d.batch.f) ∧
      (∀ j ∈ c.members, j ∉ w.C → ∀ i t, ((w.cast d.batch).point w.O j i).getD t 0 = (Q j t).eval (i : Fq)) ∧
      ∀ j ∈ c.members, j ∈ w.C → ∀ i ∈ c.members, i ∉ w.C → ∀ k, k.length = 32 ∧ w.O.keyName k c.batch.sid j i = cut (c.brought j i) sealBytes 64 → ∀ u ∈ c.batch.receive w.O j i
        (c.headers.getD (c.members.idxOf j) []) (c.brought j i) k, ∀ t, u.getD t 0 = (Q j t).eval (i : Fq) := by
    have : ∀ j, ∃ Q : ℕ → Fq[X], j ∈ c.members → (∀ t, (Q t).natDegree ≤ d.batch.f) ∧
        (j ∉ w.C → ∀ i t, ((w.cast d.batch).point w.O j i).getD t 0 = (Q t).eval (i : Fq)) ∧
        (j ∈ w.C → ∀ i ∈ c.members, i ∉ w.C → ∀ k, k.length = 32 ∧ w.O.keyName k c.batch.sid j i = cut (c.brought j i) sealBytes 64 → ∀ u ∈ c.batch.receive w.O j i
          (c.headers.getD (c.members.idxOf j) []) (c.brought j i) k, ∀ t, u.getD t 0 = (Q t).eval (i : Fq)) := fun j => by
      by_cases hj : j ∈ c.members
      swap; · exact ⟨0, fun m => absurd m hj⟩
      by_cases hC : j ∈ w.C
      · obtain ⟨Q, h1, h2⟩ := hs j hj hC
        exact ⟨Q, fun _ => ⟨h1, fun m => absurd hC m, fun _ i hi hi' k hk => (h2 i hi hi' k hk).2⟩⟩
      · choose Q h1 h2 using F.curve (fc.members.2 j hj)
        exact ⟨Q, fun _ => ⟨h1, fun _ i t => h2 t i, fun m => absurd m hC⟩⟩
    choose Q hQ using this
    exact ⟨Q, fun j hj => (hQ j hj).1, fun j hj => (hQ j hj).2.1, fun j hj => (hQ j hj).2.2⟩
  have ef : d.batch.f = w.x.who.f := h.task ▸ f.f
  obtain ⟨N, n1, n2, n3, n4, n5⟩ := pair_program (w := w) (h.task ▸ f.valid) (ef ▸ hw.low) (tapeOf c.members d.batch.f Q) (tapeOf_low q0) n
    fun k z => q.2 ⟨h.task ▸ k, h.task ▸ z⟩
  have lk : c.locked = false := h.free (by rw [hm]; nofun)
  have sh : c.shown = 0 := h.blank hm
  have l2 : c.log.length = 2 := by show (d.log ++ _).length = 2; rw [lg]; rfl
  have eP : P = N.map Prod.snd := by rw [n1, ← h.task]
  have sums (v k) (eN : N = .sum v k) : c.sums.length = v.length := by
    show ((dealers w.O w.E d a).round P).sums.length = _
    rw [eP, eN]; simp [Lead.round, Plan.map]
  have nA : ¬ Asked c := fun m => Bool.false_ne_true (lk.symm.trans m.2.1)
  refine ⟨fair, .inr ⟨N, ⟨rfl, w2 ▸ List.sublist_of_subperm_of_pairwise (fc.members.nodup.subperm fc.members.2) fc.members.1 f.sane.rising,
    rfl, rfl, rfl, rfl, h.sorted.side, fun k hk i => ?_⟩, .inl ⟨by rw [l2, w1], ⟨h.task, ⟨fc, fun m => ?_⟩, nofun,
      fun _ => ⟨eP, n3, lk ▸ n4, sums, nofun, fun _ => sh⟩, fun _ => lk, nofun, h.statements, fun m => ?_, fun m => absurd m nA⟩, fun i hi hC => ?_⟩⟩⟩
  · obtain rfl : k = 0 := by omega
    show msg c 0 i = _
    simp [msg, c, Lead.send, e, Lead.round, dealers, Lead.name, lg, o0]
  · obtain ⟨a1, a2, a3, a4, a5, -, -, a8⟩ := td.live m
    exact ⟨a1, a2, a3, a4, a5, fun m => absurd m nA, fun m => (Bool.false_ne_true (lk.symm.trans m)).elim, a8⟩
  · rw [l2, show c.vouched.1 = 0 from w5] at m; cases m
  · have : msg c d.log.length i = 2 :: (body ++ own.getD (c.members.idxOf i) []) := by
      show ((d.log ++ _)[d.log.length]?).elim _ _ = _
      rw [List.getElem?_concat_length]; rfl
    rw [this]
    exact test_step (c := c) hw F fc h.task hm rfl rfl l2 lk sh n5 sums hi hC (reads i hi) (fun j hj hj' => q1 j hj hj' i)
      (fun j hj hj' => q2 j hj hj' i hi hC) fun s1 hs1 => by rw [n2 i s1 hs1, lD]; rfl
end Gyre.Party.Naming
