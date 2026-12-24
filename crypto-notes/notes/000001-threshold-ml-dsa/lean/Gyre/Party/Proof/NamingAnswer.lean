import Gyre.Party.Proof.NamingVote
import Gyre.Party.Proof.HonestParts
/-! # Naming: answers to objections -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical Polynomial
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {M : Plan Two} {a : Answers}

theorem cut_records (n : ℕ) : ∀ (R : List Bytes) (P : Bytes), (∀ r ∈ R, r.length = n) →
    ((List.range R.length).map fun k => cut (P ++ R.flatten) (P.length + k * n) n) = R ∧ R.flatten.length = R.length * n
  | [], _, _ => by simp
  | r :: R, P, h => by
    have hr := h r (List.mem_cons_self ..)
    obtain ⟨h1, h2⟩ := cut_records n R (P ++ r) fun x hx => h x (List.mem_cons_of_mem _ hx)
    refine ⟨?_, by rw [List.flatten_cons, List.length_append, h2, hr, List.length_cons]; ring⟩
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, List.flatten_cons]
    congr 1
    · simp [cut, ← hr]
    · rw [← List.append_assoc]
      refine .trans (List.map_congr_left fun k _ => ?_) h1
      simp only [Function.comp, List.length_append, hr, Nat.succ_mul]; congr 1; ring
theorem objections_flatten {O c within l} {R : List Bytes} (hR : ∀ r ∈ R, r.length = 2 + sigBytes) (h : objections O c within R.flatten 0 = some l) :
    l = R.map pairOf := by
  obtain ⟨c1, c2⟩ := cut_records _ R [] hR
  unfold objections at h
  dsimp only at h
  split_ifs at h
  cases h
  rw [c2, Nat.sub_zero, Nat.mul_div_cancel _ (by decide)]
  exact congrArg _ c1
theorem held_pairs {O} (hf : Firm O d) (hh : ∀ y ∈ d.objections, d.book.Holds y) :
    (d.book.objections.filter fun r => ((r.getD 0 0).val, (r.getD 1 0).val) ∈ d.objections).map pairOf = d.objections := by
  have p1 : ((d.book.objections.filter fun r => ((r.getD 0 0).val, (r.getD 1 0).val) ∈ d.objections).map pairOf).Pairwise
      fun a b => codeOf a < codeOf b := List.pairwise_map.2 (hf.rising.2.sublist List.filter_sublist)
  have p2 := List.pairwise_map.1 hf.objections.1
  have nd {l : List (ℕ × ℕ)} (p : l.Pairwise fun a b => codeOf a < codeOf b) : l.Nodup := p.imp fun h e => by rw [e] at h; omega
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ h h' => by omega) p1 p2 ((List.perm_ext_iff_of_nodup (nd p1) (nd p2)).2 fun y => ⟨fun h => ?_, fun h => ?_⟩)
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 h
    exact of_decide_eq_true (List.mem_filter.1 hr).2
  · obtain ⟨r, hr, rfl⟩ := hh y h
    exact List.mem_map.2 ⟨r, List.mem_filter.2 ⟨hr, decide_eq_true h⟩, rfl⟩
theorem World.Takes.early (h : w.Takes d M a) (h2 : d.log.length = 2) : d.locked = false :=
  Bool.eq_false_iff.2 fun e => by have := h.sorted.locked e; omega
/-- The request for answers, from a state that differs in its sums and its request. -/
theorem ask_beside {d' : Lead} (h : w.Takes d M a) (hm : d.mode = .running) (hM : tagOf M ∈ [0, 2]) (hb : w.Beside d d') (ht : Tagged d')
    (ho : d'.Objected) (hh : ∀ y ∈ d'.objections, d'.book.Holds y) (e : d'.view = d.view ∧ d'.shown = d.shown ∧ d'.plan = d.plan ∧
      d'.sums.length = d.sums.length) : w.Moves d M d'.askAnswers.2 := by
  have l := h.early (hb.length ▸ ho.1)
  have n := h.node (.inl hm)
  refine send_moves (M' := M) hb l ht nofun (.inl rfl) ⟨nofun, nofun⟩ (fun _ => ⟨e.2.2.1.trans n.plan, hb.batch ▸ n.low, hb.locked ▸ n.gram,
    fun v k q => e.2.2.2.trans (n.sums v k q), fun _ => ⟨hM, by simp [Lead.send, ho.1], ho.2⟩, fun _ => e.2.1.trans (n.zero l)⟩)
    fun i hi hC y coins rep z hy q => ?_
  obtain ⟨is, st⟩ := hy.cases (.inl hm) l
  have ans : y.answer w.O (d'.book.objections.filter fun r => ((r.getD 0 0).val, (r.getD 1 0).val) ∈ d'.objections).flatten = .ok (rep, z) := by
    rw [← q, List.getD_nil, List.append_nil]
    rcases st with ⟨-, -, _, _, _, _, _, p, -⟩ | ⟨r, p, -, -, h3, h4, -⟩
    · unfold World.take Member.handle
      simp only [List.headD_cons, List.tail_cons, show y.phase = _ from p]; rfl
    · rw [take_run p h3]
      unfold Member.run
      simp only [h4, Bool.false_eq_true, false_and, if_false, show (11 : Fin 256).val = 11 from rfl]
  unfold Member.answer at ans
  split at ans
  swap; · cases ans
  rename_i k ek
  cases ans
  rw [objections_flatten (fun r hr => hb.form.fits.2.2.2.1 r (List.mem_filter.1 hr).1) ek, held_pairs hb.form hh]
  refine ⟨⟨hb.batch ▸ is, st.imp (fun s => ⟨.inr rfl, e.2.1.trans s.2.1, hb.same ▸ e.1 ▸ s.2.2⟩) fun ⟨r, p, h1, h2, h3, h4, h5⟩ =>
    ⟨r, p, h1.trans hb.same.symm, hb.same ▸ h2, h3, h5.imp (fun s => ⟨e.1 ▸ s.1, s.2.1.trans hb.locked.symm, s.2.2.trans e.2.1.symm⟩) (⟨·, h4⟩)⟩⟩,
    fun _ _ => ⟨nofun, ?_⟩, fun _ q => .inl q⟩
  show _ = 12 :: (d'.objections.filter (·.2 = i)).flatMap fun x => d'.batch.fresh w.O ((w.cast d'.batch).seed w.O i) i x.1
  rw [hb.batch, ← show y.seed = _ from is.seed, show y.batch = d.batch from is.batch, show y.me = i from is.me]
theorem ask_moves (hw : w.Fine) (h : w.Takes d M a) (hm : d.mode = .running) (hM : tagOf M ∈ [0, 2]) (ho : (d.object w.O a).Objected) :
    w.Moves (d.object w.O a) M (d.object w.O a).askAnswers.2 := by
  obtain ⟨f, b, t, hh, -⟩ := object_takes hw h hm hM
  have := ask_beside h hm hM b t ho (hh ho) (by rw [f.rest]; exact ⟨rfl, rfl, rfl, rfl⟩)
  unfold World.Moves at this ⊢
  rw [f.at, f.length]
  exact this.imp id (Or.imp id fun ⟨M', k, h⟩ => ⟨M', ⟨k.batch.trans b.batch.symm, b.same ▸ k.members, k.seen.trans b.seen.symm,
    k.sent.trans b.sent.symm, k.away.trans b.away.symm, k.behind.trans b.behind.symm, k.side,
    fun j hj i => (k.old j (f.length ▸ hj) i).trans (f.msg j i).symm⟩, h⟩)

/-! ## Requests and parts -/
theorem request_bytes {O} (hf : Firm O d) (pre : Bytes) {req} (h : request (pre ++ d.request.bytes) pre.length d.members d.batch.f = some req) :
    req = d.request := by
  obtain ⟨h1, h2, -⟩ := request_some h
  have := hf.small; have := hf.active.length_le; have b := hf.blocks.length_le
  simp only [upTo, List.length_range'] at b
  have a1 := parties_putParties pre (putParties d.request.blocks) (within := d.members) (l := d.request.active) (by omega) hf.active.1 fun x hx => by
    have := hf.entry (hf.members.2 x (hf.active.2 x hx)); exact ⟨by omega, by omega, hf.active.2 x hx⟩
  have a2 := parties_putParties (pre ++ putParties d.request.active) [] (within := upTo d.members.length) (l := d.request.blocks) (by omega) hf.blocks.1
    fun x hx => by have := mem_upTo.1 (hf.blocks.2 x hx); exact ⟨by omega, by omega, hf.blocks.2 x hx⟩
  rw [Request.bytes, ← List.append_assoc] at h1 h2
  have e1 := Option.some.inj (h1.symm.trans a1)
  rw [List.append_nil, List.length_append, length_putParties, ← Nat.add_assoc, ← e1] at a2
  rw [← e1] at h2
  cases req
  cases Option.some.inj (h2.symm.trans a2)
  cases e1; rfl
theorem parts_good {O} (hf : Firm O d) {y : Member} {r : Run} {v : List Fq} {i} (e : y.me = i ∧ y.batch = d.batch ∧ r.members = d.members ∧
    v.length = d.sums.length) (hl : y.last = true) : ∃ u : List Fq, y.answerParts O r v d.request = 2 :: pack u ∧ u.length = World.owes d i := by
  obtain ⟨rfl, e2, e3, e4⟩ := e
  refine ⟨_, by rw [Member.answerParts, if_pos hl]; rfl, ?_⟩
  rw [World.owes, ← e2, ← e3, ← e4]
  exact length_pieces (fun b => y.me ∈ d.request.group y.batch.f b) _ _ fun b hb => by
    have := mem_upTo.1 (hf.blocks.2 b hb); have := hf.small; omega
/-- A member before the lock enters a sum or an echo, or it gives up. -/
theorem enter_first {e : Lead} (hw : w.Fine) (hf : Firm w.O e) (hm : e.mode = .running) (hl : e.locked = false) (hs : ∀ v k, M = .sum v k → e.sums.length = v.length)
    (hM : tagOf M ∈ [0, 2]) {i} (hi : i ∈ e.members) {y : Member} (is : w.Is e.batch i (bare y)) {r : Run} (hr : r.members = e.members ∧ r.got.length = e.members.length ∧
      r.vote = .none ∧ r.locked = false ∧ r.view = e.view ∧ r.shown = e.shown) {Q : Plan Fq} (hQ : Q = M.map (pt i) ∨ Q = .stop) {id rep z}
    (h : y.enter w.O w.E w.Ends id e.request r Q = (rep, z)) : w.At e M i (bare z) ∧ (y.last = true → w.Good e M i rep) ∧ z.stored = y.stored := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hr
  unfold World.At World.Good
  rw [hm]
  rcases hQ with rfl | rfl
  · cases M <;> simp [tagOf] at hM <;> cases h
    · refine ⟨⟨is.same ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr ⟨_, rfl, h1, h2, h3, .inl ⟨Prod.ext h5 rfl, h4.trans hl.symm, h6⟩⟩⟩,
        fun q => ?_, rfl⟩
      obtain ⟨u, e1, e2⟩ := parts_good (y := y) (r := r) hf ⟨is.me, is.batch, h1, (List.length_map _).trans (hs _ _ rfl).symm⟩ q
      rw [e1]; exact ⟨nofun, .inl ⟨u, rfl, e2⟩⟩
    · exact ⟨⟨is.same ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr ⟨_, rfl, h1, h2, h3, .inl ⟨Prod.ext h5 rfl, h4.trans hl.symm, h6⟩⟩⟩,
        fun _ => ⟨nofun, .inl (echo_tags hw.whole.toSound hf.members.nodup (by rw [show y.me = i from is.me]; exact hi) h1 h2 _)⟩, rfl⟩
  · unfold Member.enter at h
    rw [h4] at h
    cases h
    refine ⟨⟨is.same ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, .inr ⟨_, rfl, h1, h2, h3, .inr ⟨rfl, rfl⟩⟩⟩, fun _ => ⟨nofun, ?_⟩, rfl⟩
    cases M <;> simp [tagOf] at hM
    exacts [.inr (.inl rfl), .inr (.inl ⟨hl, rfl⟩)]

/-! ## The answers -/
theorem spare_valid {O} (hf : Firm O d) {l : ℕ} (hl : l ∈ d.batch.listed) : O.validKey (d.batch.spare.getD (d.batch.listed.idxOf l) []) := by
  obtain ⟨e, -, -, -, h⟩ := hf.start
  generalize d.batch = B at h hl
  unfold batchOf at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨L, -, os, -, h⟩ := h
  split_ifs at h with c
  cases h
  have := List.idxOf_lt_length_of_mem hl
  rw [List.getD_eq_getElem _ _ (by simpa using this), List.getElem_map, List.getElem_range]
  exact (c.2.2 _ this).1
theorem fresh_length (hw : w.Fine) (hf : Firm w.O d) (seed i) {l : ℕ} (hl : l ∈ d.batch.listed) : (d.batch.fresh w.O seed i l).length = sealBytes := by
  obtain ⟨ct, s, e, hc⟩ := hw.whole.wraps _ (w.O.spareCoins seed d.batch.sid i l) (spare_valid hf hl) (hw.whole.short.2.2.2.2.2.1 ..).2.2.1
  rw [Batch.fresh, e]
  simp [Batch.seal, xor, hc, (hw.whole.short.2.2.2.2.2.1 ..).1, hw.whole.short.2.2.2.2.2.2.1, sealBytes]
def sealedBy (d : Lead) (a : Answers) (y : ℕ × ℕ) : Option Bytes :=
  (a.find? fun x => x.1 = y.2 ∧ x.2.head? = some 12 ∧ x.2.length = 1 + (d.objections.filter (·.2 = y.2)).length * sealBytes).map
    fun x => cut x.2 (1 + (d.objections.filter (·.2 = y.2)).idxOf y * sealBytes) sealBytes
theorem sealed_length {y b} (hy : y ∈ d.objections) (h : sealedBy d a y = some b) : b.length = sealBytes := by
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
  have := List.find?_some hx
  rw [decide_eq_true_eq] at this
  have := this.2.2
  have i := List.idxOf_lt_length_of_mem (List.mem_filter.2 ⟨hy, decide_eq_true rfl⟩ : y ∈ d.objections.filter (·.2 = y.2))
  have := Nat.mul_le_mul_right sealBytes (Nat.succ_le_of_lt i)
  simp only [cut, List.length_take, List.length_drop, Nat.succ_mul] at *
  omega
theorem missed_fair (hw : w.Fine) (h : w.Takes d M a) (hm : d.mode = .answers) : ∀ (l : List (ℕ × ℕ)) (c : Lead), (∀ y ∈ l, y ∈ d.objections) →
    Noted d c ∧ c.lacking = d.lacking ∧ c.book.Fair w.C w.x → let e := l.foldl (fun c y => if (sealedBy d a y).isSome then c else c.missed a y.2) c
    (Noted d e ∧ e.lacking = d.lacking ∧ e.book.Fair w.C w.x) ∧ e = { c with book := e.book }
  | [], _, _, k => ⟨k, rfl⟩
  | y :: l, c, hl, ⟨n, e, k⟩ => by
    have f := h.sorted.toFirm
    have hy := hl y (List.mem_cons_self ..)
    have step : let c' := if (sealedBy d a y).isSome then c else c.missed a y.2
        (Noted d c' ∧ c'.lacking = d.lacking ∧ c'.book.Fair w.C w.x) ∧ c' = { c with book := c'.book } := by
      dsimp only
      split
      · exact ⟨⟨n, e, k⟩, rfl⟩
      rename_i q
      unfold Lead.missed
      split
      swap
      · split
        · exact ⟨⟨n, e, k⟩, rfl⟩
        exact ⟨⟨n.trans (noted_hush ..), e, ⟨k.1.1, List.length_set.trans k.1.2.1, k.1.2.2⟩, k.2⟩, rfl⟩
      rename_i m
      refine ⟨⟨n.trans (noted_name ..), e, fair_name (f.noted n (e ▸ f.lacking)) k fun j hj => ?_⟩, rfl⟩
      obtain rfl := List.mem_singleton.1 hj
      refine ⟨by rw [n.rest]; exact (f.objections.2 y hy).2, by_contra fun hC => q ?_⟩
      obtain ⟨x, hx, ex⟩ := List.mem_map.1 m
      have g := (h.good x hx (ex ▸ hC)).2
      rw [hm] at g
      rw [sealedBy, Option.isSome_map, List.find?_isSome]
      refine ⟨x, hx, decide_eq_true ⟨ex, by rw [g]; rfl, ?_⟩⟩
      rw [g, ex, List.length_cons, length_flat fun z hz => fresh_length hw f _ _ (f.members.2 _ (f.objections.2 z (List.mem_filter.1 hz).1).1)]
      omega
    obtain ⟨i1, i2⟩ := missed_fair hw h hm l _ (fun z hz => hl z (List.mem_cons_of_mem _ hz)) step.1
    exact ⟨i1, by rw [List.foldl_cons, i2, step.2]⟩
theorem unseal_length (hw : w.Fine) {B : Batch} {s i l seed name k} {b : Bytes} (hb : b.length = sealBytes) (h : B.unseal w.O s i l seed b name = some k) :
    k.length = 32 := by
  unfold Batch.unseal at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨x, -, h⟩ := h
  split_ifs at h
  cases h
  simp [xor, cut, hb, hw.whole.short.2.2.2.2.2.2.1, sealBytes, kemBytes]
theorem map_place {L : List ℕ} (g : ℕ → Bytes) {i : ℕ} (hi : i ∈ L) : (L.map g).getD (L.idxOf i) [] = g i := by
  have := List.idxOf_lt_length_of_mem hi
  rw [List.getD_eq_getElem _ _ (by simpa using this), List.getElem_map, List.getElem_idxOf]
def passed (d : Lead) (a : Answers) (c : Lead) : Lead := (c.send [12] (c.members.map fun l => let mine := c.objections.filter (·.1 = l)
  putParties (mine.map (·.2)) ++ mine.flatMap (fun y => (sealedBy d a y).getD []) ++ c.request.bytes) .running).2
theorem answered_eq : (d.answered a).2 = let e := d.objections.foldl (fun c y => if (sealedBy d a y).isSome then c else c.missed a y.2) d
    let c : Lead := { e with request := ⟨e.steady, e.request.blocks⟩ }
    if (∃ y ∈ c.objections, sealedBy d a y = none) ∨ c.present.length < c.task.who.T ∨ c.steady.length ≤ 2 * c.batch.f then c.fail.2
    else passed d a c := apply_ite Prod.snd ..
theorem answered_moves (hw : w.Fine) (h : w.Takes d M a) (hm : d.mode = .answers) : w.Moves d M (d.answered a).2 := by
  obtain ⟨⟨n, la, fair⟩, eb⟩ := missed_fair hw h hm d.objections d (fun _ => id) ⟨.refl d, rfl, h.fair⟩
  have f := h.sorted.toFirm
  have nd := h.node (.inr hm)
  have l := h.free (by rw [hm]; nofun)
  obtain ⟨hM, -⟩ := nd.first hm
  have fc := f.noted n (la ▸ f.lacking)
  rw [answered_eq]
  generalize List.foldl _ d d.objections = c at eb fc fair ⊢
  generalize c.book = k at eb fair
  subst eb
  dsimp only
  generalize ha : Lead.steady _ = act
  have fe : Firm w.O { d with book := k, request := ⟨act, d.request.blocks⟩ } := { fc with active := ha ▸ fc.steady }
  have b : w.Beside d { d with book := k, request := ⟨act, d.request.blocks⟩ } := { h.beside (by rw [hm]; nofun) with form := fe, fair }
  have nn : w.Node (passed d a { d with book := k, request := ⟨act, d.request.blocks⟩ }) M := { nd with first := nofun }
  have same : ∀ {c'}, c' = { d with book := k, request := ⟨act, d.request.blocks⟩ } → c'.objections = d.objections ∧ c'.members = d.members ∧
    c'.batch = d.batch ∧ c'.view = d.view ∧ c'.shown = d.shown ∧ Tagged c' := by rintro _ rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, h.sorted.tagged⟩
  split_ifs with q
  · exact ⟨fair, .inl rfl⟩
  replace q := fun x => q (.inl x)
  generalize hc : ({ d with book := k, request := ⟨act, d.request.blocks⟩ } : Lead) = c' at fe b nn
  obtain ⟨ob, me, ba, vi, sh, tg⟩ := same hc.symm
  refine send_moves b l tg nofun (.inr (List.length_map _)) ⟨nofun, nofun⟩ (fun _ => nn) fun i hi hC y coins rep z hy e => ?_
  show w.At (passed d a c') M i _ ∧ (_ → _ → w.Good (passed d a c') M i _) ∧ _
  obtain ⟨is, st⟩ := hy.cases (.inr hm) l
  rw [me, show ∀ g : ℕ → Bytes, (d.members.map g).getD (d.members.idxOf i) [] = g i from fun g => map_place g hi, ob] at e
  generalize hk : d.objections.filter (·.1 = i) = mine at e
  have sub : mine.Sublist d.objections := hk ▸ List.filter_sublist
  have pl : parties (putParties (mine.map (·.2)) ++ mine.flatMap (fun y => (sealedBy d a y).getD []) ++ c'.request.bytes) 0 d.batch.listed =
      some (mine.map (·.2)) := by
    have rise : (mine.map (·.2)).Pairwise (· < ·) := List.pairwise_map.2 (List.Pairwise.imp_of_mem (fun {x y} hx hy q => by
      rw [← hk] at hx hy
      have e1 : x.1 = i := of_decide_eq_true (List.mem_filter.1 hx).2
      have e2 : y.1 = i := of_decide_eq_true (List.mem_filter.1 hy).2
      unfold codeOf at q; omega) ((List.pairwise_map.1 f.objections.1).sublist sub))
    have am : Among (mine.map (·.2)) d.members := ⟨rise, fun j hj => by
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj; exact (f.objections.2 y (sub.subset hy)).2⟩
    have := am.length_le; have := f.small
    rw [List.append_assoc]
    exact parties_putParties [] _ (by omega) rise fun x hx => by
      have m := f.members.2 x (am.2 x hx); have := f.entry m; exact ⟨by omega, by omega, m⟩
  have ln : (putParties (mine.map (·.2)) ++ mine.flatMap fun y => (sealedBy d a y).getD []).length = 1 + (mine.map (·.2)).length * (1 + sealBytes) := by
    rw [List.length_append, length_putParties, length_flat (s := sealBytes) fun y hy => ?_, List.length_map]; · ring
    cases s : sealedBy d a y with
    | none => exact absurd ⟨y, sub.subset hy, s⟩ q
    | some b => exact sealed_length (sub.subset hy) s
  have rq {req} (e : request (putParties (mine.map (·.2)) ++ mine.flatMap (fun y => (sealedBy d a y).getD []) ++ c'.request.bytes)
      (1 + (mine.map (·.2)).length * (1 + sealBytes)) d.members d.batch.f = some req) : req = c'.request :=
    request_bytes fe _ (by rwa [ln, me, ba])
  have yb : y.batch = d.batch := is.batch
  have done {r Q id} (hr : r.members = d.members ∧ r.got.length = d.members.length ∧ r.vote = .none ∧ r.locked = false ∧ r.view = d.view ∧
      r.shown = d.shown) (hQ : Q = M.map (pt i) ∨ Q = .stop) (e : y.enter w.O w.E w.Ends id c'.request r Q = (rep, z)) := enter_first
    (e := passed d a c') hw (fe.send _ nofun (.inr (List.length_map _))) rfl (b.locked.trans l) nn.sums hM (b.same ▸ hi :) (ba ▸ is)
    ⟨hr.1.trans me.symm, me ▸ hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2.1.trans vi.symm, hr.2.2.2.2.2.trans sh.symm⟩ hQ e
  rcases st with ⟨-, s0, own, got, missing, failed, test, p, t1, t2, t3, t4, t5⟩ | ⟨r, p, h1, h2, h3, h4, h5⟩
  · change y.phase = _ at p; change parties test 0 y.batch.listed = _ at t1
    unfold World.take Member.handle at e
    simp only [List.singleton_append, List.headD_cons, List.tail_cons, p, show (12 : Fin 256).val = 12 from rfl] at e
    unfold Member.answered at e
    simp only [yb, pl, yb ▸ t1, bind, Except.bind] at e
    split at e
    swap; · cases e
    rename_i req er
    obtain rfl := rq er
    split_ifs at e with em
    have e := Except.ok.inj e
    unfold Member.begin at e
    obtain ⟨o1, o2, o3⟩ := done ⟨rfl, List.length_mapIdx.trans t2, rfl, rfl, (show y.task = w.x from is.task) ▸ t4, s0.symm⟩ (by
      generalize hp : List.mapM (m := Option) _ _ = pts
      cases pts with
      | none => exact .inr rfl
      | some v =>
        dsimp only [Option.elim]
        split_ifs with nf
        · exact .inr rfl
        rw [decide_eq_true_eq, not_or] at nf
        refine .inl ((show y.task = w.x from is.task) ▸ t5 _ (List.length_mapIdx.trans t2) (fun k hk nm => ?_) (fun k hk => ?_)
          (Bool.eq_false_iff.2 nf.1) (fun k hk m => ?_) v hp)
        rotate_left 2
        · rw [← not_not.1 em] at m
          rw [List.getD_eq_getElem _ _ (by rw [List.length_mapIdx]; omega), List.getElem_mapIdx, if_pos m]
          obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 fun q => nf.2 ⟨_, m, q⟩
          rw [hu, Option.getD_some]
          have := World.unseal_named hu
          rw [List.getD_eq_getElem _ _ hk] at this ⊢
          rw [f.members.nodup.idxOf_getElem, ← yb] at this
          exact this
        · rw [List.getD_eq_getElem _ _ (by rw [List.length_mapIdx]; omega), List.getElem_mapIdx, if_neg (not_not.1 em ▸ nm),
            List.getD_eq_getElem _ _ (by omega)]
        · obtain ⟨j, hj, rfl⟩ := List.mem_mapIdx.1 hk
          split
          swap; · exact t3 _ (List.getElem_mem hj)
          rename_i m
          generalize hu : Batch.unseal _ _ _ _ _ _ _ _ = u
          cases u with
          | none => exact t3 _ (List.getElem_mem hj)
          | some k =>
            refine unseal_length hw ?_ hu
            have := Nat.mul_le_mul_right sealBytes (Nat.succ_le_of_lt (List.idxOf_lt_length_of_mem m))
            rw [cut, List.length_take, List.length_drop, List.length_append, ln]
            simp only [Nat.succ_mul, Nat.mul_add] at *
            omega) e
    exact ⟨o1, fun q _ => o2 q, fun _ q => .inl (o3 ▸ q)⟩
  rw [List.singleton_append, take_run p h3] at e
  unfold Member.run at e
  simp only [h4, Bool.false_eq_true, false_and, if_false, show (12 : Fin 256).val = 12 from rfl, yb, pl, h1] at e
  have stay (r' : Run) (e1 : r' = r) (pz : z.phase = .running r') (s : z.task = y.task ∧ z.me = y.me ∧ z.link = y.link ∧ z.seed = y.seed ∧
      z.batch = y.batch ∧ z.hedge = y.hedge ∧ z.spareSeed = y.spareSeed ∧ z.s1 = y.s1) : w.At (passed d a c') M i (bare z) := by
    subst e1
    exact ⟨ba ▸ is.same s, .inr ⟨_, pz, h1.trans me.symm, me ▸ h2, h3, h5.imp (fun s => ⟨vi ▸ s.1, s.2.1.trans b.locked.symm, s.2.2.trans sh.symm⟩) (⟨·, h4⟩)⟩⟩
  rcases h5 with s | s
  · have pe : r.plan = M.map (pt i) := by have := congrArg Prod.snd s.1; cases M <;> simp [tagOf] at hM <;> exact this
    cases M <;> simp [tagOf] at hM <;> simp only [pe, Plan.map, bind, Except.bind] at e
    · split at e
      · cases e
      rename_i req er
      obtain rfl : req = c'.request := by
        cases k : request _ _ d.members d.batch.f <;> rw [k] at er <;> cases er
        exact rq k
      cases e
      refine ⟨stay r rfl p ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun q _ => ?_, fun _ q => .inl q⟩
      obtain ⟨u, e1, e2⟩ := parts_good (y := y) (r := r) fe ⟨is.me, yb.trans ba.symm, h1.trans me.symm, (List.length_map _).trans (nn.sums _ _ rfl).symm⟩ q
      rw [e1]; exact ⟨nofun, .inl ⟨u, rfl, e2⟩⟩
    · cases e
      exact ⟨stay r rfl rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨nofun, .inl (echo_tags (c := c') hw.whole.toSound
        fe.members.nodup (by rw [show y.me = i from is.me, me]; exact hi) (h1.trans me.symm) (me ▸ h2) _)⟩, fun _ q => .inl q⟩
  · simp only [s] at e
    cases e
    refine ⟨stay r rfl p ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, fun _ _ => ⟨nofun, ?_⟩, fun _ q => .inl q⟩
    cases M <;> simp [tagOf] at hM
    exacts [.inr (.inl rfl), .inr (.inl ⟨b.locked.trans l, rfl⟩)]
end Gyre.Party.Naming
