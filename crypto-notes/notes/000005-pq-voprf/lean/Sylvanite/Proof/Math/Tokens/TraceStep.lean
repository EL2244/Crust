import Sylvanite.Proof.Math.Tokens.TraceInv
/-! The invariant holds for every reachable client object. -/
namespace Sylvanite.Tok.Client
variable {L : Lib} {N A W : Type} {c : Config L} {o : Obj L N A W} {m : Memory}

theorem good_stop (h : MemOk o m) (e) : Good c o (stop m e) :=
  ⟨h, rfl, fun _ => ⟨e, rfl⟩, fun _ hx => nomatch hx⟩

theorem good_count (h : MemOk o m) (hf : NoFail c o) (n) : Good c o (m, .idle, .count n) :=
  ⟨h, rfl, fun x => absurd hf x, fun _ hx => nomatch hx⟩

theorem good_finish (h : MemOk o m) (hf : NoFail c o) {e} (he : EndOk o e) : Good c o (finish m e) := by
  cases e
  · exact absurd rfl (he.2 _)
  · exact good_count h hf _
  · exact good_stop h _

theorem good_refund (h : MemOk o m) (hf : NoFail c o) (t) {e} (he : EndOk o e) : Good c o (refund m t e) :=
  ⟨h, rfl, he, hf⟩

theorem good_retry {n} {a b : Next L N A W} (ha : Good c o a) (hb : Good c o b) : Good c o (retry n a b) := by
  unfold retry; split <;> assumption

theorem good_ite {p : Prop} [Decidable p] {a b : Next L N A W} (ha : p → Good c o a) (hb : ¬ p → Good c o b) :
    Good c o (if p then a else b) := by
  split
  · exact ha ‹_›
  · exact hb ‹_›

theorem good_orStop {α} (h : MemOk o m) {x : Except Err α} {k} (hk : ∀ a, x = .ok a → Good c o (k a)) :
    Good c o (orStop m x k) := by
  cases x
  · exact good_stop h _
  · exact hk _ rfl

theorem good_orRefund {α} (h : MemOk o m) (hf : NoFail c o) (h1 : o.op = 1) {t} {x : Except Err α} {k}
    (hk : ∀ a, x = .ok a → Good c o (k a)) : Good c o (orRefund m t x k) := by
  cases x
  · exact good_refund h hf _ ⟨h1, nofun⟩
  · exact hk _ rfl

theorem good_haveKey (h : MemOk o m) {p e} (hk : Held c o p e) (hq : Quiet o.cur) : Good c o (haveKey m p e) :=
  ⟨h, rfl, hk, hk.1.2.2.1.1, hq⟩

theorem good_needKey (h : MemOk o m) {p} (hp : PlanOk c o p) (hl : o.op = 1 ∧ o.Noted c p.cell)
    (hq : Quiet o.cur) : Good c o (needKey c m p) := by
  unfold needKey; split
  · exact good_stop h _
  · rename_i e he
    exact good_ite (fun _ => good_stop h _) fun y =>
      good_ite (fun x => good_haveKey h ⟨⟨hp, he, hl, not_not.1 y⟩, x.2 ▸ h (x.2 ▸ x.1)⟩ hq)
        fun _ => ⟨fun x => absurd rfl x, rfl, ⟨hp, he, hl, not_not.1 y⟩, rfl, hq⟩

theorem good_keyGet {p e} (hm : m.loaded = []) (hk : KeyOk c o p e) (hq : Quiet o.cur) (old) :
    Good c o (keyGet c m p e old) := ⟨fun x => absurd hm x, rfl, hk, hm, hq⟩

theorem toBytes_ok {ev : Event N A W} {n b} (h : ev.toBytes n = .ok b) : ev = .bytes b := by
  cases ev <;> simp [Event.toBytes] at h
  split_ifs at h; cases h; rfl

theorem toFlag_ok {ev : Event N A W} {b} (h : ev.toFlag = .ok b) : ev = .flag b := by
  cases ev <;> simp [Event.toFlag] at h; rw [h]

theorem toWallet_ok {ev : Event N A W} {old w} (h : ev.toWallet = .ok (old, w)) : ev = .wallet old (some w) := by
  rcases ev with _ | ⟨_, _ | _⟩ | _ | _ | _ | _ | _ <;> simp [Event.toWallet] at h
  split_ifs at h; cases h; rfl

theorem toTimes_ok {ev : Event N A W} {old t} (h : ev.toTimes L = .ok (old, t)) : L.readTimes old = some t := by
  unfold Event.toTimes at h; split at h
  · cases h
  · rename_i b _; cases hb : L.readTimes b <;> rw [hb] at h <;> cases h; exact hb

theorem good_start {o : Obj L N A W} (h : MemOk o m) (hc : o.cur = []) :
    Good c o (start c m o.op o.field o.origin o.now) := by
  have hq : Quiet o.cur := by rw [hc]; exact ⟨fun _ h => (nomatch h), fun _ h => (nomatch h)⟩
  unfold start
  have aim : ∀ op i y, op = o.op → o.For c i y → Aim c o (plan c op i o.now) := fun op i y e f =>
    ⟨e, rfl, ⟨y, f, by simp [plan, f.1], by simp [plan, f.1]⟩, rfl⟩
  refine good_ite (fun x => ⟨h, rfl, hq, x⟩) fun _ => good_ite (fun x => ?_) fun _ =>
    good_ite (fun x => ⟨h, rfl, aim _ _ _ x.1.symm ⟨List.getElem?_eq_getElem x.2.2, .inl ⟨x.1, ?_⟩⟩, x.1, hq⟩) fun _ => good_stop h _
  · split
    · exact good_stop h _
    · rename_i i e
      obtain ⟨y, a, b⟩ := choose_ok e
      exact good_ite (fun _ => good_stop h _) fun _ =>
        ⟨h, rfl, ⟨aim _ _ y x.symm ⟨a, .inr ⟨x, b⟩⟩, by rw [hc]; nofun⟩, x, hq⟩
  · obtain ⟨b, e⟩ := List.length_eq_one_iff.1 x.2.1
    rw [e]; rfl

theorem inputs_mem {p e} {ns : List N} {i x} (h : x ∈ inputs c p e ns i) :
    x.kind = c.kind.value ∧ x.digest = p.digest ∧ x.keyId = L.sha e.key := by
  obtain ⟨n, -, rfl⟩ := List.mem_map.1 h; exact ⟨rfl, rfl, rfl⟩

theorem signed_mem {p e} {ns : List N} {as : List A} {x} (h : x ∈ signed c p e ns as) :
    x.inp.kind = c.kind.value ∧ x.inp.digest = p.digest ∧ x.inp.keyId = L.sha e.key ∧ x.ext = p.ext ∧
      x.ends = p.till := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
  simp [signed, inp]

theorem Inv.key_loaded {pos a} (h : Inv c o m pos a) (ha : a.isKey = true) : m.loaded = [] := by
  cases pos <;> simp only [Inv] at h
  case idle => cases a <;> simp_all [Action.isKey, Action.ends]
  case keyOld => exact h.2.1
  case keyNew => exact h.2.2.1
  case takeSwap => obtain ⟨-, -, -, _, _, _, -, -, rfl⟩ := h; cases ha
  case beginSwap => obtain ⟨-, -, -, _, _, -, -, rfl⟩ := h; cases ha
  all_goals first
    | (obtain ⟨rfl, -⟩ := h; cases ha)
    | (obtain ⟨⟨_, rfl⟩, -⟩ := h; cases ha)
    | (obtain ⟨⟨_, _, rfl⟩, -⟩ := h; cases ha)

variable {ev : Event N A W}

theorem quiet_after (h : Quiet o.cur) {a} (ha : o.act = a) (h1 : a.isPost = false := by rfl)
    (h2 : a.isFinalize = false := by rfl) (h3 : a.isBlind = false := by rfl) : Quiet (o.after ev).cur := by
  subst ha; exact h.cons h1 h2 h3 _

theorem goal_after {g} (h : GoalOk c o g) {a} (ha : o.act = a) (h1 : a.isPost = false := by rfl)
    (h2 : a.isFinalize = false := by rfl) (h3 : a.isBlind = false := by rfl) : GoalOk c (o.after ev) g :=
  ⟨h.1, h.2.1, quiet_after h.2.2 ha h1 h2 h3⟩

theorem walled_after (h : Walled o.cur) {a} (ha : o.act = a) (h1 : a.onWallet = true := by rfl) :
    Walled (o.after ev).cur := fun x hx => by
  rcases List.mem_cons.1 hx with rfl | hx
  exacts [ha ▸ h1, h x hx]

theorem mem_after (h : MemOk o m) {a} (ha : o.act = a) (h1 : a.isKey = false := by rfl) : MemOk (o.after ev) m :=
  h.after (ha ▸ h1)

theorem held_after {p e} (h : Held c o p e) {a} (ha : o.act = a) (h1 : a.isKey = false := by rfl) :
    Held c (o.after ev) p e := h.after (ha ▸ h1)

theorem nofail_after (h : NoFail c o) {a} (ha : o.act = a) (h1 : ∀ ev, ¬ Failure c (a, ev) := by exact fun _ => id) :
    NoFail c (o.after ev) := h.after (ha ▸ h1 ev)

theorem head_mem {a} (ha : o.act = a) : (a, ev) ∈ (o.after ev).cur := ha ▸ .head _

def At.part : At L N A → ℕ
  | .keyRead .. | .keyCheck .. | .keyOld .. | .keyGet .. | .keyNew .. | .keySeal .. | .keySwap .. | .beginRead ..
  | .beginSwap .. => 1
  | .nonces .. | .blind .. | .post .. | .finalize .. | .addRead .. | .addSwap .. => 2
  | _ => 0

theorem step_dir {pos} (hm : MemOk o m) (h : Inv c o m pos o.act) :
    pos.part = 0 →
    Good c (o.after ev) (step c m pos ev) := by
  intro hpart
  cases pos <;> try (simp [At.part] at hpart; done)
  all_goals clear hpart
  case idle =>
    exact good_stop (hm.after (by have := h.1; revert this; cases o.act <;> simp [Action.ends, Action.isKey])) _
  case dueRead g =>
    obtain ⟨ha, hg⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    have hg' := goal_after (ev := ev) hg ha
    exact good_orStop hm' fun ⟨old, t⟩ ht => good_ite (fun _ => good_count hm' hg'.2.2.noFail _) fun x =>
      ⟨hm', rfl, hg', t, toTimes_ok ht, by rw [hg.1.2.1] at x; exact x, by rw [hg.1.2.1]; rfl⟩
  case list g old new =>
    obtain ⟨ha, hg, hr⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    refine good_orStop hm' fun text ht => ?_
    obtain rfl := toBytes_ok ht
    unfold listed; split
    · exact good_stop hm' _
    split
    · exact good_stop hm' _
    rename_i d hd _ url hu
    exact ⟨hm', ⟨_, _, rfl⟩, goal_after hg ha,
      ⟨hg.1.1, hg.1.2.1, d, ⟨text, head_mem ha, by rw [hg.1.2.1] at hd; exact hd⟩, ⟨hg.1.2.2.2, fun e he => by
        have := Option.filter_eq_some_iff.1 he
        rw [hg.1.2.1, hg.1.2.2.2, decide_eq_true_eq] at this; exact this⟩, hu, hg.1.chose⟩, by rintro _ _ ⟨⟩; exact hr⟩
  case dueSwap g =>
    obtain ⟨⟨x, y, ha⟩, hg, hp, hr⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    refine good_orStop hm' fun ok hf => good_ite (fun q => ?_) fun _ => good_stop hm' _
    obtain rfl := toFlag_ok hf
    subst q
    obtain ⟨t, a, b, rfl⟩ := hr _ _ ha
    obtain ⟨-, -, ⟨z, f, -⟩, -⟩ := hg.1
    exact good_needKey hm' hp.after ⟨hg.2.1, z, x, t, f, a, b, head_mem ha⟩ (quiet_after hg.2.2 ha)
  case takeRead p =>
    obtain ⟨ha, hp, h0, hq⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    refine good_orStop hm' fun ⟨old, w⟩ hw => ?_
    dsimp only
    cases e : (pick c.kind.value p w.held).1
    · exact good_stop hm' _
    · exact ⟨hm', walled_after hp.2 ha, h0, quiet_after hq ha, p, old, w,
        ⟨hp.1, toWallet_ok hw ▸ head_mem ha, toWallet_lt hw⟩, e, rfl⟩
  case takeSwap x =>
    obtain ⟨hw, h0, hq, p, old, w, ⟨hp, hr, hv⟩, hf, ha⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    have hq' := quiet_after (ev := ev) hq ha
    refine good_orStop hm' fun ok hk => good_ite (fun hok => ?_) fun _ => good_stop hm' _
    subst hok
    obtain rfl := toFlag_ok hk
    obtain ⟨hl, ⟨-, hfit⟩, hlen⟩ := pick_some hf
    have hn := hp.2.1
    refine ⟨hm', rfl, fun y => absurd hq'.noFail y, ?_⟩
    rintro _ ⟨⟩
    refine ⟨h0, hl.1, ?_, ⟨walled_after hw ha, hn ▸ hl.2⟩, old, w, .tail _ hr, ?_,
      _, head_mem ha, pick_sub .., hlen, pick_subperm hf, hv⟩
    · rw [hfit.1, hfit.2]; exact hp.chose
    · rw [← hf]; congr 1; exact pick_congr hn.symm hfit.1 hfit.2 hp.2.2.2.symm _
  case forgetRead =>
    obtain ⟨ha, hq, h3⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    cases ev
    case wallet => exact ⟨hm', ⟨_, _, rfl⟩, quiet_after hq ha, h3⟩
    all_goals exact good_stop hm' _
  case forgetSwap =>
    obtain ⟨⟨_, _, ha⟩, hq, -⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    exact good_orStop hm' fun _ _ => good_ite (fun _ => good_count hm' (quiet_after hq ha).noFail _) fun _ => good_stop hm' _
  case refundRead t e n =>
    obtain ⟨ha, he, hf⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    have hf' := nofail_after (ev := ev) hf ha
    simp only [step]; split
    · exact good_finish hm' hf' he
    · exact ⟨hm', ⟨_, _, rfl⟩, he, hf'⟩
  case refundSwap t e n =>
    obtain ⟨⟨_, _, ha⟩, he, hf⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    have hf' := nofail_after (ev := ev) hf ha
    simp only [step]; split
    · exact good_retry ⟨hm', rfl, he, hf'⟩ (good_finish hm' hf' he)
    · exact good_finish hm' hf' he

theorem step_key {pos} (hm : MemOk o m) (h : Inv c o m pos o.act) :
    pos.part = 1 →
    Good c (o.after ev) (step c m pos ev) := by
  intro hpart
  have hnil : m.loaded = [] → MemOk (o.after ev) m := fun h x => absurd h x
  cases pos <;> try (simp [At.part] at hpart; done)
  all_goals clear hpart
  case keyRead p e =>
    obtain ⟨ha, hk, hl, hq⟩ := h
    have hq' := quiet_after (ev := ev) hq ha
    exact good_orStop (hnil hl) fun old _ => good_ite (fun _ => good_keyGet hl hk.after hq' _) fun _ =>
      good_ite (fun x => ⟨hnil hl, rfl, hk.after, hl, hq', x⟩) fun _ => ⟨hnil hl, hk.after, hl, hq', .inl rfl⟩
  case keyCheck p e old =>
    obtain ⟨ha, hk, hl, hq, hs⟩ := h
    have hq' := quiet_after (ev := ev) hq ha
    refine good_orStop (hnil hl) fun ok hf => good_ite (fun x => ⟨hnil hl, hk.after, hl, hq', .inr ⟨rfl, hs, ?_⟩⟩)
      fun _ => good_keyGet hl hk.after hq' _
    obtain rfl := toFlag_ok hf
    obtain rfl : ok = true := x.1
    exact head_mem ha
  case keyOld p e old =>
    obtain ⟨hk, hl, hq, ha⟩ := h
    have hq' : Quiet (o.after ev).cur := by
      rcases ha with ha | ⟨ha, -⟩ <;> exact quiet_after hq ha
    simp only [step]; split
    · have : slot (o.after (.bytes ‹_›)).hist = some e.key := by
        rcases ha with ha | ⟨ha, -⟩ <;> simp [ha, slot]
      exact good_haveKey (fun _ => this) ⟨hk.after, this⟩ hq'
    · have : slot (o.after (.flag true)).hist = some e.key := by
        rcases ha with ha | ⟨ha, -⟩ <;> simp [ha, slot]
      exact good_haveKey (fun _ => this) ⟨hk.after, this⟩ hq'
    · exact good_keyGet hl hk.after hq' _
  case keyGet p e old =>
    obtain ⟨ha, hk, hl, hq⟩ := h
    exact good_orStop (hnil hl) fun _ _ => ⟨hnil hl, rfl, hk.after, hl, quiet_after hq ha⟩
  case keyNew p e old pk =>
    obtain ⟨ha, hk, hl, hq⟩ := h
    have hq' := quiet_after (ev := ev) hq ha
    refine good_orStop (hnil hl) fun s hs => ?_
    obtain rfl := toBytes_ok hs
    have : slot (o.after (.bytes s)).hist = some e.key := by simp [ha, slot]
    exact good_ite (fun _ => ⟨fun _ => this, rfl, ⟨hk.after, this⟩, hq', pk, head_mem ha⟩)
      fun _ => ⟨fun _ => this, ⟨_, _, rfl⟩, ⟨hk.after, this⟩, hq'⟩
  case keySeal =>
    obtain ⟨ha, hk, hq, -⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    exact good_orStop hm' fun _ _ => ⟨hm', ⟨_, _, rfl⟩, held_after hk ha, quiet_after hq ha⟩
  case keySwap =>
    obtain ⟨⟨_, _, ha⟩, hk, hq⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    exact good_orStop hm' fun _ _ => good_haveKey hm' (held_after hk ha) (quiet_after hq ha)
  case beginRead p e n =>
    obtain ⟨ha, hk, h2, hq⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    have hn : p.now = o.now := hk.1.1.2.1
    refine good_orStop hm' fun ⟨old, t⟩ ht => good_ite (fun _ => good_stop hm' _) fun x =>
      ⟨hm', held_after hk ha, h2, quiet_after hq ha, old, t, toTimes_ok ht, ?_, ?_⟩
    · simpa [hn] using x
    · simp [hn]
  case beginSwap p e n =>
    obtain ⟨hk, h2, hq, old, t, h3, h4, ha⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    refine good_orStop hm' fun ok hf => good_ite
      (fun x => ⟨hm', rfl, held_after hk ha, h2, quiet_after hq ha, old, t, h3, h4, ?_⟩) fun _ =>
      good_retry ⟨hm', rfl, held_after hk ha, h2, quiet_after hq ha⟩ (good_stop hm' _)
    obtain rfl := toFlag_ok hf
    subst x
    exact head_mem ha

theorem blinds_after {a} (ha : o.act = a) : blinds (o.after ev).cur = blinds o.cur + if a.isBlind then 1 else 0 := by
  subst ha; simp only [blinds, after_cur, List.filter_cons]; split <;> simp

theorem fins_after {a} (ha : o.act = a) : fins (o.after ev).cur = fins o.cur + if a.isFinalize then 1 else 0 := by
  subst ha; simp only [fins, after_cur, List.filter_cons]; split <;> simp

theorem step_session {pos} (hm : MemOk o m) (h : Inv c o m pos o.act) :
    pos.part = 2 →
    Good c (o.after ev) (step c m pos ev) := by
  intro hpart
  cases pos <;> try (simp [At.part] at hpart; done)
  all_goals clear hpart
  case nonces p e =>
    obtain ⟨ha, hk, h2, hq, hc⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    have hq' := quiet_after (ev := ev) hq ha
    cases ev
    case nonces ns =>
      exact good_ite (fun x => ⟨hm', rfl, held_after hk ha, h2, hq'.1, hq'.noFail, hc.after, ⟨head_mem ha, x⟩,
        hq'.blinds, by simp, fun _ _ _ hx => absurd rfl (hq'.2 _ hx)⟩) fun _ => good_refund hm' hq'.noFail _ ⟨h2, nofun⟩
    all_goals exact good_refund hm' hq'.noFail _ ⟨h2, nofun⟩
  case blind p e ns reqs =>
    obtain ⟨ha, hk, h2, hu, hf, hc, hd, hb, hlt, hall⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    refine good_orStop hm' fun b hb' => ?_
    have hf' : NoFail c (o.after ev) := hf.after (by rw [ha]; exact fun x => x b hb')
    have hu' : Unsent (o.after ev).cur := fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · simp [ha, Action.isPost, Action.isFinalize]
      · exact hu x hx
    have hn : blinds (o.after ev).cur = (reqs ++ [request c p e b]).length := by
      rw [blinds_after ha, hb]; simp [Action.isBlind]
    refine good_ite (fun x => ⟨hm', rfl, held_after hk ha, h2, hu', hf', hc.after, ⟨.tail _ hd.1, hd.2⟩, hn,
      lt_max_of_lt_right x, fun xs tag ev' hx => ?_⟩) fun x => ⟨hm', ⟨_, _, rfl⟩, hk.1.after, h2, hu', hf', ?_⟩
    · rcases List.mem_cons.1 hx with hx | hx
      · rw [ha] at hx; cases hx
        exact ⟨rfl, fun y hy => ⟨(inputs_mem hy).2.2, (inputs_mem hy).2.1⟩⟩
      · exact hall _ _ _ hx
    · rw [hn]; simp at x ⊢; omega
  case post p e ns =>
    obtain ⟨⟨b, l, ha⟩, hk, h2, hu, hf, hb⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    have hf' := nofail_after (ev := ev) hf ha
    exact good_orRefund hm' hf' h2 fun parts hr => ⟨hm', ⟨_, rfl⟩, hk.after, h2, hf',
      by rw [blinds_after ha, hb]; rfl, by rw [fins_after ha, hu.fins]; rfl, .inl rfl, _, _, _, _, _, head_mem ha, hr⟩
  case finalize p e ns as parts i =>
    obtain ⟨⟨r, ha⟩, hk, h2, hf, hb, hi, -, u, f, b, l, ev', hx, hr⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    cases ev
    case outputs out =>
      refine good_ite (fun _ => good_stop hm' _) fun hl => ?_
      have hf' : NoFail c (o.after (.outputs out)) := hf.after (by rw [ha]; exact fun x => hl (x out rfl))
      exact good_ite (fun x => ⟨hm', ⟨_, rfl⟩, hk.after, h2, hf', by rw [blinds_after ha, hb]; rfl,
        by rw [fins_after ha, hi]; rfl, .inr x, _, _, _, _, _, .tail _ hx, hr⟩)
        fun _ => ⟨hm', rfl, ⟨e, hk.after, fun _ q => (show p.till = till c _ from let ⟨_, _, _, _, t, _⟩ := hk.1; t.1) ▸ signed_mem q⟩, ⟨h2, _, .tail _ hx, rfl⟩, hf'⟩
    all_goals exact good_stop hm' _
  case addRead p got =>
    obtain ⟨ha, hs, h2, hf⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    have hf' := nofail_after (ev := ev) hf ha
    exact good_orRefund hm' hf' h2.1 fun _ _ => ⟨hm', ⟨_, _, rfl⟩, hs.after, h2.after, hf'⟩
  case addSwap p got =>
    obtain ⟨⟨_, _, ha⟩, hs, h2, hf⟩ := h
    have hm' := mem_after (ev := ev) hm ha
    have hf' := nofail_after (ev := ev) hf ha
    exact good_orRefund hm' hf' h2.1 fun ok _ => good_refund hm' hf' _ ⟨h2.1, by split <;> nofun⟩

theorem Obj.Reach.good (h : o.Reach c) : Good c o (o.mem, o.pos, o.act) := by
  induction h with
  | init => exact good_count (fun x => absurd rfl x) (fun ⟨_, h, _⟩ => nomatch h) _
  | @move o mv _ ih =>
    cases mv with
    | begin op field origin now =>
      refine good_start (o := o.move c (.begin op field origin now)) (fun x => ?_) rfl
      have hk : o.act.isKey = false := by
        by_contra hk; exact x (ih.2.key_loaded (by simpa using hk))
      exact (slot_skip hk _ _).trans (ih.1 x)
    | got ev =>
      change Good c (o.after ev) (step c o.mem o.pos ev)
      obtain ⟨h1, h2⟩ := ih
      dsimp only at h1 h2
      generalize o.pos = pos at h2
      cases pos <;> first
        | exact step_dir h1 h2 rfl
        | exact step_key h1 h2 rfl
        | exact step_session h1 h2 rfl

end Sylvanite.Tok.Client
