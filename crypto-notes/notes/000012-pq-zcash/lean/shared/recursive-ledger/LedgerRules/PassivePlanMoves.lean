import LedgerRules.PlanUpdatePost
import LedgerRules.BuiltSlotDials
import LedgerRules.PassiveNamedPlans
import LedgerRules.PassiveSimShowMoves
/-! Post for the moves that change a plan: the common part. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.QuadFileSlot
open LedgerRules.BuiltQuadSlot
variable [Dm]
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role} {g : CoreLeakView.Dial} {E : Env Term}
  {w v : World (cD lt P two Kc)} {s u : CoreLeakView.S} {τ : List Nat}
theorem ref_ok (hP : P.Ok) (yes : ∀ r x, w.plan? r = some x → PlanM E s r x) (no : ∀ r, w.plan? r = none → (s.t.plan r).no ≠ 0)
    (got : s.t.got.length = w.got.length) (ok : SOk s) (more : SimN E w s) (i) : (CoreLeakView.ref s i).2 = (noteAt w i).isSome := by
  cases i with
  | got k => by_cases l : k < w.got.length <;> simp [CoreLeakView.ref, Tab.ref, noteAt, got, l]
  | out k j =>
    cases e : w.plan? k with
    | none => simp [CoreLeakView.ref, noteAt, e, no k e]
    | some x =>
      have N := more.plan k x e; obtain ⟨t, d, o, f⟩ := N.frm; have n := (yes k x e).st.1
      rw [show (noteAt w (.out k j)).isSome = (sl (ax s k) ((ax s k).ins + j)).isSome from
        ((congrArg _ (out_at hP e f.f j)).trans Option.isSome_map).trans (by rw [N.len.1]; exact (f.fold _).symm), Bool.eq_iff_iff]
      refine ⟨fun c => by obtain ⟨_, _, _, z, _⟩ := (ref_outO ok).1 (Prod.ext rfl c); simp only [z, Option.isSome_some], fun c => ?_⟩
      obtain ⟨i, z⟩ := Option.isSome_iff_exists.1 c
      exact congrArg (·.2) ((ref_outO ok).2 ⟨n, i, _, z, List.getElem?_eq_getElem (List.mem_range.1 ((ok.plan k n).slot.1.1 ▸
        List.mem_filterMap.2 ⟨_, List.mem_of_getElem? (Option.join_eq_some_iff.1 z), rfl⟩)), rfl⟩)
  | chg k f =>
    cases e : w.plan? k with
    | none => simp [CoreLeakView.ref, noteAt, e, no k e]
    | some x =>
      obtain ⟨t, d, _, fr, _⟩ := (more.plan k x e).frm; have M := (yes k x e).st
      have : ((cD lt P two Kc).made x.plan f).2.head?.isSome = true := by
        show ((x.plan.q.chg (symOps lt) P).toList.map (ChainCircuits.atFee · f)).head?.isSome = true; rw [(from_acts hP fr).2.2]; rfl
      simp only [CoreLeakView.ref, noteAt, e, M.1, M.2.2.1, Option.bind_some]; cases x.closed; rfl; exact this.symm
theorem key_mono (p : w.hkeys <+: v.hkeys) {n k} (a : KeyM E w n k) : KeyM E v n k := ⟨a.1, fun e => by
  obtain ⟨l, z⟩ := p; have := a.2 e; rw [← z, List.idxOf_append, if_pos this.1]; exact ⟨List.mem_append_left _ this.1, this.2⟩⟩
theorem Lk.mono {r t d o} {x y : PlanRec (cD lt P two Kc)} (L : Lk s r x t d o) (f : PlanLayout.From y t d o) (a : ordK u r = ordK s r) (b : ax u r = ax s r) : Lk u r y t d o :=
  ⟨f, by rw [a, b]; exact L.ord, b ▸ L.fold⟩
theorem PlanO.mono {r x y} (N : PlanO E w s r x) (nm : ∀ n m, NM w s n m → NM v u n m) (p : w.hkeys <+: v.hkeys) (sd : ∀ y ∈ s.seeds, y ∈ u.seeds)
    (f : ∃ t d o, Lk u r y t d o) (a : (u.t.plan r).q.acts = (s.t.plan r).q.acts ∧ ((u.t.plan r).q.chg = (s.t.plan r).q.chg ∧ (u.t.plan r).q.cap = (s.t.plan r).q.cap) ∧ ax u r = ax s r)
    (q : y.req = x.req) (x1 : y.plan.dr.x1 = x.plan.dr.x1 := by rfl) : PlanO E v u r y :=
  ⟨f, by rw [a.2.2, q]; exact N.len, by rw [a.1, q]; exact fun i b c d e => nm _ _ (N.ins i b c d e), by
    rw [a.1, a.2.2, q]; exact fun i b j c d k e => let ⟨x, y, z⟩ := N.outs i b j c d k e; ⟨x, key_mono p y, z.imp (fun ⟨k, a, b⟩ => ⟨k, a, sd _ b⟩) id⟩,
    by rw [a.2.1.1, q]; exact key_mono p N.chg, by rw [x1, N.x1, x1K, x1K, a.2.2], by rw [a.2.1.2, q]; exact N.cap⟩
theorem post_upd {m e d k y z ex} (h : Pre g w s accts roles τ m v) (q : Quiet w v e d) (eu : u = CoreLeakView.lowerEv g s e) (ek : EvK s e)
    (hv : ∀ r, v.plan? r = if r = k then y else w.plan? r) (hs : ∀ r, r ≠ k → u.t.plan r = s.t.plan r ∧ ax u r = ax s r) (ln : u.t.plans.length = v.plans.length)
    (hk : w.hkeys <+: v.hkeys ∧ v.hkeys.Nodup ∧ ∀ x ∈ v.hkeys, acctOf (cD lt P two Kc) (symEnv accts roles lt) x = none)
    (sd : (∀ y ∈ s.seeds, y ∈ u.seeds) ∧ (SOk u → ∀ y ∈ u.seeds, y ∈ s.seeds ∨ ∃ (r i : Nat) (x : _) (o : _), v.plan? r = some x ∧ CoreLeakView.ref u (.out r i) = (y.1, true) ∧
      x.req.outs[i]? = some o ∧ 0 < y.2 ∧ o.2.2 = .coin (3 * (y.2 - 1) + 2) 0))
    (old : ∀ x, w.plan? k = some x → ∃ b, y = some b ∧ b.outs = x.outs ∧ b.p = x.p ∧ b.req = x.req ∧
      (x.closed = true → b.closed = true ∧ b.plan = x.plan ∧ (x.txid.isSome → b.txid.isSome)))
    (non : y = none → (u.t.plan k).no ≠ 0)
    (new : ∀ b G, y = some b → Inv (symEnv accts roles lt) v G → (∀ n m, NM w s n m → NM v u n m) →
      PlanM (symEnv accts roles lt) u k b ∧ PlanO (symEnv accts roles lt) v u k b)
    (fr : u.t.out = z :: s.t.out ∧ (u.t.packs = s.t.packs ∧ u.anc = s.anc ∧ u.t.nodes = s.t.nodes ∧ u.t.inbox = s.t.inbox) ∧ u.ex = ex :: s.ex ∧ u.t.bad = s.t.bad)
    (sh : Show (symEnv accts roles lt) g v u τ z ex d) : Post (symEnv accts roles lt) g w s τ v := by
  have p := h.sim.p; obtain ⟨ok, le⟩ := PassiveNames.step_ok h.d.mx p.ok ek; rw [← eu] at ok le
  obtain ⟨_, rv⟩ := reach_step h.reach h.step
  have gu : u.t.got = s.t.got := eu ▸ low_got fun _ _ _ z => by subst z; exact ek
  have up : ∀ r x, w.plan? r = some x → ∃ b, v.plan? r = some b ∧ b.outs = x.outs ∧ b.p = x.p ∧ b.req = x.req ∧
      (x.closed = true → b.closed = true ∧ b.plan = x.plan ∧ (x.txid.isSome → b.txid.isSome)) := fun r x e => by
    rw [hv]; split
    · rename_i c; exact old x (c ▸ e)
    · exact ⟨x, e, rfl, rfl, rfl, fun c => ⟨c, rfl, id⟩⟩
  have nm : ∀ n m, NM w s n m → NM v u n m := fun n m ⟨i, a, b⟩ => ⟨i, ref_mono p.ok le (gu ▸ List.prefix_refl _) a, by
    cases i with
    | got j => exact (congrArg (·[j]?) q.2.2.2.1).trans b
    | out r j => obtain ⟨x, e, b⟩ := Option.bind_eq_some_iff.1 b; obtain ⟨c, f, o, _⟩ := up r x e; exact Option.bind_eq_some_iff.2 ⟨c, f, o ▸ b⟩
    | chg r j =>
      obtain ⟨x, e, b⟩ := Option.bind_eq_some_iff.1 b; obtain ⟨c, f, _, _, _, o⟩ := up r x e
      split at b <;> try cases b
      exact Option.bind_eq_some_iff.2 ⟨c, f, by rw [if_pos (o ‹_›).1, (o ‹_›).2.1]; exact b⟩⟩
  have x : Ext w s τ v u τ := ⟨nm, fun r a c => by
    obtain ⟨b, f, _, o1, o2, o⟩ := up r a c.1; have M := (p.yes r a c.1).st
    exact ⟨b, ⟨f, (o c.2).1⟩, (o c.2).2.1, o1, o2, (o c.2).2.2, ((le r (no_lt M.1)).2.2.2.2.2 M.1 (M.2.2.1.trans c.2)).2⟩,
    fun i n e => ⟨q.2.2.1.2.2.2.1 ▸ e, by simp only [CoreLeakView.ht, Tab.node, fr.2.1.2.2.1]⟩, fun _ _ => id⟩
  have both : ∀ r a, v.plan? r = some a → PlanM (symEnv accts roles lt) u r a ∧ PlanO (symEnv accts roles lt) v u r a := fun r a e => by
    rw [hv] at e; split at e <;> rename_i c
    · exact c ▸ new a _ e (run_inv rv) nm
    · have M := p.yes r a e; have N := p.more.plan r a e; obtain ⟨b1, b2⟩ := hs r c
      exact ⟨⟨b1 ▸ M.st, M.sg, M.id, by rw [b1, show u.aux.getD r default = _ from b2]; exact M.hd⟩,
        N.mono nm hk.1 sd.1 (let ⟨_, _, _, L⟩ := N.frm; ⟨_, _, _, L.mono L.f (by simp only [ordK, b1]) b2⟩) (by rw [b1]; exact ⟨rfl, ⟨rfl, rfl⟩, b2⟩) rfl⟩
  have no : ∀ r, v.plan? r = none → (u.t.plan r).no ≠ 0 := fun r e => by
    rw [hv] at e; split at e <;> rename_i c
    · exact c ▸ non e
    · exact (hs r c).1 ▸ p.no r e
  have more : SimN (symEnv accts roles lt) v u := ⟨fun r a e => (both r a e).2, hk.2, fun y m => (sd.2 ok y m).elim (fun m => by
    obtain ⟨r, i, a, o, e, b, c⟩ := p.more.seeds y m; obtain ⟨a', f, _, _, z, _⟩ := up r a e
    exact ⟨r, i, a', o, f, ref_mono p.ok le (gu ▸ List.prefix_refl _) b, z ▸ c⟩) id⟩
  have gt := p.got.mono q.2.2.2.1 gu (pre_apart h q.2.2.2.1)
  unfold Post; rw [run_cons q.1, ← h.eq, ← eu]
  exact ⟨τ, z, ex, d, ⟨⟨ln, ok.len.trans ln⟩, fun r a e => (both r a e).1, no, ref_ok h.d.ok (fun r a e => (both r a e).1) no (all2_len gt.m) ok more, gt,
    fr.2.2.2.trans (p.bad.trans q.2.2.2.2.symm), ok, more⟩, simK_frame h.sim.k x q.2.2.1 ⟨by simp [fr.1], fr.2.1⟩, x, fr.1, fr.2.2.1, q.2.1, sh, fun n => absurd (congrArg _ q.2.2.1.2.2.1) n⟩
/-- a delivery -/
theorem simP_deliver (hP : P.Ok) (p : SimP E w s) (a : v.plans = w.plans ∧ v.hkeys = w.hkeys ∧ w.got <+: v.got ∧ v.nodes = w.nodes)
    (b : u.t.plans = s.t.plans ∧ u.aux = s.aux ∧ u.seeds = s.seeds ∧ u.t.credits = s.t.credits ∧ s.t.got <+: u.t.got ∧ u.t.nodes = s.t.nodes)
    (o : s.t.out.length ≤ u.t.out.length) (bad : u.t.bad = v.bad) (gn : GotN u) (gm : GotM E v u) : SimP E v u ∧ Ext w s τ v u τ := by
  obtain ⟨a1, a2, ⟨_, a3⟩, a4⟩ := a; obtain ⟨b1, b2, b3, b4, b5, b6⟩ := b; have le := le_of_eq b1 b2
  have e1 : u.t.plan = s.t.plan := by funext k; simp only [Tab.plan, b1]
  have e2 : v.plan? = w.plan? := by funext k; simp only [World.plan?, a1]
  have e3 : ax u = ax s := by funext k; simp only [ax, b2]
  have ok := ok_got p.ok le (by rw [b1, b2, p.ok.len]) ⟨b5, gn⟩ (fun x m => by have := p.ok.src x (b1 ▸ m); omega) (by rw [e1, e3]; exact p.ok.plan) fun y m => .inl (b4 ▸ m)
  have nm : ∀ n m, NM w s n m → NM v u n m := fun n m ⟨i, c, d⟩ => ⟨i, ref_mono p.ok le b5 c, by
    cases i <;> simp only [noteAt, e2] at d ⊢ <;> try exact d
    rw [← a3, List.getElem?_append_left (List.getElem?_eq_some_iff.1 d).1]; exact d⟩
  have yes : ∀ r x, v.plan? r = some x → PlanM E u r x := fun r x e => let M := p.yes r x (e2 ▸ e); ⟨e1 ▸ M.st, M.sg, M.id, by rw [e1, b2]; exact M.hd⟩
  have no : ∀ r, v.plan? r = none → (u.t.plan r).no ≠ 0 := by rw [e1, e2]; exact p.no
  have more : SimN E v u := ⟨fun r x e => let N := p.more.plan r x (e2 ▸ e); N.mono nm (a2 ▸ List.prefix_refl _) (fun _ => b3 ▸ id)
      (let ⟨_, _, _, L⟩ := N.frm; ⟨_, _, _, L.mono L.f (by simp only [ordK, e1]) (by rw [e3])⟩) (by rw [e1, e3]; exact ⟨rfl, ⟨rfl, rfl⟩, rfl⟩) rfl,
    a2 ▸ p.more.hk, fun y m => let ⟨r, i, x, z, c, d, e⟩ := p.more.seeds y (b3 ▸ m); ⟨r, i, x, z, e2 ▸ c, ref_mono p.ok le b5 d, e⟩⟩
  exact ⟨⟨by rw [b1, b2, a1]; exact p.len, yes, no, ref_ok hP yes no (all2_len gm.m) ok more, gm, bad, ok, more⟩, nm,
    fun r x c => ⟨x, ⟨e2 ▸ c.1, c.2⟩, rfl, rfl, rfl, id, by rw [e1]⟩, fun i n e => ⟨a4 ▸ e, by simp only [CoreLeakView.ht, Tab.node, b6]⟩, fun _ _ => id⟩
theorem set_get {r y} (e : v.plans = w.plans.set r y) (l : r < w.plans.length) (k) : v.plan? k = if k = r then y else w.plan? k := by
  simp only [World.plan?, e, List.getElem?_set]; by_cases c : k = r
  · simp [c, l]
  · simp [c, Ne.symm c]
theorem post_press {r to_} (h : Pre g w s accts roles τ (.press r to_) v) : Post (symEnv accts roles lt) g w s τ v := by
  have p := h.sim.p; obtain ⟨l, hk, c⟩ := inv_press h.step; have l' : r < s.t.plans.length := p.len.1 ▸ l
  have hk' : w.hkeys <+: v.hkeys ∧ v.hkeys.Nodup ∧ ∀ x ∈ v.hkeys, acctOf (cD lt P two Kc) (symEnv accts roles lt) x = none := by
    rw [hk]; exact ⟨List.prefix_refl _, p.more.hk⟩
  have pl : ∀ {u : CoreLeakView.S}, u.t.plans = s.t.plans.set r { s.t.plan r with signed := (s.t.plan r).closed.toNat } → ∀ k, u.t.plan k =
      if k = r then { s.t.plan r with signed := (s.t.plan r).closed.toNat } else s.t.plan k := fun e k => by rw [plan_set r k _ e]; simp [l', eq_comm]
  rcases c with ⟨c, q, e⟩ | ⟨x, c, q | ⟨m, ss, q, e⟩⟩
  · have n : why [((s.t.plan r).closed, 1)] [(s.t.plan r).no] ≠ 0 := fun z => by obtain ⟨x, k⟩ := (cl_iff p r).1 z; rw [cl_filter.2 k] at c; cases c
    refine post_upd (k := r) (y := w.plan? r) h q (if_neg n).symm trivial (fun k => by simp only [World.plan?, e]; split <;> simp [*])
      (fun k z => ⟨(pl rfl k).trans (if_neg z), rfl⟩) (by rw [e, ← p.len.1]; exact List.length_set) hk' ⟨fun _ => id, fun _ _ => .inl⟩
      (fun x z => ⟨x, z, rfl, rfl, rfl, fun c => ⟨c, rfl, id⟩⟩) (fun z => by rw [pl rfl, if_pos rfl]; exact p.no r z) (fun b G z i nm => ?_)
      ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ (.no2 to_)
    have M := p.yes r b z; have N := p.more.plan r b z
    have o : b.closed = false := Bool.eq_false_iff.2 fun o => by rw [cl_filter.2 ⟨z, o⟩] at c; cases c
    have t : b.txid = none := by have := M.sg; cases y : b.txid; rfl; simp [y, o] at this
    exact ⟨⟨by rw [pl rfl, if_pos rfl]; exact ⟨M.st.1, M.st.2.1, M.st.2.2.1, by simp [M.st.2.2.1, o, t], M.st.2.2.2.2⟩, M.sg, M.id, by rw [pl rfl, if_pos rfl]; exact M.hd⟩,
      N.mono nm hk'.1 (fun _ => id) (let ⟨_, _, _, L⟩ := N.frm; ⟨_, _, _, L.mono L.f (by unfold ordK; rw [pl rfl, if_pos rfl]) rfl⟩) (by rw [pl rfl, if_pos rfl]; exact ⟨rfl, ⟨rfl, rfl⟩, rfl⟩) rfl⟩
  · have n := (cl_iff p r).2 ⟨x, cl_filter.1 c⟩
    have := agree_last q h.ob.2 rfl (k := some (why [((s.t.plan r).closed, 1)] [(s.t.plan r).no] == 0)) (r := s.ok) (by rw [← h.eq]; exact congrArg CoreLeakView.S.ok (if_pos n))
    simp [n] at this
  · have c := cl_filter.1 c; have n := (cl_iff p r).2 ⟨x, c⟩; have M := p.yes r x c.1; have N := p.more.plan r x c.1
    have gv := set_get e l
    refine post_upd (k := r) h q (if_pos n).symm trivial gv (fun k z => ⟨(pl rfl k).trans (if_neg z), rfl⟩)
      (by rw [e, List.length_set, ← p.len.1]; exact List.length_set) hk' ⟨fun _ => id, fun _ _ => .inl⟩
      (fun a z => by cases c.1.symm.trans z; exact ⟨_, rfl, rfl, rfl, rfl, fun c => ⟨c, rfl, fun _ => rfl⟩⟩) nofun (fun b G z i nm => ?_)
      ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ ?_
    · have pi := plan_id h.d.ok i ((gv r).trans ((if_pos rfl).trans z)); cases z; obtain ⟨t, d, o, f⟩ := N.frm
      exact ⟨⟨by rw [pl rfl, if_pos rfl]; exact ⟨M.st.1, M.st.2.1, M.st.2.2.1, by simp [M.st.2.2.1, c.2], M.st.2.2.2.2⟩, pi.2, pi.1, by rw [pl rfl, if_pos rfl]; exact M.hd⟩,
        N.mono nm hk'.1 (fun _ => id) ⟨t, d, o, f.mono (f.f.congr ⟨rfl, rfl, rfl, rfl, rfl⟩) (by unfold ordK; rw [pl rfl, if_pos rfl]) rfl⟩
          (by rw [pl rfl, if_pos rfl]; exact ⟨rfl, ⟨rfl, rfl⟩, rfl⟩) rfl⟩
    · generalize hu : CoreLeakView.put _ _ _ _ = u
      have : (u.t.plan r).q = (s.t.plan r).q := by rw [pl (by rw [← hu]; rfl), if_pos rfl]
      rw [← this]; exact .press (x := { x with txid := some m, sigs := ss }) to_ ⟨(gv r).trans (if_pos rfl), c.2⟩
end LedgerRules.Priv.DeliverySim.QuadFileSlot
