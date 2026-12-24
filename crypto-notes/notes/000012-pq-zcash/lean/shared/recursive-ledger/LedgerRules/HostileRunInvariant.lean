import LedgerRules.HostileBlocks
/-! The simulation proof with hostile objects: plan, join, press, and the invariant. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim.PostAnswers
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {E : Env Term} {g : CoreLeakView.Dial}
  {w v : World (cD lt P two Kc)} {s s' u : CoreLeakView.S} {τ τ' : List Nat} {accts : List Acct} {roles : List LedgerRules.Role}
theorem post_upd {m e d k y z ex} (h : Pre g w s accts roles τ m v) (q : Quiet w v e d) (eu : u = CoreLeakView.lowerEv g s e) (ek : EvK s e)
    (hv : ∀ r, v.plan? r = if r = k then y else w.plan? r) (hs : ∀ r, r ≠ k → u.t.plan r = s.t.plan r ∧ ax u r = ax s r) (ln : u.t.plans.length = v.plans.length)
    (hk : w.hkeys <+: v.hkeys ∧ v.hkeys.Nodup ∧ ∀ x ∈ v.hkeys, acctOf (cD lt P two Kc) (symEnv accts roles lt) x = none)
    (sd : (∀ y ∈ s.seeds, y ∈ u.seeds) ∧ (SOk u → ∀ y ∈ u.seeds, y ∈ s.seeds ∨ ∃ (r i : Nat) (x : _) (o : _), v.plan? r = some x ∧ CoreLeakView.ref u (.out r i) = (y.1, true) ∧
      x.req.outs[i]? = some o ∧ 0 < y.2 ∧ o.2.2 = .coin (3 * (y.2 - 1) + 2) 0))
    (carryOver : ∀ x, w.plan? k = some x → ∃ b, y = some b ∧ b.outs = x.outs ∧ b.p = x.p ∧ b.req = x.req ∧
      (x.closed = true → b.closed = true ∧ b.plan = x.plan ∧ (x.txid.isSome → b.txid.isSome)))
    (non : y = none → (u.t.plan k).no ≠ 0)
    (new : ∀ b G, y = some b → Inv (symEnv accts roles lt) v G → (∀ n m, NM w s n m → NM v u n m) →
      PlanM (symEnv accts roles lt) u k b ∧ PlanO (symEnv accts roles lt) v u k b)
    (fr : u.t.out = z :: s.t.out ∧ (u.t.packs = s.t.packs ∧ u.anc = s.anc ∧ u.t.nodes = s.t.nodes ∧ u.t.inbox = s.t.inbox) ∧ u.ex = ex :: s.ex ∧ u.t.bad = s.t.bad)
    (sh : DeliverySim.Show (symEnv accts roles lt) g v u τ z ex d) : Post (symEnv accts roles lt) g w s τ v := by
  have p := h.sim.p; obtain ⟨ok, le⟩ := PassiveNames.step_ok h.d.mx p.ok ek; rw [← eu] at ok le
  obtain ⟨_, rv⟩ := reach_step h.reach h.step
  have gu : u.t.got = s.t.got := eu ▸ low_got fun _ _ _ z => by subst z; exact ek
  have up : ∀ r x, w.plan? r = some x → ∃ b, v.plan? r = some b ∧ b.outs = x.outs ∧ b.p = x.p ∧ b.req = x.req ∧
      (x.closed = true → b.closed = true ∧ b.plan = x.plan ∧ (x.txid.isSome → b.txid.isSome)) := fun r x e => by
    rw [hv]; split
    · rename_i c; exact carryOver x (c ▸ e)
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
    fr.2.2.2.trans (p.bad.trans q.2.2.2.2.symm), ok, more⟩, simK_frame h.sim.k x q.1 q.2.2.1 ⟨by simp [fr.1], fr.2.1⟩, x, fr.1, fr.2.2.1, q.2.1, .carryOver sh, fun n => absurd (congrArg _ q.2.2.1.2.2.1) n⟩
theorem post_press {r to} (h : Pre g w s accts roles τ (.press r to) v) : Post (symEnv accts roles lt) g w s τ v := by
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
      ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ (.no2 to)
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
      rw [← this]; exact .press (x := { x with txid := some m, sigs := ss }) to ⟨(gv r).trans (if_pos rfl), c.2⟩
theorem post_join {r hon hos ord} (h : Pre g w s accts roles τ (.join r hon hos ord) v) : Post (symEnv accts roles lt) g w s τ v := by
  have p := h.sim.p; obtain ⟨_, rw_⟩ := h.reach
  obtain ⟨y, o, q, hk, e, l, op, c⟩ := inv_join (run_inv rw_) rfl h.step; have l' : r < s.t.plans.length := p.len.1 ▸ l
  have ag : ((s.t.plan r).no == 0) = y.isSome := Option.some.inj (agree_last q.1 h.ob.2 rfl (r := s.ok) (by rw [← h.eq]; rfl))
  have hk' : w.hkeys <+: v.hkeys ∧ v.hkeys.Nodup ∧ ∀ x ∈ v.hkeys, acctOf (cD lt P two Kc) (symEnv accts roles lt) x = none := by
    rw [hk]; exact ⟨List.prefix_refl _, p.more.hk⟩
  have fz : ∀ z, y = some z → ∃ x t d, w.plan? r = some x ∧ PlanLayout.From z t d o ∧ z.p = x.p ∧ z.req = x.req ∧ z.outs = x.outs ∧ z.closed = true ∧ (z.txid = x.txid ∧ z.plan.dr.x1 = x.plan.dr.x1) ∧
      o.Perm (List.range (ax s r).slot.length) ∧ ∀ i : Nat, (sl (ax s r) i).isSome = (d.acts[i]?.join).isSome := fun z a => by
    obtain ⟨x, _, b, j, c1, c2, c3, c4, c5⟩ := c z a; have N := p.more.plan r x b; obtain ⟨t, d, _, f, _, fo⟩ := N.frm
    have c3 : z.outs = x.outs := c3.trans ((List.map_congr_left fun o _ => by cases o <;> rfl).trans (List.map_id _))
    have k := from_join h.d.ok f (op x b) j ⟨c1, c2, c3, c4⟩
    exact ⟨x, t, d, b, k, c1, c2, c3, c4, ⟨c5, (from_x1 k).trans (from_x1 f).symm⟩, by rw [N.len.2, ← from_len f]; exact k.run.pm, fo⟩
  have sm : (s.t.plan r).no = 0 → ∃ z, y = some z := fun n => Option.isSome_iff_exists.1 (by rw [← ag, n]; rfl)
  generalize hu : CoreLeakView.lowerEv g s (.join r hon hos.length o y.isSome) = u
  have pl : ∀ k, u.t.plan k = if k = r then { s.t.plan r with q := { (s.t.plan r).q with ord := o.filterMap fun i => (((s.aux.getD r default).slot)[i]?).join }, closed := true }
      else s.t.plan k := fun k => by rw [plan_set (s := s) r k _ (by rw [← hu]; rfl)]; simp [l', eq_comm]
  have ea : u.aux = s.aux := by rw [← hu]; rfl
  have es : u.seeds = s.seeds := by rw [← hu]; rfl
  refine post_upd (k := r) h q hu.symm (fun n => ?_) (set_get e l) (fun k z => ⟨(pl k).trans (if_neg z), by simp only [ax, ea]⟩)
    (by rw [e, List.length_set, ← p.len.1, ← hu]; exact List.length_set) hk' ⟨fun _ => es ▸ id, fun _ _ m => .inl (es ▸ m)⟩ (fun x a => ?_)
    (fun z => by rw [pl, if_pos rfl]; intro n; obtain ⟨_, k⟩ := sm n; rw [z] at k; cases k) (fun b G z i nm => ?_)
    (by rw [← hu]; exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩) .hid
  · obtain ⟨z, a⟩ := sm n; obtain ⟨x, _, _, b, _, _, _, _, _, _, k, _⟩ := fz z a; exact ⟨(p.yes r x b).st.2.2.1.trans (op x b), k⟩
  · obtain ⟨z, b⟩ := sm (p.yes r x a).st.1; obtain ⟨_, _, _, a', _, c1, c2, c3, _⟩ := fz z b; cases a.symm.trans a'
    exact ⟨z, b, c3, c1, c2, by simp [op x a]⟩
  · obtain ⟨x, t, d, a, f, c1, c2, _, c4, ⟨c5, c6⟩, _, fo⟩ := fz b z; have M := p.yes r x a
    have pi := plan_id h.d.ok i ((set_get e l r).trans ((if_pos rfl).trans z)); obtain ⟨m1, m2, m3, m4, m5, m6, m7, _, m9⟩ := M.hd
    exact ⟨⟨by rw [pl, if_pos rfl, c1, c4, c5]; exact ⟨M.st.1, M.st.2.1, rfl, M.st.2.2.2⟩, by have := pi.2; revert this; cases b.txid <;> exact id, pi.1, by
        rw [pl, if_pos rfl, ea, f.run.dr.2.2.2, f.run.D.coin, c1, c2]; exact ⟨m1, m2, m3, m4, m5, m6, m7, rfl, m9⟩⟩,
      (p.more.plan r x a).mono nm hk'.1 (fun _ => es ▸ id) ⟨t, d, o, f, by unfold ordK ax; rw [pl, if_pos rfl, ea]; rfl, by unfold ax; rw [ea]; exact fo⟩
        (by rw [pl, if_pos rfl]; exact ⟨rfl, ⟨rfl, rfl⟩, by simp only [ax, ea]⟩) c2 c6⟩
theorem post_plan {a d tip q tape} (h : Pre g w s accts roles τ (.plan a d tip q tape) v) : Post (symEnv accts roles lt) g w s τ v := by
  have p := h.sim.p; obtain ⟨outs, chg, y, qt, hk, e, o1, o2, c⟩ := inv_plan h.step
  obtain rfl : tape = 0 := by simpa [actD, actE] using act_headD h.eq qt.1 h.pas.1
  generalize ho : (outs.zip q.outs).map _ = eo at qt; generalize hh : (outs.map Prod.fst ++ [chg]).map _ = hl at qt
  have l1 : eo.length = outs.length := by rw [← ho]; simp [o1]
  have ge : ∀ (i : Nat) b, outs[i]? = some b → ∃ z, q.outs[i]? = some z ∧ eo[i]? = some (acctOf (cD lt P two Kc) (symEnv accts roles lt) b.1, z.2) := fun i b z => by
    have l := List.getElem?_eq_getElem (o1 ▸ (List.getElem?_eq_some_iff.1 z).1)
    exact ⟨_, l, by rw [← ho, List.getElem?_map, List.getElem?_zip_eq_some.2 (show outs[i]? = some (b, _).1 ∧ q.outs[i]? = some (b, _).2 from ⟨z, l⟩)]; rfl⟩
  have km : ∀ (i : Nat) k, (outs.map Prod.fst ++ [chg])[i]? = some k → ∀ b c kd,
      KeyM (symEnv accts roles lt) v (mkNote (acctOf (cD lt P two Kc) (symEnv accts roles lt) k) b c c kd (hl.getD i 0)) k := fun i k z b c kd => ⟨rfl, fun n => by
    have n : acctOf (cD lt P two Kc) (symEnv accts roles lt) k = none := n
    exact ⟨by rw [hk, List.mem_eraseDups]; exact List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_of_getElem? z, by simp [n]⟩), by
      show hl.getD i 0 = _; rw [← hh, List.getD_eq_getElem?_getD, List.getElem?_map, z]; simp [n]⟩⟩
  have ki : ∀ (i : Nat) b, outs[i]? = some b → (outs.map Prod.fst ++ [chg])[i]? = some b.1 := fun i b k => by
    rw [List.getElem?_append_left (by simpa using (List.getElem?_eq_some_iff.1 k).1)]; simp [k]
  have kl : (outs.map Prod.fst ++ [chg])[eo.length]? = some chg := by simp [l1]
  have tc : ∀ (i : Nat) b, outs[i]? = some b → toChg eo (acctOf (cD lt P two Kc) (symEnv accts roles lt) chg) hl i = (b.1 == chg) := fun i b k => by
    obtain ⟨_, _, z⟩ := ge i b k
    rw [Bool.eq_iff_iff]; simp only [toChg, z, Option.any_some, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    refine ⟨fun c => ?_, fun c => ⟨by rw [c], by rw [← hh]; simp only [List.getD_eq_getElem?_getD, List.getElem?_map, ki i b k, kl, c]⟩⟩
    have := key_pk (s := s) h.d.ok (km i _ (ki i b k) 0 0 0); rw [c.1, c.2] at this; exact this.symm.trans (key_pk h.d.ok (km _ _ kl 0 0 0))
  have pn := plan_newO (g := g) p.ok w.plans.length a tip q.ins eo q.pub q.cap (acctOf (cD lt P two Kc) (symEnv accts roles lt) chg) q.memo q.len q.ext hl y.isSome
  extract_lets u0 k0 fold at pn; obtain ⟨pq, src, no, eu, es, _, eq, ln, cq, f⟩ := pn; simp only [u0, k0] at eu es eq
  have ag : (no == 0) = y.isSome := Option.some.inj (agree_last qt.1 h.ob.2 rfl (r := s.ok) (by rw [← h.eq, eu]; rfl))
  generalize hu : CoreLeakView.lowerEv g s _ = u at eu es
  rw [p.len.1] at es eq
  have pa := plan_app (u := u) p.ok (by rw [eu]; rfl) (by rw [eu]; rfl); rw [p.len.1] at pa
  obtain ⟨n1, n2⟩ := Prod.mk.inj ((pa _).trans (if_pos rfl))
  have gv : ∀ r, v.plan? r = if r = w.plans.length then y else w.plan? r := fun r => by
    simp only [World.plan?, e, List.getElem?_append]; rcases Nat.lt_trichotomy r w.plans.length with l | l | l
    · simp [l, Nat.ne_of_lt l]
    · simp [l]
    · simp [Nat.ne_of_gt l, Nat.not_lt.2 (Nat.le_of_lt l), List.getElem?_cons, Nat.sub_ne_zero_of_lt l]
  have ag' : ∀ i j : Nat, (slotK fold q.ins.length eo.length)[i]?.join = some j →
      pq.acts[j]? = ((optK s fold q.ins eo hl)[i]?.join).map fun z => ⟨2 * w.plans.length, j, z.1, z.2⟩ := fun i j z => by
    rw [eq, ← optK_at z]; simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Nat.zero_add]; rfl
  have ao : ∀ (i j : Nat) z, eo[i]? = some z → (slotK fold q.ins.length eo.length)[q.ins.length + i]?.join = some j → fold i = false ∧
      pq.acts[j]? = some ⟨2 * w.plans.length, j, false, outN w.plans.length hl (z, i)⟩ := fun i j z k t => by
    have := (slotK_get fold q.ins.length eo.length (q.ins.length + i)).1; rw [t] at this
    have fo : fold i = false := by have := of_decide_eq_true this.symm; rw [Nat.add_sub_cancel_left] at this; exact (this.resolve_left (by omega)).2
    exact ⟨fo, by rw [ag' _ _ t, optK_get, if_neg (by omega), Nat.add_sub_cancel_left, k, p.len.1]; simp [fo]⟩
  refine post_upd (k := w.plans.length) h qt hu.symm rfl gv (fun k z => Prod.mk.inj ((pa k).trans (if_neg z)))
    (by rw [eu, e]; simp [CoreLeakView.put, addPlan, Tab.emit, p.len.1]) ⟨?_, hk ▸ nodup_erase _, fun x m => ?_⟩ ⟨fun _ m => es ▸ List.mem_append_left _ m, fun ok z m => ?_⟩
    (fun x z => by simp [World.plan?] at z) (fun z => by rw [n1]; intro n; rw [z, show no = 0 from n] at ag; cases ag) (fun b G z i nm => ?_)
    (by rw [eu]; exact ⟨rfl, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩) .hid
  · rw [hk, List.eraseDups_append, dedup_self p.more.hk.1]; exact List.prefix_append _ _
  · rw [hk, List.mem_eraseDups] at m; exact (List.mem_append.1 m).elim (p.more.hk.2 x) fun m => by simpa using (List.mem_filter.1 m).2
  · rw [es] at m; refine (List.mem_append.1 m).imp id fun m => ?_
    obtain ⟨m, t⟩ := List.mem_filter.1 m; obtain ⟨⟨o, i⟩, k, rfl⟩ := List.mem_map.1 m; obtain ⟨k', fo⟩ := List.mem_filter.1 k
    have k : eo[i]? = some o := List.mem_zipIdx_iff_getElem?.1 k'
    obtain ⟨j, sj⟩ := Option.isSome_iff_exists.1 ((slotK_get fold q.ins.length eo.length (q.ins.length + i)).1.trans (decide_eq_true (.inr (by
      rw [Nat.add_sub_cancel_left]; exact ⟨(List.getElem?_eq_some_iff.1 k).1, by simpa using fo⟩))))
    simp only [Bool.and_eq_true, decide_eq_true_eq] at t
    obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.1 (by rw [← ag, t.1]; rfl : y.isSome = true); obtain ⟨_, _, _, ins, rq, _⟩ := c x rfl
    obtain ⟨oo, b⟩ : ∃ oo, outs[i]? = some oo := ⟨_, List.getElem?_eq_getElem (l1 ▸ (List.getElem?_eq_some_iff.1 k).1)⟩
    obtain ⟨z, z1, z2⟩ := ge i _ b; cases k.symm.trans z2
    exact ⟨_, i, x, _, (gv _).trans (if_pos rfl), (ref_outO ok).2 (by rw [n1, n2]; exact ⟨t.1, j, _, sj, (ao i j _ k sj).2, rfl⟩), by rw [rq]; exact b, t.2, by
      rw [o2 i _ _ z1 b, if_neg (Nat.ne_of_gt t.2)]; rfl⟩
  · subst z; have n : no = 0 := beq_iff_eq.1 ag; obtain ⟨⟨c1, c0⟩, c2, c3, ins, rq, c4, c5⟩ := c b rfl; obtain ⟨f1, f2, _⟩ := f n
    have vb := (gv _).trans (if_pos rfl); have pi := plan_id h.d.ok i vb; obtain ⟨b0, _, _, dd, od, fr⟩ := plan_from h.d.ok i vb
    obtain ⟨bi, mb, _, po⟩ := i.plan _ _ vb; have co := (i.born bi mb).coin; rw [← po.same.1, ← po.same.2.2.1] at co
    have D := (from_O h.d.ok fr).1; have l2 : (slotK fold q.ins.length eo.length).length = b.req.ins.length + b.req.outs.length := by rw [rq, ← c4, l1]; simp [slotK]
    have ni : ∀ (j : Nat) z x, q.ins[j]? = some z → ins[j]? = some x → NM w s (CoreLeakView.ref s z.2).1 x.2 := fun j z x k t =>
      ⟨z.2, Prod.ext rfl (Bool.and_eq_true _ _ ▸ f1 _ (List.mem_of_getElem? k) :).1, c5 j _ _ k t⟩
    have tt := tot_eq h.d.ok p q.pub c4 ni
    have fe : ∀ (i : Nat) x, outs[i]? = some x → fold i = foldR P b.req x.1 := fun i x k => by
      have al : (List.range eo.length).all (toChg eo (acctOf (cD lt P two Kc) (symEnv accts roles lt) chg) hl) = outs.all (·.1 == chg) := by
        rw [Bool.eq_iff_iff]; simp only [List.all_eq_true, List.mem_range, l1]
        exact ⟨fun z y m => let ⟨j, t⟩ := List.getElem?_of_mem m; tc j y t ▸ z j (List.getElem?_eq_some_iff.1 t).1,
          fun z j l => (tc j _ (List.getElem?_eq_getElem l)).trans (z _ (List.getElem_mem l))⟩
      have em : q.ins.isEmpty = ins.isEmpty := by rw [Bool.eq_iff_iff, List.isEmpty_iff_length_eq_zero, List.isEmpty_iff_length_eq_zero, c4]
      simp only [fold, tc i x k, al, tt, em, h.d.dial.1, ← h.d.lay.1, rq]; rfl
    refine ⟨⟨by rw [n1, c1, c2, c3]; exact ⟨n, rfl, rfl, by simp, rfl⟩, by have := pi.2; revert this; cases b.txid <;> exact id, pi.1, ?_⟩, ⟨tick b0, dd, od, fr, ?_, fun j => ?_⟩, by rw [n2]; exact ⟨by rw [rq]; exact c4.symm, l2⟩,
      fun j x z k t => ?_, fun j x i z k sj t => ?_, ?_, ?_, ?_⟩
    · rw [n1, show u.aux.getD _ default = _ from n2, fr.run.dr.2.2.2, fr.run.D.coin]
      refine ⟨by rw [eq], by rw [eq], by rw [eq, rq], by rw [rq]; exact f2, by rw [eq, rq], by rw [rq], ?_, rfl, co.resolve_left nofun⟩
      rw [rq, eq]; dsimp only; split
      · rename_i z; rw [z]; rfl
      · rfl
    · unfold ordK; rw [n1, n2, (fr.opn c2).1, from_len fr, ← l2]; exact ((sl_range ⟨_, _, _, _, _⟩).trans ((slotK_fm ..).trans (congrArg _ ln.symm))).symm
    · rw [n2]; refine (slotK_get ..).1.trans ?_; have c4 : b.req.ins.length = q.ins.length := by rw [rq]; exact c4
      by_cases l : j < q.ins.length
      · rw [D.inp (List.getElem?_eq_getElem (c4 ▸ l))]; simp [l]
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt l)
        rw [show dd.acts[q.ins.length + j]?.join = _ from c4 ▸ D.out j, show b.req.outs = outs by rw [rq], Nat.add_sub_cancel_left, l1]
        by_cases m : j < outs.length
        · rw [fe j _ (List.getElem?_eq_getElem m), List.getElem?_eq_getElem m, Option.bind_some]; cases foldR P b.req outs[j].1 <;> simp [m]
        · simp [m]
    · rw [rq] at k; have l := c4 ▸ (List.getElem?_eq_some_iff.1 k).1
      rw [n1, ag' j j ((slotK_get ..).2 l), optK_get, if_pos l, List.getElem?_eq_getElem l] at t; cases t
      exact nm _ _ (ni j _ _ (List.getElem?_eq_getElem l) k)
    · rw [rq] at k sj; obtain ⟨o, z1, z2⟩ := ge j x k; rw [n2, show ins.length = _ from c4] at sj; obtain ⟨fo, ao⟩ := ao j i _ z2 sj; rw [n1, ao] at t; cases t
      refine ⟨by rw [o2 j _ _ z1 k]; rfl, km j _ (ki j x k) .., ?_⟩
      rw [o2 j _ _ z1 k]; dsimp only; split
      · exact .inr ⟨_, _, rfl⟩
      · refine .inl ⟨o.2.2 - 1, rfl, es ▸ List.mem_append_right _ (List.mem_filter.2 ⟨List.mem_map.2 ⟨(_, j), List.mem_filter.2 ⟨List.mem_zipIdx_iff_getElem?.2 z2, by simp [fo]⟩, ?_⟩, by simp [n]⟩)⟩
        rw [show o.2.2 - 1 + 1 = o.2.2 by omega]
    · rw [n1, rq, eq, l1]; exact km _ _ (by simp) ..
    · obtain ⟨nd, z1, z2⟩ := born_x1 i vb c2; rw [c0, qt.2.2.1.2.2.2.1] at z1; obtain ⟨y1, y2, _⟩ := h.sim.k.node _ _ z1
      rw [z2, x1K, n2, CoreLeakView.ht, y1, y2.len.2.2, h.d.dial.2.2.2.1, show b.req.ext = q.ext by rw [rq]]; simp only [uu, UInt64.ofNat_toNat, Nat.add_sub_cancel, ← UInt64.toNat_inj, bne_iff_ne]; rfl
    · have w0 := D.w.2.2.1
      have : totK s q.ins q.pub - ((eo.zipIdx.filter (!fold ·.2)).map fun y => (y.1.2.1 : Int)).sum = wR P b.req := by
        rw [tt, kept_eq fold (foldR P b.req ·.1) (fun o => (o.2.1 : Int)) (fun x => (x.2.1 : Int)) eo outs 0 l1 fun i o x k t => by
          obtain ⟨z, z1, z2⟩ := ge i x t; cases k.symm.trans z2; exact ⟨by rw [Nat.zero_add]; exact fe i x t, by rw [o2 i _ _ z1 t]⟩]
        unfold wR; generalize foldR P b.req = F; rw [rq]
      rw [n1]; show (pq.cap : Int) = _; omega
theorem actd_back {x y : List Ev} (l : x <:+ y) (p : actd g y = true) : actd g x = true := by
  obtain ⟨z, rfl⟩ := l; induction z with | nil => exact p | cons e r ih => exact ih (Bool.and_eq_true_iff.1 p).2
theorem gi_of {ms} (r : run E (World.start _) ms = some w) (p : actd g w.ev = true) : GI E w (CoreLeakView.run g w.ev.reverse) :=
  gi_run r fun a n tip l k => (Bool.and_eq_true_iff.1 (actd_back k p)).1
theorem all2_at {R : α → β → Prop} {l m} (h : All2 R l m) : ∀ (i : Nat) a b, l[i]? = some a → m[i]? = some b → R a b := by
  induction h with
  | nil => nofun
  | cons p _ ih => intro i a b x y; cases i with | zero => cases x; cases y; exact p | succ i => exact ih i a b x y
theorem GI.out (h : GI E w s) (ap : Apart w) : GotN s ∧ GotM E w s := by
  have two : ∀ {y z : INote × Nt} {m n : Note Term}, (∃ u, w.names[y.1.id]? = some u ∧ u.nid = m.cm (symOps lt) ∧ u.note = some m) →
      (∃ u, w.names[z.1.id]? = some u ∧ u.nid = n.cm (symOps lt) ∧ u.note = some n) → (y.1.id = z.1.id ↔ m = n) := fun ⟨u, a, b, _⟩ ⟨u', a', b', _⟩ =>
    ⟨fun e => by rw [e, a'] at a; cases a; exact cm_inj (b.symm.trans b'), fun e => (List.getElem?_inj (by simpa using (List.getElem?_eq_some_iff.1 a).1) h.nd).1 (by
      rw [List.getElem?_map, List.getElem?_map, a, a']; exact congrArg some (b.trans (e ▸ b'.symm)))⟩
  refine ⟨fun y my => ?_, all2_imp h.at_ fun y m ⟨_, ⟨a, p, q⟩, _⟩ => by rw [q]; exact ⟨p, by simp [ownN, mkNote, uu]⟩, fun i j y m z n a b c d => ?_, ap⟩
  · obtain ⟨m, _, p, ⟨a, p1, p2⟩, _⟩ := all2_l h.at_ y my
    refine ⟨⟨a, _, _, _, p2, by omega, m.v.toNat_lt⟩, fun z mz => ?_⟩
    obtain ⟨n, _, q, ⟨b, q1, q2⟩, _⟩ := all2_l h.at_ z mz
    have k : y.1.id = z.1.id → y.2 = z.2 := fun e => by cases (two p q).1 e; cases p1.symm.trans q1; rw [p2, q2, e]
    refine ⟨⟨fun e => k ?_, congrArg _⟩, fun e => ?_⟩
    · rw [p2, q2] at e; simp only [ownN] at e; omega
    · have : y.2 = z.2 := k (by rw [p2, q2] at e; simp only [ownN, mkNote] at e; omega)
      exact ⟨congrArg _ this, fun _ => this⟩
  · obtain ⟨p, ⟨_, _, p2⟩, _⟩ := all2_at h.at_ i y m a b; obtain ⟨q, ⟨_, _, q2⟩, _⟩ := all2_at h.at_ j z n c d
    rw [p2, q2]; simp only [ownN, mkNote, Prod.mk.injEq]
    exact ⟨fun e => by cases (two p q).1 (by omega); exact ⟨rfl, rfl, rfl⟩, fun e => by rw [(two p q).2 (h.one m (List.mem_of_getElem? b) n (List.mem_of_getElem? d) e)]⟩
theorem post_deliver {a n tip} (h : Pre g w s accts roles τ (.deliver a n tip) v) : Post (symEnv accts roles lt) g w s τ v := by
  obtain ⟨_, rv⟩ := reach_step h.reach h.step; have gi := (gi_of rv h.pas.1).out h.more.1; have K := h.sim.k
  obtain ⟨_, _, st⟩ := bind_some h.step; unchg st w; cases st
  unfold Post; rw [run_cons (w := w) rfl, ← h.eq] at gi ⊢
  obtain ⟨sp, x⟩ := (fun a b c d => simP_deliver (τ := τ) h.d.ok h.sim.p a b c d gi.1 gi.2) ⟨rfl, rfl, List.prefix_append .., rfl⟩
    ⟨rfl, rfl, rfl, rfl, List.prefix_append .., rfl⟩ (Nat.le_succ _) h.sim.p.bad
  have ln := all2_len h.sim.p.got.m
  suffices nm : NM _ _ _ n from ⟨τ, _, .nil, _, sp, ⟨⟨congrArg (· + 1) K.t.1, K.t.2⟩, ⟨K.tau.1, K.tau.2.1, fun t m => Nat.lt_succ_of_lt (K.tau.2.2 t m)⟩, K.len,
    fun u m => let ⟨z, q, r⟩ := K.off u m; ⟨z, ⟨q.1.imp fun _ => .tail _, q.2⟩, r⟩, fun u z e o => let k := K.yes u z e o; ⟨k.1, k.2.1.mono x, k.2.2⟩, K.no,
    fun i z e => let k := K.node i z e; ⟨k.1, k.2.1.mono x, k.2.2⟩,
    let ⟨l, p, q⟩ := K.box; BG.app ⟨l, all2_imp p fun _ _ z => ⟨z.1, x.nm _ _ z.2⟩, q⟩ ⟨_, .cons ⟨rfl, nm⟩ .nil, .refl _⟩⟩,
    x, rfl, rfl, rfl, .carryOver (.note nm), fun k => absurd rfl k⟩
  exact ⟨.got w.got.length, ref_got.2 ⟨_, (get_snoc ..).trans (if_pos ln.symm), rfl⟩, (get_snoc ..).trans (if_pos rfl)⟩
theorem post_all {m} (h : Pre g w s accts roles τ m v) : Post (symEnv accts roles lt) g w s τ v := by
  have pa := h.pas.1; have st := h.step
  cases m with
  | plan => exact post_plan h
  | join => exact post_join h
  | press => exact post_press h
  | prove => exact post_prove h
  | job => exact post_job h
  | send => exact post_send h
  | agg => exact post_agg h
  | ask => exact post_ask h
  | serve => exact post_serve h
  | mine => exact post_mine h
  | credit => exact post_credit h
  | reveal => exact post_reveal h
  | nop => exact post_nop h
  | part => cases st
  | pressX => exact post_pressX h
  | answer => exact post_answer h
  | forge => exact post_forge h
  | offer => exact post_offer h
  | deliver => exact post_deliver h
theorem sim_start : Sim E g (World.start (cD lt P two Kc)) {} [] :=
  let h := DeliverySim.sim_start (E := E) (g := g) (lt := lt) (P := P) (two := two) (Kc := Kc)
  ⟨h.p, ⟨⟨rfl, fun u => ⟨fun _ => rfl, fun _ => nofun⟩⟩, h.k.tau, h.k.len, nofun, nofun, h.k.no, h.k.node, h.k.box⟩, rfl, .nil⟩
theorem act_back {x y : List Ev} (l : x <:+ y) (p : actv g y = true) : actv g x = true := by
  obtain ⟨z, rfl⟩ := l; induction z with | nil => exact p | cons e r ih => exact ih (Bool.and_eq_true_iff.1 p).2
theorem act_tape : ∀ {x : List Ev}, actv g x = true → ∀ e ∈ x, e.tape = 0
  | e :: l, p, f, m => by
    have q := Bool.and_eq_true_iff.1 p; rcases List.mem_cons.1 m with rfl | m
    · cases f <;> first | rfl | simpa [actE, Ev.tape] using q.1
    · exact act_tape q.2 f m
theorem back (l : Le w v) (p : actv g v.ev = true ∧ fair .any v = true) : actv g w.ev = true ∧ fair .any w = true := by
  refine ⟨act_back l.ev p.1, ?_⟩; have p := p.2
  simp only [fair, fair0, Bool.and_eq_true, List.all_eq_true] at p ⊢
  exact ⟨⟨fun e m => p.1.1 e (l.ev.subset m), rfl⟩, fun n m => p.2 n (l.nodes.subset m)⟩
theorem gr_le (l : Le w v) : Gr w v := ⟨l.ev.subset, fun u k e => by
  rw [pack?_iff] at e ⊢; obtain ⟨z, q⟩ := l.packs; rw [← q, List.getElem?_append_left (List.getElem?_eq_some_iff.1 e).1]; exact e⟩
theorem actd_tape : ∀ {x : List Ev}, actd g x = true → ∀ e ∈ x, e.tape = 0
  | e :: l, p, f, m => by
    have q := Bool.and_eq_true_iff.1 p; rcases List.mem_cons.1 m with rfl | m
    · cases f <;> first | rfl | simpa [actD, actE, Ev.tape] using q.1
    · exact actd_tape q.2 f m
theorem backD (l : Le w v) (p : actd g v.ev = true ∧ fair .any v = true) : actd g w.ev = true ∧ fair .any w = true := by
  refine ⟨actd_back l.ev p.1, ?_⟩; have p := p.2
  simp only [fair, fair0, Bool.and_eq_true, List.all_eq_true] at p ⊢
  exact ⟨⟨fun e m => p.1.1 e (l.ev.subset m), rfl⟩, fun n m => p.2 n (l.nodes.subset m)⟩
theorem sim_indD (d : DialOk g P) {I : List (Move (cD lt P two Kc)) → World (cD lt P two Kc) → Prop} (i0 : I [] (World.start _))
    (is : ∀ a u τ m v, I a u → run (symEnv accts roles lt) (World.start _) a = some u → Sim (symEnv accts roles lt) g u (CoreLeakView.run g u.ev.reverse) τ →
      Uq (symEnv accts roles lt) u (CoreLeakView.run g u.ev.reverse) → step (symEnv accts roles lt) u m = some v → actd g v.ev = true ∧ fair .any v = true → Le v w →
      (∃ b, ms = a ++ m :: b) → (Obey g u (CoreLeakView.run g u.ev.reverse) v (CoreLeakView.run g v.ev.reverse) m ∧ CoreLeakView.agrees g v.ev.reverse = true) ∧ More u (CoreLeakView.run g u.ev.reverse) v m ∧ I (a ++ [m]) v)
    (r : run (symEnv accts roles lt) (World.start _) ms = some w) (p : actd g w.ev = true ∧ fair .any w = true) : FolD accts roles g w := by
  have : ∀ b a u, ms = a ++ b → run (symEnv accts roles lt) (World.start _) a = some u → run (symEnv accts roles lt) u b = some w → I a u →
      FolD accts roles g u → FolD accts roles g w := fun b => by
    induction b with
    | nil => intro a u _ _ e _ o; cases e; exact o
    | cons m b ih =>
      intro a u e ra rb i o; obtain ⟨v, st, rb⟩ := LedgerRules.run_cons rb; have sm := o.sim
      have rv : run (symEnv accts roles lt) (World.start _) (a ++ [m]) = some v := by
        unfold run at ra ⊢; rw [List.foldlM_append, ra]; simpa using st
      have le := (run_ok (run_inv rv) rb).1.le; have pv := backD le p
      have uq := uqU sm.p d ⟨a, ra⟩ (actd_tape o.pas); have k := is a u _ m v i ra sm uq st pv le ⟨b, e⟩
      have po := post_all ⟨d, ⟨a, ra⟩, rfl, sm, uq, st, pv, k.1, k.2.1⟩; have sv := sim_of_post sm (gr_le (LedgerRules.step_ok (run_inv ra) st).le) po
      obtain ⟨z, ev⟩ : ∃ z, v.ev = z :: u.ev ∧ v.t = u.t + 1 := by
        obtain ⟨_, _, _, _, _, _, _, o1, _⟩ := po; have l := congrArg List.length o1
        have t : v.t = u.t + 1 := by rw [sv.k.t.1, sm.k.t.1, l]; rfl
        rw [List.length_cons, out_len, out_len, List.length_reverse, List.length_reverse] at l
        obtain ⟨y, q⟩ := (LedgerRules.step_ok (run_inv ra) st).le.ev; rw [← q] at l ⊢
        rcases y with _ | ⟨z, _ | _⟩ <;> simp at l; exact ⟨z, rfl, t⟩; omega
      refine ih (a ++ [m]) v (by simp [e]) rv rb k.2.2 ⟨⟨_, rv⟩, pv.1, k.1.2, ?_, by rw [ev.2, ev.1, o.t]; rfl⟩
      have : tauOf g v.ev = if v.packs.length = u.packs.length then tauOf g u.ev else tauOf g u.ev ++ [u.t] := by
        rw [← sv.k.len.1, ← sm.k.len.1, o.t, ev.1]; rfl
      exact this ▸ sv
  exact this ms [] _ rfl rfl r i0 ⟨⟨[], rfl⟩, rfl, rfl, sim_start, rfl⟩
theorem act_nodlv : ∀ {x : List Ev}, actv g x = true → ∀ a b c, .deliver a b c ∉ x
  | e :: l, p, a, b, c, m => by
    have q := Bool.and_eq_true_iff.1 p; rcases List.mem_cons.1 m with rfl | m
    · cases q.1
    · exact act_nodlv q.2 a b c m
theorem act_nil (p : SimP E w s) (q : s = CoreLeakView.run g w.ev.reverse) (a : actv g w.ev = true) : w.got = [] ∧ s.t.got = [] :=
  got_nil0 p q fun _ _ _ m => act_nodlv a _ _ _ (List.mem_reverse.1 m)
theorem more_nil {m} (p : SimP E w s) (q : s = CoreLeakView.run g w.ev.reverse) (st : step E w m = some v) (a : actv g v.ev = true) : More w s v m := by
  rcases step_ng st with ⟨_, _, _, rfl⟩ | ⟨k, e, ev, _⟩
  · obtain ⟨_, _, st⟩ := bind_some st; cases st; exact absurd (.head _) (act_nodlv a _ _ _)
  · have n := act_nil p q (act_back (ev ▸ List.suffix_cons ..) a)
    exact ⟨fun _ u => absurd ((k.2.trans n.1) ▸ u) List.not_mem_nil, fun _ _ _ _ _ _ _ => by simp [CoreLeakView.ref, Tab.ref, Tab.credited, noteAt, n]⟩
theorem sim_ind (d : DialOk g P) {I : List (Move (cD lt P two Kc)) → World (cD lt P two Kc) → Prop} (i0 : I [] (World.start _))
    (is : ∀ a u τ m v, I a u → run (symEnv accts roles lt) (World.start _) a = some u → Sim (symEnv accts roles lt) g u (CoreLeakView.run g u.ev.reverse) τ →
      Uq (symEnv accts roles lt) u (CoreLeakView.run g u.ev.reverse) → step (symEnv accts roles lt) u m = some v → actv g v.ev = true ∧ fair .any v = true → Le v w →
      (∃ b, ms = a ++ m :: b) → (Obey g u (CoreLeakView.run g u.ev.reverse) v (CoreLeakView.run g v.ev.reverse) m ∧ CoreLeakView.agrees g v.ev.reverse = true) ∧ I (a ++ [m]) v)
    (r : run (symEnv accts roles lt) (World.start _) ms = some w) (p : actv g w.ev = true ∧ fair .any w = true) : Fol accts roles g w :=
  let k := sim_indD d i0 (fun a u τ m v i ra sm uq st _ le e => let pv := back le p; let k := is a u τ m v i ra sm uq st pv le e
    ⟨k.1, more_nil sm.p rfl st pv.1, k.2⟩) r ⟨actv_d g p.1, p.2⟩
  ⟨k.reach, p.1, k.agr, k.sim, k.t⟩
theorem sim_run (d : DialOk g P) {ms mde} (r : run (symEnv accts roles lt) (World.start _) ms = some w)
    (p : actv g w.ev = true) (f : fair mde w = true) (o : Obeys (symEnv accts roles lt) g ms) : Fol accts roles g w :=
  sim_ind (I := fun _ _ => True) d trivial (fun a u _ m v _ ra _ _ st _ _ ⟨b, e⟩ => ⟨o a m b u v e ra st, trivial⟩) r ⟨p, fair_any f⟩
def Mores (E : Env Term) (g : CoreLeakView.Dial) (ms : List (Move (cD lt P two Kc))) : Prop := ∀ a m b u v, ms = a ++ m :: b → run E (World.start _) a = some u →
  step E u m = some v → More u (CoreLeakView.run g u.ev.reverse) v m
theorem sim_runD (d : DialOk g P) {ms mde} (r : run (symEnv accts roles lt) (World.start _) ms = some w) (p : actd g w.ev = true) (f : fair mde w = true)
    (o : Obeys (symEnv accts roles lt) g ms) (k : Mores (symEnv accts roles lt) g ms) : FolD accts roles g w :=
  sim_indD (I := fun _ _ => True) d trivial (fun a u _ m v _ ra _ _ st _ _ ⟨b, e⟩ => ⟨o a m b u v e ra st, k a m b u v e ra st, trivial⟩) r ⟨p, fair_any f⟩
#print axioms sim_run
#print axioms sim_runD
end LedgerRules.Priv.DeliverySim.PostAnswers
