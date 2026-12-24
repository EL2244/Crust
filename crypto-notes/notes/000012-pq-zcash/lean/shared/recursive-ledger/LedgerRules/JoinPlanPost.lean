import LedgerRules.PlanUpdatePost
/-! Post for join and plan. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role} {g : CoreLeakView.Dial}
  {w v : World (cD lt P two Kc)} {s : CoreLeakView.S} {τ : List Nat}
theorem from_len {x : PlanRec (cD lt P two Kc)} {t d o} (f : PlanLayout.From x t d o) : d.acts.length = x.req.ins.length + x.req.outs.length := by
  obtain ⟨_, a, _⟩ := f.run.D.acts; rw [a, List.length_append, List.length_map, List.length_map, List.length_zipIdx, List.length_zipIdx]; rfl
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
theorem dedup_self {α} [BEq α] [LawfulBEq α] : ∀ {l : List α}, l.Nodup → l.eraseDups = l
  | [], _ => rfl
  | a :: l, h => by
    have h := List.nodup_cons.1 h
    rw [List.eraseDups_cons, List.filter_eq_self.2 fun b m => by simpa using fun e : b = a => h.1 (e ▸ m), dedup_self h.2]
theorem pasv_head {x y : List Ev} {a b c d e f i j k l m n t o} (h : x = .plan a b c d e f i j k l m n t o :: y) (p : pasv x = true) : t = 0 := by
  subst h; have := List.all_eq_true.1 p _ List.mem_cons_self; exact beq_iff_eq.1 this
theorem kept_eq {α β : Type} (fold : Nat → Bool) (F : β → Bool) (f : α → Int) (g : β → Int) : ∀ (l : List α) (m : List β) (k : Nat), l.length = m.length →
    (∀ (i : Nat) a b, l[i]? = some a → m[i]? = some b → fold (k + i) = F b ∧ f a = g b) → ((l.zipIdx k).filter (!fold ·.2)).map (f ·.1) = (m.filter (!F ·)).map g
  | [], [], _, _, _ => rfl
  | a :: l, b :: m, k, e, p => by
    have z := p 0 a b rfl rfl
    have := kept_eq fold F f g l m (k + 1) (Nat.succ.inj e) fun i x y u v => by rw [Nat.add_right_comm]; exact p (i + 1) x y u v
    rw [List.zipIdx_cons, List.filter_cons, List.filter_cons, show fold k = _ from z.1]; split <;> simp only [List.map_cons, this, z.2]
theorem cast_sum {α : Type} (f : α → Nat) : ∀ l : List α, (((l.map f).sum : Nat) : Int) = (l.map fun x => (f x : Int)).sum
  | [] => rfl | a :: l => by simp only [List.map_cons, List.sum_cons, ← cast_sum f l]; omega
theorem tot_eq (hP : P.Ok) (p : SimP (symEnv accts roles lt) w s) {is : List (Acct × NRef)} {ins : List (Acct × Note Term)} (pub) (c : ins.length = is.length)
    (ni : ∀ (j : Nat) z x, is[j]? = some z → ins[j]? = some x → NM w s (CoreLeakView.ref s z.2).1 x.2) : totK s is pub = sumV (ins.map (·.2)) - pub := by
  refine congrArg (· - pub) ((cast_sum _ _).trans (congrArg List.sum (List.ext_getElem (by simp [c]) fun j a b => ?_)))
  have z := ni j _ _ (List.getElem?_eq_getElem (by simpa using a)) (List.getElem?_eq_getElem (by simpa using b))
  have := (sc_v p.ok (ref_sc p.ok z.choose_spec.1)).1
  simp only [List.getElem_map, ← (nm_kn hP p z).1, LeakWd.kn, uu, UInt64.toNat_ofNat', Nat.mod_eq_of_lt this]
theorem post_plan {a d tip q tape} (h : Pre g w s accts roles τ (.plan a d tip q tape) v) : Post (symEnv accts roles lt) g w s τ v := by
  have p := h.sim.p; obtain ⟨outs, chg, y, qt, hk, e, o1, o2, c⟩ := inv_plan h.step
  obtain rfl : tape = 0 := pasv_head qt.1 h.pas.1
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
#print axioms post_plan
#print axioms post_join
#print axioms post_press
end LedgerRules.Priv.DeliverySim
