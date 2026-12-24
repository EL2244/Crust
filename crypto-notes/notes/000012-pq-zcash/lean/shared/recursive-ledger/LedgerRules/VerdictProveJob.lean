import LedgerRules.VerdictNames
/-! The moves prove and job. -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
  {g : CoreLeakView.Dial} {w v : World (cD lt P two Kc)} {s : CoreLeakView.S} {τ : List Nat} {G : Ghost (cD lt P two Kc)}
local notation "EE" => symEnv accts roles lt
local notation "oo" => symOps lt
local notation "HH" => hGap P two Kc

theorem lk_chunks {α} {C} : ∀ {k} {l ch : List α}, ch ∈ CoreLeakView.chunks C k l → ch.length ≤ C
  | 0, _, _, h => nomatch h
  | _ + 1, _, _, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact List.length_take_le ..
    · exact lk_chunks h
theorem sum_le_mul {α} {f : α → Nat} {q} (h : ∀ z, f z ≤ q) : ∀ l : List α, (l.map f).sum ≤ l.length * q
  | [] => Nat.zero_le _
  | a :: l => by have := h a; have := sum_le_mul h l; simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul]; omega
theorem mem_chunk {α} (hC : 0 < P.C) {all : List α} {a} (m : a ∈ all) : ∃ k < P.cells all.length, a ∈ chunk P all k := by
  have := flatten_chunks P ((List.range (P.cells all.length)).map (chunk P all)) all (by simpa using cells_ge hC _) fun k l e => by
    obtain ⟨_, e⟩ := List.getElem?_eq_some_iff.1 e; simpa using e.symm
  rw [← this] at m
  obtain ⟨_, ml, m⟩ := List.mem_flatten.1 m
  obtain ⟨k, mk, rfl⟩ := List.mem_map.1 ml
  exact ⟨k, List.mem_range.1 mk, m⟩
theorem run_wide {W} [DecidableEq W] {o : Ops W} {Hs vs st} (r : ChainCircuits.Run o P Hs vs st) : ∀ y ∈ vs, y.pairs.length ≤ 2 ^ P.dI := by
  induction r with
  | nil => nofun
  | snoc _ f _ ih => exact List.forall_mem_append.2 ⟨ih, List.forall_mem_singleton.2 (Nat.le_of_lt f.2.1)⟩
theorem bind_in {α β} {a : Option α} {f : α → Option β} {x y} (p : a = some x) (q : f x = some y) : (a >>= f) = some y := p ▸ q

namespace Cv
variable (c : Cv accts roles g w s τ G)
include c
/-- the block at depth d below the tip -/
theorem below {tip d a : Nat} {n} (t : w.nodes[tip]? = some n) (p : n.path[d]? = some a) : ∃ na, w.nodes[a]? = some na ∧
    na.chain = n.chain.drop d ∧ d ≤ n.chain.length ∧ (ar n).leaves.take (n.chain.length - d) = (ar na).leaves := by
  obtain ⟨ls, h⟩ := c.inv.node tip n t
  obtain ⟨na, k, e, _, l⟩ := h.down p
  refine ⟨na, k.at, e, l, ?_⟩
  rw [(c.node t).2.1.arch.2.2, (c.node k.at).2.1.arch.2.2, e]
  exact List.map_take.symm.trans (congrArg _ List.reverse_drop.symm)
theorem x_cap {tip : Nat} {n} (t : w.nodes[tip]? = some n) {j} (l : j ≤ n.chain.length) : P.x j ≤ (HH).cap := by
  have a : n.chain.length / P.E + 1 < min ((HH).cap + 1) _ := c.ep n (List.mem_of_getElem? t)
  have b : P.x j ≤ n.chain.length / P.E := Nat.div_le_div_right (by omega)
  omega
theorem x1_iff {r e} (he : e < 2 ^ 62) :
    uu e ≤ PassiveNames.x1K s P.win.toNat r ↔ (g.win = 0 ∨ (s.aux.getD r default).pub = true) ∨ e ≤ (s.aux.getD r default).xp + g.win := by
  have hx : (s.aux.getD r default).xp < 2 ^ 62 := by
    rw [List.getD_eq_getElem?_getD]
    cases e : s.aux[r]? with
    | none => exact Nat.two_pow_pos _
    | some a => exact c.xp a (List.mem_of_getElem? e)
  have hw := c.dl.win
  have m : (0 - 1 : U).toNat = 2 ^ 64 - 1 := by decide
  rw [← c.d.lay.2.1, PassiveNames.x1K, UInt64.le_iff_toNat_le]
  split <;> rename_i k <;> simp only [PassiveNames.ax] at k <;> simp only [k, true_or, false_or, iff_true, m, uu, PassiveNames.ax, UInt64.toNat_add, UInt64.toNat_ofNat'] <;> omega
/-- on a fair chain the reads always fit, so provable is zero exactly when the fee, x1 and spend checks pass -/
theorem provable_zero {r x fee tip} {a : Nat} {na} (h : w.plan? r = some x) (ta : w.nodes[a]? = some na) :
    CoreLeakView.provable g s r fee tip a = 0 ↔ fee ≤ x.req.cap ∧ uu (P.x na.chain.length) ≤ PassiveNames.x1K s P.win.toNat r ∧
      ∀ y ∈ wireQ (s.t.plan r).q, y.spend = true →
      CoreLeakView.spent s tip y.n = false ∧ s.t.born a y.n ≠ [] := by
  have one : ∀ b, g.reads b (g.x (CoreLeakView.ht s a)) ≤ Kc / P.C := fun b => by
    have := c.x_cap ta (Nat.le_refl _)
    rw [c.x_eq, (c.node ta).2.2.1, show ∀ e, g.reads b e = (reads two b e).length from fun e => by
      unfold CoreLeakView.Dial.reads reads; rw [c.dl.ep.2.2.2.1], length_reads]
    simp only [hGap] at this
    generalize Kc / P.C = q at *
    cases two <;> simp at this ⊢
    · omega
    · split <;> omega
  have cap : ∀ l : List AllowedLeakage.Act, ∀ ch ∈ CoreLeakView.chunks g.C l.length l, (ch.map fun z =>
      if z.spend then g.reads ((s.t.born a z.n).headD 0) (g.x (CoreLeakView.ht s a)) else 0).sum ≤ g.K := fun l ch m => by
    rw [c.dl.ep.2.2.2.2]
    exact Nat.le_trans (sum_le_mul (fun z => by split; exact one _; exact Nat.zero_le _) ch)
      (Nat.le_trans (Nat.mul_le_mul_right _ (c.d.dial.2.2.2.2.1 ▸ lk_chunks m)) (Nat.mul_div_le _ _))
  rw [c.x1_iff ((c.node ta).1.small c.d.ok (Nat.le_of_eq (c.sim.k.node a na ta).2.1.len.2.1.symm)).2, ← (c.node ta).2.2.1, ← c.x_eq]
  unfold CoreLeakView.provable
  simp only [why_zero, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Nat.reduceEqDiff, or_false,
    Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, (c.sim.p.yes r x h).hd.2.2.2.2.2.1,
    Bool.or_eq_true, List.forall_mem_map, List.mem_filter, and_imp, Bool.not_eq_true', bne_iff_ne]
  exact and_congr_right' ⟨fun k => ⟨k.2.1.2, fun y m q => ⟨k.1 y m q, k.2.1.1 y m q⟩⟩,
    fun k => ⟨fun y m q => (k.2 y m q).1, ⟨fun y m q => (k.2 y m q).2, k.1⟩, cap _⟩⟩

variable {r x fee} {tip d a : Nat} {n} (h : Cl w r x) (t : w.nodes[tip]? = some n) (p : n.path[d]? = some a)
include h t p
theorem proves (z : CoreLeakView.provable g s r fee tip a = 0) : ∃ k st,
    prove oo P HH (ar n) (nkOf oo EE x.p) x.plan [] fee (n.chain.length - d) = some (k, st) ∧ ∀ tab ss,
      sigOk EE w ss (x.plan.au, x.plan.q.msg oo P) = true →
      ∃ tb, runSteps EE w none ss tab st = some tb ∧ (restrict tb (k.facts oo P)).isSome = true := by
  have hP := c.d.ok
  obtain ⟨na, ta, ec, l, lv⟩ := c.below t p
  obtain ⟨hf, hx, z⟩ := (c.provable_zero h.1 ta).1 z
  obtain ⟨X, ck, all, f, b, im, _, _, x1⟩ := c.built h
  rw [ec, List.length_drop, ← x1] at hx
  have A := (c.node t).1
  have sp : ∀ y ∈ all, y.1.sp = true → ∃ u k, NM w s u y.1.nt ∧ u.key = some k ∧ y.key oo P x.plan.au = mkA lt P k y.1.nt ∧
      CoreLeakView.spent s tip u = false ∧ s.t.born a u ≠ [] := fun y m q => by
    obtain ⟨u, mu, e, nm, k⟩ := all2_r im y m
    rw [q] at e; rw [e] at k
    obtain ⟨k, k1, k2⟩ := k
    exact ⟨u.n, k, nm, k1, k2, z u mu e⟩
  have ln := (c.sim.k.node tip n t).2.1.len
  obtain ⟨an, e⟩ : ∃ an, (ar n).ancs[n.chain.length - d]? = some an := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have sm := (A.small hP (A.spec.anc.le e)).2
  obtain ⟨ws, hw, hR⟩ := A.wits (Au := box) (sig := []) (fee := fee) hP c.law b.ok e
    (fun y m q => by obtain ⟨u, _, nm, _, _, _, bn⟩ := sp y m q; rw [lv]; exact (c.born ta nm).1.1 bn)
    (fun y m q j lj => by obtain ⟨u, k, nm, k1, k2, sn, _⟩ := sp y m q; rw [k2]; exact (c.spent t nm k1).2 sn j (by omega))
    (fun k ex q => hGap_cap two (by rw [psOf_length, q]; have := chunk_le P all k; omega) (c.x_cap t (Nat.sub_le ..)))
    hx
    (b.fee.2.1 ▸ hf) (box_sig ..) (run_wide A.spec.run)
  have en := (A.spec.anc.opn _ an e).1
  rw [← en] at hR
  refine ⟨_, _, ?_, fun tab ss sg => let k := b.ok.version hP hw _ fee EE w tab an.n hR sg; ⟨_, k.1, k.2.1⟩⟩
  refine Option.bind_eq_some_iff.2 ⟨an, e, (proveWith_eq ..).trans (Option.map_eq_some_iff.2 ⟨ws, Option.filter_eq_some_iff.2 ⟨hw, ?_⟩, rfl⟩)⟩
  refine Bool.and_eq_true_iff.2 ⟨Bool.and_eq_true_iff.2 ⟨decide_eq_true ?_, b.ok.live hw fun y m q => ?_⟩,
    (vOk_iff _ _ _ box).2 fun k y m => (hR k y m).1⟩
  · exact Nat.lt_of_le_of_lt (b.fee.2.1 ▸ hf) (UInt64.toNat_lt_size _)
  · obtain ⟨u, k, nm, k1, k2, sn, _⟩ := sp y m q
    rw [k2]; simpa [sn] using (c.spent t nm k1).1
theorem of_prove {y} (e : prove oo P HH (ar n) (nkOf oo EE x.p) x.plan [] fee (n.chain.length - d) = some y) :
    CoreLeakView.provable g s r fee tip a = 0 := by
  have hP := c.d.ok
  obtain ⟨na, ta, ec, l, lv⟩ := c.below t p
  obtain ⟨X, ck, all, f, b, im, _, _, x1⟩ := c.built h
  obtain ⟨an, ws, ea, hw, ok, _⟩ := ChainCircuits.prove_inv (k := y.1) (st := y.2) _ _ _ e
  obtain ⟨lo, vo⟩ := Bool.and_eq_true_iff.1 ok
  obtain ⟨len, inv⟩ := b.ok.wits_inv hw
  refine (c.provable_zero h.1 ta).2 (and_assoc.1 ⟨?_, fun u mu q => ?_⟩)
  · have pos := (b.ok.cells_pos hP).1
    have m := List.getElem?_eq_getElem (show x.plan.q.cells.length - 1 < ws.length by omega)
    have r := (vOk_iff _ _ _ box).1 vo _ _ m
    obtain ⟨cl, pv, ex, rows, hc, hp, _, _, _, _, q⟩ := inv _ _ m
    rw [q] at r
    have vk := (Safe.V_ok hP.on (Bool.and_eq_true_iff.1 (LedgerRules.ite_some r).1).2).2
    have := UInt64.le_iff_toNat_le.1 vk.fee.1
    have la : x.plan.q.cells.length - 1 + 1 = x.plan.q.cells.length := by omega
    simp only [Body.vpub, Plan.body, b.ok.lenAs, witOf, (b.ok.cell _ cl pv hc hp).fee, la, beq_self_eq_true, ite_true,
      Option.getD_some, b.fee.2.1, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (prove_fee _ _ _ e)] at this
    rw [ec, List.length_drop, ← x1, ← b.ok.win cl (List.mem_of_getElem? hc), ← ((c.node t).1.spec.anc.opn _ an ea).1]
    exact ⟨this, vk.win⟩
  · obtain ⟨y, my, es, nm, k⟩ := all2_l im u mu
    rw [q] at es k
    obtain ⟨k, k1, k2⟩ := k
    obtain ⟨j, lj, mj⟩ := mem_chunk hP.C.1 my
    have m := List.getElem?_eq_getElem (show j < ws.length by rw [len, b.ok.len]; exact lj)
    obtain ⟨cl, pv, ex, rows, _, _, _, _, fd, _, q⟩ := inv _ _ m
    have lo := List.all_eq_true.1 (List.all_eq_true.1 lo _ (q ▸ List.mem_of_getElem? m)) _
      (List.mem_append_left _ (List.mem_map_of_mem mj))
    simp only [key_off (y := mkPos oo P x.plan.au y _) rfl, mkPos_sp, mkPos_key _ es.symm, ← es, k2, Bool.not_true, Bool.false_or] at lo
    refine ⟨by rw [(c.spent t nm k1).1, lo]; rfl, (c.born ta nm).1.2 ?_⟩
    have fd := fd y mj
    simp only [fnd, ← es, ite_true] at fd
    obtain ⟨i, fi, _⟩ := Option.bind_eq_some_iff.1 fd
    obtain ⟨li, pi, _⟩ := List.findIdx?_eq_some_iff_getElem.1 fi
    exact ⟨_, lv ▸ List.getElem_mem li, List.contains_iff_mem.1 pi⟩
theorem provable_iff : CoreLeakView.provable g s r fee tip a = 0 ↔
    (prove oo P HH (arch oo P HH n.chain) (keyT x.p 2) x.plan [] fee (n.chain.length - d)).isSome :=
  ⟨fun z => let ⟨_, _, e, _⟩ := c.proves h t p z; Option.isSome_iff_exists.2 ⟨_, e⟩,
    fun e => let ⟨_, e⟩ := Option.isSome_iff_exists.1 e; c.of_prove h t p e⟩
end Cv

/-- the signatures of a pressed plan pass the box -/
theorem Cv.sig (c : Cv accts roles g w s τ G) {r x} (h : w.plan? r = some x) (q : x.txid.isSome = true) (ex) :
    x.closed = true ∧ sigOk EE w (x.sigs ++ ex) (x.plan.au, x.plan.q.msg oo P) = true := by
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 q
  have sg := (c.sim.p.yes r x h).sg
  rw [hi] at sg
  obtain ⟨cl, _, D, dv⟩ := sg
  obtain ⟨_, _, _, _, b, _⟩ := c.built ⟨h, cl⟩
  refine ⟨cl, Bool.or_eq_true_iff.2 (b.au.imp (fun ⟨_, tau, au⟩ => ?_) fun ⟨_, _, au, y, tm⟩ => ?_)⟩
  · obtain ⟨_, e, m⟩ := device_some dv
    obtain ⟨z, mz, _, po⟩ := c.inv.plan r x h
    obtain ⟨a, ma, ea⟩ := (c.inv.born z mz).party
    cases (LedgerRules.ite_some e).2
    refine List.contains_iff_mem.2 (List.mem_append_left _ ((m _).2 ⟨by rw [au, tau]; exact .head _, .inr ⟨a, ma, ea.trans po.same.1.symm, ?_⟩⟩))
    rw [au, po.same.1, ← ea]; rfl
  · rw [Bool.not_eq_true', honestKey, au, tm]
    exact List.any_eq_false.2 fun a _ k => nomatch eq_of_beq (Bool.and_eq_true_iff.1 k).2

theorem v_job (c : Cv accts roles g w s τ G) {r tip fee d ro} (h : step EE w (.job r tip fee d ro) = some v) :
    Out g w s τ (.job r tip fee d ro) v := by
  simp only [step] at h
  obtain ⟨n, t, h⟩ := bind_some h; obtain ⟨a, p, h⟩ := bind_some h
  generalize Option.getD _ _ = k at h
  have F : v.ev = .job r tip fee a ro :: w.ev ∧ v.nodes = w.nodes ∧ v.credits = w.credits ∧ v.inbox = w.inbox := by
    simp only [pure, Option.some.injEq] at h
    split at h <;> cases h <;> exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨_, F.1, nofun, fun _ => ⟨fun n a x t p h => c.provable_iff h t p, fun _ x => ?_⟩⟩
  obtain ⟨z, e, o, q⟩ : ∃ z e o, CoreLeakView.lowerEv g s (.job r tip fee a ro) = CoreLeakView.put s z e o := by
    simp only [CoreLeakView.lowerEv, CoreLeakView.put?]; split; exact ⟨_, _, _, rfl⟩; split <;> exact ⟨_, _, _, rfl⟩
  rw [q] at x ⊢
  exact c.l.frame x F.2 ⟨rfl, rfl, rfl⟩ c.l.idx

theorem v_prove (c : Cv accts roles g w s τ G) {r d tip fee dp help} (h : step EE w (.prove r d tip fee dp help) = some v) :
    Out g w s τ (.prove r d tip fee dp help) v := by
  simp only [step] at h
  obtain ⟨n, t, h⟩ := bind_some h; obtain ⟨a, p, h⟩ := bind_some h; obtain ⟨na, ta, h⟩ := bind_some h
  replace h := bind_some h; obtain ⟨_, hlp, h⟩ := h
  generalize hr : (bind (Option.filter _ _) _ : Option (World _ × PackRec _)) = res at h
  have key : why [((s.t.plan r).signed > 0, 1)] ((s.t.plan r).no :: CoreLeakView.provable g s r fee tip a :: help.map fun u => (s.t.pack u).2) = 0 ↔
      res.isSome = true := by
    simp only [why_zero, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true, Nat.reduceEqDiff, or_false,
      decide_eq_true_eq, List.forall_mem_map]
    subst hr
    refine ⟨fun ⟨sg, no, pz, hp⟩ => ?_, fun e => ?_⟩
    · obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 fun e => c.sim.p.no r e no
      have q := (c.sim.p.yes r x hx).st.2.2.2.1.1 sg
      obtain ⟨hs, hh⟩ := Option.isSome_iff_exists.1 (mapM_isSome (g := w.pack?) fun u m =>
        Option.isSome_iff_ne_none.2 fun e => c.sim.k.no u e (hp u m))
      obtain ⟨k, st, pv, run⟩ := c.proves ⟨hx, (c.sig hx q []).1⟩ t p pz
      obtain ⟨tb, rs, re⟩ := run ((diskOf w x.p d).2 ++ hs.flatMap (·.tab)) _
        (c.sig hx q (hs.flatMap fun k => ((cD lt P two Kc).claims k.pack).2.filter w.log.contains)).2
      obtain ⟨cl, re⟩ := Option.isSome_iff_exists.1 re
      exact Option.isSome_iff_exists.2 ⟨_, bind_in (Option.filter_eq_some_iff.2 ⟨hx, q⟩) (bind_in hh
        (bind_in (Option.map_eq_some_iff.2 ⟨_, pv, rfl⟩) (bind_in rs (bind_in re rfl))))⟩
    · obtain ⟨_, e⟩ := Option.isSome_iff_exists.1 e
      obtain ⟨x, hx, e⟩ := bind_some e; obtain ⟨hs, hh, e⟩ := bind_some e; obtain ⟨_, pv, _⟩ := bind_some e
      obtain ⟨hx, q⟩ := Option.filter_eq_some_iff.1 hx
      obtain ⟨_, pv, _⟩ := Option.map_eq_some_iff.1 pv
      have m := (c.sim.p.yes r x hx).st
      exact ⟨m.2.2.2.1.2 q, m.1, c.of_prove ⟨hx, (c.sig hx q []).1⟩ t p pv, fun u mu =>
        let ⟨k, _, e⟩ := all2_l (all2_mapM hh) u mu; (c.sim.k.yes u k e).1⟩
  have F : v.ev = .prove w.packs.length r fee tip a (tagEpoch _ na) help res.isSome :: w.ev ∧
      v.nodes = w.nodes ∧ v.credits = w.credits ∧ v.inbox = w.inbox := by
    cases res with
    | none => cases h; exact ⟨rfl, rfl, rfl, rfl⟩
    | some z =>
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨⟨_, _, _⟩, _, hr⟩ := bind_some hr
      obtain ⟨_, _, hr⟩ := bind_some hr; obtain ⟨_, _, hr⟩ := bind_some hr; cases hr; cases h; exact ⟨rfl, rfl, rfl, rfl⟩
  refine ⟨_, F.1, fun _ e => ?_, fun _ => ⟨trivial, fun _ x => c.l.frame x F.2 ⟨rfl, rfl, rfl⟩
    (idx_add c.l (c.sim.k.len.2.1.trans c.sim.k.len.1.symm) fun _ y m => ?_)⟩⟩
  · cases e; exact congrArg (fun b => some (some b)) (Bool.eq_iff_iff.2 (beq_iff_eq.trans key))
  · cases List.mem_singleton.1 m
    refine ⟨?_, (c.rep (List.getElem?_eq_some_iff.1 ta).1).2.1⟩
    show tagEpoch _ na ≤ g.x (CoreLeakView.ht s (CoreLeakView.cls s a))
    rw [(c.rep (List.getElem?_eq_some_iff.1 ta).1).2.2, (c.node ta).2.2.1, c.x_eq]
    exact Nat.le_of_eq (show (_ - (P.lag + 1)) / P.E = (_ - 1 - P.lag) / P.E by congr 1; omega)
end LedgerRules.Priv.DeliverySim
#print axioms LedgerRules.Priv.DeliverySim.v_prove
#print axioms LedgerRules.Priv.DeliverySim.v_job
