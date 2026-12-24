import LedgerRules.PlanWordWorld
import LedgerRules.ShowBags
/-! Uq and Br from Wk. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Priv.DeliverySim
open LedgerRules.ChainCircuits LedgerRules.Priv LedgerRules.Priv.PlanLayout LedgerRules.AllowedLeakage LedgerRules.Priv.PassiveNames
variable {lt : Term → Term → Bool} {P : Par} {two : Bool} {Kc : Nat} {accts : List Acct} {roles : List LedgerRules.Role}
theorem root_head (t) : ∀ (d : Nat) (a b : Term) (l m : List Term), root (symOps lt) t d (a :: l) = root (symOps lt) t d (b :: m) → a = b
  | 0, _, _, _, _, e => e
  | d + 1, a, b, l, m, e => by
    have e : H t [root (symOps lt) t d ((a :: l).take (2 ^ d)), _] = H t [root (symOps lt) t d ((b :: m).take (2 ^ d)), _] := e
    obtain ⟨k, z⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.two_pow_pos d))
    simp only [H_inj, List.cons.injEq, z, List.take_succ_cons] at e; exact root_head t d a b _ _ e.2.1
theorem fm_self {α : Type} (L : List α) : (List.range L.length).filterMap (L[·]?) = L :=
  List.ext_getElem? fun t => by rw [fm_get L _ fun i m => List.mem_range.1 m]; by_cases l : t < L.length <;> simp [l]
theorem all2_self {R : α → β → Prop} {f : α → β} : ∀ {l : List α}, (∀ x ∈ l, R x (f x)) → All2 R l (l.map f)
  | [], _ => .nil | _ :: _, h => .cons (h _ (by simp)) (all2_self fun x m => h x (by simp [m]))
variable {w : World (cD lt P two Kc)} {s : CoreLeakView.S} {X : LeakWd} (hP : P.Ok) (h : SimP (symEnv accts roles lt) w s) (k : Wk w s X)
include hP h k
theorem kn_inj {n m} (a : scK s n) (b : scK s m) (e : X.kn n = X.kn m) : n = m := by
  have ky : n.key = m.key := (sc_key hP h a).symm.trans ((congrArg (fun y : Note Term => acctOf (cD lt P two Kc) (symEnv accts roles lt) y.pk) (k.kn ▸ e)).trans (sc_key hP h b))
  have cl := k.wf.cls n m (k.sk.2.2.2.1 ▸ a) (k.sk.2.2.2.1 ▸ b) ky (congrArg Note.rcm e) (congrArg Note.psi e); have z := congrArg (srcK s) cl
  have v := uu_inj (sc_v h.ok a).1 (sc_v h.ok b).1 (congrArg ChainCircuits.Note.v e)
  rcases sc_src h.ok a with ⟨_, _, _, p, _, rfl, x⟩ | ⟨_, _, u, rfl, _, x⟩ | ⟨_, p, rfl, x⟩ <;>
    rcases sc_src h.ok b with ⟨_, _, _, q, _, rfl, y⟩ | ⟨_, _, _, rfl, _, y⟩ | ⟨_, q, rfl, y⟩ <;> cases x.symm.trans (z.trans y)
  · cases p.symm.trans q; rfl
  · obtain ⟨_, _, _, _, c⟩ := cf_eq h.ok u; rw [c, c] at v ⊢; exact congrArg (mkNote _ · _ _ 1 _) v
  · exact (((h.ok.got _ p).2 _ q).2 cl).2 v
theorem nm_x {i n} (e : CoreLeakView.ref s i = (n, true)) : NM w s n (X.kn n) := by
  have := h.ref i; rw [e] at this; obtain ⟨m, f⟩ := Option.isSome_iff_exists.1 this.symm
  rw [k.kn, (nm_kn hP h ⟨i, e, f⟩).1]; exact ⟨i, e, f⟩
theorem as_eq {r x} (e : w.plan? r = some x) : ∃ l, x.plan.q.hd.As = X.val (.A (2 * r) (X.ci (2 * r) (.z 0))) :: l ∧ l.length + 1 < 2 ^ 16 := by
  obtain ⟨L, o, _⟩ := k.plan r x e; have c := c_pos hP L; obtain ⟨j, z⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt c.1)
  rw [(own_eq hP (k.wf.loc _) L o.own).1, z, List.range_succ_eq_map]; exact ⟨_, rfl, by simp; omega⟩
theorem uq_of : Uq (symEnv accts roles lt) w s := by
  refine ⟨fun r x r' x' a b e => ?_, fun r x e f b st b' st' c p q => ?_, fun n m n' m' a b => ?_, fun r x e f c => ?_, fun n m a => ?_⟩
  · obtain ⟨l, p, p'⟩ := as_eq hP h k a.1; obtain ⟨l', q, q'⟩ := as_eq hP h k b.1
    suffices z : X.val (.A (2 * r) (X.ci (2 * r) (.z 0))) = X.val (.A (2 * r') (X.ci (2 * r') (.z 0))) by
      have := val_inj _ z; injection this with this; omega
    rcases e with e | e
    · exact List.head_eq_of_cons_eq (p.symm.trans (e.trans q))
    · rw [(h.yes r x a.1).id, (h.yes r' x' b.1).id, if_pos a.2, if_pos b.2] at e
      have e : H DomainTagNumber.m [_, n2 (uu x.plan.q.hd.As.length) _, _, _, _, tree (symOps lt) DomainTagNumber.ta x.plan.q.hd.As] =
        H DomainTagNumber.m [_, n2 (uu x'.plan.q.hd.As.length) _, _, _, _, tree (symOps lt) DomainTagNumber.ta x'.plan.q.hd.As] := Option.some.inj e
      simp only [H_inj, List.cons.injEq, n2_inj, p, q, tree, List.length_cons] at e
      rw [uu_inj (by omega) (by omega) e.2.2.1.1] at e; exact root_head _ _ _ _ _ _ e.2.2.2.2.2.2.1
  · obtain ⟨L, o, _⟩ := k.plan r x c.1; have u : X.run (2 * r) := k.sk.2.2.2.2.1 ▸ run_of hP h c.1
    have ox : X.own (2 * r) = x.p := by rw [(k.so _).2.2.2.1, half]; exact (h.yes r x c.1).st.2.1
    obtain ⟨_, _, _, _, p, rfl, _⟩ := p; obtain ⟨_, _, _, _, q, z, _⟩ := q; rw [← ox] at p q
    have p := (prove_eq hP k.wf L o (fun _ => hGap_nf hP two Kc) u p).1; have q := (prove_eq hP k.wf L o (fun _ => hGap_nf hP two Kc) u q).1
    rw [z] at q; exact (congrArg (·.1) (List.head_eq_of_cons_eq p)).trans (congrArg (·.1) (List.head_eq_of_cons_eq q)).symm
  · rw [← (nm_kn hP h a).1, ← (nm_kn hP h b).1, ← k.kn]
    exact ⟨congrArg _, kn_inj hP h k (ref_sc h.ok a.choose_spec.1) (ref_sc h.ok b.choose_spec.1)⟩
  · have M := h.yes r x c.1; have p := h.ok.plan r M.st.1; obtain ⟨t, d, _, Lf⟩ := (h.more.plan r x c.1).frm; have fr := Lf.f
    have ou : ∀ (i : Nat) a, (s.t.plan r).q.acts[i]? = some a → a.spend = false → (ax s r).ins ≤ i := fun i a e o => by simpa [o] using (p.act i a e).2.2.1
    have md : made (CoreLeakView.formOf s r e f) = ((s.t.plan r).q.acts.filter (!·.spend)).map (·.n) ++ [CoreLeakView.chgAt (s.t.plan r).q f] := by
      exact congrArg (_ ++ ·) (if_pos (show (s.t.plan r).q.f % 2 = 0 by rw [p.f.1]; omega))
    rw [md]
    have rf : ∀ n ∈ ((s.t.plan r).q.acts.filter (!·.spend)).map (·.n) ++ [CoreLeakView.chgAt (s.t.plan r).q f], ∃ i, CoreLeakView.ref s i = (n, true) := fun n m => by
      rcases List.mem_append.1 m with m | m
      · obtain ⟨a, m1, rfl⟩ := List.mem_map.1 m; obtain ⟨m2, o⟩ := List.mem_filter.1 m1; obtain ⟨i, q⟩ := List.getElem?_of_mem m2
        obtain ⟨j, _, _, _, z, _⟩ := (p.act i a q).2.2.2.2 (ou i a q (by simpa using o)); exact ⟨.out r j, (ref_outO h.ok).2 ⟨M.st.1, _, a, z, q, rfl⟩⟩
      · exact ⟨.chg r f, by rw [List.mem_singleton.1 m]; simp [CoreLeakView.ref, CoreLeakView.formOf, M.st.1, M.st.2.2.1, c.2]⟩
    have pm : ((((s.t.plan r).q.acts.filter (!·.spend)).map (·.n) ++ [CoreLeakView.chgAt (s.t.plan r).q f]).map X.kn).Perm (madeAll (cD lt P two Kc) x.plan f) := by
      show List.Perm _ (x.plan.outs ++ (x.plan.q.chg (symOps lt) P).toList.map (ChainCircuits.atFee · f))
      rw [(chg_at hP h c.1 fr).1, List.map_append, k.kn]
      refine .append ?_ (.of_eq (congrArg ([·]) ((chg_at hP h c.1 fr).2 f).symm))
      have o : x.plan.outs = (((x.plan.q.cells.flatMap (·.acts)).map fun a => (a.sp, a.nt)).filter (!·.1)).map (·.2) := by
        unfold ChainCircuits.Plan.outs SReq.acts; rw [if_pos (show x.plan.dr.acts.isEmpty = true by rw [fr.shut c.2]; rfl), List.filter_map, List.map_map]
        refine congrArg (List.map _) (List.filter_congr fun a m => ?_)
        rw [(from_acts hP fr).1] at m; obtain ⟨y, m1, rfl⟩ := List.mem_map.1 m; obtain ⟨j, q⟩ := List.getElem?_of_mem m1
        obtain ⟨_, _, _, ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩⟩ := wire_at hP fr.run.D fr.run.pm q <;> rfl
      have wp : (wireK s (2 * r)).Perm (s.t.plan r).q.acts := by
        rw [wireK, if_pos (run_of hP h c.1), half]; exact ((ord_perm h.ok M.st.1).filterMap _).trans (.of_eq (fm_self _))
      rw [o, (named hP h c.1 Lf).acts]
      show List.Perm _ (((((wireK s (2 * r)).map _).map _).filter _).map _)
      simp only [List.map_map, List.filter_map]; exact ((wp.filter _).map _).symm
    refine ⟨⟨_, all2_self fun n m => let ⟨_, z⟩ := rf n m; nm_x hP h k z, pm⟩, pm.nodup_iff.1 (List.pairwise_map.2 (List.Pairwise.imp_of_mem
      (fun a b ne z => ne (kn_inj hP h k (ref_sc h.ok (rf _ a).choose_spec) (ref_sc h.ok (rf _ b).choose_spec) z)) (?_ : List.Nodup _)))⟩
    obtain ⟨_, _, cc⟩ := p.chg
    refine List.nodup_append.2 ⟨List.pairwise_map.2 (List.pairwise_filter.2 (List.pairwise_iff_getElem.2 fun i j a b l x y z => ?_)), by simp, fun a m b n z => ?_⟩
    · have a := List.getElem?_eq_getElem a; have b := List.getElem?_eq_getElem b
      have u := ou i _ a (by simpa using x); have v := ou j _ b (by simpa using y)
      obtain ⟨_, _, _, _, a0, a, _⟩ := (p.act i _ a).2.2.2.2 u; obtain ⟨_, _, _, _, b0, b, _⟩ := (p.act j _ b).2.2.2.2 v
      obtain rfl := (cp_inj (Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) (Nat.succ.inj (congrArg AllowedLeakage.Note.cls (a.symm.trans (z.trans b)))))).2
      have := Option.some.inj (a0.symm.trans b0); omega
    · obtain ⟨y, m1, rfl⟩ := List.mem_map.1 m; obtain ⟨m2, o⟩ := List.mem_filter.1 m1; obtain ⟨i, q⟩ := List.getElem?_of_mem m2
      obtain ⟨_, _, _, _, _, a, _⟩ := (p.act i _ q).2.2.2.2 (ou i y q (by simpa using o))
      have : 4 * cp _ _ + 1 = (s.t.plan r).q.chg.cls := congrArg AllowedLeakage.Note.cls (a.symm.trans (z.trans (List.mem_singleton.1 n)))
      rw [cc] at this; simp only [mkNote] at this; omega
  · have y := (nm_kn hP h a).2
    refine ⟨y.1, ?_⟩; cases q : n.key with
    | none => simpa using (y.2 q).1
    | some b => simpa using fun m => by have := h.more.hk.2 _ m; rw [y.1, q] at this; cases this
omit h k in
theorem br_of {b} (_ : P.own = b) (h : SimP (symEnv accts roles lt) w s) (k : Wk w s X) {c : TallyMatch.Cx} {τ} (eX : c.X = X) (ei : c.ix = ixK s) (er : ∀ v t, τ[v]? = some t → c.rx v = t) : Br c w s τ := by
  subst eX
  refine ⟨fun n m a => ⟨k.sk.2.2.2.1 ▸ ref_sc h.ok a.choose_spec.1, k.kn ▸ (nm_kn hP h a).1⟩, fun r x cl => ?_, er⟩
  have M := h.yes r x cl.1; obtain ⟨t, d, _, Lf⟩ := (h.more.plan r x cl.1).frm; have f := Lf.f; obtain ⟨L, o, cu, _⟩ := k.plan r x cl.1
  have N := named hP h cl.1 Lf; have so := k.so (2 * r); have u := run_of hP h cl.1
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, _⟩ := M.hd; obtain ⟨d1, d2, d3, d4, d5, _⟩ := f.run.D.hd
  have fe := (from_acts hP f).2.1.symm.trans N.fee.1; simp only [Option.some.injEq, Prod.mk.injEq] at fe
  have od : ordK s r = (s.t.plan r).q.ord := by simp only [ordK, M.st.2.2.1, cl.2, if_true]
  have ln : (s.t.plan r).q.ord.length = (wireK s (2 * r)).length := by
    rw [wireK, if_pos u, half, (((ord_perm h.ok M.st.1).filterMap _).trans (.of_eq (fm_self _))).length_eq, ← od, (ord_perm h.ok M.st.1).length_eq, List.length_range]
  refine ⟨?_, ?_, ?_, ⟨f.hd.2.1, cu⟩, ?_, ?_, ?_⟩ <;> try rw [m2]
  · exact ⟨k.sk.2.2.2.2.1 ▸ u, so.1, by rw [so.2.2.2.1, half]; exact M.st.2.1, so.2.1, m1⟩
  · exact L
  · exact o
  · rw [f.hd.2.2, m3, m5]; exact ⟨d1, f.run.D.coin, d3, d2, f.lane, d4.trans (m7.trans (by rw [show 6 * _ + 1 = 3 * (2 * (s.t.plan r).q.memo) + 1 by omega]; rfl))⟩
  · rw [f.shut cl.2, f.hd.2.2, so.2.2.1, k.sk.1]
    exact ⟨by simp only [d5], rfl, rfl, rfl, f.run.D.au.2.2.1, fe.1.trans (congrArg (fun g : Nt → Note Term => (g (plK s (2 * r)).chg).pk) k.kn).symm, fe.2.2.1, fe.2.2.2⟩
  · rw [x_n k.sk.1]; refine ⟨ln, fun j l => ?_⟩
    have v := List.getElem?_eq_getElem l; obtain ⟨_, a, b⟩ := wire_inv h.ok v; rw [half] at a b; rw [od] at a
    have z := (wire_r h.ok v).1; generalize (wireK s (2 * r))[j] = y at v a b z
    simp only [Priv.TallyMatch.Cx.orig, x_at k.sk.1 v, ei, ixK, List.getD_eq_getElem?_getD, a, v, Option.getD_some, b]; rw [← z]
omit hP k in
theorem uqU {g} (d : DialOk g P) (re : ∃ ms, run (symEnv accts roles lt) (World.start _) ms = some w) (pa : ∀ e ∈ w.ev, e.tape = 0) : Uq (symEnv accts roles lt) w s :=
  let ⟨_, r⟩ := re; let ⟨_, k⟩ := wk_any d.ok h (run_inv r) pa; uq_of d.ok h k
omit hP k in
theorem uq {g} (d : DialOk g P) (re : ∃ ms, run (symEnv accts roles lt) (World.start _) ms = some w) (pa : pasv w.ev = true) : Uq (symEnv accts roles lt) w s :=
  uqU h d re (pasv_tape pa)
#print axioms uq
#print axioms br_of
end LedgerRules.Priv.DeliverySim
