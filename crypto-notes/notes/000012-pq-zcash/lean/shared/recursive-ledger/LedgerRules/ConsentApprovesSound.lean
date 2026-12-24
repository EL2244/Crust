import LedgerRules.ConsentLimits
import LedgerRules.CoFundingPressEnds
/-! approves_sound: what a consented press spends is what was meant, what comes back, and the fee. Any range, any host and co-payers. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {A : ChainCircuits.Tab W} {d : Nat} {sd : W} {R : ChainCircuits.Reads W}
/-- what a page says leaves the account -/
def wt : Pg W → Int | .pg (.to _ v) => v.toNat | .inf .share _ [v, x] => x - v | .inf .gift _ [_, _, t] => t | _ => 0
/-- payments, less what others give to them, gifts to a foreign fee note, her part of vbal -/
def _root_.LedgerRules.ChainCircuits.Means.sum (M : Means W) : Int := (M.pay.map fun y => (y.2.1.toNat : Int)).sum + (M.parts.map wt).sum + M.out
abbrev Line (W : Type) := (Note W × Int) × ChainCircuits.Shown W
variable (o) in
/-- a line with a page that names a payee -/
def named (y : Line W) : Bool := y.2.first && y.2.fp != zero o
def tos (ps : List (Pg W)) : List (W × U) := (Pg.base ps).filterMap fun | .to f v => some (f, v) | _ => none
theorem psum {l m : List Int} (h : l ~ m) : l.sum = m.sum := by induction h <;> simp only [sum_cons, *] <;> omega
theorem split_wt : ∀ ps : List (Pg W), (ps.map wt).sum = ((tos ps).map fun y => (y.2.toNat : Int)).sum +
    ((ps.filter fun | .inf t .. => t == .share || t == .gift || t == .held | _ => false).map wt).sum
  | [] => rfl
  | p :: ps => by
    have := split_wt ps
    rcases p with (_ | _ | _ | _) | ⟨_ | _ | _ | _ | _ | _ | _ | _ | _, _, _⟩ <;> simp [tos, Pg.base] at this ⊢ <;> simp [wt] <;> omega
theorem tos_app (a b : List (Pg W)) : tos (a ++ b) = tos a ++ tos b := by simp [tos, Pg.base]
variable (o) in
def hx (y : W × U × List W) : W × U × W := (y.1, y.2.1, o.H DomainTagNumber.stx y.2.2)
def Line.says (y : Line W) : W × U × W := (y.2.fp, y.1.1.v, y.2.text)
theorem trips_nil : ∀ {ps : List (Pg W)}, tos ps = [] → trips ps = [] := fun {ps} h => by
  fun_induction trips ps
  · cases h
  · next p r _ ih => exact ih (append_eq_nil_iff.1 ((tos_app [p] r).symm.trans h)).2
  · rfl
theorem pagesK {zs} (on : P.off (.slot 104) = false) (r) : ∀ {L : List (Line W)} {pp}, L.mapM (pageK o P zs) = some pp → tos pp.flatten = (L.filter (named o)).map (fun y => (y.2.fp, y.1.1.v)) ∧
    (trips (pp.flatten ++ r)).map (hx o) = (L.filter (named o)).map Line.says ++ (trips r).map (hx o) ∧ (pp.flatten.map wt).sum = (L.map (·.1.2)).sum - sumV ((L.filter (!named o ·)).map (·.1.1))
  | [], _, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | y :: L, _, h => by
    simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨_, a0, _, b, rfl⟩ := h
    obtain ⟨l, a, rfl⟩ := Option.map_eq_some_iff.1 a0; clear a0
    obtain ⟨u, w, v⟩ := pagesK on r b
    have k : if named o y then ∃ t, l = [.to y.2.fp y.1.1.v, .text t] ∧ o.H DomainTagNumber.stx t = y.2.text else l = [] ∨ ∃ v k, l = [.own v k] := by
      unfold page at a; unfold named; split at a
      · cases a; simp_all
      split at a
      · cases a; simp_all
      · obtain ⟨_, g, rfl⟩ := Option.map_eq_some_iff.1 a; have := find?_some g; simp_all
    rw [flatten_cons, tos_app, map_append, sum_append, u, v]
    split at k <;> rename_i n
    · obtain ⟨_, rfl, k⟩ := k; split <;> simp [n, w, trips, hx, k, Line.says, tos, Pg.base, wt, sumV] <;> omega
    · obtain rfl | ⟨_, _, rfl⟩ := k <;> split <;> simp [n, w, trips, tos, Pg.base, wt, sumV] <;> omega
variable {one sole : R.Sec → Bool} {tab : List BrRow} {ys gs} {c : Card W} {en ln own} {F : FReq W} {x r} {M : Means W}
/-- On the request (cc on or off): the account and the payees are those meant; spent = meant + the other outputs shown + its part of the own fee note -/
theorem sound_req {B} (a : tab.find? (·.par.branch == F.q.hd.branch) = some B) (on : ∀ k, B.par.off k = false)
    (h : pressK o A d sd R one sole tab ys gs c en ln own F x = some r) (u : consents M r.2 = true) : let L := F.lines o B.par r.1.1.2.2.2.2.1
    (c.avk o d sd = M.src ∧ ((F.q.display o B.par).rest ≤ M.rest ∧ F.q.lo = M.seat ∧ F.q.hd.As.length ≤ M.cells) ∧ laneKeys ln own = M.keys ∧
      ∀ y ∈ F.q.conds.zip (r.1.1.2.2.2.2.1.drop (F.q.paid o B.par).length), Pg.inf .held y.2.fp [y.1.nt.v.toNat] ∈ M.parts) ∧ L.map (·.1) = F.pays o B.par ∧ (L.filter (named o)).map Line.says ~ M.pay.map (hx o) ∧
    sumV (F.q.acts true) = M.sum + sumV ((L.filter (!named o ·)).map (·.1.1)) + (if F.q.fee.isSome then (F.tail o B.par).1 else 0) ∧
    ∀ f ∈ F.q.fee, (F.tail o B.par).1 - (f.2.2.1.toNat - f.2.2.2.toNat) ≤ M.cap := by
  intro L
  obtain ⟨_, a', _, p, pp, g, e⟩ := pressK_iff.1 h
  cases a.symm.trans a'
  obtain ⟨u, w⟩ := Bool.and_eq_true_iff.1 u
  obtain ⟨u, u3⟩ := Bool.and_eq_true_iff.1 u
  obtain ⟨u1, u2⟩ := Bool.and_eq_true_iff.1 u
  have k := fun y q => all_eq_true.1 w y (e ▸ mem_append_right _ q)
  obtain ⟨_, ⟨_, _, s, _⟩, _, _, _, _, len, _⟩ := pressF_inv on p
  have s := (Bool.and_eq_true_iff.1 (all_append ▸ (Option.ite_none_right_eq_some.1 s).1 :)).2
  simp only [FReq.cks, all_cons, on, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at s
  obtain ⟨_, _, _, _, _, s7, n, _⟩ := s
  have n : sumV (F.q.acts true) = ((F.pays o B.par).map (·.2)).sum + (F.tail o B.par).1 + (F.tail o B.par).2 := n
  have v := beq_iff_eq.1 (Bool.and_eq_true_iff.1 (k _ (mem_append_right _ (.head _)))).1
  have la : L.map (·.1) = _ := lines_all len
  have ft : F.tl = none ∨ F.q.fee = none := by cases q : F.tl; exact .inl rfl; simp [q] at s7; exact .inr s7.1.1.1
  have i : ∀ ls s ks, tos (F.info o B.par ls s ks) = [] ∧ ((F.info o B.par ls s ks).map wt).sum = if F.q.fee.isSome then 0 else (F.tail o B.par).1 := fun _ _ _ => by
    revert ft; cases q : F.tl <;> cases q' : F.q.fee <;> simp [q, q', FReq.info, FReq.fees, tos, Pg.base, wt, FReq.tail, Function.comp_def, filterMap_map, map_const']
  have j : ∀ (l : List (Note W)) (f : Note W → U) b, tos (l.map fun n => Pg.pg (.own (f n) b)) = ([] : List (W × U)) ∧ ((l.map fun n => (Pg.pg (.own (f n) b) : Pg W)).map wt).sum = 0 :=
    fun l _ _ => by induction l <;> simp_all [tos, Pg.base, wt]
  have t0 : tos r.2 = tos pp.flatten := by rw [e, tos_app, tos_app, (i _ _ _).1, (j _ _ _).1, append_nil, append_nil]; rfl
  have pm : tos r.2 ~ M.pay.map _ := isPerm_iff.1 (Bool.and_eq_true_iff.1 u1).1
  obtain ⟨-, t1, t2⟩ := pagesK (on _) _ g
  have t3 := (isPerm_iff.1 u3).map (hx o)
  rw [e, append_assoc, cons_append, trips, t1, trips_nil (by rw [tos_app, (i _ _ _).1, (j _ _ _).1]; rfl), map_nil, append_nil] at t3; swap; · nofun
  have sw := (split_wt r.2).trans (congrArg (_ + ·) (psum ((isPerm_iff.1 u2).map wt)))
  rw [psum (pm.map _), map_map, e, map_append, map_append, sum_append, sum_append, (i _ _ _).2, (j _ _ _).2, map_cons, sum_cons, t2] at sw
  refine ⟨⟨beq_iff_eq.1 (all_eq_true.1 w (banner o d sd c) (by rw [e]; exact .head _)), by simpa using k _ (mem_append_right _ (.tail _ (.tail _ (.head _)))),
    beq_iff_eq.1 (k _ (mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _)))))), fun y m => (isPerm_iff.1 u2).subset (mem_filter.2
      ⟨e ▸ mem_append_right _ (mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _ (mem_map.2 ⟨y, m, rfl⟩)))))), rfl⟩)⟩, la, t3, ?_, fun f q => ?_⟩
  · rw [n, ← la, map_map, Means.sum, v]
    simp only [Function.comp_def, L, Line, show ∀ a b c d, wt (W := W) (.pg (.acct a b c d)) = 0 from fun _ _ _ _ => rfl] at sw ⊢; revert sw; split <;> intro sw <;> omega
  · have := k _ (mem_append_left _ (mem_map_of_mem (mem_append_left _ (Option.mem_toList.2 q))))
    simpa [ft.resolve_right (by rw [Option.mem_def.1 q]; nofun)] using this
/-- On the mined body with the txid shown. The range's spends are the inputs shown; the lines are distinct notes made; named lines are the payees meant, with their texts,
    each delivered (PD.Delivered, Vs.Given); other lines are found by the account's scan, or void; so is the change at the fee paid;
    a gift to a fee note names its owner; and spent <= meant + found + cap. -/
theorem approves_sound {Hs D Au Sg z} {N : Slot o P Hs} (k : Cx o P D) (h : BOk Au N Sg D z) (e : pressK o A d sd R one sole tab ys gs c en ln own F x = some r)
    (row : ∀ B ∈ tab, B.par.branch = F.q.hd.branch → B.par = P) (dc : devC N.sc (c.avk o d sd) F.q ++ fundC o P F ⊆ D) (tx : r.1.1.1.txid = z.b.m o P)
    (lw : ∀ V, BranchPress.pick o (DefaultFormat.row A) F.q.hd = some (V, true) → PS.Law o V.s ∧ ∀ y ∈ ys ++ gs.map (·.1), PS.fpC o V.s y.a ⊆ D) (u : consents M r.2 = true) :
    let L := F.lines o P r.1.1.2.2.2.2.1; let vr := c.view o sd; let ch := (F.q.chg o P).toList.map (atFee · z.b.fee.toNat)
    c.avk o d sd = M.src ∧ F.q.hd = z.b.toHd ∧ F.q.acts true = insOf ((rng F.q).flatMap (z.ks o P)) ∧ L.map (svn o ·.1.1) <+~ (z.mv o P).outs ∧ ch.map (svn o) ⊆ (z.mv o P).chg ∧
    (L.filter (named o)).map Line.says ~ M.pay.map (hx o) ∧ ∃ V, BranchPress.pick o (DefaultFormat.row A) F.q.hd = some (V, true) ∧
    (∀ y ∈ L, if named o y then (y.1.1 ∈ F.q.acts false ∧ ∃ b, PD.Delivered o P V D M.src vr z.b y.1.1 { y.2 with kept := b }) ∨ y.1.1 ∈ F.q.conds.map (·.nt) ∧ Vs.Given o P V D gs z.b y.1.1 y.2
      else (∃ g ∈ V.scan o P M.src vr z.b, g.nt = y.1.1) ∨ y.1.1.v = 0) ∧ (∀ n ∈ ch, ∃ g ∈ V.s.change o P M.src vr z.b, g.nt = n) ∧
    (∀ t, F.tl = some t → (F.tail o P).1 ≠ 0 → ∃ y ∈ gs, y.1.a.pk = t.2.2.1 ∧ ∃ l, Pg.inf .gift (V.s.fp o y.1.a) l ∈ M.parts) ∧
    sumV (F.q.acts true) ≤ M.sum + sumV ((L.filter (!named o ·)).map (·.1.1) ++ ch) + if F.q.fee.isSome then M.cap else 0 := by
  intro L vr ch
  obtain ⟨B, a, _, p, _, _, ep⟩ := pressK_iff.1 e
  obtain rfl := row B (mem_of_find?_eq_some a) (by simpa using find?_some a)
  obtain ⟨⟨sr, -⟩, la, pm, sm, cp⟩ := sound_req a k.ok.on e u
  obtain ⟨_, ⟨_, _, sg, _⟩, dp, _⟩ := pressF_inv k.ok.on p
  have rn := (k.ranF (N := N) sg dc).1; obtain ⟨_, dv⟩ := rn.dev
  have hd : F.q.hd = z.b.toHd := k.dev_hdF h dv (by rw [← tx, dp]; rfl)
  have s := k.shownF h dv hd
  obtain ⟨V, pi, g⟩ := k.pressedK h e (fun B m b => row B m (b.trans (congrArg Hd.branch hd).symm)) dc hd
  obtain ⟨l, g, w, f, el, wl, gt, ll, gl, dl, cg, gv⟩ := g (lw V pi).1 (lw V pi).2
  dsimp only at el gl gv dl wl gt cg
  rw [sr] at dl cg
  refine ⟨sr, hd, s.ins, by have : (F.pays o B.par).map (svn o ·.1) <+~ (z.mv o B.par).outs := (k.pays h rn hd :); rw [← la, map_map] at this; exact this, fun _ m => ?_, pm, V, pi,
    fun y m => ?_, forall_mem_map.2 fun n m => cg n (Option.mem_toList.1 m), fun t et n => ?_, ?_⟩
  · obtain ⟨_, m1, rfl⟩ := mem_map.1 m; obtain ⟨n, m', rfl⟩ := mem_map.1 m1
    rw [(s.chg n (Option.mem_toList.1 m')).2.2.1]; exact .head _
  · have o1 : F.outs.map (·.nt) = (F.q.outsAt B.par).map (·.1) := (PS.outsAt_fst F.q).symm
    have n1 : F.outs.length = l.length := by simpa [ll] using congrArg length o1
    have n2 : (F.q.paid o B.par).length = l.length + (F.q.chg o B.par).toList.length := by simp [SReq.paid, ← PS.outsAt_fst (P := B.par), ll]
    simp only [L] at m
    rw [FReq.lines, FReq.pays, zip_append (by simp [el, n1]), el] at m
    obtain ⟨y1, y2⟩ := y
    rcases mem_append.1 m with m | m <;> obtain ⟨i, q⟩ := getElem?_of_mem m <;> obtain ⟨q1, q2⟩ := getElem?_zip_eq_some.1 q
    · have li : i < l.length := by simpa [n1] using (List.getElem?_eq_some_iff.1 q1).1
      rw [getElem?_take_of_lt (n1 ▸ li), getElem?_mapIdx, append_assoc, append_assoc, getElem?_append_left li] at q2
      obtain ⟨v, q4, rfl⟩ := Option.map_eq_some_iff.1 q2
      have q3 := congrArg (·[i]?) o1; rw [getElem?_map] at q1; simp only [getElem?_map] at q3
      obtain ⟨a1, q5, rfl⟩ := Option.map_eq_some_iff.1 q1; rw [q5] at q3; obtain ⟨t, q3, e3⟩ := Option.map_eq_some_iff.1 q3.symm
      have := dl (t, v) (mem_of_getElem? (getElem?_zip_eq_some.2 ⟨q3, q4⟩)); rw [e3] at this
      split <;> rename_i nm <;> simp only [named, Bool.and_eq_true, bne_iff_ne, not_and, ne_eq, Classical.not_not] at nm
      · exact this.elim (fun t => .inl ⟨mem_map_of_mem (mem_of_getElem? q5), v.kept, t.1⟩) fun t => absurd (congrArg Shown.fp t.2.2) nm.2
      · exact this.imp (fun t => t.1.1 (.inr (by cases b : v.first; rfl; exact b ▸ t.2 (nm b)))) (·.1)
    · have li : i < g.length := by simpa [gl] using (List.getElem?_eq_some_iff.1 q1).1
      rw [getElem?_drop, getElem?_mapIdx, append_assoc, getElem?_append_right (by simp [n2]), getElem?_append_left (by simp [n2, li])] at q2
      obtain ⟨v, q4, rfl⟩ := Option.map_eq_some_iff.1 q2
      rw [getElem?_map] at q1; obtain ⟨a1, q5, rfl⟩ := Option.map_eq_some_iff.1 q1
      have := gv (a1, v) (mem_of_getElem? (getElem?_zip_eq_some.2 ⟨q5, by simpa [n2] using q4⟩))
      split; swap; · next nm => exact absurd (Bool.and_eq_true_iff.2 ⟨this.1, bne_iff_ne.2 this.2.2.1⟩) nm
      exact .inr ⟨mem_map_of_mem (mem_of_getElem? q5), this.1, Bool.and_eq_false_iff.2 (.inr this.2.1), this.2.2⟩
  · obtain ⟨y, m, b, _, rfl⟩ := gt t et n
    refine ⟨y, m, b, _, (isPerm_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 u).1).1).2).subset (mem_filter.2 ⟨ep ▸ mem_append_right _ (mem_append_left _
      (mem_map.2 ⟨t.2.2, by simp [FReq.fees, et], by rw [el, mapIdx_concat]; simp [et]; rfl⟩)), rfl⟩)⟩
  · rw [sm]; simp only [sumV, map_append, sum_append, ch, L]
    cases q : F.q.fee with
    | none => simp [SReq.chg, q]
    | some t =>
      have := cp t q; obtain ⟨b1, b2, _⟩ := s.chg _ (congrArg (Option.map _) q)
      have b2 := UInt64.le_iff_toNat_le.1 b2; have := t.2.2.1.toNat_lt
      simp only [SReq.display, q, Option.map_some, Option.getD_some] at b1 b2
      simp [SReq.chg, q, atFee]; omega
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.approves_sound
#print axioms LedgerRules.ChainCircuits.DevicePress.sound_req
