import LedgerRules.SafePaid
import LedgerRules.ConsentApprovesSound
import LedgerRules.DevicePayments
import LedgerRules.EnrolRestore
import LedgerRules.ScreenDeterminesPages
/-! The screen's end, whole requests, on the chain: what moves was released on consent, and is what was meant. The family is the quorum file with no cc port; once, heights, cards and lane are added in device_end. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe Safe.Fam
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist}
/-- One release: the device's table, seed and card, the request, its answer, the act M; who: any addresses (show_who); Y: the version picked; t: a height of the row -/
structure Rel (R : ChainCircuits.Reads W) where
  t : Nat
  T : Table W
  (sd en : W)
  c : Card W
  occ : W → Card W → SReq W → Bool
  (one sole : R.Sec → Bool)
  ys : List (Payee W)
  gs : List (Payee W × W)
  ln : Option Nat
  own : Bool
  F : FReq W
  x : Option R.Sec
  r : Reply R × List (Pg W)
  M : Means W
  who : List (Mean W)
  Y : Vs W
  cards : List (W × Card W) := []   -- any seeds and cards, the enrolled one among them
variable {R : ChainCircuits.Reads W} {F : Fam o P Hs} {A : Table W} {d : Nat}
theorem release_iff {T : Table W} {sd M occ one sole ys gs c en ln own G x y} : T.release o sd R M occ one sole ys gs c en ln own G x = some y ↔
    ∃ r, T.press o sd R occ one sole ys gs c en ln own G x = some r ∧ consents M r.2 = true ∧ r.1.2 = y := by
  simp only [Table.release, Option.map_eq_some_iff, Option.filter_eq_some_iff, and_assoc]
variable (F A d) in
/-- A: the reader's table, the device's or a later one -/
structure Rel.Ok (ρ : Rel R) : Prop where
  pr : ρ.T.press o ρ.sd R ρ.occ ρ.one ρ.sole ρ.ys ρ.gs ρ.c ρ.en ρ.ln ρ.own ρ.F ρ.x = some ρ.r
  yes : consents ρ.M ρ.r.2 = true
  rows : ∀ B ∈ ρ.T.rows, B.par.branch = ρ.F.q.hd.branch → B.par = F.at' ρ.t ∧ B.d = d
  pi : BranchPress.pick o (row ρ.T.tab) ρ.F.q.hd = some (ρ.Y, true)
  rd : ρ.T.rows ⊆ A.rows
  hm : ∀ m ∈ ρ.who, m.Z ∈ all A.tab ∧ m.Z.s.has m.j = true
variable (o A) in
/-- what ok cannot test: xor and numbers are lawful, a par names one KEM -/
structure Lawful : Prop where
  ok : A.ok = true
  law : ∀ V ∈ all A.tab, (∀ a k, V.s.xor (V.s.xor a k) k = a) ∧ ∀ n : Nat, n < 2 ^ 256 → V.s.un (o.num n) = n
  one : ∀ V ∈ all A.tab, ∀ Z ∈ all A.tab, V.s.par o = Z.s.par o → V = Z
theorem mem_all {T : Table W} {V} : V ∈ all T.tab ↔ ∃ b ∈ T.rows, ∃ y ∈ b.memo, y.1 = V := by simp only [DefaultFormat.all, Table.tab, flatMap_map, mem_flatMap, mem_map]
theorem all_sub {T : Table W} (s : T.rows ⊆ A.rows) : all T.tab ⊆ all A.tab := fun _ m => let ⟨b, u, r⟩ := mem_all.1 m; mem_all.2 ⟨b, s u, r⟩
theorem Lawful.of (h : Lawful o A) {V} (m : V ∈ all A.tab) : PS.Law o V.s := by
  obtain ⟨b, u, y, w, rfl⟩ := mem_all.1 m
  have z := all_eq_true.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 h.ok).1).1 b u
  simp only [Branch.ok, Bool.and_eq_true, all_eq_true, decide_eq_true_eq] at z
  exact ⟨(h.law _ m).1, (h.law _ m).2, (z.2.2 y w).1.2, (z.2.2 y w).1.1.2⟩
/-- a fingerprint that a device showed is an address for who -/
theorem show_who {T : Table W} (on : ∀ k, P.off k = false) (s : T.rows ⊆ A.rows) {sd br c en j y} (h : T.shw o sd br c en j = some y) : ∃ b ∈ T.at? br, ∃ Z ∈ all A.tab,
    Z.s.has j = true ∧ ∀ v, y.2 = [banner o b.d sd c, .inf .addr (Mean.pg o P ⟨Z, c.avk o b.d sd, c.view o sd, j, v⟩).1 []] := by
  obtain ⟨b, u, h⟩ := Option.bind_eq_some_iff.1 h
  obtain ⟨r, h', rfl⟩ := Option.map_eq_some_iff.1 h
  obtain ⟨V, m, a, e, f, _⟩ := shw_spec h'
  exact ⟨b, u, V.1, all_sub s (row_all m), a, fun _ => by rw [f, e, adr_par b.on on]; rfl⟩
variable (o P d) in
/-- Body b is the act: account, lane, keys, life, cap; no action unshown; outputs = those meant (a row g with the text meant, in Sent and with every
    holder of that fingerprint, or the KEM fails on its one coin) + the account's own or void; and the sum is exact. -/
def Rel.Did (Cr : W → W → Got W → Prop) (b : Body W) (ρ : Rel R) : Prop := let M := ρ.M; let q := ρ.F.q; let vr := ρ.c.view o ρ.sd
  (ρ.c.avk o d ρ.sd = M.src ∧ q.hd = b.toHd ∧ laneKeys ρ.ln ρ.own = M.keys ∧ b.lane = M.lane ∧ toInt b.vbal = M.out ∧ (b.fee.toNat : Int) ≤ M.cap ∧
    (b.till ≠ 0 ∧ b.till.toNat ≤ M.till ∨ b.x.toNat ≤ M.last) ∧ (∃ s ∈ R.surplus o P b.toHd ρ.x, s ≤ M.tip) ∧ (M.into = some M.src ∨ ρ.c.own o P ρ.ln q = true) ∧
    (q.display o P).rest = 0 ∧ q.hd.As.length ≤ M.cells) ∧
  ∃ (chg : Got W) (pay : List (Note W × W × W)) (rest : List (Note W)), b.cmF = chg.nt.cm o ∧ Cr M.src vr chg ∧ pay.map (·.1) ++ rest ~ q.acts false ∧
    (pay.map (·.1) ++ rest).map (fun n => (n.cm o, n.psi)) <+~ b.pairs ∧ (∀ n ∈ rest, (∃ g, g.nt = n ∧ Cr M.src vr g) ∨ n.v = 0 ∧ n.pk = zero o) ∧
    pay.map (fun y => (y.2.1, y.1.v, y.2.2)) ~ M.pay.map (hx o) ∧
    (∀ y ∈ pay, ∃ g ∈ ρ.Y.s.sent o P vr b, g.nt = y.1 ∧ g.fp = y.2.1 ∧ o.H DomainTagNumber.stx g.text = y.2.2 ∧ (g.fp, g.nt.v, g.text) ∈ M.pay ∧ ∀ m ∈ ρ.who, (m.pg o P).1 = g.fp →
      g.j = m.j ∧ (Cr m.au m.vr g ∨ ∃ p : Nat, b.pairs[p]? = some (y.1.cm o, y.1.psi) ∧ ρ.Y.Bad o (ρ.Y.s.key o m.vr 0 0) m.j (ρ.Y.s.key o vr 1 0) y.2.1 (y.1.cm o) p b.toHd)) ∧
    sumV (q.acts true) = (M.pay.map fun y => (y.2.1.toNat : Int)).sum + sumV rest + chg.nt.v.toNat + b.fee.toNat + M.out
variable (o P) in
def Rel.txt (ρ : Rel R) (bs : List (Body W)) : List (Safe.Call W) :=
  (ρ.M.pay.map (·.2.2) ++ bs.flatMap fun b => (ρ.Y.s.sent o P (ρ.c.view o ρ.sd) b).map (·.text)).flatMap fun t => [(DomainTagNumber.stx, t)]
theorem Rel.Ok.wh {ρ : Rel R} (k : ρ.Ok F A d) : ρ.F.whole = true := let ⟨_, _, _, _, _, w, _⟩ := Table.press_inv k.pr; w
theorem Rel.Ok.dev {ρ : Rel R} (k : ρ.Ok F A d) : ∀ B ∈ ρ.T.dev, B.par.branch = ρ.F.q.hd.branch → B.par = F.at' ρ.t := forall_mem_map.2 fun b m e => (k.rows b m e).1
theorem Rel.Ok.mem {ρ : Rel R} (k : ρ.Ok F A d) : ρ.Y ∈ all A.tab := all_sub k.rd (row_all (mem_of_find?_eq_some k.pi))
theorem zip_lines {α β γ δ} (f : α → β) (g : α → γ) (e : List δ) : ∀ (u : List α) (ls : List δ), u.length ≤ ls.length →
    ((u.map fun a => (f a, g a)).zip (ls.take u.length ++ e)).map (fun y => (y.1.1, y.2)) = (u.map f).zip ls
  | [], _, _ => rfl
  | _ :: u, _ :: ls, h => congrArg (_ :: ·) (zip_lines f g e u ls (Nat.le_of_succ_le_succ h))
theorem Rel.Ok.facts {ρ : Rel R} (k : ρ.Ok F A d) : let Q := F.at' ρ.t; let r := ρ.r
    pressK o ρ.T.tab d ρ.sd R ρ.one ρ.sole ρ.T.dev ρ.ys ρ.gs ρ.c ρ.en ρ.ln ρ.own ρ.F ρ.x = some r ∧
    DefaultFormat.press o Q ρ.T.tab d ρ.sd R ρ.ys ρ.c ρ.en ρ.ln ρ.own ρ.F.q ρ.x = some ((((r.1.1.1, r.1.1.2.2.2.2.1, r.1.2.1), r.1.1.2.2.2.2.2), r.1.2.2), Pg.base r.2) := by
  obtain ⟨_, b, mb, e, p, _⟩ := Table.press_inv k.pr
  rw [(k.rows b mb e).2] at p
  obtain ⟨g, _⟩ := pressK_whole Table.dev_on p k.wh
  obtain ⟨Q, a, u⟩ := Option.bind_eq_some_iff.1 g
  have a := (Option.filter_eq_some_iff.1 a).1
  obtain ⟨Z, m, rfl⟩ := mem_map.1 (mem_of_find?_eq_some a)
  exact ⟨p, k.dev Z m (beq_iff_eq.1 (find?_some (p := fun Q : Par => Q.branch == ρ.F.q.hd.branch) a)) ▸ u⟩
theorem did_of {D H' Q HQ AQ Sg z} {Cr : W → W → Got W → Prop} {ρ : Rel R} {N' : Slot o (F.at' ρ.t) H'} {NQ : Slot o Q HQ} (c0 : Cx o P D) (c' : Cx o (F.at' ρ.t) D) (cq : Cx o Q D)
    (la : Lawful o A) (k : ρ.Ok F A d) (h : BOk AQ NQ Sg D z) (ag : Agree o P z.b ρ.F.q) (tx : ρ.r.1.1.1.txid = z.b.m o P)
    (dc : devC N'.sc (ρ.c.avk o d ρ.sd) ρ.F.q ++ calls o P ρ.Y ρ.ys ρ.who ⊆ D) (tc : ρ.txt o P [z.b] ⊆ D)
    (fd : ∀ au vr, ∀ g ∈ ρ.Y.scan o P au vr z.b, Cr au vr g) : ρ.Did o P d Cr z.b := by
  obtain ⟨p, pe⟩ := k.facts
  obtain ⟨B, a, _, pf, _, _, ep⟩ := pressK_iff.1 p
  have eB := k.dev B (mem_of_find?_eq_some a) (by simpa using find?_some a)
  have on : ∀ k, B.par.off k = false := eB ▸ c'.ok.on
  obtain ⟨⟨sr, ⟨-, -, cl⟩, ks, -⟩, -, pm, -, cp⟩ := sound_req a on p k.yes
  obtain ⟨_, _, _, _, ⟨tp, ln, -⟩, lf⟩ := limits Table.dev_on p k.yes
  have kk := fun y q => all_eq_true.1 (Bool.and_eq_true_iff.1 k.yes).2 y (ep ▸ mem_append_right _ q)
  have v : (ρ.F.tail o B.par).2 = ρ.M.out := beq_iff_eq.1 (Bool.and_eq_true_iff.1 (kk _ (mem_append_right _ (.head _)))).1
  have ap := (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 k.yes).1).1).1
  have io := into_spec c'.ok.on pe ap
  obtain ⟨fe, e, g⟩ := whole_shape on pf k.wh
  have p0 := (pressN_inv _ _ _ _ _ c'.ok.on (pressL_inv _ _ _ _ _ (c'.ok.on _) (press_inv pe).1).1).1
  have my := k.mem; have law := la.of my; have pi := k.pi; have hm := k.hm
  have fc : ∀ y ∈ ρ.ys, PS.fpC o ρ.Y.s y.a ⊆ D := fun y my _ s => dc (mem_append_right _ (mem_append_left _ (mem_flatMap.2 ⟨y.a, mem_append_left _ (mem_map_of_mem my), s⟩)))
  have f : (∀ x ∈ ρ.r.1.1.1.outs.zip ρ.r.1.1.2.2.2.2.1, PD.Delivered o P ρ.Y D (ρ.c.avk o d ρ.sd) (ρ.c.view o ρ.sd) z.b x.1 x.2 ∧ (x.2.fp = zero o → x.2.first = false) ∨ Vs.Void o x.1 x.2) ∧
      ρ.r.1.1.1.outs.length ≤ ρ.r.1.1.2.2.2.2.1.length ∧ ∀ n, ρ.r.1.1.1.chg = some n → ∃ g ∈ ρ.Y.s.change o P (ρ.c.avk o d ρ.sd) (ρ.c.view o ρ.sd) z.b, g.nt = atFee n z.b.fee.toNat := by
    obtain ⟨v, rfl⟩ := c0.par cq
    have p1 := p0; simp only [ChainCircuits.press, BranchPress.chkB_eq pi, ite_true] at p1
    exact Vs.pressed cq c' law h p1 (append_subset.1 dc).1 fc tx
  generalize z.b = b at *
  clear kk k ap p pe ep a
  obtain ⟨t, T', sd, en, c, _, one, sole, ys, gs, l0, own, ⟨q, _, _, l⟩, x, ⟨r, ps⟩, M, who, Y, _⟩ := ρ; cases g
  dsimp only at *
  obtain ⟨s, ls, ss, -, p2, -, p4, -, p6, rfl⟩ := (pressF_iff on fe e).1 pf
  rw [tail_solo fe] at v
  rw [eB] at *
  obtain ⟨u, fu⟩ := Option.isSome_iff_exists.1 fe
  obtain ⟨n, cn, nv⟩ : ∃ n, q.chg o P = some n ∧ n.v = u.2.2.1 := ⟨_, by rw [SReq.chg, fu]; rfl, rfl⟩
  obtain ⟨c1, c2, c3⟩ := ag.chg n cn
  have nt := ag.whole p6
  have cp := cp u fu
  simp only [FReq.tail, fu, FReq.sh, FReq.sh?, find?_nil, Option.map_none, Option.getD_none, Sh.x, map_nil, sum_nil] at cp
  simp only [SReq.display, fu, Option.map_some, Option.getD_some] at c2
  obtain ⟨f3, f2, f1⟩ := f
  obtain ⟨gc, g1, g2⟩ := f1 n cn
  generalize map (fun y : ChainCircuits.Shown W => { y with kept := c.own o (F.at' t) l0 q && y.kept }) ls = ls' at *
  generalize hL : FReq.lines o (F.at' t) ⟨q, [], none, l⟩ ls' = L at pm
  have zl : L.map (fun y => (y.1.1, y.2)) = (q.acts false).zip ls' := by
    rw [← hL, FReq.lines, FReq.pays, e, map_nil, append_nil]; exact zip_lines _ _ _ _ _ (by simpa [SReq.display, SReq.acts, FReq.outs] using f2)
  have mz : ∀ y ∈ L, (y.1.1, y.2) ∈ (q.acts false).zip ls' := fun y m => zl ▸ mem_map_of_mem m
  have pr : ((L.filter (named o)).map fun y => (y.1.1, y.2.fp, y.2.text)).map (·.1) ++ (L.filter (!named o ·)).map (·.1.1) ~ q.acts false := by
    rw [map_map]; exact (map_append ..).symm ▸ ((filter_append_perm _ L).map (·.1.1)).trans (.of_eq (by have := congrArg (map (·.1)) zl; rwa [map_map, map_fst_zip (l₁ := q.acts false) (l₂ := ls') f2] at this))
  have vb : toInt b.vbal = M.out := by rw [← v, ag.hd]
  refine ⟨⟨sr, ag.hd, ks, by rw [← ln, ag.hd], vb, by dsimp only; omega, lf.imp (ag.hd ▸ ·) fun ⟨y, m, w⟩ => ?_, ⟨s, ag.hd ▸ p2, tp _ rfl⟩,
    io.imp (sr ▸ ·) (·.resolve_right fun w => by cases cn.symm.trans w.1), p6, cl⟩, gc, _, _, g2 ▸ c1, sr ▸ fd _ _ _ (Vs.mem_scan.2 (.inr (.inr g1))), pr, ?_, fun _ m => ?_,
    by rw [map_map]; exact pm, fun _ m => ?_, ?_⟩
  · have := UInt64.le_iff_toNat_le.1 (ag.win y m); dsimp only; omega
  · have := ag.outs; rw [e, map_nil, append_nil] at this; exact (pr.map _).subperm.trans this
  · obtain ⟨y, m', rfl⟩ := mem_map.1 m; obtain ⟨m, g⟩ := mem_filter.1 m'
    refine (f3 _ (mz y m)).imp (fun t => ?_) fun t => ⟨t.1, t.2.1⟩
    obtain ⟨u, a, e⟩ := t.1.1 (.inr (by cases h : y.2.first; rfl; exact h ▸ t.2 (by simpa [named, h] using g)))
    exact ⟨u, e, sr ▸ fd _ _ _ a⟩
  · obtain ⟨y, m', rfl⟩ := mem_map.1 m; have m := mz y (mem_filter.1 m').1
    have nz : y.2.fp ≠ zero o := bne_iff_ne.1 (Bool.and_eq_true_iff.1 (mem_filter.1 m').2).2
    obtain ⟨g, g0, g3, g4, g5, g6⟩ := ((f3 _ m).resolve_right fun w => nz (congrArg (·.fp) w.2.2)).1.2.resolve_left fun w => nz w.1
    refine ⟨g, g0, g3, g4, g5, ?_, fun w mw e => ?_⟩
    · obtain ⟨⟨a1, a2, a3⟩, ma, ea⟩ := mem_map.1 (pm.subset (mem_map_of_mem m'))
      simp only [hx, Line.says, Prod.mk.injEq] at ea
      have := (c0.nc.args (tc (mem_flatMap.2 ⟨_, mem_append_left _ (mem_map_of_mem ma), .head _⟩))
        (tc (mem_flatMap.2 ⟨_, mem_append_right _ (mem_flatMap.2 ⟨_, .head _, mem_map_of_mem g0⟩), .head _⟩)) (ea.2.2.trans g5.symm)).2
      rw [g3, g4, ← this]; exact ea.1 ▸ ea.2.1 ▸ ma
    obtain ⟨h2, h1⟩ := hm w mw
    have lj : (w.Z.adr o P w.au w.vr w.j).j < 2 ^ 128 := by
      have : (w.Z.adr o P w.au w.vr w.j).j = w.j := by cases w.Z <;> rfl
      rw [this]; exact (la.of h2).lt h1
    have kw : PS.fpC o w.Z.s (w.Z.adr o P w.au w.vr w.j) ⊆ D := fun _ s => dc (mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨w, mw, s⟩)))
    have e := (e.trans g4).symm
    obtain rfl := la.one _ my _ h2 (BranchPress.line_par c' law pi p0 (append_subset.1 dc).1 fc kw lj m e)
    have t := g6 _ _ _ h1 kw e
    exact ⟨t.1, (t.2.2 (fun j _ => some ((pakV o w.au w.vr j).pk o P)) (congrArg some Vs.adr_pk.symm)).imp_left fun r => fd _ _ _ (Vs.mem_scan.2 (.inl r))⟩
  · have a := psum (pr.map fun n => (n.v.toNat : Int)); have g := psum (pm.map fun y => (y.2.1.toNat : Int))
    have c3 := UInt64.le_iff_toNat_le.1 c3; have := n.v.toNat_lt
    simp only [g2, SReq.net, cn, e, sumV, map_map, map_append, sum_append, Function.comp_def, hx, Line.says, Option.toList_some, map_cons, map_nil, sum_cons, sum_nil, atFee, UInt64.toNat_ofNat'] at a g nt ⊢
    omega
/-- the pages of a press fit the screen (texts have the wire's length: getYs), so its bytes have one reading -/
theorem press_fit {T : Table W} {sd occ one sole ys gs c en ln own G x r k} (h : T.press o sd R occ one sole ys gs c en ln own G x = some r)
    (tl : ∀ y ∈ ys ++ gs.map (·.1), y.text.length = k) : ∀ p ∈ r.2, ScreenPages.Fit k p := fun p m => by
  obtain ⟨_, b, _, _, u, _, _, f⟩ := Table.press_inv h
  obtain ⟨B, _, _, _, ps, v, e⟩ := pressK_iff.1 u
  have f := f p m
  have w {y} (a : Pg.pg y ∈ ps.flatten) : ∃ z l, page o B.par (ys ++ if G.q.conds = [] then [] else gs.map (·.1)) z = some l ∧ y ∈ l := by
    obtain ⟨l, a, g⟩ := mem_flatten.1 a; obtain ⟨n, v⟩ := PS.mapM_zip.1 v
    obtain ⟨i, li, rfl⟩ := getElem_of_mem a
    obtain ⟨l, t, q⟩ := Option.map_eq_some_iff.1 (v (_, _) (mem_of_getElem? (getElem?_zip_eq_some.2 ⟨getElem?_eq_getElem (n ▸ li), getElem?_eq_getElem li⟩)))
    refine ⟨_, l, t, ?_⟩; dsimp only at q; rw [← q] at g; split at g <;> simpa using g
  rw [e] at m
  obtain ⟨⟨_, _, t, n⟩ | _ | _ | t⟩ | _ := p
  any_goals trivial
  any_goals simp [FReq.info, - mem_flatten] at m
  · obtain ⟨_, _, rfl, rfl⟩ | m | ⟨_, _, _, _, _, m⟩ := m
    · exact ⟨c.t.toNat_lt, of_decide_eq_true f⟩
    · obtain ⟨z, l, a, g⟩ := w m; unfold page at a; split at a; cases a; simp at g
      split at a; cases a; simp at g
      obtain ⟨y, u, rfl⟩ := Option.map_eq_some_iff.1 a; simp at g
    · split at m <;> cases m
  · obtain m | ⟨_, _, _, _, _, m⟩ := m
    · obtain ⟨z, l, a, g⟩ := w m; unfold page at a; split at a; cases a; simp at g
      split at a; cases a; simp at g
      obtain ⟨y, u, rfl⟩ := Option.map_eq_some_iff.1 a
      obtain rfl : t = y.text := by simpa using g
      refine tl y ((mem_append.1 (mem_of_find?_eq_some u)).elim (mem_append_left _) fun u => ?_); split at u; cases u; exact mem_append_right _ u
    · split at m <;> cases m
  · exact fun n q => of_decide_eq_true (all_eq_true.1 f n q)
/-- N: honest notes with their policies; L: all releases of their devices -/
def hon (o : Ops W) (d : Nat) (N : List (HN W × Quo W)) (L : List (Rel R)) : Hon W := ⟨N, L.map fun ρ => ((ρ.t, ρ.c.key), ρ.c.avk o d ρ.sd, ρ.F.q)⟩
variable (F d) in
def relC (bs : List (Body W)) (J : Nat) (N : List (HN W × Quo W)) (L : List (Rel R)) : List (Safe.Call W) := (hon o d N L).calls d F J ++ L.flatMap fun ρ => calls o P ρ.Y ρ.ys ρ.who ++ (ρ.txt o P bs ++ ((ρ.sd, ρ.c) :: ρ.cards).flatMap fun e => cardC o d e.1 e.2)
variable (o P Hs d) in
/-- (1) A mined body with a released txid did the act, under the view root that the account's policy and cards name; its inputs are distinct leaves, and honest ones are spent here. (2) A body that shows the nullifier of an honest note
    carries max(1, t) member signatures on one message; each left in a release for this account and txid, all of whose twins list the note, or left in no release (key lost or forged). -/
def Screened (Cr : W → W → Got W → Prop) (Ver : W × W → Prop) (J : Nat) (ch : List (Blk W × List (Mt W))) (N : List (HN W × Quo W)) (L : List (Rel R)) : Prop :=
  ∀ b ∈ Safe.bodies (ch.map (·.1)), (∀ ρ ∈ L, ρ.F.q.hd.m o P = b.m o P → (ρ.Did o P d Cr b ∧ (∀ x ∈ N, x.1.1.au = ρ.M.src → o.H DomainTagNumber.hv [ρ.c.view o ρ.sd] = x.2.hv) ∧
      ∀ e ∈ ρ.cards, e.2.avk o d e.1 = ρ.M.src → e.2.view o e.1 = ρ.c.view o ρ.sd) ∧ (ρ.F.q.acts true).Nodup ∧ ∀ n ∈ ρ.F.q.acts true, n.cm o ∈ leafs o ch ∧
      ∀ x ∈ N, x.1.2 = n → ∃ g ∈ b.pairs, x.1.hit o P Hs J g = true) ∧
    ∀ x ∈ N, x.1.2.cm o ∈ leafs o ch → ∀ g ∈ b.pairs, x.1.hit o P Hs J g = true → ∃ m : U × U, let s := msgOf (val o) P (b.m o P) m.1 m.2
      Safe.Met x.2 fun k => Ver (k, s) ∧ ∀ ρ ∈ L, (k, s) ∈ ρ.r.1.2.1 → ρ.F.q.hd = b.toHd ∧
        ∀ ρ' ∈ L, ρ'.F.q.hd = b.toHd → ρ'.F.q.tau = none → ρ'.M.src = x.1.1.au ∧ x.1.2 ∈ ρ'.F.q.acts true
variable (F A) in
/-- Row g is found from (au, vr) and the chain. It is credited, and in the wallet of every seed whose single account this is, enrolled under any earlier table;
    or a body shows its nullifier (then the second case of Screened). -/
def Kept (J : Nat) (ch : List (Blk W × List (Mt W))) (ms : List (Nat × Nat × W × U)) (au vr : W) (g : Got W) : Prop :=
  let a := archS o P Hs F.sch (ch.map (mb o)); let bs := ch.map (·.1)
  g ∈ DefaultFormat.found o P A.tab bs ms au vr ∧ g.nt.pk = (pakV o au vr g.j).pk o P ∧ g.nt.cm o ∈ leafs o ch ∧
  ((g.nt ∈ A.credit o Hs P bs ms a au vr ∧ ∀ (T0 : Table W) KL sd br LZ lz i c en, T0.rows ⊆ A.rows → T0.cap ≤ A.cap → T0.enrol o KL sd br LZ lz (.inl i) = some (c, en) →
      (∀ b ∈ T0.at? br, c.avk o b.d sd = au) → c.view o sd = vr → (i, g.nt) ∈ A.wallet o Hs KL sd P bs ms a) ∨
    ∃ b ∈ Safe.bodies bs, ∃ w ∈ b.pairs, HN.hit o P Hs J (pakV o au vr g.j, g.nt) w = true)
theorem kept_of (on : ∀ k, P.off k = false) {J ch ms s au vr g V b} (hJ : P.x ch.length < J) (cs : ChainS o P Hs F.sch (ch.map (mb o)) s) (mv : V ∈ all A.tab)
    (hb : b ∈ Safe.bodies (ch.map (·.1))) (h : g ∈ V.scan o P au vr b) : Kept F A J ch ms au vr g := by
  obtain ⟨bl, m1, m2⟩ := mem_flatMap.1 hb
  obtain ⟨y, my, rfl⟩ := mem_map.1 m2
  obtain ⟨u, mu, rfl⟩ := mem_map.1 (mem_reverse.1 m1)
  obtain ⟨p, q⟩ := Vs.scan_sound on h
  have f : g ∈ DefaultFormat.found o P A.tab (ch.map (·.1)) ms au vr := mem_append_left _ (PD.mem_found.2 ⟨V, mv, .inl ⟨_, mem_map_of_mem mu, y, my, h⟩⟩)
  have l : ∃ l ∈ leavesM (ch.map (mb o)), g.nt.cm o ∈ l := ⟨_, mem_map_of_mem (mem_reverse.2 (mem_map_of_mem mu)), mem_append_left _ (mem_flatMap.2 ⟨y, my, q⟩)⟩
  refine ⟨f, p, mem_flatten.2 l, ?_⟩
  cases e : (archS o P Hs F.sch (ch.map (mb o))).live o P Hs ((pakV o au vr g.j).mkk o P g.nt)
  · simp only [Arch.live, cs.arch.2.1, viewsM, all_eq_false, Bool.not_eq_true, mem_map, mem_reverse, bne_eq_false_iff_eq, length_map, length_reverse] at e
    obtain ⟨_, ⟨_, ⟨u, mu, rfl⟩, rfl⟩, _, mg, e⟩ := e
    obtain ⟨y, my, mg⟩ := mem_flatMap.1 mg
    obtain ⟨w, mw, rfl⟩ := mem_map.1 mg
    obtain ⟨i, li, e⟩ := mem_map.1 (mem_of_getElem? e)
    exact .inr ⟨y.1, mem_flatMap.2 ⟨u.1, mem_reverse.2 (mem_map_of_mem mu), mem_map_of_mem my⟩, w, mw,
      any_eq_true.2 ⟨i, mem_range.2 (by have := mem_range.1 li; omega), Bool.or_eq_true_iff.2 (.inl (beq_iff_eq.2 e.symm))⟩⟩
  · have c : g.nt ∈ A.credit o Hs P (ch.map (·.1)) ms (archS o P Hs F.sch (ch.map (mb o))) au vr := mem_eraseDups.2 (mem_map_of_mem (mem_filter.2 ⟨f, by
      simp only [accept, on, e, cs.arch.2.2, Bool.false_or, Bool.and_true, Bool.and_eq_true, beq_iff_eq, any_eq_true, contains_iff_mem]; exact ⟨p, l⟩⟩))
    exact .inl ⟨c, fun T0 _ _ _ _ _ _ _ _ s le e a v => let ⟨b, u, r⟩ := Table.restore s le e; r (a b u ▸ v ▸ c)⟩
/-- from the witness of any end theorem (bytesQuad, nodeQuad, span_all) -/
theorem screened {Ver D D2 J ch N s ms} {L : List (Rel R)} (la : Lawful o A) (ok : ∀ ρ ∈ L, ρ.Ok F A d) (nt : ∀ x ∈ N, x.1.2.pk = x.1.1.pk o P ∧ x.2.au o d = x.1.1.au)
    (k : relC F d (Safe.bodies (ch.map (·.1))) J N L ⊆ D) (hJ : P.x ch.length < J) (cs : ChainS o P Hs F.sch (ch.map (mb o)) s) (w : WitClean F (SgQ o d 1 Ver D) ch D D2) :
    Screened o P Hs d (Kept F A J ch ms) Ver J ch N L := by
  have on : ∀ k, P.off k = false := w.elim fun _ w => w.1.ok.on
  have rn := fun (ρ : Rel R) (m : ρ ∈ L) => have p := (pressL_inv _ _ _ _ _ ((F.ok ρ.t).on _) (DefaultFormat.press_inv (ok ρ m).facts.2).1).1; press_run (Q := F.p ρ.t) on p
  have ws := Hon.words (h := hon o d N L) ⟨nt, forall_mem_map.2 fun ρ m => (rn ρ m).1⟩ (append_subset.1 k).1 hJ w
  have lg : ∀ ρ ∈ L, (ρ.c.avk o d ρ.sd, ρ.F.q) ∈ (hon o d N L).runs.map (·.2) := fun ρ m => mem_map_of_mem (mem_map_of_mem m)
  obtain ⟨nc2, c, Z, zb, H, _⟩ := w
  intro b hb
  have did : ∀ ρ ∈ L, ρ.F.q.hd.m o P = b.m o P → ρ.Did o P d (Kept F A J ch ms) b := fun ρ m e => by
    have ag := (ws.tile b hb _ (lg ρ m) e).1; have r := ok ρ m
    obtain ⟨z, mz, ez⟩ := mem_map.1 (zb ▸ hb)
    subst ez
    have dc : devC ((F.N ρ.t).split _ nc2).sc (ρ.c.avk o d ρ.sd) ρ.F.q ++ calls o P ρ.Y ρ.ys ρ.who ⊆ D := append_subset.2
      ⟨fun _ q => k (mem_append_left _ (mem_append_right _ (mem_flatMap.2 ⟨_, mem_map_of_mem m, q⟩))), fun _ q => k (mem_append_right _ (mem_flatMap.2 ⟨ρ, m, mem_append_left _ q⟩))⟩
    have tx : ρ.r.1.1.1.txid = z.b.m o P := by
      obtain ⟨B, mb, br, p, _⟩ := pressK_F r.facts.1
      obtain ⟨_, _, dp, _⟩ := pressF_inv (Table.dev_on B mb) p; rw [dp, r.dev B mb br]; exact e
    refine did_of c (cx (F := F) c ρ.t) (cx (F := F) c z.t) la r (H.body z mz).1 ag tx dc (fun _ q => k (mem_append_right _ (mem_flatMap.2 ⟨ρ, m, mem_append_right _ (mem_append_left _ ?_)⟩)))
      fun _ _ _ => kept_of on hJ cs r.mem hb
    obtain ⟨t, a, q⟩ := mem_flatMap.1 q
    exact mem_flatMap.2 ⟨t, (mem_append.1 a).elim (mem_append_left _) fun a => mem_append_right _ (mem_flatMap.2 ⟨_, hb, by simpa using a⟩), q⟩
  have cd : ∀ ρ ∈ L, ∀ e ∈ (ρ.sd, ρ.c) :: ρ.cards, cardC o d e.1 e.2 ⊆ D := fun ρ m e q _ u =>
    k (mem_append_right _ (mem_flatMap.2 ⟨ρ, m, mem_append_right _ (mem_append_right _ (mem_flatMap.2 ⟨e, q, u⟩))⟩))
  refine ⟨fun ρ m e => ⟨⟨did ρ m e, fun x mx a => ?_, fun y my a => ?_⟩, ?_, fun n q => (ws.listed b hb _ (lg ρ m) e n q).imp_right fun g x mx => g _ (mem_map_of_mem mx)⟩, fun x m l g mg e => ?_⟩
  · have := (c.nc.args (cd ρ m _ (.head _) (.tail _ (.head _))) (k (mem_append_left _ (mem_append_left _ (mem_flatMap.2 ⟨x, mx, mem_append_right _ (.head _)⟩))))
      ((did ρ m e).1.1.trans (a.symm.trans (nt x mx).2.symm))).2
    exact (cons.inj (cons.inj (cons.inj this).2).2).1
  · have u := cd ρ m _ (.tail _ my); have w := cd ρ m _ (.head _)
    have := (c.nc.args (u (.tail _ (.head _))) (w (.tail _ (.head _))) (a.trans (did ρ m e).1.1.symm)).2
    exact (cons.inj (c.nc.args (u (.tail _ (.tail _ (.head _)))) (w (.tail _ (.tail _ (.head _)))) (cons.inj (cons.inj (cons.inj this).2).2).1).2).1
  · simpa using (ws.joint b hb [_] (cons_subset.2 ⟨lg ρ m, nil_subset _⟩) (forall_mem_singleton.2 e) (by simpa [rng] using nodup_range')).2
  obtain ⟨lo, hi, sg, u⟩ := ws.theft _ (mem_map_of_mem m) l b hb g mg e
  refine ⟨(lo, hi), (sg x m (nt x m).2).imp fun _ v => ⟨v, fun ρ mr q => ?_⟩⟩
  obtain ⟨t, q⟩ := (rn ρ mr).2 _ q
  have q := (Prod.mk.inj q).2.symm; have hd := (u _ (lg ρ mr) t q).2.1.hd
  refine ⟨hd, fun ρ' m' hd' t' => ?_⟩
  have a := Bool.and_eq_true_iff.1 (ok ρ mr).wh; have a' := Bool.and_eq_true_iff.1 (ok ρ' m').wh
  have := u _ (lg ρ' m') t' (by rw [← q]; simp only [SReq.msg, beq_iff_eq.1 a.1, beq_iff_eq.1 a.2, beq_iff_eq.1 a'.1, beq_iff_eq.1 a'.2, hd', show ρ.F.q.hd = _ from hd])
  exact ⟨(did ρ' m' (by rw [hd'])).1.1.symm.trans this.1, this.2.2⟩
end
variable {net : UInt64} {chid pk : W4} {Kp : List U → W4} {P : Par} {d : Nat} {v : Nat → Dial} (k : DialOk P v) {ch : List (Blk W4 × List (Mt W4))}
/-- from chain bytes; the end is device_end -/
theorem screen_end {Ver X} (tr : Safe.AllTrue (famQ net chid pk Kp d k) Ver X) {B} (hB : Tg B) {Lm} {Lb : LaneB W4} {Check xs} {s : St W4 (Win W4 × Ch W4) × Lb.S}
    (h : AcceptedN (opsQuadK net chid pk Kp) P ((v 0).h P) (famQ net chid pk Kp d k).sch Lm Lb Check xs ch s) {R A N ms} {L : List (Rel R)} :
    let o := opsQuadK net chid pk Kp; let F := famQ net chid pk Kp d k; let J := P.x ch.length + 2; let H0 := (v 0).h P
    let C := clear1 F ch ++ (stmtC (o := o) F.at' Lm ch ++ (B ++ relC F d (Safe.bodies (ch.map (·.1))) J N L))
    Lawful o A → (∀ ρ ∈ L, ρ.Ok F A d) → (∀ x ∈ N, x.1.2.pk = x.1.1.pk o P ∧ x.2.au o d = x.1.1.au) → (NC o.H (zero o) B → LaneRun o P Lb (xs.map (·.2.1)) ch s.2 → Safe.Fresh ch) →
    (NC o.H (zero o) (C ++ X.flatMap (cl1 d F)) → Safe.Knows o F.at' Lm Check (xs.map (·.2.2)) ch (Ans o X Lm)) →
    OrBreak Kp (fun c => lanesQuad pk c.1 c.2) o.H (zero o) (clear2 F ch) X (cl2 F) (OrBreak ByteBridge.hash (b3in net chid) o.H (zero o) C X (cl1 d F)
      (Screened o P H0 d (Kept F A J ch ms) Ver J ch N L)) := fun la ok nt fr kn =>
  (bytesQuad k tr (Tg_app.2 ⟨hB, Tg_app.2 ⟨Hon.tg (scQuad k) _ _, Tg_flat fun _ => Tg_app.2 ⟨Tg_app.2 ⟨Tg_flat fun _ => by unfold PS.fpC; tg, Tg_flat fun _ => by unfold PS.fpC; tg⟩, Tg_app.2 ⟨Tg_flat fun _ => by tg, Tg_flat fun _ => by unfold cardC; tg⟩⟩⟩⟩) h.split.1 fun nc =>
    ⟨fr (nc.mono fun _ m => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_left _ m)))) h.split.2,
      (kn nc).imp fun t y ⟨e, m, it⟩ => hasQuad k tr nc m (by cases e <;> exact it)⟩).imp (·.imp (screened la ok nt
    (fun _ u => mem_append_left _ (mem_append_right _ (mem_append_right _ (mem_append_right _ u)))) (by omega) h.split.1.toNode.split.1))
/-- a table whose rows list one version alone is Lawful once ok -/
theorem lawful_single (Ka) (Kb : PD W4) {A : Table W4} (ok : A.ok = true) (m : ∀ b ∈ A.rows, b.memo = [(vsDf Ka, true)]) : Lawful (opsQuadK net chid pk Kp) A :=
  have e : ∀ V ∈ all A.tab, V = vsDf Ka := fun _ h => by obtain ⟨b, u, y, w, rfl⟩ := mem_all.1 h; rw [m b u] at w; cases mem_singleton.1 w; rfl
  have L := laws (net := net) (chid := chid) (pk := pk) (Kp := Kp) Ka Kb _ (.head _)
  ⟨ok, fun V h => e V h ▸ ⟨L.xor, L.un⟩, fun V h Z g _ => (e V h).trans (e Z g).symm⟩
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.press_fit
#print axioms LedgerRules.ChainCircuits.DevicePress.show_who
#print axioms LedgerRules.ChainCircuits.DevicePress.screened
#print axioms LedgerRules.ChainCircuits.DevicePress.screen_end
