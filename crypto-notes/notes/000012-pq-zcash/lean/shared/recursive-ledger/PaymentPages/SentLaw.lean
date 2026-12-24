import PaymentPages.PageLaw
/-! SentLaw: what k's Sent and lane view list for a drawn, mined tx is what the pages said. -/
set_option linter.unusedSimpArgs false
namespace LedgerRules.HushGames.OnceLinks
open List LedgerRules.ChainCircuits LedgerRules.ChainCircuits.TransparentLane LedgerRules.Safe LedgerRules.ChainCircuits.DevicePress LedgerRules.ChainCircuits.DefaultFormat LedgerRules.ChainCircuits.SingleDevice
variable (S : Setup) (k : Key)
def sentP (n : Nat) (t : Body W4) : List (To W4) := (((DefaultFormat.all S.T.tab).flatMap (·.s.sent S.o (br S n).par k.vr t)).eraseDups.filter (·.j < 2 ^ 127)).map fun g => (g.fp, g.nt.v.toNat, g.text)
def sentOf (n : Nat) (x : Tx) : List (To W4) := x.body.toList.flatMap (sentP S k n) ++ ((x.sec.toList.flatMap (·.2.2.outs)).filter (!k.coin S ·)).map (toL S)
variable {S} in
def SentLaw {P : Prog (net S)} (E : Env (net S)) (U : Univ P) : Prop := ∀ {c b k x p q z a}, U.ch (b :: c) → Hon U E k → x ∈ txsOf S b → Drew U E p q (.pay z 0) a → z.src = k.au → P.about q = x.id →
  (sentOf S k c.length x).filter (·.2.1 != 0) ~ z.to.filter (·.2.1 != 0)
/-- the card is k's, and k's lane text has one leaf -/
def TieS (seed : Nat) (br : U) (a : Ask) : Prop := ∀ u ∈ a.card, u.1.view S.o (acctSeed S.net seed) = k.vr ∧ ∀ l ∈ a.lq, ∀ B ∈ S.T.at? br, ∀ t ∈ l.text S.net S.o seed B u.1 u.2,
  t = ⟨0, 0, 1, 0, []⟩ ∧ k.z = none ∨ k.z = some t ∧ t.th' = 0
variable {S k}
theorem sent_pool {Sg D D2 BL Sh b c R bd n} {ρ : Rel R} (G : Ground S Sg D D2 BL Sh (b :: c)) (la : Lawful S.o S.T) (mb : bd ∈ bodies S b) (ok : ρ.Ok G.F S.T S.b0.d)
    (tx : ρ.F.q.hd.m S.o S.b0.par = bd.m S.o S.b0.par) (kc : readC S k bd ⊆ D) (k2 : relC1 S G.F ρ bd ⊆ D) (sr : ρ.M.src = k.au) (vw : ρ.c.view S.o ρ.sd = k.vr) :
    ρ.F.q.hd = bd.toHd ∧ (sentP S k n bd).filter (·.2.1 != 0) ~ (ρ.M.pay.map toP).filter (·.2.1 != 0) := by
  simp only [relC1, append_subset] at k2
  have cx0 := G.cx; have on := cx0.ok.on; have c' := Fam.cx (F := G.F) cx0 ρ.t
  obtain ⟨hb, nd⟩ := G.body (.head _) mb
  have p1 := (pressL_inv _ _ _ _ _ (c'.ok.on _) (DefaultFormat.press_inv ok.facts.2).1).1
  have rn : Ran S.o S.b0.par D (ρ.c.avk S.o S.b0.d ρ.sd, ρ.F.q) := by
    obtain ⟨⟨_, _, _, _, s, e⟩, -⟩ := press_run (Q := G.F.p ρ.t) on p1
    have := cx0.ran (N := G.F.N ρ.t) c' s (e ▸ k2.1.1.1); rwa [e] at this
  have ag := ((G.w.words (Hn := []) nofun (forall_mem_singleton.2 rn) (Nat.lt_succ_self _)).tile _ hb _ (.head _) tx).1
  have fc : ∀ y ∈ ρ.ys, PS.fpC S.o ρ.Y.s y.a ⊆ D := fun y my _ s => k2.1.1.2 (mem_append_left _ (mem_flatMap.2 ⟨y.a, mem_append_left _ (mem_map_of_mem my), s⟩))
  obtain ⟨B, mB, br, p, _⟩ := pressK_F ok.facts.1
  have cd := (whole_shape (Table.dev_on B mB) p ok.wh).2.1
  have tx' : ρ.r.1.1.1.txid = bd.m S.o S.b0.par := by obtain ⟨_, _, dp, _⟩ := pressF_inv (Table.dev_on B mB) p; rw [dp, ok.dev B mB br]; exact tx
  have ⟨did, dl, ll⟩ : ρ.Did S.o S.b0.par S.b0.d (fun _ _ _ => True) bd ∧ (∀ x ∈ ρ.r.1.1.1.outs.zip ρ.r.1.1.2.2.2.2.1, x.1.v = 0 ∨ (∃ g ∈ ρ.Y.s.change S.o S.b0.par (ρ.c.avk S.o S.b0.d ρ.sd) k.vr bd, g.nt = x.1) ∨
      ∃ g ∈ ρ.Y.s.sent S.o S.b0.par k.vr bd, g.nt = x.1 ∧ g.fp = x.2.fp) ∧ ρ.r.1.1.1.outs.length ≤ ρ.r.1.1.2.2.2.2.1.length := by
    obtain ⟨nc2, c0, Z, zb, H, _⟩ := G.w
    obtain ⟨z, mz, rfl⟩ := mem_map.1 (zb ▸ hb)
    have p0 := (pressN_inv _ _ _ _ _ c'.ok.on p1).1; simp only [ChainCircuits.press, BranchPress.chkB_eq ok.pi, ite_true] at p0
    have f := Vs.pressed (N' := G.F.N ρ.t) (Fam.cx (F := G.F) c0 z.t) c' (la.of ok.mem) (H.body z mz).1 p0 k2.1.1.1 fc tx'
    rw [vw] at f
    exact ⟨did_of (N' := G.F.N ρ.t) c0 c' (Fam.cx (F := G.F) c0 z.t) la ok (H.body z mz).1 ag tx' (append_subset.2 k2.1.1) k2.1.2 fun _ _ _ _ => trivial,
      fun x m => (f.1 x m).elim (fun t => .inr (t.1.2.imp (·.2) fun ⟨g, a, b, c, _⟩ => ⟨g, a, b, c⟩)) (.inl ·.1), f.2.1⟩
  have ap := outs_apart did nd
  obtain ⟨⟨av, hd, -, -, -, -, -, -, -, z0, -⟩, chg, pay, rest, -, -, po, -, -, pm, hp, -⟩ := did
  rw [av, sr] at dl; rw [vw] at hp k2
  obtain ⟨eo, lp, lf⟩ := lines_of (N' := G.F.N ρ.t) c' la ok k2.1.1.1
  haveI : Nonempty (Got W4) := ⟨chg⟩
  choose! f f1 f2 f3 f4 f5 f6 using hp
  have pg : (pay.map f).map (fun g => (g.fp, g.nt.v, g.text)) ~ ρ.M.pay := perm_inj (forall_mem_map.2 (forall_mem_map.2 f5)) (fun a ma a' ma' e => by
      simp only [DevicePress.hx, Prod.mk.injEq] at e
      exact Prod.ext e.1 (Prod.ext e.2.1 (cx0.nc.args (k2.1.2 (mem_flatMap.2 ⟨_, mem_append_left _ (mem_map_of_mem ma), .head _⟩)) (k2.1.2 (mem_flatMap.2 ⟨_, mem_append_left _ (mem_map_of_mem ma'), .head _⟩)) e.2.2).2))
    (.trans (.of_eq (by rw [map_map, map_map]; exact map_congr_left fun u m => by simp [DevicePress.hx, f2 u m, f3 u m, f4 u m])) pm)
  have en : (pay.map f).map (·.nt) = pay.map (·.1) := by rw [map_map]; exact map_congr_left f2
  rw [← en] at po
  have hs : ∀ g ∈ pay.map f, g ∈ ρ.Y.s.sent S.o S.b0.par k.vr bd := forall_mem_map.2 f1
  generalize pay.map f = Gs at pg po hs
  have kv := fun V (mv : V ∈ DefaultFormat.all S.T.tab) => append_subset.1 fun _ z => kc (mem_flatMap.2 ⟨V, mv, z⟩)
  have v0 {v : U} : (v.toNat != 0) = (v != 0) := Bool.eq_iff_iff.2 (by simp only [bne_iff_ne, ne_eq, ← UInt64.toNat_inj]; rfl)
  generalize eA : (((DefaultFormat.all S.T.tab).flatMap (·.s.sent S.o S.b0.par k.vr bd)).eraseDups.filter (·.j < 2 ^ 127)).filter (·.nt.v != 0) = A
  have mA {g} : g ∈ A ↔ ((∃ V ∈ DefaultFormat.all S.T.tab, g ∈ V.s.sent S.o S.b0.par k.vr bd) ∧ g.j < 2 ^ 127) ∧ g.nt.v ≠ 0 := by
    simp only [← eA, mem_filter, mem_eraseDups, mem_flatMap, decide_eq_true_eq, bne_iff_ne]
  have nA : A.Nodup := eA ▸ ((nodup_eraseDups _).filter _).filter _
  have s1 : Gs.filter (·.nt.v != 0) <+~ A := subperm_of_subset ((((nodup_append.1 ((po.nodup_iff).2 (nodup_cons.1 ap).2.of_map)).1).of_map).filter _) fun g m => by
    obtain ⟨m, t⟩ := mem_filter.1 m
    exact mA.2 ⟨⟨⟨_, ok.mem, hs g m⟩, pay_pub (N' := G.F.N ρ.t) cx0 c' la ok (append_subset.2 k2.1.1) k2.2 (hs g m) (pg.subset (mem_map_of_mem m))⟩, bne_iff_ne.1 t⟩
  have s2 : A.map (·.nt) <+~ (((ρ.r.1.1.1.outs.zip ρ.r.1.1.2.2.2.2.1).filter fun x => x.2.first && x.2.fp != zero S.o).filter (·.1.v != 0)).map (·.1) :=
    subperm_of_subset ((nodup_map_iff_inj_on nA).2 fun g m g' m' e => let ⟨⟨⟨V, a, u⟩, _⟩, _⟩ := mA.1 m; let ⟨⟨⟨V', a', u'⟩, _⟩, _⟩ := mA.1 m'
      (PD.once on cx0.nc cx0.num (kv V a).1 (kv V' a').1 (.inr u) (.inr u') (by rw [e])).1) (forall_mem_map.2 fun g m => by
    obtain ⟨⟨⟨V, a, u⟩, j⟩, t⟩ := mA.1 m; obtain ⟨_, w⟩ := G.w
    obtain ⟨nz, nc, pr, fj⟩ := sent_fp (Y := ρ.Y) cx0 (kv V a).1 u
    have i := (w.outs hb rn tx z0 cd nc (by simp only [Body.leaves, mem_append, mem_cons, mem_map]; first | exact .inr ⟨_, pr, rfl⟩ | exact .inl ⟨_, pr, rfl⟩)).resolve_right
      fun e => (nodup_cons.1 nd).1 (mem_flatMap.2 ⟨_, pr, e ▸ .head _⟩)
    rw [← show _ = ρ.F.q.acts false from eo, ← map_fst_zip ll] at i
    obtain ⟨x, mx, e⟩ := mem_map.1 i
    obtain z | ⟨g', a', e'⟩ | ⟨g', a', e', q⟩ := dl x mx
    · exact (t (e ▸ z)).elim
    · exact (change_apart cx0 nd (kv _ ok.mem).2 (kv V a).1 a' (.inr u) (by rw [e', e])).elim
    obtain rfl := (PD.once on cx0.nc cx0.num (kv V a).1 k2.2 (.inr u) (.inr a') (by rw [e', e])).1
    obtain ⟨y, my, b1, b2, b3⟩ := (lf x mx).resolve_left (q ▸ nz)
    exact mem_map.2 ⟨x, mem_filter.2 ⟨mem_filter.2 ⟨mx, by rw [b3.1 (fj _ (fc y my) b2 (q.trans b1) ▸ j), ← q]; exact bne_iff_ne.2 nz⟩, by rw [e]; exact bne_iff_ne.2 t⟩, e⟩)
  have pa := s1.perm_of_length_le (by
    have a1 := s2.length_le; have a2 := lp.countP_eq (·.2 != 0); have a3 := pg.countP_eq (·.2.1 != 0)
    simp only [length_map, countP_map, Function.comp_def, ← countP_eq_length_filter] at a1 a2 a3 ⊢; omega)
  refine ⟨hd, .trans (.of_eq ?_) (((pa.symm.map fun g => toP (g.fp, g.nt.v, g.text)).trans (.of_eq ?_)).trans ((pg.map toP).filter _))⟩
  · rw [sentP, ← G.par, filter_map, ← eA]; simp only [Function.comp_def, v0]; rfl
  · rw [map_map, filter_map]; simp only [Function.comp_def, toP, v0]
theorem sent_at {a Sg Sh c b br A s ans str z KL occ seed} {y : Tx × Box (net S)} (h : PgOk S) (g : Good S a) (G : Ground S Sg a.D a.D2 a.B Sh (b :: c)) (my : y ∈ walk (N := net S) k 0 c b)
    (lc : TransparentLane.laneC S.o S.c (lvOf S (b :: c)) ⊆ a.B) (sub : (pageC S k G.F occ seed [] c b A).Sub a) (dv : SingleDevice.device S.net S.o S.T KL S.c occ seed br A = some (s, ans)) (rd : read S (s, str) = some (.pay z 0))
    (tx : txA S A = y.1.id) (sr : z.src = k.au) (tie : TieS S k seed br A) : (sentOf S k c.length y.1).filter (·.2.1 != 0) ~ z.to.filter (·.2.1 != 0) := by
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ : ((_ ⊆ a.D ∧ _ ⊆ a.D) ∧ _ ⊆ a.D) ∧ _ ⊆ a.D := by simpa only [pageC, append_subset] using sub.D
  obtain ⟨sb, b3⟩ := append_subset.1 sub.B
  have z0 : zero S.o = .z := by show S.o.num _ = _; rw [h.num]; show numW (limbs 0 0 0 0 : Nat) = _; decide +kernel
  have mx := (walk_coin my).1
  have xp {i w : W4} (u : ∃ x ∈ a.D, i = S.o.H x.1 x.2) (v : ∃ y ∈ a.B, w = .ofNat (hN S.net y.1 y.2)) : w ≠ i := fun e =>
    let ⟨_, p, q⟩ := u; let ⟨_, r, t⟩ := v; g.cross p r (q.symm.trans (e.symm.trans t))
  have nz {w : W4} (v : ∃ y ∈ a.B, w = .ofNat (hN S.net y.1 y.2)) : w ≠ .z := fun e =>
    let ⟨_, r, t⟩ := v; g.ncL.ne (mem_map_of_mem r) (by rw [z0, ← e, t]; exact (W4.ofNat_toNat _).symm)
  have lane {B cd en v m cl u} {l : Lq} (eB : B ∈ S.T.at? br) (ec : A.card = some (cd, en)) (el : A.lq = some l) (r : l.run S.net S.o S.T S.c seed B cd en v m cl = some u)
      (f : ∀ w L, Meant S.net w L l.x v → ∃ x, y.1.sec = some x ∧ Meant S.net w L x.2.2 v) :
      (((y.1.sec.toList.flatMap (·.2.2.outs)).filter (!k.coin S ·)).map (toL S)).filter (·.2.1 != 0) ~ (laneTo S (u.1, l.mm)).filter (·.2.1 != 0) := by
    obtain ⟨t, mt, me, -⟩ := run_ok (m' := m.getD .z) r (lm_ok (u.1, l.mm)) (by rintro _ ⟨⟩; rfl)
    obtain ⟨x, ex, -, -, ⟨-, ln⟩, kept, named, p1, ow, p2, -⟩ := f _ _ me
    obtain ⟨e1, e2⟩ := tie _ ec; replace e2 := e2 l el B eB t mt
    obtain ⟨_, q, r⟩ := Option.bind_eq_some_iff.1 r; cases q.symm.trans mt
    replace r := (Option.filter_eq_some_iff.1 r).1
    simp only [devLane, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at r
    obtain ⟨_, -, _, -, _, -, r⟩ := r
    have en := congrArg (·.1.named) r; dsimp only at en e1
    have p : x.2.2.outs.filter (!k.coin S ·) ~ u.1.named := by
      refine (p1.symm.filter _).trans ?_
      obtain ⟨rfl, n⟩ | ⟨n, w⟩ := e2
      · have := p1.length_eq; have := p2.length_eq; replace ln : x.2.2.outs.length ≤ (lmOf (u.1, l.mm)).named.length + 0 := ln
        rw [show kept = [] from length_eq_zero_iff.1 (by rw [length_append] at *; omega), filter_eq_self.2 fun _ _ => by simp [Key.coin, n]]; exact p2
      · rw [filter_append, filter_eq_nil_iff.2 fun q j => by simp only [Key.coin, n, ← e1, Option.any_some, Bool.not_eq_true, Bool.not_eq_false']; exact ow q j, filter_eq_self.2 fun q j => by
          simpa [Key.coin, n, ← e1, w] using (mem_filter.1 (en ▸ (show q ∈ u.1.named from p2.subset j) :)).2]; exact p2
    rw [ex, Option.toList_some, flatMap_singleton, laneTo, filter_append, show filter _ (ite ..) = [] by split <;> rfl, append_nil]
    exact (p.map _).filter _
  have cs {l} (el : A.lq = some l) : digC S l.x ⊆ a.B ∧ cSec S.c ((l.y, false, l.x), .z, 0) ⊆ a.B := ⟨fun _ q => b3 (by rw [el]; simp [q]), fun _ q => b3 (by rw [el]; simp [q])⟩
  simp only [SingleDevice.device, Option.bind_eq_some_iff, Option.filter_eq_some_iff] at dv
  obtain ⟨B, ⟨eB, -⟩, dv⟩ := dv
  rw [sentOf, filter_append]
  by_cases k0 : s.kind = 0
  · obtain ⟨M, e, x1, m1, -, m3, -, -, -, -, ⟨tr, -⟩, -, cs'⟩ := read0 k0 rd
    cases A <;> simp only [Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, DevicePress.gd, beq_iff_eq] at dv
    any_goals first | (obtain ⟨_, _, rfl, _⟩ := dv; cases k0) | (obtain ⟨_, rfl, _⟩ := dv; cases k0)
    rename_i cd en ys q l
    obtain ⟨_, rfl, r, p, u, ru, rfl, -⟩ := dv
    obtain ⟨_, _, _, _, pk, wh, _⟩ := Table.press_inv p
    obtain ⟨_, _, _, _, _, ⟨Y, pi⟩, _⟩ := pressK_whole Table.dev_on pk wh
    cases eb : y.1.body with
    | none => exact (xp (m_call d3) (free_id h.lo G lc (suffix_refl _) mx eb) tx.symm).elim
    | some bd =>
    obtain ⟨mb, ei⟩ := tx_bd mx eb
    obtain ⟨-, e3⟩ := append_subset.1 (fun _ j => d4 (mem_flatMap.2 ⟨bd, mb, j⟩))
    simp only [askD, p, pi, Option.toList_some, flatMap_singleton] at e3
    obtain ⟨f1, f2, f3, f4, pay, f6, f7, f8, cap, out, f9, f10, f11, f12, f13⟩ := M; cases tr
    let ρ := relOf S occ seed cd en ys q l r ⟨f1, f2, f3, f4, trips r.2, f6, f7, f8, cap, out, f9, 0, x1, f12, f13⟩ (whoOf S k []) Y
    have ok : ρ.Ok G.F S.T S.b0.d := ⟨p, cs' 0 x1 (.inr (Int.le_refl _)), fun B m e => ⟨by rw [G.par]; exact congrArg (·.par) ((show B.par.branch = q.hd.branch from e) ▸ (row_at h m).1.symm), (row_at h m).2⟩, pi, Subset.refl _, who_ok⟩
    obtain ⟨hd, hp⟩ := sent_pool (n := c.length) G h.la mb ok (tx.trans ei) (fun _ j => d1 (mem_append_right _ (mem_flatMap.2 ⟨bd, mem_flatMap.2 ⟨b, .head _, mb⟩, j⟩))) e3 (m1.trans sr) (tie _ rfl).1
    have on := (G.F.ok ρ.t).on
    have pl := pressL_inv _ _ _ _ _ (on _) (press_inv ok.facts.2).1
    obtain ⟨Z, fz, _, pF, _⟩ := pressK_iff.1 pk
    obtain ⟨sp, su, -⟩ := (pressN_inv _ _ _ _ _ on pl.1).2.1 (Bool.or_eq_true_iff.2 (.inl (whole_shape (Table.dev_on Z (mem_of_find?_eq_some fz)) pF wh).1))
    dsimp only [ρ, relOf] at hd
    rw [m3, filter_append, Option.toList_some, flatMap_singleton]; refine Perm.append hp ?_
    cases l with
    | none =>
      cases ru
      have w := (Option.ite_none_right_eq_some.1 su).1; simp only [Bool.and_eq_true, beq_iff_eq] at w
      rw [(tied (w := ⟨[], [], [], 0, 0⟩) (L := ⟨0, 0, [], 0, [], []⟩) (x := ((0, false, ⟨0, 0, 0, [], []⟩), .z, 0)) h.lo G lc my eb).1 (hd ▸ w.1.1)]; exact .nil
    | some l =>
      obtain ⟨_, g', ⟨⟩⟩ := Option.map_eq_some_iff.1 ru; obtain ⟨u, j, rfl⟩ := Option.map_eq_some_iff.1 g'
      have w := (Option.ite_none_right_eq_some.1 su).1; simp only [Bool.and_eq_true, beq_iff_eq] at w
      have dg : (l.x.dig S.c).isSome := by
        have := pl.2.1 _ rfl; cases e : l.x.dig S.c; swap; rfl
        exact (this (by simp only [TransparentLane.reads, e, h.lo.builtLane.num.2, z0]; rfl)).elim
      exact (lane eB rfl rfl j fun w' L me => (tied h.lo G lc my eb).2 (cs rfl).2 dg (hd ▸ w.1.1) _ me).trans (.of_eq (congrArg _ (append_nil _).symm))
  · obtain ⟨k1, u, mu, _, _, _, -, -, m3, -⟩ := read1 k0 rd
    cases A <;> simp only [Option.map_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.filter_eq_some_iff] at dv
    any_goals first | (obtain ⟨_, _, rfl, _⟩ := dv; cases k1; done) | (obtain ⟨_, rfl, _⟩ := dv; cases k1) | (obtain ⟨_, _, _, _, _, _, rfl, _⟩ := dv; cases k1)
    rename_i cd en l
    obtain ⟨v, ⟨j, -⟩, rfl, -⟩ := dv; cases mu
    have hd : (l.x.head S.c).1 ≠ .z → (l.x.dig S.c).isSome ∧ ∃ y ∈ a.B, (l.x.head S.c).1 = .ofNat (hN S.net y.1 y.2) := fun n => by
      cases e : l.x.dig S.c with
      | none => exact (n (by simp only [Sec.head, e]; rfl)).elim
      | some w =>
        obtain ⟨mu, p, q⟩ := Option.bind_eq_some_iff.1 e; rw [h.lo.builtLane.h] at q
        exact ⟨rfl, _, (cs rfl).1 (mem_map_of_mem (Option.mem_toList.2 p)), by simp only [Sec.head, e, ← Option.some.inj (Option.ite_none_right_eq_some.1 q).2]; rfl⟩
    cases eb : y.1.body with
    | some bd =>
      obtain ⟨mb, ei⟩ := tx_bd mx eb
      have mc := m_call (fun _ j => d4 (mem_flatMap.2 ⟨bd, mb, mem_append_left _ (mem_append_left _ j)⟩) : mC S.o bd.toHd ⊆ a.D)
      exact (xp mc (hd fun e => let ⟨_, p, q⟩ := mc; g.nc.ne p (by rw [← q, z0, ← e]; exact (tx.trans ei).symm)).2 (tx.trans ei)).elim
    | none => exact m3 ▸ lane eB rfl rfl j fun w' L me => lone h.lo G lc my eb (cs rfl).2 (hd fun e => nz (free_id h.lo G lc (suffix_refl _) mx eb) (tx.symm.trans e)).1 tx.symm me
variable {P : Prog (net S)} (F : Fam S.o S.b0.par S.Hs) (occ : W4 → P.Req → W4 → Card W4 → SReq W4 → Bool) (ask : P.Req → W4 → U × Ask)
def TieSLaw (E : Env (net S)) (U : Univ P) : Prop := ∀ p q z y k, Drew U E p q (.pay z 0) y → Hon U E k → z.src = k.au → ∀ sd ∈ E.seeds[p]?, ∀ co pg, U.word co → P.dev sd q co = some (pg, y) →
  read S pg = some (.pay z 0) → TieS S k sd.toNat (ask q co).1 (ask q co).2
/-- page's lists with no string (so no KEM call) -/
def sentF (E : Env (net S)) (Y : Lst P) : Cs := .join ((keysOf E Y).flatMap fun k => Y.blk.flatMap fun b => Y.rq.flatMap fun q => E.seeds[q.1]?.toList.flatMap fun sd =>
  Y.word.map fun co => pageC S k F (occ sd q.2) sd.toNat [] b.1 b.2.1 (ask q.2 co).2)
variable {F occ ask}
theorem sent_gives {sp ft} (ti : Tie S F sp) (h : PgOk S) (dv : Dv occ ask) (tie : Gives ft (TieSLaw ask)) :
    Gives (fun E Y => .join [nodeC F sp Y, sentF (mix S F sp) occ ask E Y, ft E Y]) (SentLaw (P := P)) := by
  refine ⟨fun E Y => .join (forall_mem_cons.2 ⟨nodeC_wf ti Y, forall_mem_cons.2 ⟨.join fun _ u => ?_, forall_mem_singleton.2 (tie.1 E Y)⟩⟩), fun E ms a w s g => ?_⟩
  · simp only [mem_flatMap, mem_map] at u
    obtain ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ := u; exact pageC_wf (F := mix S F sp) ti.tg
  intro c b k x p q z r ⟨⟨_, _, ub, o⟩, v⟩ hk mx dr sr ab
  have n := s.of_join (.head _); have i := of_in E ms
  obtain ⟨_, _, _, _, _, _, G⟩ := grounds ti h.lo.builtLane i n g v ub o
  obtain ⟨G, eF⟩ := G [] (nil_subset _)
  have l := (n.of_join (mem_map_of_mem (i.blk ub))).B
  obtain ⟨uq, sd, hs, co, pg, uw, d, rd⟩ := dr.1
  obtain ⟨_, _, e, tx⟩ := dv _ _ _ _ _ _ _ d rd
  have mk : k ∈ keysOf E (.of E ms) := by
    cases hk with
    | one u v => exact mem_append_left _ (mem_flatMap.2 ⟨_, u, mem_map_of_mem (mem_range.2 v)⟩)
    | many u w v =>
      obtain ⟨⟨u, _, a1, co, _, a2, a3, a4⟩, -⟩ := u; obtain ⟨g, b1, b2, b3, b4, b5⟩ := w
      refine mem_append_right _ (mem_map_of_mem (mem_filterMap.2 ⟨_, mem_filter.2 ⟨i.rq u, (Option.any_eq_true ..).2 ⟨_, a1, any_eq_true.2 ⟨co, i.word a2, ?_⟩⟩⟩, v⟩))
      dsimp only; rw [a3, Option.bind_some, show read S _ = _ from a4]; exact any_eq_true.2 ⟨g, b1, by simp [*]⟩
  obtain ⟨y, my, rfl⟩ := mem_map.1 (show x ∈ (walk (N := net S) k 0 c b).map (·.1) by rw [walk, map_fst_zip (by simp)]; exact mx)
  exact sent_at h g G my (fun _ u => l (mem_append_left _ (mem_append_left _ u)))
    (eF ▸ (s.of_join (.tail _ (.head _))).of_join (mem_flatMap.2 ⟨k, mk, mem_flatMap.2 ⟨_, i.blk ub, mem_flatMap.2 ⟨_, i.rq uq, mem_flatMap.2 ⟨sd, Option.mem_toList.2 hs, mem_map_of_mem (i.word uw)⟩⟩⟩⟩))
    e rd (tx.symm.trans ab) sr (tie.2 E ms a w (s.of_join (.tail _ (.tail _ (.head _)))) g _ _ _ _ _ dr hk sr sd hs co pg uw d rd)
end LedgerRules.HushGames.OnceLinks
#print axioms LedgerRules.HushGames.OnceLinks.sent_gives
