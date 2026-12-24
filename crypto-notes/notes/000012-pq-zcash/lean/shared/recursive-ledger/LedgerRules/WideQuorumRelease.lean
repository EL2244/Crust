import LedgerRules.HonestBuildRelease
import LedgerRules.QuorumBuild
import LedgerRules.SpreadWideLiveness
/-! Quorums above r under the default memo: Build answers, the table's device releases, the plan is one that wide_live proves. -/
set_option linter.unusedSimpArgs false
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe
open PS hiding gd
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {V : Vs W} {ys : List (Payee W)} {au vr : W} {D : List (Safe.Call W)} {rr t : Nat} {bs : Nat → U}
omit [DecidableEq W] in
theorem more_eq (ck : W) (i k w) : ∃ ex : List W, Vs.more o P ck i k w = ex.map (fun s => (zero o, 0, s)) ∧ ex.length = P.C * (w - Vs.cells P i k) :=
  ⟨(range' _ _).map fun a : Nat => o.H DomainTagNumber.sco [ck, o.num a, zero o, zero o], by rw [map_map]; rfl, by simp⟩
theorem _root_.LedgerRules.ChainCircuits.Built.wide {Au ks nk x q ck p all f rg} (b : Built o P Au ks nk x q ck p all f rg) : Built o P Au ks nk x q ck (p.wide o P rr bs) all f rg :=
  have h := b.ok.spread (r := rr) (bs := bs); { b with ok := { h with cell := fun k c v x y => { h.cell k c v x y with } } }
theorem core_lane {Au low live ks x q z lane} {p : Plan W} (b : ChainCircuits.build o P Au low live ks x q z [] lane = some p) : p.q.hd.lane = lane := by
  obtain ⟨_, _, b⟩ := Option.bind_eq_some_iff.1 b
  obtain ⟨d, a, c⟩ := Option.bind_eq_some_iff.1 b
  obtain ⟨p, c', rfl⟩ := Option.map_eq_some_iff.1 c
  rw [draft_eq] at a; split at a
  · obtain ⟨gr, _, rfl⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨_, _, c'⟩ := Option.bind_eq_some_iff.1 c'
    obtain ⟨_, _, c'⟩ := Option.bind_eq_some_iff.1 c'
    cases c'; rfl
  · cases a
theorem say_more (on : ∀ c, P.off c = false) (nc : NC o.H (zero o) D) (num : NumInj o) {x r ck j c i0 k0 w0} {ps : Nat → W} {q0 : Req (Note W) W} {q : SReq W} (a : V.req o P au vr x r = some (ck, j, ys, q0)) (k : meanC o P V ys au vr r.chg q ⊆ D)
    (pm : q.acts false ~ (q0.outs ++ Vs.more o P ck i0 k0 w0).zipIdx.map fun y => ⟨y.1.1, ps y.2, o.H DomainTagNumber.rcm [y.1.2.2, ps y.2], .ofNat y.1.2.1⟩)
    (mi : V.s.mine o P au vr q.hd = some (j, c, fun s => ⟨(pakV o au vr j).pk o P, s, o.H DomainTagNumber.rcm [V.s.seedC o vr j r.chg, s], r.chg⟩))
    (ad : ∀ y ∈ r.to, y.1.j < 2 ^ 128 ∧ (V.s.inner y.1.j = false → y.1.pk ≠ zero o ∨ y.2.1 ≠ 0)) :
    (q.acts false).filterMap (say o P V ys au vr q.hd) ~ (r.to.filter (!V.s.inner ·.1.j)).map fun y => (V.s.fp o y.1, y.2) := by
  have tt := let ⟨_, _, _, _, _, _, t⟩ := (Vs.req_inv a).2.2.2.2.2.2; t
  obtain ⟨⟨_, _, _, q1⟩, a1, h⟩ := Option.bind_eq_some_iff.1 a
  obtain ⟨d, -, h1⟩ := Option.bind_eq_some_iff.1 a1
  obtain ⟨l, vs, ey, el, eo⟩ : ∃ (l : List (Payee W × U)) (vs : List W), ys = l.map (·.1) ∧ r.to = l.map (fun y => (y.1.a, y.2, y.1.text)) ∧
      q0.outs = ((pakV o au vr j).pk o P, r.chg.toNat, V.s.seedC o vr j r.chg) :: (l.map (fun y => (y.1.a.pk, y.2.toNat, seed o y.1.r (V.s.fp o y.1.a) y.2 y.1.text (PS.hr o y.1.a.ek y.1.a.pk))) ++ vs.map fun s => (zero o, 0, s)) := by
    cases h1; cases h
    exact ⟨_, (range _).map fun a : Nat => o.H DomainTagNumber.sco [d.ck, o.num a, zero o, zero o], rfl, by rw [map_map]; exact (zipIdx_map_fst ..).symm, by simp [Function.comp_def]; rfl⟩
  clear h h1 a1
  obtain ⟨ex, ee, -⟩ := more_eq (o := o) (P := P) ck i0 k0 w0
  rw [eo, ee, cons_append, append_assoc, ← map_append] at pm; generalize vs ++ ex = vs at pm
  rw [zipIdx_cons, map_cons, zipIdx_append, map_append, zipIdx_map, map_map, zipIdx_map, map_map] at pm
  refine (pm.filterMap _).trans (.of_eq ?_)
  rw [filterMap_cons_none (by simp [say, isMine, mi]), filterMap_append, (filterMap_eq_nil_iff (l := map _ (vs.zipIdx _))).2 (forall_mem_map.2 fun _ _ => by simp [say, Vs.void]), append_nil,
    filterMap_map, el, filter_map, map_map, ← zipIdx_map_fst (0 + 1) l, filter_map, map_map, zipIdx_map_fst, ← filterMap_eq_filter, map_filterMap]
  refine filterMap_congr fun y m => ?_
  have ml := fst_mem_of_mem_zipIdx m
  have my : y.1.1 ∈ ys := ey ▸ mem_map_of_mem ml
  have mn := pm.symm.subset (.tail _ (mem_append_left _ (mem_map_of_mem m)))
  simp only [Function.comp_def, Prod.map, id, UInt64.ofNat_toNat] at mn ⊢
  have kn := fun c u => k (mem_append_right _ (mem_flatMap.2 ⟨_, mn, u⟩) : c ∈ _)
  have ky := fun z mz c u => kn c (mem_append_left _ (mem_flatMap.2 ⟨z, mz, u⟩))
  have kf := fun z mz c u => k (mem_append_left _ (mem_flatMap.2 ⟨z, mz, u⟩) : c ∈ _)
  have km := fun c u => kn c (mem_append_right _ (mem_flatMap.2 ⟨_, Option.mem_toList.2 mi, u⟩))
  have jl (z) (mz : z ∈ ys) : z.a.j < 2 ^ 128 := let ⟨_, t⟩ := (tt z mz).1; (ad _ t).1
  obtain ⟨z, fz⟩ := Option.isSome_iff_exists.1 (find?_isSome.2 ⟨y.1.1, my, beq_self_eq_true _⟩ :
    (ys.find? (V.s.fits o ⟨y.1.1.a.pk, ps y.2, o.H DomainTagNumber.rcm [seed o y.1.1.r (V.s.fp o y.1.1.a) y.1.2 y.1.1.text (PS.hr o y.1.1.a.ek y.1.1.a.pk), ps y.2], y.1.2⟩)).isSome)
  have mz := mem_of_find?_eq_some fz
  have e1 := (cons.inj (nc.args (ky _ my _ (.head _)) (ky _ mz _ (.head _)) (congrArg Note.rcm (beq_iff_eq.1 (find?_some (p := V.s.fits o _) fz)))).2).1
  have e2 := (nc.args (ky _ my _ (.tail _ (.head _))) (ky _ mz _ (.tail _ (.head _))) e1).2
  simp only [cons.injEq, and_true, true_and] at e2
  have ea := (PS.fp_binds nc num (fun c u => kf _ my c (.tail _ u)) (fun c u => kf _ mz c (.tail _ u)) (jl _ my) (jl _ mz) e2.2.1).2
  have et := (nc.args (kf _ my _ (.head _)) (kf _ mz _ (.head _)) e2.2.2.1).2
  simp only [say, fz, Option.bind_some, (tt z mz).2, ← ea, ← et, Option.guard]
  obtain w | w := (Bool.eq_false_or_eq_true (V.s.inner y.1.1.a.j)).symm
  · rw [if_neg]; · simp [w]
    simp only [isMine, mi, Option.any_some, Vs.void, on, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, not_or]
    refine ⟨fun e => ?_, fun e => ((ad _ (el ▸ mem_map_of_mem ml)).2 w).elim (· e.2) (· e.1)⟩
    exact absurd (nc.args (km _ (.tail _ (.head _))) (ky _ my _ (.tail _ (.head _))) (cons.inj (nc.args (km _ (.head _)) (ky _ my _ (.head _)) (congrArg Note.rcm e)).2).1).1 (by decide)
  · simp [w]

section
open Vs
/-- ANSWERS: once the recursive design builds, the memo fits in 32768 and the change fits no payee, the guard never bites -/
theorem wide_answers (hP : P.Ok) (ow : P.own = false) (L : V.s.Law o) (ct : V.Sized) (r0 : 0 < rr) {Au low live x r0' os r ck j q p1} (ak : ask o P V au vr x (r0'.quo o os.length t rr bs) os = some r)
    (a : V.req o P au vr x r = some (ck, j, ys, q))
    (b : ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x { q with outs := q.outs ++ Vs.more o P ck r.ins.length r.to.length ((t + rr - 1) / rr) } r.z [] r.lane = some p1)
    (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o au vr y.1.2).pk o P)
    (ad : ∀ y ∈ r.to, (V.s.has y.1.j = true ∨ V.s.inner y.1.j = true ∧ y.1.pk = (pakV o au vr y.1.j).pk o P) ∧ y.2.2.length = V.s.t ∧ V.okEk y.1.ek ∧ y.1.pk ≠ zero o)
    (sz : 3 + V.s.wide * max (cells P r.ins.length r.to.length) ((t + rr - 1) / rr) ≤ 32768)
    (ap : ∀ n ∈ p1.q.acts false, ∀ y ∈ ys, n.rcm = o.H DomainTagNumber.rcm [V.s.seedC o vr j r.chg, n.psi] → V.s.fits o n y = false) :
    (DefaultFormat.buildW o P Au V low live au vr x r0' os t rr bs).isSome = true := by
  obtain ⟨e1, _, _, _, ec, ⟨c, ej⟩, l, vs, ey, eo, lv, ly, tt⟩ := Vs.req_inv a
  have hk : Keyed o P (fun a => pakV o au vr a.2) (fun j => (pakV o au vr j).nk) q := fun y m => ⟨hi y (e1 ▸ m), rfl, rfl⟩
  obtain ⟨_, all, f, B1⟩ := build_ok (nk := fun j => (pakV o au vr j).nk) (rg := False) hP b hk nofun
  obtain ⟨n, ps, pm⟩ := build_outs (nk := fun j => (pakV o au vr j).nk) hP ow b hk
  have B := B1.wide (rr := rr) (bs := bs)
  rw [B1.ok.acts hP, ← B.ok.acts hP] at pm ap
  replace n : (p1.wide o P rr bs).q.hd.n.toNat = _ := n
  generalize ep : p1.wide o P rr bs = p at B pm ap n
  obtain ⟨ex, ee, el⟩ := more_eq (o := o) (P := P) ck r.ins.length r.to.length ((t + rr - 1) / rr)
  have nc : p.q.hd.n.toNat = P.C * max (cells P r.ins.length r.to.length) ((t + rr - 1) / rr) := by
    have := Vs.cells_le hP.C.1 r.ins.length r.to.length
    rw [n, ee, eo, e1, show ∀ a b, max a b = a + (b - a) by omega, Nat.mul_add]; simp only [length_cons, length_append, length_map, lv, el, show l.length = r.to.length by rw [← ly, ey, length_map]]; omega
  have cl : p.q.cells.length = max (cells P r.ins.length r.to.length) ((t + rr - 1) / rr) := by
    have := hP.C.1
    rw [B.ok.len, ← B.ok.n.1, nc, Par.cells, Nat.add_sub_assoc this, Nat.mul_add_div this, Nat.div_eq_of_lt (a := P.C - 1) (by omega)]; rfl
  have tc : t ≤ rr * p.q.cells.length := by
    have := Nat.mul_le_mul_left rr (cl ▸ Nat.le_max_right .. : (t + rr - 1) / rr ≤ p.q.cells.length); have := Nat.lt_mul_div_succ (t + rr - 1) r0; rw [Nat.mul_succ] at this; omega
  dsimp only at pm
  rw [eo, ee, cons_append, append_assoc, ← map_append] at pm; generalize vs ++ ex = vs at pm
  rw [zipIdx_cons, map_cons, zipIdx_append, map_append, zipIdx_map, map_map, zipIdx_map, map_map] at pm
  have pay : ∀ y ∈ l.zipIdx (0 + 1), (ys.find? (V.s.fits o ⟨y.1.1.a.pk, ps y.2, o.H DomainTagNumber.rcm [seed o y.1.1.r (V.s.fp o y.1.1.a) y.1.2 y.1.1.text (PS.hr o y.1.1.a.ek y.1.1.a.pk), ps y.2],
      .ofNat y.1.2.toNat⟩)).isSome = true := fun y m =>
    find?_isSome.2 ⟨y.1.1, ey ▸ mem_map_of_mem (fst_mem_of_mem_zipIdx m), by simp [fits, note]⟩
  have ok : ∀ y ∈ ys, (V.s.has y.a.j = true ∨ V.s.inner y.a.j = true ∧ y.a.pk = (pakV o au vr y.a.j).pk o P) ∧ y.text.length = V.s.t ∧ V.okEk y.a.ek ∧ y.a.pk ≠ zero o :=
    fun y m => let ⟨⟨_, t⟩, _⟩ := tt y m; ad _ t
  generalize he : ((p.q.outsAt P).filterMap fun x => (ys.find? (V.s.fits o x.1)).map (V.entry o (V.s.key o vr 1 0) p.q.hd · x.1 x.2)) = es
  have cnt : es.length = ys.length := by
    rw [← he, length_filterMap_eq_countP]; simp only [Option.isSome_map]
    refine (countP_map (p := fun n => (ys.find? (V.s.fits o n)).isSome) (f := fun x : Note W × Nat => x.1)).symm.trans ?_
    rw [outsAt_fst, pm.countP_eq, countP_cons_of_neg, countP_append, countP_map, countP_eq_zero (l := map _ (vs.zipIdx _)).2]
    · exact (countP_eq_length.2 pay).trans (by simp [ey])
    · intro u m h
      obtain ⟨_, _, rfl⟩ := mem_map.1 m; obtain ⟨y, my, h⟩ := find?_isSome.1 h
      exact (ok y my).2.2.2 (congrArg Note.pk (beq_iff_eq.1 h)).symm
    simpa using fun y m => ap _ (pm.symm.subset (.head _)) y m rfl
  generalize hs : (es ++ (range (p.q.cells.length - es.length)).map fun i : Nat => V.filler fun k : Nat =>
    o.H DomainTagNumber.sco [o.H DomainTagNumber.sco [ck, o.num i, o.num k], (p.change o f).psi]).foldr
    (insBy o fun e => o.H DomainTagNumber.sc (V.s.ct e)) [] = st
  have sp := hs ▸ srt_perm o _ _
  have wd : ∀ e ∈ st, e.length = V.s.wide := fun e m => (mem_append.1 (sp.subset m)).elim (fun m => by
      obtain ⟨u, _, g⟩ := mem_filterMap.1 (he ▸ m); obtain ⟨y, fy, rfl⟩ := Option.map_eq_some_iff.1 g
      have := (ok y (mem_of_find?_eq_some fy)).2
      exact entry_len ct this.1 this.2.1)
    fun m => by obtain ⟨_, _, rfl⟩ := mem_map.1 m; exact filler_len ct
  have sl : st.length = p.q.cells.length := by
    have : ys.length ≤ p.q.cells.length := by rw [cl, ly]; exact Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
    rw [sp.length_eq]; simp [cnt]; omega
  have fl : st.flatten.length = V.s.wide * st.length := by
    rw [length_flatten, map_congr_left wd, map_const', sum_replicate_nat, Nat.mul_comm]
  have pa := parse_put (o := o) (vr := vr) (A := (p.change o f).psi) (rcm := (p.change o f).rcm) (w := (p.change o f).v) (j := j) (v := r.chg) wd
  generalize hm : V.s.par o :: V.s.ownRec o vr _ _ _ j r.chg ++ st.flatten = m at pa
  have mi := mine_rec (P := P) (au := au) (h := (p.withMemo m).q.hd) L (show p.q.hd.As.getLast? = _ by
    have := (B.ok.cells_pos hP).1; have := B.ok.lenAs
    rw [getLast?_eq_getElem?, Plan.change, getD_eq_getElem?_getD, ← this, getElem?_eq_getElem (by omega)]; rfl) (ej ▸ L.inn.1) pa
  have ln : m.length = 3 + V.s.wide * p.q.cells.length := by rw [← hm, ← sl, ← fl]; simp [ownRec, mask_len]; omega
  obtain ⟨ls, hl⟩ := Option.isSome_iff_exists.1 (mapM_isSome (l := p.q.outsAt P) (g := fun x =>
      if V.s.isMine o P au vr (p.withMemo m).q.hd x.1 then some (kept o) else if void o P x.1 then some (blank o) else V.line o P ys au vr (p.withMemo m).q.hd st x) fun u mu => by
    split; · rfl
    next g =>
    split; · rfl
    next g' =>
    obtain e | m1 := mem_cons.1 (pm.subset (outsAt_fst p.q ▸ mem_map_of_mem mu))
    · exact absurd (by rw [isMine, mi, e]; simp [ec]) g
    obtain m1 | m1 := (mem_append.1 m1).symm
    · obtain ⟨y, my, e⟩ := mem_map.1 m1
      exact absurd (by rw [← e]; simp [void]) g'
    · obtain ⟨y, my, e⟩ := mem_map.1 m1
      obtain ⟨y', fy⟩ := Option.isSome_iff_exists.1 (show (ys.find? (V.s.fits o u.1)).isSome = true from e ▸ pay y my)
      have m' := mem_of_find?_eq_some fy
      exact line_of (h := p.q.hd) hP.on rfl fy (by rw [(tt _ m').2]; exact (ok _ m').1.elim (fun h => by rw [has_out h]; exact h) fun h => by simp [h.1])
        (ok _ m').2.1 (ok _ m').2.2.1 (sp.symm.subset (mem_append_left _ (he ▸ mem_filterMap.2 ⟨u, mu, by rw [fy]; rfl⟩))) fun t =>
        (ok _ m').1.elim (fun h => by rw [(tt _ m').2, has_out h] at t; cases t) (·.2))
  have ch : V.chk o P ys au vr (p.withMemo m).q = some _ := (Vs.chk_iff hP.on).2 ⟨_, ls, pa, by
      show p.q.plain = true
      rw [SReq.plain, ← all_flatMap, B.ok.flat hP, all_map]; exact all_eq_true.2 fun a m => by simp [(B.ok.item a m).nv],
    fun n e => ⟨_, mi, by cases (B.ok.chg hP).symm.trans e; rw [← ec, ← B.fee.1]; rfl⟩, (mapM_zip.1 hl).1,
    fun x m => by have := (mapM_zip.1 hl).2 x m
                  split at this
                  · next g => rw [ite_eq_left g]; exact (Option.some.inj this).symm
                  next g =>
                  rw [ite_eq_right g]; split at this
                  · next g => rw [ite_eq_left g]; exact (Option.some.inj this).symm
                  · next g => rw [ite_eq_right g]; exact this, rfl⟩
  have sh : V.shape P (p.withMemo m).q.hd = true := Bool.and_eq_true_iff.2 ⟨beq_iff_eq.2 (nc.trans (by rw [← cl, ← B.ok.lenAs]; rfl)), beq_iff_eq.2 (ln.trans (by rw [← B.ok.lenAs]; rfl))⟩
  have mm : V.memo o P vr j r.chg (fun i k => o.H DomainTagNumber.sco [ck, o.num i, o.num k]) ys p.q = some m := by simp only [Vs.memo, B.ok.chg hP, Option.bind_eq_bind, Option.bind_some, he, hs, hm]; rfl
  simp only [DefaultFormat.buildW, ak, a, b, ep, mm, ch, Option.bind_eq_bind, Option.bind_some]
  rw [(gd (u := ())).2 (by subst ep; simp [sh, ch, tc, ln]; rw [cl]; exact sz)]; rfl
end
/-- what it returns; p1 is wide_live's plan, and the plan differs from its p1 only in a field that no witness reads -/
theorem wide_inv (hP : P.Ok) {Au low live x r os p} (b : DefaultFormat.buildW o P Au V low live au vr x r os t rr bs = some (p, ys)) (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o au vr y.1.2).pk o P)
    {rg : Prop} (hv : rg → ∀ y ∈ r.ins, y.2.v ≤ P.MAX) : ∃ r' ck j q p1 m all f c, ask o P V au vr x (r.quo o os.length t rr bs) os = some r' ∧ V.req o P au vr x r' = some (ck, j, ys, q) ∧
      let q' := { q with outs := q.outs ++ Vs.more o P ck r'.ins.length r'.to.length ((t + rr - 1) / rr) }
      ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x q' r'.z [] r'.lane = some p1 ∧ Built o P Au (fun a => pakV o au vr a.2) (fun j => (pakV o au vr j).nk) x q' c p1 all f rg ∧
      V.memo o P vr j r'.chg (fun i k => o.H DomainTagNumber.sco [ck, o.num i, o.num k]) ys (p1.wide o P rr bs).q = some m ∧ p = (p1.wide o P rr bs).withMemo m ∧ m.length ≤ 32768 ∧
      V.shape P p.q.hd = true ∧ t ≤ p1.q.cells.length * rr ∧ (V.chk o P ys au vr p.q).isSome = true ∧ p.q = ((p1.spread o P rr bs).withMemo m).q ∧
      ∀ nk an find hist sg, p.wits o P nk an find hist sg = ((p1.spread o P rr bs).withMemo m).wits o P nk an find hist sg := by
  simp only [DefaultFormat.buildW, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.and_eq_true, decide_eq_true_eq, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at b
  obtain ⟨r', ak, ⟨ck, j, _, q⟩, a, p1, b, m, e, _, g, rfl, rfl⟩ := b
  obtain ⟨_, _, _, er⟩ := ask_spec hP.on ak
  dsimp only [PS.Ask.quo] at er
  have e1 : q.ins = r.ins := (Vs.req_inv a).1.trans (by rw [er])
  obtain ⟨c, all, f, B⟩ := build_ok (nk := fun j => (pakV o au vr j).nk) (rg := rg) hP b (fun y m => ⟨hi y (e1 ▸ m), rfl, rfl⟩) (fun g y m => hv g y (e1 ▸ m))
  exact ⟨r', ck, j, q, p1, m, all, f, c, ak, a, b, B, e, rfl, g.1.1.1, g.1.1.2, Nat.mul_comm .. ▸ (spread_len (o := o) (P := P) (p := p1) (r := rr) (bs := bs)) ▸ g.1.2, g.2, rfl, fun _ _ _ _ _ => rfl⟩
theorem wide_consents (nc : NC o.H (zero o) D) (hP : P.Ok) (ow : P.own = false) (num : NumInj o) (L : PS.Law o V.s) {A d sd R one sole tab B en ln own l y z Au low live x r os p0 w} {c : Card W} {M : Means W}
    (b : DefaultFormat.buildW o P Au V low live (c.avk o d sd) (c.view o sd) x r os t rr bs = some (p0, ys)) (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o (c.avk o d sd) (c.view o sd) y.1.2).pk o P)
    (nz : ∀ y ∈ r.to, y.1.pk ≠ zero o ∨ y.2.1 ≠ 0) (tb : tab.find? (·.par.branch == P.branch) = some B) (eP : B.par = P) (my : (V, true) ∈ row A P.branch)
    (u : ∀ Z ∈ row A P.branch, Z.1.s.par o = V.s.par o → Z = (V, true)) : let q := (p0.withMemo (p0.q.hd.memo ++ w)).q
    meanC o P V ys (c.avk o d sd) (c.view o sd) r.chg q ⊆ D → pressK o A d sd R one sole tab ys [] c en ln own ⟨q, [], none, l⟩ y = some z →
    (M.src = c.avk o d sd → M.pay ~ r.to.map (fun y => (V.s.fp o y.1, y.2)) → M.keys = laneKeys ln own →
      M.into = some M.src ∨ r.ins ≠ [] ∧ r.ext.coin = 0 ∨ c.own o P ln q = true → M.parts = [] ∧ M.seat = 0 ∧ 0 ≤ M.rest → q.hd.As.length ≤ M.cells → (r.cap.toNat : Int) ≤ M.cap →
      M.out = r.pub → (∀ s ∈ R.surplus o P q.hd y, s ≤ M.tip) → M.lane = r.lane → r.ext.till ≠ 0 ∧ r.ext.till ≤ M.till ∨ (bX1 P x r.ext.till).toNat ≤ M.last → consents M z.2 = true) ∧
    (c.n < 256 ^ 8 ∧ A.cap ≤ 256 → (∀ s ∈ R.surplus o P q.hd y, s.natAbs < 256 ^ 16) → ∀ p ∈ z.2, p.fit = true) := by
  obtain ⟨r', ck, j, q0, p1, m, all, f, _, ak, a, b1, B1, b2, rfl, sz, -⟩ := wide_inv (rg := False) hP b hi nofun
  obtain ⟨hs, kk, _, er⟩ := ask_spec hP.on ak
  dsimp only [PS.Ask.quo] at er
  obtain ⟨e1, e2, e3, e4, ec, ⟨_, ej⟩, _⟩ := Vs.req_inv a
  obtain ⟨-, ps, pm⟩ := build_outs (nk := fun j => (pakV o (c.avk o d sd) (c.view o sd) j).nk) hP ow b1 fun y m => ⟨hi y (by rw [er] at e1; exact e1 ▸ m), rfl, rfl⟩
  have B2 := B1.wide (rr := rr) (bs := bs)
  rw [B1.ok.acts hP, ← B2.ok.acts hP] at pm
  have bl : (p1.wide o P rr bs).q.hd.lane = r'.lane := (core_lane b1 :)
  generalize p1.wide o P rr bs = p at *
  intro q k h
  have Bt := B2.withMemo m p.q.hd.lane (by omega)
  have br : q.hd.branch = P.branch := Bt.ok.branch
  have fe : q.fee = some f := Bt.ok.fee hP
  have cp := (Bt.ok.cells_pos hP).1; have la := Bt.ok.lenAs
  refine ⟨fun src pay ks into z ce cap out tip ln' li => ?_, fun n => fit_of hP.on (br ▸ tb) eP h fe Bt.ok.conds n ⟨?_, ?_⟩⟩
  · obtain ⟨cn, c1, b2⟩ := Option.bind_eq_some_iff.1 b2
    cases (Bt.ok.chg hP).symm.trans c1
    obtain ⟨es, pa⟩ : ∃ es, V.s.parse o q.hd.memo = some (V.s.ownRec o (c.view o sd) ((p.withMemo m).change o f).psi f.2.1 f.2.2.1 j r'.chg, es) := by
      show ∃ es, V.s.parse o (m ++ w) = _
      rw [← Option.some.inj b2]; exact ⟨_, by simp [parse, ownRec, mask, Plan.change, Plan.withMemo]; rfl⟩
    have mi := mine_rec (P := P) (au := c.avk o d sd) (h := q.hd) L (show (p.withMemo m).q.hd.As.getLast? = _ by
      rw [getLast?_eq_getElem?, Plan.change, getD_eq_getElem?_getD, ← la, getElem?_eq_getElem (by omega)]; rfl) (ej ▸ L.inn.1) pa
    have so (z) : V.s.inner (DefaultFormat.self o P V (c.avk o d sd) (c.view o sd) z).j = true ∧ (DefaultFormat.self o P V (c.avk o d sd) (c.view o sd) z).j < 2 ^ 128 := by
      have : ∀ x, V.s.inner (V.s.inn x) = true := fun x => by have := L.ver; simp only [inner, inn, idx, beq_iff_eq]; omega
      cases V <;> exact ⟨this _, L.inn.1⟩
    have sp := say_more hP.on nc num (q := q) a (by rw [er]; exact k) pm mi fun y m => by
      rw [er] at m; rcases mem_append.1 m with m | m
      · exact ⟨L.lt (hs y m), fun _ => nz y m⟩
      · obtain ⟨_, _, rfl⟩ := mem_map.1 m; exact ⟨(so _).2, fun e => by rw [(so _).1] at e; cases e⟩
    have hd := Bt.hd; have au := Bt.au; have fv := Bt.fee.2.1; have wn := Bt.ok.win
    dsimp only at hd au fv wn; rw [e2, e4, er] at hd; rw [e1, er] at au; rw [e3, er] at fv; rw [e4, er] at wn; rw [er] at bl; dsimp only at hd au fv wn bl
    refine consents_of hP.on nc (fun y m _ u => k (mem_append_left _ (mem_flatMap.2 ⟨y, m, u⟩))) (br ▸ tb) eP (BranchPress.pick_of (br ▸ my) (br ▸ u) (by rw [pa]; rfl)) h fe Bt.ok.conds
      (sp.trans (.trans (.of_eq ?_) pay.symm)) src ks (into.imp_right (·.elim (fun g => ?_) id)) z ce (fv ▸ cap) (out.trans hd.1.symm) tip (ln'.trans bl.symm)
      (li.imp (fun g => ⟨fun e => g.1 (hd.2.2.2.symm.trans (congrArg UInt64.toNat e)), hd.2.2.2 ▸ g.2⟩) fun g => ⟨_, getElem_mem cp, wn _ (getElem_mem cp) ▸ g⟩)
    · rw [er]; dsimp only
      rw [filter_append, filter_eq_self.2 fun y m => by rw [has_out (hs y m)]; rfl, (filter_eq_nil_iff (l := map _ _)).2 (forall_mem_map.2 fun _ _ => by simp [(so _).1]), append_nil]
    · have a1 : q.hd.coin = 0 := hd.2.2.1.trans g.2
      have a2 : q.tau = none := (au.resolve_right fun e => g.1 e.1).2.1
      simp [Card.own, a1, a2]
  · have := (p.withMemo m).q.hd.n.toNat_lt; have := Bt.ok.n.1
    have : ((p.withMemo m).q.acts true).length ≤ all.length := by rw [SReq.acts, Bt.ok.flat hP, length_map]; exact Nat.le_trans (length_filter_le ..) (Nat.le_of_eq (length_map _))
    exact Nat.lt_of_le_of_lt this (by omega)
  · have := (p.withMemo m).q.hd.n.toNat_lt; have := Bt.ok.n; have := hP.C.1
    have : P.cells all.length ≤ all.length := by
      unfold Par.cells; refine Nat.div_le_of_le_mul ?_
      obtain ⟨c, e⟩ : ∃ c, P.C = c + 1 := ⟨P.C - 1, by omega⟩
      have := Nat.le_mul_of_pos_right c (show 0 < all.length by omega); rw [e, Nat.succ_mul]; omega
    show (p.withMemo m).q.hd.As.length < _; rw [la, Bt.ok.len]; omega
theorem wide_count (hP : P.Ok) (ow : P.own = false) {Au low live x r os p} (b : DefaultFormat.buildW o P Au V low live au vr x r os t rr bs = some (p, ys))
    (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o au vr y.1.2).pk o P) : (p.q.acts false).countP (·.v != 0) ≤ r.to.countP (·.2.1 != 0) + os.countP (· != 0) + 1 := by
  obtain ⟨r', ck, _, q, p1, m, _, _, _, ak, a, b1, B1, _, rfl, -⟩ := wide_inv (rg := False) hP b hi nofun
  obtain ⟨_, kk, _, rfl⟩ := ask_spec hP.on ak
  erw [(B1.wide (rr := rr) (bs := bs)).ok.acts hP, ← B1.ok.acts hP]; clear B1
  simp only [Vs.req, PS.req, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at a
  obtain ⟨_, ⟨_, _, rfl⟩, rfl, rfl, _, rfl⟩ := a
  obtain ⟨-, ps, pm⟩ := build_outs (nk := fun j => (pakV o au vr j).nk) hP ow b1 fun y m => ⟨hi y m, rfl, rfl⟩
  have z {α} (l : List α) (f : α → Bool) (n) : (l.zipIdx n).countP (f ·.1) = l.countP f := (countP_map (f := Prod.fst) (p := f)).symm.trans (by rw [zipIdx_map_fst])
  erw [pm.countP_eq, countP_map, z _ (fun y : W × Nat × W => UInt64.ofNat y.2.1 != 0)]
  simp only [Vs.more, map_cons, map_map, cons_append, countP_cons, countP_append, countP_map, Function.comp_def, UInt64.ofNat_toNat]
  rw [z _ (fun y : Adr W × U × List W => y.2.1 != 0), countP_append, countP_map]; erw [z os (· != 0)]
  simp [PS.Ask.quo]; split <;> omega
/-- RELEASED: any t <= tmax: the wide Build, the cc words, the table's press -/
theorem wide_release (nc : NC o.H (zero o) D) (hP : P.Ok) (ow : P.own = false) (num : NumInj o) (L : PS.Law o V.s) {T : Table W} {B sd R occ one sole ln own y s Au low live x r os p0 w} {c : Card W} {M : Means W}
    (tb : T.at? P.branch = some B) (eP : B.par = P) (my : (V, true) ∈ B.memo) (u : ∀ Z ∈ B.memo, Z.1.s.par o = V.s.par o → Z = (V, true))
    (b : DefaultFormat.buildW o P Au V low live (c.avk o B.d sd) (c.view o sd) x r os c.t.toNat B.r bs = some (p0, ys)) (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o (c.avk o B.d sd) (c.view o sd) y.1.2).pk o P)
    (nz : ∀ y ∈ r.to, y.1.pk ≠ zero o ∨ y.2.1 ≠ 0) (lw : w.length = B.cc.toNat * p0.q.hd.As.length) (lm : lim o P T.tab c = true ∧ ln.all (· < T.cap) = true)
    (t1 : c.t.toNat ≤ B.tmax) (n : c.n < 256 ^ 8 ∧ T.cap ≤ 256) (tl : r.ext.till ≠ 0 ∨ P.win ≠ 0) (fw : os.countP (· != 0) ≤ 2) : let q := (p0.withMemo (p0.q.hd.memo ++ w)).q
    meanC o P V ys (c.avk o B.d sd) (c.view o sd) r.chg q ⊆ D → ((B.cc || B.au == .e) = true → occ sd c q = true) →
    R.surplus o P q.hd y = some s ∧ s.natAbs < 256 ^ 16 ∧ s ≤ M.tip → (∀ u ∈ y, R.dig u ≠ zero o) → ((ln.isSome || own) = true → y.all sole = true) →
    M.src = c.avk o B.d sd → M.pay ~ r.to.map (fun y => (V.s.fp o y.1, y.2)) → M.keys = laneKeys ln own →
    M.into = some M.src ∨ r.ins ≠ [] ∧ r.ext.coin = 0 ∨ c.own o P ln q = true → M.parts = [] ∧ M.seat = 0 ∧ 0 ≤ M.rest → q.hd.As.length ≤ M.cells → (r.cap.toNat : Int) ≤ M.cap →
    M.out = r.pub → M.lane = r.lane → r.ext.till ≠ 0 ∧ r.ext.till ≤ M.till ∨ (bX1 P x r.ext.till).toNat ≤ M.last →
    ∃ z, T.press o sd R occ one sole ys [] c (c.tag o B.d sd) ln own ⟨q, [], none, false⟩ y = some z ∧ consents M z.2 = true ∧ z.1.2.1 = if r.ins = [] then [] else [(c.key, q.msg o P)] := by
  intro q k oc e dz so m1 m2 m3 m4 m5 m6 m7 m8 m9 m10
  obtain ⟨f, rw⟩ := row_at tb
  obtain ⟨r', _, _, q0, p1, m, _, _, _, ak, a, _, B1, _, ep, sz, s0, tc, ck, -⟩ := wide_inv (rg := False) hP b hi nofun
  obtain ⟨_, _, _, er⟩ := ask_spec hP.on ak
  dsimp only [PS.Ask.quo] at er
  obtain ⟨e1, _, _, e4, _⟩ := Vs.req_inv a
  rw [er] at e1 e4
  have B0 := (B1.wide (rr := B.r) (bs := bs)).withMemo m (p1.wide o P B.r bs).q.hd.lane (by omega)
  have ml : p0.q.hd.memo.length ≤ 32768 := ep ▸ sz
  have lc : p0.q.cells.length = p1.q.cells.length := ep ▸ (spread_len (o := o) (P := P) (p := p1) (r := B.r) (bs := bs) :)
  rw [← ep] at B0
  simp only [Vs.shape, Bool.and_eq_true, beq_iff_eq] at s0
  have : B.cc.toNat * p0.q.hd.As.length ≤ V.s.wide * p0.q.hd.As.length := Nat.mul_le_mul_right _ (by have := B.cc.toNat_le; unfold PS.wide; omega)
  have Bt := B0.withMemo (p0.q.hd.memo ++ w) p0.q.hd.lane (by rw [length_append]; omega)
  have sh : V.shapeT P B.cc q.hd = true := by simp [q, Vs.shapeT, Plan.withMemo, s0, lw, Nat.add_mul, Nat.add_assoc]
  replace ck : (V.chk o P ys (c.avk o B.d sd) (c.view o sd) q).isSome = true := let ⟨ls, g⟩ := Option.isSome_iff_exists.1 ck; Option.isSome_iff_exists.2 ⟨ls, Vs.chk_tail hP.on g⟩
  have br : q.hd.branch = P.branch := Bt.ok.branch
  have wh : FReq.whole ⟨q, [], none, false⟩ = true := by simp [FReq.whole, q, SReq.hi, Bt.ok.lo, Bt.ok.As, Plan.lks]
  obtain ⟨_, ck⟩ := Option.isSome_iff_exists.1 ck
  obtain ⟨_, _, pm, _⟩ := (Vs.chk_iff hP.on).1 ck
  have hd := beq_iff_eq.1 (find?_some (p := fun Z : Vs W × Bool => q.hd.memo.head? == some (Z.1.s.par o)) (BranchPress.pick_of (row := row T.tab) (h := q.hd) (V := (V, true)) (br ▸ rw ▸ my) (br ▸ rw ▸ u) (by rw [pm]; rfl)))
  obtain ⟨z1, a1, s1⟩ : ∃ z, pressN o P B.d sd R (V.chk o P ys) c (c.tag o B.d sd) ln q y = some (z, some (y, s)) ∧ z.2.2 = if r.ins = [] then [] else [(c.key, q.msg o P)] := by
    split
    · exact press_deposit hP Bt (e1.trans ‹_›) ck (Vs.chk_len hP.on ck) e.1
    · exact pressN_ok hP Bt rfl (fun g => ‹¬ _› (e1.symm.trans g)) ck (Vs.chk_len hP.on ck) e.1
  obtain ⟨ps, pe⟩ := press_live (own := own) hP.on lm.1 (br ▸ rw ▸ my) (br ▸ rw ▸ u) (by rw [pressL, a1, (Option.all_eq_true ..).2 fun u m => bne_iff_ne.2 (dz u m), Bool.or_true]; rfl)
  have en : q.ends = true := tl.elim (fun tl => by
      have : q.hd.till ≠ 0 := fun g => tl (by have := Bt.hd.2.2.2; rw [g] at this; exact (congrArg Ext.till e4).symm.trans this.symm)
      simp [SReq.ends, this]) fun w => by simpa [w] using Bt.ok.life.ends Bt.ok.win (length_pos_iff.1 (Bt.ok.cells_pos hP).1)
  have w2 : q.lo = 0 ∧ q.hi = q.hd.As.length := by simpa [FReq.whole] using wh
  have hi2 : q.hi = p1.q.cells.length := by rw [w2.2, ← lc]; exact B0.ok.lenAs
  subst eP
  obtain ⟨z, pr, _, sg⟩ := pressK_live (B := B.row) (gs := []) (l := false) (one := one) (br ▸ f) hP.on (by show (!B.cc || _) = true; cases g : B.cc; rfl; simp [q, Hd.full, Plan.withMemo, lw, g]) pe
    (BranchPress.pick_of (br ▸ rw ▸ my) (br ▸ rw ▸ u) (by rw [pm]; rfl)) w2 (Bt.disp hP).2.1 ((Bt.disp hP).2.2.2.2.1.trans Bt.hd.1.symm)
    ⟨en, by simp [BrRow.fits, Card.fits, Branch.row, t1, w2.1, ← w2.2, hi2, Nat.mul_comm B.r, tc], lm.2⟩ so
  replace sg : z.1.2.1 = if r.ins = [] then [] else [(c.key, q.msg o B.par)] := by rw [sg]; exact s1
  have eP : B.par = B.par := rfl
  obtain ⟨c1, c2⟩ := wide_consents nc hP ow num L (M := M) b hi nz f rfl (rw ▸ my) (rw ▸ u) k pr
  have cs := c1 m1 m2 m3 m4 m5 m6 m7 m8 (fun _ g => by cases e.1.symm.trans g; exact e.2.2) m9 m10
  have fe := few_of Table.dev_on pr wh (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 cs).1).1).1 (by
    have := wide_count hP ow b hi; have g := (m2.map fun y => (y.1, y.2.1)).countP_eq (·.2 != 0)
    simp only [countP_map, Function.comp_def] at g ⊢; rw [g]; exact Nat.le_trans this (by omega))
  refine ⟨z, Option.bind_eq_some_iff.2 ⟨B, br ▸ tb, Option.filter_eq_some_iff.2 ⟨pr, ?_⟩⟩, cs, sg⟩
  simp only [Vs.shapeT, Bool.and_eq_true] at sh
  simp only [wh, fe, Bool.or_true, Bool.true_and, Bool.and_true, Bool.and_eq_true, all_eq_true, Branch.shaped, any_eq_true]
  exact ⟨by cases g : (B.cc || B.au == .e); rfl; exact oc g, c2 n fun _ g => by cases e.1.symm.trans g; exact e.2.1, sh.1, _, my, beq_iff_eq.2 hd, sh.2⟩
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.wide_answers
#print axioms LedgerRules.ChainCircuits.DevicePress.wide_inv
#print axioms LedgerRules.ChainCircuits.DevicePress.wide_release
