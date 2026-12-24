import LedgerRules.WideQuorumRelease
import LedgerRules.SpreadFileLiveness
import LedgerRules.SingleDevice
/-! The device's give step answers: give on what Build returns (no lane section), and from the seed alone. -/
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe TransparentLane LedgerRules.ChainCircuits.SingleDevice
open PS hiding gd
section
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par}
theorem pages_of {A d sd R one sole tab ys gs c en ln own F x t} (h : pressK o A d sd R one sole tab ys gs c en ln own F x = some t) : ∃ l, t.2 = banner o d sd c :: l ∧
    ∀ p ∈ l, match p with | .pg (.acct ..) => False | .inf .range _ u => u.head? = some (sumV (F.q.acts true)) | _ => True := by
  obtain ⟨B, _, _, _, pp, g, e⟩ := pressK_iff.1 h
  refine ⟨_, e, fun p m => ?_⟩
  rcases mem_append.1 m with m | m
  · rcases mem_append.1 m with m | m
    · obtain ⟨u, a, m⟩ := mem_flatten.1 m
      obtain ⟨n, g⟩ := mapM_zip.1 g
      obtain ⟨i, hi, rfl⟩ := getElem_of_mem a
      obtain ⟨z, s, e⟩ := Option.map_eq_some_iff.1 (g (_, _) (mem_of_getElem? (getElem?_zip_eq_some.2 ⟨getElem?_eq_getElem (n ▸ hi), getElem?_eq_getElem hi⟩)))
      rw [← show _ = pp[i] from e] at m
      rcases mem_append.1 m with m | m
      · obtain ⟨y, m', rfl⟩ := mem_map.1 m
        simp only [page] at s; split at s; rotate_left; split at s; rotate_left; obtain ⟨_, _, s⟩ := Option.map_eq_some_iff.1 s
        all_goals cases s; simp only [mem_cons, not_mem_nil, or_false] at m'
        · rcases m' with rfl | rfl <;> trivial
        · subst m'; trivial
      · split at m; cases m; cases mem_singleton.1 m; trivial
    · obtain ⟨_, _, rfl⟩ := mem_map.1 m; trivial
  · simp only [FReq.info, mem_append, mem_map, mem_cons] at m
    rcases m with ⟨_, _, rfl⟩ | rfl | rfl | rfl | rfl | ⟨_, _, rfl⟩ <;> first | trivial | rfl | (cases F.tl.isSome <;> trivial)
/-- the plan before the spread, from the coins that Plan.wide keeps -/
def _root_.LedgerRules.ChainCircuits.Plan.unspread (p : Plan W) : Plan W := { p with q.cells := p.q.cells.zipWith (fun c z => { c with z }) p.dr.hd.As }
theorem unspread_rows {r d bs m Q s} {p : Plan W} : ((p.wide o P r bs).withMemo m).unspread.rowsAt o P r d Q s bs = p.rowsAt o P r d Q s bs := by
  have z (l : List (Cell W)) (f : Nat → Cell W → W) : (l.mapIdx fun k c => { c with z := f k c }).zipWith (fun c z => { c with z }) (l.map Cell.z) = l :=
    ext_getElem (by simp) fun i _ _ => by rw [getElem_zipWith, getElem_mapIdx, getElem_map]
  have g {a b : Plan W} (e : a.q.cells = b.q.cells) (u : a.au = b.au) : a.rowsAt o P r d Q s bs = b.rowsAt o P r d Q s bs := by unfold Plan.rowsAt; rw [e, u]
  exact g (z _ _) rfl
/-- what buildW returns meets lives_box, all objects named: Built on its request, and the rows read off the plan fit -/
theorem wide_fit (hP : P.Ok) {V : Vs W} {Au low live vr x a os r d p ys} {Q : Quo W} {s : Nat → Nat} (rl : r < 2 ^ 32) (r0 : 0 < r) (dl : d ≤ 64) (n : Q.ks.length ≤ 2 ^ d) (sl : ∀ i, s i < Q.ks.length)
    (up : ∀ i, i + 1 < Q.t.toNat → s i < s (i + 1)) (hi : ∀ y ∈ a.ins, y.2.pk = (pakV o (Q.au o d) vr y.1.2).pk o P ∧ y.2.v ≤ P.MAX) (ne : a.ins ≠ []) (w : r < Q.t.toNat)
    (h : DefaultFormat.buildW o P Au V low live (Q.au o d) vr x a os Q.t.toNat r (tight r s) = some (p, ys)) : let au := Q.au o d; let t := Q.t.toNat; let ks := fun y : Acct => pakV o au vr y.2
    ∃ a' ck j q all f, ask o P V au vr x (a.quo o os.length t r (tight r s)) os = some a' ∧ V.req o P au vr x a' = some (ck, j, ys, q) ∧
      let q' := { q with outs := q.outs ++ Vs.more o P ck a'.ins.length a'.to.length ((t + r - 1) / r) }
      Built o P Au ks (fun j => (pakV o au vr j).nk) x { q' with memo := p.q.hd.memo } (buildCk o P live ks x a'.z a'.lane q') p all f ∧ p.q.hd.till.toNat < 2 ^ 32 ∧
      (q.ins = a.ins ∧ q.cap = a.cap.toNat ∧ q.ext = a.ext) ∧ FitS o P r d p (p.unspread.rowsAt o P r d Q s (tight r s)) fun y => ∃ i, y = (Q.ks.getD (s i) (zero o, zero o)).1 := by
  simp only [DefaultFormat.buildW, Option.bind_eq_bind, Option.bind_eq_some_iff, gd, Bool.and_eq_true, decide_eq_true_eq, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨a', ak, ⟨ck, j, _, q⟩, rq, p0, b, m, _, _, g, rfl, rfl⟩ := h
  obtain ⟨_, _, _, er⟩ := ask_spec hP.on ak
  obtain ⟨e1, -, e3, e4, -⟩ := Vs.req_inv rq
  rw [er] at e1 e3 e4
  obtain ⟨all, f, B⟩ := build_ck (rg := True) (nk := fun j => (pakV o (Q.au o d) vr j).nk) hP b (fun y m => ⟨(hi y (e1 ▸ m :)).1, rfl, rfl⟩) fun _ y m => (hi y (e1 ▸ m :)).2
  have c : Q.t.toNat ≤ p0.q.cells.length * r := by rw [Nat.mul_comm, ← spread_len (o := o) (P := P) (r := r) (bs := tight r s)]; exact g.1.2
  have t := fitS B.ok hP rl r0 dl n sl up (B.au.resolve_right fun z => ne (e1.symm.trans z.1)).2.2 c m
  rw [Plan.forS, if_pos w, show p0.rowsS o P r d Q s (tight r s) = p0.rowsAt o P r d Q s (tight r s) from funext fun _ => if_pos w] at t
  exact ⟨a', ck, j, q, all, f, ak, rq, B.wide.withMemo m _ (by omega), B.hd.2.2.2 ▸ build_till b, ⟨e1, e3, e4⟩, by rw [unspread_rows]; exact t⟩
end
section
variable {nt : Prim} {c : Cf W4 Bytes} {KL : Nat → W4 → W4 × W4} {occ} {seed : Nat} {o : Ops W4} {T : Table W4} {B : Branch W4}
variable (nt KL seed o B) in
def Made (k : Card W4) : Prop := let y := KL B.alg (k.seed o (acctSeed nt seed)); algOf k = B.alg ∧ k.key = y.1 ∧ (k.single = true → k.root = root o ChainCircuits.DomainTagNumber.kn B.d [o.H ChainCircuits.DomainTagNumber.kl [y.1, y.2]])
/-- from the table's press and the page test (build_release, wide_release) to the give step, no section -/
theorem give_of {k en ys t w g} {q : SReq W4} {M : Means W4} (tb : T.at? q.hd.branch = some B) (mk : Made nt KL seed o B k)
    (pr : T.press o (acctSeed nt seed) (TransparentLane.reads c) occ (TransparentLane.one c) (fun _ => true) ys [] k en none false ⟨q, [], none, false⟩ none = some t) (cs : consents M t.2 = true)
    (m : M.src = k.avk o B.d (acctSeed nt seed) ∧ (∀ u ∈ M.into, u = M.src) ∧ M.lane = q.hd.lane) (li : M.till = 0 ∨ M.last < 0)
    (sp : M.total = some (sumV (q.acts true)) ∨ M.total = none ∧ M.pay ≠ []) (nm : (∃ u ∈ names o q.hd.coin (q.acts true), g = some u) ∨ g = none ∧ k.n ≤ 1)
    (wh : w = .avk M.src ∨ ∃ i : Nat, w = .idx i ∧ k.label = o.num i ∧ k.t = 1 ∧ k.n = 1) :
    give nt o T KL c occ seed w (.pay M none g) q.hd.branch (.press k en ys q none) = some (.sigs t.1.2.1 []) := by
  have dv : SingleDevice.device nt o T KL c occ seed q.hd.branch (.press k en ys q none) = some (⟨0, names o q.hd.coin (q.acts true), t.2, none, [], q.hd.lane⟩, .sigs t.1.2.1 []) := by
    have : SingleDevice.pool nt o T c occ seed k en ys q none = some t := by simp only [SingleDevice.pool, SingleDevice.own, Option.any_none, Bool.and_false, Bool.false_eq_true, ite_false]; exact pr
    obtain ⟨a, b, r⟩ := mk
    have r : _ := (show ∀ {a : Bool} {x y : W4}, (a = true → x = y) → (!a || x == y) = true from fun {a _ _} h => by cases a; rfl; exact beq_iff_eq.2 (h rfl)) r
    simp only [SingleDevice.device, tb, Option.filter, Ask.alg, Ask.lq, Ask.card, Option.all_some, Option.all_none, a, r, beq_iff_eq.2 b, beq_self_eq_true, Bool.and_self, ite_true, Option.bind_some, this, guard]; rfl
  obtain ⟨_, tb', pk⟩ := Option.bind_eq_some_iff.1 pr; cases tb.symm.trans tb'
  obtain ⟨l, e, pg⟩ := pages_of (Option.filter_eq_some_iff.1 pk).1
  have un : SingleDevice.Act.under M.src (.pay M none g) = .pay M none g := by
    obtain ⟨_, _, _, _, _, _, _ | u⟩ := M; rfl; have : u = _ := m.2.1 u rfl; dsimp only at this; subst this; rfl
  have ac : w.act o ⟨0, names o q.hd.coin (q.acts true), t.2, none, [], q.hd.lane⟩ (.pay M none g) = some (.pay M none g) := by
    obtain rfl | ⟨i, rfl, a, b, n⟩ := wh
    · simp [Who.act, un]
    · simp [Who.act, e, banner, a, b, n, ← m.1, un]
  have y : yes ⟨0, names o q.hd.coin (q.acts true), t.2, none, [], q.hd.lane⟩ (.pay M none g) = true := by
    simp only [yes, ← m.2.2, cs, beq_self_eq_true, Bool.true_and, Bool.and_true, Bool.and_eq_true]
    refine ⟨⟨by simpa using li, ?_⟩, ?_⟩
    · obtain s | s := sp <;> simp only [Screen.spent, s]
      · rw [e]; exact all_eq_true.2 (forall_mem_cons.2 ⟨rfl, fun p u => by have := pg p u; split; exact beq_iff_eq.2 this; rfl⟩)
      · simp [s.2]
    · obtain ⟨u, a, rfl⟩ | ⟨rfl, n⟩ := nm
      · exact contains_iff_mem.2 a
      · simp only [Screen.names]; rw [e]; exact all_eq_true.2 (forall_mem_cons.2 ⟨decide_eq_true n, fun p u => by have := pg p u; split; exact this.elim; rfl⟩)
  have f : Screen.fit ⟨0, names o q.hd.coin (q.acts true), t.2, none, [], q.hd.lane⟩ = true := by
    have (x : W4) : x.toNat < 256 ^ 32 := x.toNat_lt
    simp [Screen.fit, Screen.rows, -Nat.reducePow, this]
  simp only [give, SingleDevice.release, dv, ac, y, f, Option.bind_some, Option.filter, Bool.and_self, ite_true, Option.map_some]
theorem at_ok {br} (tb : T.at? br = some B) : B ∈ T.rows ∧ (0 < B.r ∧ B.r ≤ B.tmax) ∧ B.alg < 256 ∧ T.cap ≤ 256 ∧ ∀ b ∈ T.rows, b.alg = B.alg ∧ b.d = B.d := by
  obtain ⟨a, k⟩ := Option.filter_eq_some_iff.1 tb; have m := mem_of_find?_eq_some a
  simp only [Table.ok, Branch.ok, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, beq_iff_eq] at k
  exact ⟨m, (k.1.1 B m).1.1.1.1.1, (k.2.1.1.1.1 B m B m).1.1.2, k.2.1.2, fun b u => (k.2.1.1.1.1 b u B m).1.1.1.1.1⟩
variable (nt KL seed o T B) in
/-- card k, tag en of this seed hold place i of policy Q with view root vr; w: how she names the account -/
def Holds (Q : Quo W4) (vr : W4) (i : Nat) (w : Who) (k : Card W4) (en : W4) : Prop := let sd := acctSeed nt seed
  Made nt KL seed o B k ∧ en = k.tag o B.d sd ∧ k.avk o B.d sd = Q.au o B.d ∧ k.view o sd = vr ∧ (k.t = Q.t ∧ k.n = Q.ks.length) ∧ lim o B.par T.tab k = true ∧ k.key = (Q.ks.getD i (zero o, zero o)).1 ∧
  (w = .avk (Q.au o B.d) ∨ ∃ a : Nat, w = .idx a ∧ k.label = o.num a ∧ k.t = 1 ∧ k.n = 1)
/-- the give step hands out single account i again -/
theorem give_one {br i} (tb : T.at? br = some B) (l : i < T.cap) : let s := sub o (acctSeed nt seed) 0 [o.num i]; let vr := ChainCircuits.key o s 4 0
    ∃ k en, give nt o T KL c occ seed .new (.see 8 [o.num i]) br (.one i) = some (.card (k, en)) ∧ Holds nt KL seed o T B ⟨1, [KL B.alg s], o.H ChainCircuits.DomainTagNumber.hv [vr]⟩ vr 0 (.idx i) k en := by
  obtain ⟨-, -, a, cp, -⟩ := at_ok tb
  have (x : W4) : x.toNat < 256 ^ 32 := x.toNat_lt
  refine ⟨⟨true, o.num i, 1, 1, 0, _, zero o, _, .ofNat B.alg⟩, _, ?_, ⟨W4.toNat_ofNat (by omega), rfl, fun _ => rfl⟩, rfl, rfl, rfl, ⟨rfl, rfl⟩,
    Bool.or_eq_true_iff.2 (.inr (any_eq_true.2 ⟨i, mem_range.2 l, beq_self_eq_true _⟩)), rfl, .inr ⟨i, rfl, rfl, rfl, rfl⟩⟩
  simp [give, SingleDevice.release, SingleDevice.device, tb, Option.filter, Ask.alg, Ask.lq, Ask.card, Table.enrol, enrolK, DefaultFormat.enrol, enrol1, Table.tab, l, show i < 256 by omega, Who.act, yes, Screen.fit, Screen.rows,
    -Nat.reducePow, this, Card.seed]
  exact ⟨by decide, rfl, rfl⟩
/-- a card that the give step returned for a roster holds its place -/
theorem join_holds {br w a R z k en} (tb : T.at? br = some B) (d : B.d < 8) (h : give nt o T KL c occ seed w a br (.join R z) = some (.card (k, en))) :
    Holds nt KL seed o T B (R.quo o) (R.vr o) k.place (.avk ((R.quo o).au o B.d)) k en ∧ k.place < R.ks.length ∧ R.ks.length ≤ 2 ^ B.d := by
  simp only [give, SingleDevice.release, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff] at h
  obtain ⟨_, _, _, _, ⟨_, _⟩, ⟨h, _⟩, rfl⟩ := h
  simp only [SingleDevice.device, tb, Table.enrol, enrolK, enrolN, Option.bind_eq_some_iff, Option.map_eq_some_iff, Option.filter_eq_some_iff, Option.some.injEq, Option.ite_none_right_eq_some,
    Prod.mk.injEq, Ans.card.injEq, Ask.alg, Option.all_some, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨_, ⟨rfl, al, _⟩, _, ⟨_, rfl, t, _, g⟩, _, rfl⟩ := h
  replace g := Option.ite_none_right_eq_some.1 g; obtain ⟨g, e⟩ := g; cases e
  simp only [Roster.cks, B.on, all_cons, all_nil, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at g
  obtain ⟨⟨⟨_, n⟩, n'⟩, _, w, _⟩ := g
  have p := n' ▸ (List.getElem?_eq_some_iff.1 w).1
  have := Nat.pow_le_pow_right (n := 2) (by omega) (show B.d ≤ 7 by omega)
  refine ⟨⟨⟨?_, rfl, nofun⟩, rfl, rfl, rfl, ⟨rfl, rfl⟩, by simp [lim, Roster.card], ?_, .inl rfl⟩, p, n⟩
  · exact (if_pos ⟨show R.ks.length < _ by omega, Nat.lt_of_lt_of_le p (by omega)⟩).trans ((if_pos t).trans al)
  · simp [Roster.card, Roster.quo, p]
theorem wallet_one {br Hs P i m bs ms a} (tb : T.at? br = some B) (on : ∀ k, P.off k = false) (w : (i, m) ∈ T.wallet o Hs KL (acctSeed nt seed) P bs ms a) :
    let s := sub o (acctSeed nt seed) 0 [o.num i]; let vr := ChainCircuits.key o s 4 0; let au := Quo.au o B.d ⟨1, [KL B.alg s], o.H ChainCircuits.DomainTagNumber.hv [vr]⟩
    i < T.cap ∧ ∃ g ∈ DefaultFormat.found o P T.tab bs ms au vr, g.nt = m ∧ accept o P Hs a (pakV o au vr g.j) m = true := by
  obtain ⟨_, mk, cd, en, e, w⟩ := wallet_sound w
  obtain ⟨b, mb, rfl⟩ := mem_map.1 mk
  obtain ⟨-, -, -, -, sm⟩ := at_ok tb
  obtain ⟨l, e⟩ := enrol_one on e
  cases (Option.ite_none_right_eq_some.1 e).2
  simp only [DefaultFormat.credit, mem_eraseDups, mem_map, mem_filter, (sm b mb).1, (sm b mb).2] at w
  obtain ⟨g, ⟨gm, acc⟩, rfl⟩ := w
  exact ⟨l, g, gm, rfl, acc⟩
/-- what she means by a sweep -/
def sweepM (o : Ops W4) (P : Par) (au : W4) (x tl : Nat) (cap v : U) : Means W4 :=
  { src := au, pay := [], cap := cap.toNat, out := 0, tip := 0, till := tl, last := if tl = 0 then (bX1 P x 0).toNat else -1, lane := zero o, total := some v.toNat }
theorem sweep_give {P} {Y : Vs W4} {Q : Quo W4} {Au low live vr x j m cap chg tl z p ys i w cd en} (hP : P.Ok) (num : NumInj o) (tb : T.at? P.branch = some B) (eP : B.par = P) (cc : (B.cc || B.au == .e) = false)
    (my : (Y, true) ∈ B.memo) (u : ∀ Z ∈ B.memo, Z.1.s.par o = Y.s.par o → Z = (Y, true)) (law : Y.s.Law o) (ow : P.own = false) (c1 : Vs.cells P 1 0 = 1) (t : Q.t.toNat ≤ B.r) (n : Q.ks.length < 2 ^ 64)
    (pk : m.pk = (pakV o (Q.au o B.d) vr j).pk o P) (tt : tl ≠ 0 ∨ P.win ≠ 0) (b : Y.build o P Au low live (Q.au o B.d) vr x ⟨[((0, j), m)], [], 0, cap, chg, { till := tl }, zero o, z⟩ = some (p, ys)) :
    DefaultFormat.build o P Au Y low live (Q.au o B.d) vr x ⟨[((0, j), m)], [], 0, cap, chg, { till := tl }, zero o, z⟩ [] = some (p, ys) ∧ (NC o.H (zero o) (meanC o P Y ys (Q.au o B.d) vr chg p.q) →
    Holds nt KL seed o T B Q vr i w cd en → give nt o T KL c occ seed w (.pay (sweepM o P (Q.au o B.d) x tl cap m.v) none (names o 0 [m]).head?) P.branch (.press cd en ys p.q none) =
      some (.sigs [((Q.ks.getD i (zero o, zero o)).1, p.q.msg o P)] [])) := by
  have hi : ∀ y ∈ [(((0, j) : Acct), m)], y.2.pk = (pakV o (Q.au o B.d) vr y.1.2).pk o P := fun y g => by cases mem_singleton.1 g; exact pk
  obtain ⟨-, r0, -, cp, -⟩ := at_ok tb
  obtain ⟨c0, j0, q, all, _, a, Bt, _⟩ := Vs.build_built (rg := False) hP b hi nofun
  obtain ⟨e5, e2, e3, e4, -, -, l0, vs, ey, eo, lv, ly, -⟩ := Vs.req_inv a
  obtain ⟨k0, a0, _⟩ := Option.bind_eq_some_iff.1 a
  have b' : DefaultFormat.build o P Au Y low live (Q.au o B.d) vr x ⟨[((0, j), m)], [], 0, cap, chg, { till := tl }, zero o, z⟩ [] = some (p, ys) :=
    Option.bind_eq_some_iff.2 ⟨_, Option.bind_eq_some_iff.2 ⟨(), gd.2 (Bool.or_true _), Option.bind_eq_some_iff.2 ⟨k0, a0, rfl⟩⟩, b⟩
  refine ⟨b', fun nc ⟨mad, e, h1, h2, h3, lm, ky, wh⟩ => ?_⟩
  have la := Vs.build_lane b; have co : p.q.hd.coin = 0 := Bt.hd.2.2.1.trans (congrArg Ext.coin e4)
  have pi : p.q.acts true = [m] := perm_singleton.1 (by have : p.q.acts true ~ q.ins.map (·.2) := (Bt.disp hP).1; rw [e5] at this; exact this)
  have cl : p.q.hd.As.length ≤ 2 := by
    simp only [Vs.build, a, Vs.shape, Option.bind_eq_bind, Option.bind_some, Option.bind_eq_some_iff, gd, Bool.and_eq_true, beq_iff_eq, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at b
    obtain ⟨p1, b1, _, _, _, ⟨⟨_, s, _⟩, _⟩, rfl, _⟩ := b
    have g := (build_outs (nk := fun j => (pakV o (Q.au o B.d) vr j).nk) hP ow b1 fun y m => ⟨hi y (e5 ▸ m :), rfl, rfl⟩).1.symm.trans s
    have := Vs.cells_le hP.C.1 1 0
    simp only [e5, eo, ey, lv, c1, length_cons, length_append, length_map, length_nil, Nat.zero_add] at g ly this
    exact Nat.le_of_mul_le_mul_left (by omega) hP.C.1
  have g := build_release (w := []) (M := sweepM o P (Q.au o B.d) x tl cap m.v) (c := cd) (sd := acctSeed nt seed) (R := TransparentLane.reads c) (occ := occ) (one := TransparentLane.one c) (sole := fun _ => true) (ln := none) (own := false) (y := none) (s := 0) nc hP ow num law tb eP my u
    (by rw [h1, h2]; exact b') (by rw [h1, h2]; exact hi) (fun _ m => (not_mem_nil m).elim) (by rw [(Bool.or_eq_false_iff.1 cc).1]; simp) ⟨eP ▸ lm, rfl⟩ (by rw [h3.1]; omega) ⟨by omega, cp⟩ tt (Nat.zero_le _)
  simp only [append_nil] at g
  obtain ⟨y, pr, yes, sg⟩ := g (by rw [h1, h2]; exact Subset.refl _) (by rw [cc]; nofun) ⟨no_section _ la co (Bt.hd.1.trans e2), by decide, Int.le_refl _⟩ nofun nofun h1.symm (.refl _) rfl
    (.inr (.inl ⟨nofun, trivial⟩)) ⟨rfl, rfl, Int.le_refl _⟩ (Int.ofNat_le.2 cl) (Int.le_refl _) rfl rfl
    ((Decidable.em (tl = 0)).symm.imp (⟨·, Int.le_refl _⟩) fun e => by subst e; exact Int.le_refl _)
  have br : p.q.hd.branch = P.branch := Bt.ok.branch
  have := give_of (q := p.q) (w := w) (g := (names o 0 [m]).head?) (br ▸ tb) mad pr yes ⟨h1.symm, nofun, la.symm⟩
    ((Decidable.em (tl = 0)).imp (congrArg Int.ofNat) fun e => by simp [sweepM, e]) (.inl (by rw [pi]; simp [sweepM, sumV])) (.inl ⟨_, by rw [co, pi]; exact .head _, rfl⟩) wh
  rw [e, ← br, this, sg, if_neg (cons_ne_nil _ _), ky]; rfl
end
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.give_of
#print axioms LedgerRules.ChainCircuits.DevicePress.wide_fit
#print axioms LedgerRules.ChainCircuits.DevicePress.give_one
#print axioms LedgerRules.ChainCircuits.DevicePress.join_holds
#print axioms LedgerRules.ChainCircuits.DevicePress.sweep_give
