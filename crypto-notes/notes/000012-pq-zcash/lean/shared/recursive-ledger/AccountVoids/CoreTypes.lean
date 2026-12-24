import AccountVoids.CoreObligations
import LedgerRules.NodeCore
import LedgerRules.DesignLaws
/-! The core: types, facts and the node. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
namespace LedgerRules.LiteralVoids.TermBytesModel
open LedgerRules.ChainCircuits hiding S R
variable [S : Src] {α : Type} {β : Tgt → Type}
instance  : Mp (Row Term U Bool) fun t => Row t.W U Bool := ⟨fun t x => { ws := mp t x.ws, ns := x.ns, bs := x.bs, path := mp t x.path }⟩
instance  : Mp (ChainCircuits.Link Term U Bool) fun t => ChainCircuits.Link t.W U Bool := ⟨fun t x => { rk := mp t x.rk, b := mp t x.b, rho := mp t x.rho, s := x.s, x1 := x.x1, owed := x.owed }⟩
instance  : Mp (Pos Term U Bool) fun t => Pos t.W U Bool := ⟨fun τ x => { sp := x.sp, r := x.r, vt := x.vt, v := x.v, o := mp τ x.o, x := mp τ x.x, z := mp τ x.z, f := mp τ x.f, t := mp τ x.t, path := mp τ x.path, row := mp τ x.row }⟩
instance  : Mp (VPub Term U Bool) fun t => VPub t.W U Bool := ⟨fun t x => { anc := mp t x.anc, first := x.first, last := x.last, hasU := x.hasU, Ap := mp t x.Ap, A := mp t x.A, u := mp t x.u, g := mp t x.g, vbal := x.vbal, fee := x.fee, cmF := mp t x.cmF, x := x.x }⟩
instance  : Mp (VWit Term U Bool) fun t => VWit t.W U Bool := ⟨fun t x => { e := x.e, rt := mp t x.rt, hr := mp t x.hr, sp := mp t x.sp, al := mp t x.al, rho := mp t x.rho, tr := mp t x.tr, gr := mp t x.gr, nw := x.nw, cu := x.cu, x1 := x.x1, pos := mp t x.pos, prev := mp t x.prev, kF := mp t x.kF, w := x.w, cap := x.cap, hist := mp t x.hist }⟩
instance  : Mp (SPub Term U) fun t => SPub t.W U := ⟨fun t x => { A := mp t x.A, k := x.k, m := mp t x.m, Ap := mp t x.Ap }⟩
instance  : Mp (SWit Term U Bool) fun t => SWit t.W U Bool := ⟨fun t x => { au := mp t x.au, al := mp t x.al, rest := mp t x.rest, blinds := mp t x.blinds, «lo» := x.lo, hi := x.hi, auth := mp t x.auth }⟩
instance  : Mp (LWit Term U Bool) fun t => LWit t.W U Bool := ⟨fun t x => { low := mp t x.low, e := x.e, rt := mp t x.rt, hr := mp t x.hr, sp := mp t x.sp, path := mp t x.path }⟩
instance : Mp (Chk Term U Bool) fun t => Chk t.W U Bool := ⟨fun t => fun | .eqW g x y => .eqW g (mp t x) (mp t y) | .eqN g x y => .eqN g x y | .isT g b => .isT g b⟩
instance  : Mp (View Term) fun t => View t.W := ⟨fun t x => { pairs := mp t x.pairs, root := mp t x.root }⟩
instance  : Mp (Hd Term) fun t => Hd t.W := ⟨fun t x => { n := x.n, As := mp t x.As, vbal := x.vbal, branch := x.branch, till := x.till, coin := x.coin, lane := mp t x.lane, memo := mp t x.memo }⟩
instance  : Mp (Body Term) fun t => Body t.W := ⟨fun t x => { toHd := mp t x.toHd, x := x.x, pairs := mp t x.pairs, fee := x.fee, cmF := mp t x.cmF }⟩
instance : Mp (Fact Term) fun t => Fact t.W := ⟨fun t => fun | .v x => .v (mp t x) | .s x => .s (mp t x) | .d i l => .d i (mp t l)⟩
instance : Mp (Wit Term) fun t => Wit t.W := ⟨fun t => fun | .v l x => .v (mp t l) (mp t x) | .s x => .s (mp t x) | .d => .d⟩
instance [Mp α β] : Mp (St Term α) fun t => St t.W (β t) := ⟨fun t x => { n := x.n, fr := mp t x.fr, spf := mp t x.spf, ancs := mp t x.ancs, hs := mp t x.hs, last := mp t x.last }⟩
instance  : Mp (Win Term) fun t => Win t.W := ⟨fun t x => { s0 := mp t x.s0, s1 := mp t x.s1, s2 := mp t x.s2, shut := mp t x.shut, cur := mp t x.cur }⟩
instance {Z two Kc} : Mp ((hGap Z two Kc).S Term) fun t => (hGap Z two Kc).S t.W := inferInstanceAs (Mp (Win Term) fun t => Win t.W)
instance  : Mp (Note Term) fun t => Note t.W := ⟨fun t x => { pk := mp t (srW (.num 0) (.adv 0) x.rcm x.pk), psi := mp t x.psi, rcm := mp t x.rcm, v := x.v }⟩
instance  : Mp (PK Term) fun t => PK t.W := ⟨fun t x => { au := mp t x.au, bl := mp t x.bl, nk := mp t x.nk, hk := mp t x.hk }⟩
instance  : Mp (Act Term) fun t => Act t.W := ⟨fun t x => { sp := x.sp, nt := mp t x.nt, th := mp t x.th, vr := mp t x.vr }⟩
instance feeM : Mp (Term × Term × U × U) fun t => t.W × t.W × U × U := ⟨fun t x => (mp t (srW (.num 0) (.adv 0) x.2.1 x.1), mp t x.2.1, x.2.2)⟩
instance  : Mp (Cell Term) fun t => Cell t.W := ⟨fun t x => { acts := mp t x.acts, blinds := mp t x.blinds, z := mp t x.z, rho := mp t x.rho, s := x.s, x1 := x.x1, owed := x.owed, fee := mp t x.fee }⟩
instance  : Mp (Cond Term) fun t => Cond t.W := ⟨fun t x => { j := x.j, i := x.i, lk := mp t x.lk, as := mp t x.as, nt := mp t x.nt, th := mp t x.th }⟩
instance  : Mp (SReq Term) fun t => SReq t.W := ⟨fun t x => { hd := mp t x.hd, «lo» := x.lo, cells := mp t x.cells, conds := mp t x.conds, tau := mp t x.tau }⟩
instance  : Mp (Draft Term) fun t => Draft t.W := ⟨fun t x => { hd := mp t x.hd, acts := mp t x.acts, ck := mp t x.ck, au := mp t x.au, tr := mp t x.tr, gr := mp t x.gr, rho := mp t x.rho, chg := mp t (srW (.num 0) (.adv 0) (x.rc.getD (.adv 0)) x.chg), w := x.w, cap := x.cap, x1 := x.x1, rc := mp t x.rc }⟩
instance  : Mp (Plan Term) fun t => Plan t.W := ⟨fun t x => { dr := mp t x.dr, q := mp t x.q, au := mp t x.au, tmp := mp t x.tmp, hx := mp t x.hx, prev := mp t x.prev, nw := x.nw }⟩
instance  : Mp (Anc Term) fun t => Anc t.W := ⟨fun t x => { n := x.n, rt := mp t x.rt, hr := mp t x.hr, sp := mp t x.sp }⟩
instance [Mp α β] : Mp (Arch Term α) fun t => Arch t.W (β t) := ⟨fun t x => { st := mp t x.st, leaves := mp t x.leaves, views := mp t x.views, ancs := mp t x.ancs }⟩
class Emp (Z : Par) : Prop where e : Z.vt = .empty
variable {Z : Par} [Emp Z] {two : Bool} {Kc : Nat}
theorem LibMirrorModel.LedgerRules.ChainCircuits.dPath {a0 : Path Term Bool}  : R (_root_.LedgerRules.ChainCircuits.dPath a0) fun t => _root_.LedgerRules.ChainCircuits.dPath (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.dRow {a0 : Row Term U Bool}  : R (_root_.LedgerRules.ChainCircuits.dRow a0) fun t => _root_.LedgerRules.ChainCircuits.dRow (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.dLink {a0 : ChainCircuits.Link Term U Bool}  : R (_root_.LedgerRules.ChainCircuits.dLink a0) fun t => _root_.LedgerRules.ChainCircuits.dLink (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.dPos {a0 : Pos Term U Bool}  : R (_root_.LedgerRules.ChainCircuits.dPos a0) fun t => _root_.LedgerRules.ChainCircuits.dPos (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.dVW {a0 : VWit Term U Bool}  : R (_root_.LedgerRules.ChainCircuits.dVW a0) fun t => _root_.LedgerRules.ChainCircuits.dVW (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.dLW {a0 : LWit Term U Bool}  : R (_root_.LedgerRules.ChainCircuits.dLW a0) fun t => _root_.LedgerRules.ChainCircuits.dLW (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.dWit {a0 : Wit Term}  : R (_root_.LedgerRules.ChainCircuits.dWit a0) fun t => _root_.LedgerRules.ChainCircuits.dWit (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.dFact {a0 : Fact Term}  : R (_root_.LedgerRules.ChainCircuits.dFact a0) fun t => _root_.LedgerRules.ChainCircuits.dFact (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.dHd {a0 : Hd Term}  : R (_root_.LedgerRules.ChainCircuits.dHd a0) fun t => _root_.LedgerRules.ChainCircuits.dHd (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.dBody {a0 : Body Term}  : R (_root_.LedgerRules.ChainCircuits.dBody a0) fun t => _root_.LedgerRules.ChainCircuits.dBody (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.dPack {a0 : Pack Term}  : R (_root_.LedgerRules.ChainCircuits.dPack a0) fun t => _root_.LedgerRules.ChainCircuits.dPack (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.dHX {a0 : HX Term}  : R (_root_.LedgerRules.ChainCircuits.dHX a0) fun t => _root_.LedgerRules.ChainCircuits.dHX (mp t a0) := by unf; par
theorem sr2 (r x : Term) : srW (.num 0) (.adv 0) r (srW (.num 0) (.adv 0) r x) = x := by simp only [srW, sgW]; (repeat' split) <;> simp_all
theorem dN {a : Note Term} : R (dNote (swN (.num 0) (.adv 0) a)) fun t => dNote (mp t a) := .all fun _ => rfl
theorem dm_dl {A B X} (f : A → B) (g : X → Doc A) (l) : Criterion.dmap f (dl g l) = dl (fun x => Criterion.dmap f (g x)) l := by simp [dl, Criterion.dmap_list, Function.comp_def]
theorem dm_ws {A B} (f : A → B) (l) : Criterion.dmap f (.ws l) = .ws (l.map f) := by simp [Doc.ws, Criterion.dmap_list, Function.comp_def, Criterion.dmap]
theorem dl_map {A X Y} (f : X → Y) (g : Y → Doc A) (l : List X) : dl g (l.map f) = dl (fun x => g (f x)) l := by simp [dl, Function.comp_def]
theorem dQ {a : SReq Term} : R (dSReq (swQ (.num 0) (.adv 0) a)) fun t => dSReq (mp t a) := .all fun t => by
  simp only [mp, dSReq, dHd, dCell, dAct, dNote, dLink, dRow, dPath, swQ, swC, swA, swN, swF, Criterion.dmap_list, dm_dl, dm_ws, dl_map, List.map_cons, List.map_nil, Criterion.dmap, dn, db, Option.toList_map]; rfl
theorem dP {a : Plan Term} : R (dPlan (swP (.num 0) (.adv 0) a)) fun t => dPlan (mp t a) := .all fun t => by
  simp only [mp, dPlan, dDraft, dHX, swP, swD, dSReq, dHd, dCell, dAct, dNote, dLink, dRow, dPath, swQ, swC, swA, swN, swF, Criterion.dmap_list, dm_dl, dm_ws, dl_map, List.map_cons, List.map_nil, Criterion.dmap, dn, db, Option.toList_map]; rfl
instance : Inj (Note Term) := .via (fun a => dNote (swN (.num 0) (.adv 0) a)) (fun _ => dNote) (fun a b e => by
  have := congrArg (swN (.num 0) (.adv 0)) ((design_wire S.o {} false 0).1 _ _ e); simpa only [swN, sr2] using this) fun _ => dN
theorem kR {r x} : R (kOf (val S.o) r x) fun t => kOf (val t.o) (mp t r) (mp t (srW (.num 0) (.adv 0) r x)) := hash (ys := [r, srW (.num 0) (.adv 0) r x]) rfl
/-- a key next to its rcm -/
theorem CoreTerms.LedgerRules.ChainCircuits.kOf {r x r' x'} (a : R r r') (b : R (srW (.num 0) (.adv 0) r x) x') : R (kOf (val S.o) r x) fun t => kOf (val t.o) (r' t) (x' t) :=
  R.sub (fun t y => _root_.LedgerRules.ChainCircuits.kOf (val t.o) y (x' t)) a (R.sub (fun t y => _root_.LedgerRules.ChainCircuits.kOf (val t.o) (mp t r) y) b kR)
theorem sr_h (r g a) : srW (.num 0) (.adv 0) r (Term.h g a) = .h g a := by simp [srW, sgW]
theorem CoreTerms.Prod.mk {k : Term} {y : Term × U × U} {k' y'} (a : R y y') (b : R (srW (.num 0) (.adv 0) y.1 k) k') : R (k, y) fun t => (k' t, y' t) :=
  (Box.and a b).mono fun t z => by dsimp only; rw [z.1, z.2]; rfl
theorem CoreTerms.LedgerRules.ChainCircuits.Note.mk {k p r : Term} {v k' p' r' v'} (a : R p p') (b : R r r') (c : R v v') (d : R (srW (.num 0) (.adv 0) r k) k') : R (⟨k, p, r, v⟩ : Note Term) fun t => ⟨k' t, p' t, r' t, v' t⟩ :=
  (Box.and (Box.and a b) (Box.and c d)).mono fun t z => by dsimp only; rw [z.1.1, z.1.2, z.2.1, z.2.2]; rfl
theorem CoreTerms.LedgerRules.ChainCircuits.Draft.mk {a b c d e f g k w x y r} {a' : ∀ t : Tgt, Hd t.W} {b' : ∀ t : Tgt, List (Option (Act t.W × t.W × HX t.W))} {c' d' e' f' g' k' : ∀ t : Tgt, t.W} {w' x' y' : Tgt → U} {r' : ∀ t : Tgt, Option t.W} (h : R (α := Hd Term × List (Option (Act Term × Term × HX Term)) × List Term × List U × Option Term) (a, b, [c, d, e, f, g], [w, x, y], r) fun t => (a' t, b' t, [c' t, d' t, e' t, f' t, g' t], [w' t, x' t, y' t], r' t))
    (i : R (srW (.num 0) (.adv 0) (r.getD (.adv 0)) k) k') : R (⟨a, b, c, d, e, f, g, k, w, x, y, r⟩ : Draft Term) fun t => ⟨a' t, b' t, c' t, d' t, e' t, f' t, g' t, k' t, w' t, x' t, y' t, r' t⟩ :=
  (Box.and h i).mono fun t z => by
    have := z.1; simp only [mp, List.map_cons, List.map_nil, Prod.mk.injEq, List.cons.injEq, and_true] at this
    obtain ⟨h1, h2, ⟨h3, h4, h5, h6, h7⟩, ⟨h8, h9, h10⟩, h11⟩ := this; dsimp only; rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, z.2]; rfl
theorem CoreTerms.LedgerRules.Ops.H {xs ys} (h : R (tau 33 xs) ys) : R (S.o.H 33 xs) fun t => t.o.H 33 (ys t) := R.sub (fun t y => t.o.H 33 y) h (hash rfl)
theorem sr_H (g a k) : srW (.num 0) (.adv 0) (S.o.H g a) k = sgW (.num 0) (.adv 0) k := if_neg nofun
instance : Inj (Body Term) := .via dBody (fun _ => dBody) (design_wire S.o {} false 0).2.1 fun _ => LibMirrorModel.LedgerRules.ChainCircuits.dBody
instance : Inj (Fact Term) := .via dFact (fun _ => dFact) (design_wire S.o {} false 0).2.2.2.2.2.1 fun _ => LibMirrorModel.LedgerRules.ChainCircuits.dFact
theorem LibMirrorModel.LedgerRules.ChainCircuits.Alg.n2 {a1} {a2}  : R (_root_.LedgerRules.ChainCircuits.Alg.n2 (val S.o) a1 a2) fun t => _root_.LedgerRules.ChainCircuits.Alg.n2 (val t.o) a1 a2 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Alg.n {a1}  : R (_root_.LedgerRules.ChainCircuits.Alg.n (val S.o) a1) fun t => _root_.LedgerRules.ChainCircuits.Alg.n (val t.o) a1 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Alg.z   : R (_root_.LedgerRules.ChainCircuits.Alg.z (val S.o)) fun t => _root_.LedgerRules.ChainCircuits.Alg.z (val t.o) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.zero   : R (_root_.LedgerRules.ChainCircuits.zero S.o) fun t => _root_.LedgerRules.ChainCircuits.zero t.o := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Alg.climb {a1} {a2} (h : Tag a1) {a3}  : R (_root_.LedgerRules.ChainCircuits.Alg.climb (val S.o) a1 a2 a3) fun t => _root_.LedgerRules.ChainCircuits.Alg.climb (val t.o) a1 (mp t a2) (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Virt.a {a2} {a3}  : R (_root_.LedgerRules.ChainCircuits.Virt.a Z.vt (val S.o) a2 a3) fun t => _root_.LedgerRules.ChainCircuits.Virt.a Z.vt (val t.o) (mp t a2) (mp t a3) := by rw [Emp.e]; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Virt.g {a2} {a3} {a4}  : R (_root_.LedgerRules.ChainCircuits.Virt.g Z.vt (val S.o) a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Virt.g Z.vt (val t.o) (mp t a2) a3 (mp t a4) := by rw [Emp.e]; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Virt.leaf {a2} {a3} {a4}  : R (_root_.LedgerRules.ChainCircuits.Virt.leaf Z.vt (val S.o) a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Virt.leaf Z.vt (val t.o) (mp t a2) a3 (mp t a4) := by rw [Emp.e]; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Virt.key {a2} {a3} {a4}  : R (_root_.LedgerRules.ChainCircuits.Virt.key Z.vt (val S.o) a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Virt.key Z.vt (val t.o) (mp t a2) a3 (mp t a4) := by rw [Emp.e]; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Virt.chk {a2} {a3} {a4}  : R (_root_.LedgerRules.ChainCircuits.Virt.chk Z.vt (val S.o) a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Virt.chk Z.vt (val t.o) (mp t a2) a3 (mp t a4) := by rw [Emp.e]; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.u {a2} {a3}  : R (_root_.LedgerRules.ChainCircuits.u (val S.o) Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.u (val t.o) Z a2 (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.cmOf {a1} {a2} {a3}  : R (_root_.LedgerRules.ChainCircuits.cmOf (val S.o) a1 a2 a3) fun t => _root_.LedgerRules.ChainCircuits.cmOf (val t.o) (mp t a1) (mp t a2) a3 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.mkOf {a2} {a3} {a4} {a5}  : R (_root_.LedgerRules.ChainCircuits.mkOf (val S.o) Z a2 a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.mkOf (val t.o) Z (mp t a2) (mp t a3) (mp t a4) (mp t a5) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.desc {a2} {a3} {a4}  : R (_root_.LedgerRules.ChainCircuits.desc (val S.o) Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.desc (val t.o) Z a2 (mp t a3) (mp t a4) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.feeDesc {a2} {a3} {a4}  : R (_root_.LedgerRules.ChainCircuits.feeDesc (val S.o) Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.feeDesc (val t.o) Z (mp t a2) a3 a4 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.rkOf {a2} {a3}  : R (_root_.LedgerRules.ChainCircuits.rkOf (val S.o) Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.rkOf (val t.o) Z (mp t a2) (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Link.rest {a2}  : R (_root_.LedgerRules.ChainCircuits.Link.rest (val S.o) Z a2) fun t => _root_.LedgerRules.ChainCircuits.Link.rest (val t.o) Z (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Link.cell {a2}  : R (_root_.LedgerRules.ChainCircuits.Link.cell (val S.o) Z a2) fun t => _root_.LedgerRules.ChainCircuits.Link.cell (val t.o) Z (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.ancOf {a2} {a3} {a4} {a5}  : R (_root_.LedgerRules.ChainCircuits.ancOf (val S.o) Z a2 a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.ancOf (val t.o) Z a2 (mp t a3) (mp t a4) (mp t a5) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.msgOf {a2} {a3} {a4}  : R (_root_.LedgerRules.ChainCircuits.msgOf (val S.o) Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.msgOf (val t.o) Z (mp t a2) a3 a4 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.nfOf {a2} {a3}  : R (_root_.LedgerRules.ChainCircuits.nfOf Z (val S.o) a2 a3) fun t => _root_.LedgerRules.ChainCircuits.nfOf Z (val t.o) (mp t a2) a3 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Par.ok {a1 : Cks Term U Bool}  : R (_root_.LedgerRules.ChainCircuits.Par.ok Z a1) fun t => _root_.LedgerRules.ChainCircuits.Par.ok Z (mp t a1) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pos.isV {a2}  : R (_root_.LedgerRules.ChainCircuits.Pos.isV (val S.o) Z a2) fun t => _root_.LedgerRules.ChainCircuits.Pos.isV (val t.o) Z (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pos.y {a2} {a3}  : R (_root_.LedgerRules.ChainCircuits.Pos.y (val S.o) Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.Pos.y (val t.o) Z (mp t a2) (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pos.k {a2} {a3} : R (_root_.LedgerRules.ChainCircuits.Pos.k (val S.o) Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.Pos.k (val t.o) Z (mp t a2) (mp t a3) := by
  unf; par; rw [show srW _ _ _ (a3.y (val S.o) Z a2) = a3.y (val S.o) Z a2 from sr_h ..]; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pos.cm {a2} {a3}  : R (_root_.LedgerRules.ChainCircuits.Pos.cm (val S.o) Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.Pos.cm (val t.o) Z (mp t a2) (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pos.a {a2} {a3}  : R (_root_.LedgerRules.ChainCircuits.Pos.a (val S.o) Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.Pos.a (val t.o) Z (mp t a2) (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pos.leaf {a2} {a3} {a4}  : R (_root_.LedgerRules.ChainCircuits.Pos.leaf (val S.o) Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Pos.leaf (val t.o) Z (mp t a2) a3 (mp t a4) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pos.key {a2} {a3}  : R (_root_.LedgerRules.ChainCircuits.Pos.key (val S.o) Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.Pos.key (val t.o) Z a2 (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pos.g0 {a3} {a4} {a5}  : R (_root_.LedgerRules.ChainCircuits.Pos.g0 (val S.o) Z (hGap Z two Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Pos.g0 (val t.o) Z (hGap Z two Kc) (mp t a3) a4 (mp t a5) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pos.g1 {a3} {a4} {a5}  : R (_root_.LedgerRules.ChainCircuits.Pos.g1 (val S.o) Z (hGap Z two Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Pos.g1 (val t.o) Z (hGap Z two Kc) (mp t a3) a4 (mp t a5) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pos.cks {a3} {a4}  : R (_root_.LedgerRules.ChainCircuits.Pos.cks (val S.o) Z (hGap Z two Kc) a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Pos.cks (val t.o) Z (hGap Z two Kc) (mp t a3) (mp t a4) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.VWit.clr {a1} {a2}  : R (_root_.LedgerRules.ChainCircuits.VWit.clr (val S.o) a1 a2) fun t => _root_.LedgerRules.ChainCircuits.VWit.clr (val t.o) (mp t a1) (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.VWit.link {a2} {a3}  : R (_root_.LedgerRules.ChainCircuits.VWit.link (val S.o) Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.VWit.link (val t.o) Z (mp t a2) (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.gapRow {a3} {a4} {a5}  : R (_root_.LedgerRules.ChainCircuits.gapRow Z two (val S.o) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.gapRow Z two (val t.o) (mp t a3) (mp t a4) (mp t a5) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.gapChk {a3} {a4} {a5} {a6}  : R (_root_.LedgerRules.ChainCircuits.gapChk Z two (val S.o) a3 a4 a5 a6) fun t => _root_.LedgerRules.ChainCircuits.gapChk Z two (val t.o) (mp t a3) a4 (mp t a5) (mp t a6) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.V {a3} {a4}  : R (_root_.LedgerRules.ChainCircuits.V (val S.o) Z (hGap Z two Kc) a3 a4) fun t => _root_.LedgerRules.ChainCircuits.V (val t.o) Z (hGap Z two Kc) (mp t a3) (mp t a4) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Lift {a2} {a3}  : R (_root_.LedgerRules.ChainCircuits.Lift (val S.o) Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.Lift (val t.o) Z (mp t a2) (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.root {a1} {a2} (h : Tag a1)  : ∀ {a3}, R (_root_.LedgerRules.ChainCircuits.root S.o a1 a2 a3) fun t => _root_.LedgerRules.ChainCircuits.root t.o a1 a2 (mp t a3) := by induction a2 <;> intro l <;> cases l <;> unf <;> par
theorem LibMirrorModel.LedgerRules.ChainCircuits.pathOf {a1} {a2} (h : Tag a1)  : ∀ {a3 a4}, R (_root_.LedgerRules.ChainCircuits.pathOf S.o a1 a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.pathOf t.o a1 a2 (mp t a3) a4 := by ind a2
theorem LibMirrorModel.LedgerRules.ChainCircuits.Fr.push {a1} {a2} (h : Tag a1)  : ∀ {a3}, R (_root_.LedgerRules.ChainCircuits.Fr.push S.o a1 a2 a3) fun t => _root_.LedgerRules.ChainCircuits.Fr.push t.o a1 (mp t a2) (mp t a3) := by induction a2 with | nil => intro; unf; par | cons x _ _ => intro; cases x <;> unf <;> par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Fr.root {a1} {a2} (h : Tag a1)  : R (_root_.LedgerRules.ChainCircuits.Fr.root S.o a1 a2) fun t => _root_.LedgerRules.ChainCircuits.Fr.root t.o a1 (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Fr.doc {a0 : ChainCircuits.Fr Term}  : R (_root_.LedgerRules.ChainCircuits.Fr.doc a0) fun t => _root_.LedgerRules.ChainCircuits.Fr.doc (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.chunks [Mp α β] {C n} : ∀ {l : List α}, R (_root_.LedgerRules.ChainCircuits.chunks C n l) fun t => _root_.LedgerRules.ChainCircuits.chunks C n (mp t l) := by ind n
theorem LibMirrorModel.LedgerRules.ChainCircuits.tree {a1} {a2} (h : Tag a1)  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.tree S.o a1 a2) fun t => _root_.LedgerRules.ChainCircuits.tree t.o a1 (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Hd.m {a2}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Hd.m S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.Hd.m t.o Z (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Hd.u {a1}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Hd.u S.o a1) fun t => _root_.LedgerRules.ChainCircuits.Hd.u t.o (mp t a1) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Body.vpub {a2} {a3} {a4}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Body.vpub S.o Z a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Body.vpub t.o Z (mp t a2) (mp t a3) a4 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Hd.spub {a2} {a3}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Hd.spub S.o Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.Hd.spub t.o Z (mp t a2) a3 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Body.facts {a2} {a3}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Body.facts S.o Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.Body.facts t.o Z (mp t a2) (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pack.facts {a2}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Pack.facts S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.Pack.facts t.o Z (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Pack.one {a0 : Pack Term}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Pack.one a0) fun t => _root_.LedgerRules.ChainCircuits.Pack.one (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.unlift {a3}  : ∀ {a2}, TermBytesModel.R (_root_.LedgerRules.ChainCircuits.unlift S.o Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.unlift t.o Z (mp t a2) (mp t a3) := by ind a3
theorem LibMirrorModel.LedgerRules.ChainCircuits.R {a4} {a5}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.R S.o Z (hGap Z two Kc) box a4 a5) fun t => _root_.LedgerRules.ChainCircuits.R t.o Z (hGap Z two Kc) box (mp t a4) (mp t a5) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.genesis   : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.genesis S.o Z (hGap Z two Kc)) fun t => _root_.LedgerRules.ChainCircuits.genesis t.o Z (hGap Z two Kc) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Blk.leaves {a0 : Blk Term}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Blk.leaves a0) fun t => _root_.LedgerRules.ChainCircuits.Blk.leaves (mp t a0) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Blk.view {a2} {a3}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Blk.view S.o Z a2 a3) fun t => _root_.LedgerRules.ChainCircuits.Blk.view t.o Z (mp t a2) (mp t a3) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.insW {a1} {a2}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.insW S.o a1 a2) fun t => _root_.LedgerRules.ChainCircuits.insW t.o (mp t a1) (mp t a2) := by ind a2
theorem LibMirrorModel.LedgerRules.ChainCircuits.sortW {a1}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.sortW S.o a1) fun t => _root_.LedgerRules.ChainCircuits.sortW t.o (mp t a1) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.gaps {a1}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.gaps S.o a1) fun t => _root_.LedgerRules.ChainCircuits.gaps t.o (mp t a1) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.gapLeaves {a1}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.gapLeaves S.o a1) fun t => _root_.LedgerRules.ChainCircuits.gapLeaves t.o (mp t a1) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.fileRoot {a2}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.fileRoot S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.fileRoot t.o Z (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Win.file {a2} {a3 : Win Term} {a4}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Win.file Z two a2 a3 a4) fun t => _root_.LedgerRules.ChainCircuits.Win.file Z two a2 (mp t a3) (mp t a4) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Win.step {a3} {a4} {a5}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Win.step S.o Z two a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.Win.step t.o Z two (mp t a3) a4 (mp t a5) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.setOf {a2 : List (View Term)} {a3}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.setOf Z two a2 a3) fun t => _root_.LedgerRules.ChainCircuits.setOf Z two (mp t a2) a3 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.gapRead {a3} {a4} {a5} {a6} {a7} {a8}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.gapRead S.o Z two a3 a4 a5 a6 a7 a8) fun t => _root_.LedgerRules.ChainCircuits.gapRead t.o Z two (mp t a3) (mp t a4) a5 (mp t a6) a7 a8 := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.St.sp {a2 : St Term ((hGap Z two Kc).S Term)}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.St.sp S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.St.sp t.o Z (mp t a2) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.apply {a3} {a4} {a5}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.apply S.o Z (hGap Z two Kc) a3 a4 a5) fun t => _root_.LedgerRules.ChainCircuits.apply t.o Z (hGap Z two Kc) (mp t a3) (mp t a4) (mp t a5) := by unf; par
theorem LibMirrorModel.LedgerRules.ChainCircuits.rises {a1}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.rises S.o a1) fun t => _root_.LedgerRules.ChainCircuits.rises t.o (mp t a1) := by induction a1 with | nil => unf; par | cons _ l _ => cases l <;> unf <;> par
theorem LibMirrorModel.LedgerRules.ChainCircuits.Blk.sorted {a2}  : TermBytesModel.R (_root_.LedgerRules.ChainCircuits.Blk.sorted S.o Z a2) fun t => _root_.LedgerRules.ChainCircuits.Blk.sorted t.o Z (mp t a2) := by unf; par
end LedgerRules.LiteralVoids.TermBytesModel
