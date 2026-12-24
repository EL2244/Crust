import LedgerRules.DevicePayments
import LedgerRules.HonestBuildShown
/-! An honest Build is released: Table.press answers (with fit) and the user consents. t <= r. -/
namespace LedgerRules.ChainCircuits.DevicePress
open List DefaultFormat Safe
open PS hiding gd
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {V : Vs W} {ys : List (Payee W)}
theorem page_count : ∀ {l : List (Note W × ChainCircuits.Shown W)} {pp}, l.mapM (page o P ys) = some pp → pp.flatten.countP (fun | .own v _ => v != 0 | _ => false) +
    (pp.flatten.filterMap fun | .to f v => some (f, v) | _ => none).countP (·.2 != 0) ≤ l.countP (·.1.v != 0)
  | [], _, h => by cases h; exact Nat.le_refl _
  | x :: l, _, h => by
    simp only [mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
    obtain ⟨a, u, _, v, rfl⟩ := h
    have := page_count v
    simp only [page] at u; split at u; rotate_left; split at u; rotate_left; obtain ⟨_, _, u⟩ := Option.map_eq_some_iff.1 u
    all_goals cases u; simp [countP_cons] at this ⊢ <;> (try split) <;> omega
theorem few_of {A d sd R one sole tab c en ln own F x t M i} (on : ∀ B ∈ tab, ∀ k, B.par.off k = false) (h : pressK o A d sd R one sole tab ys [] c en ln own F x = some t) (w : F.whole = true)
    (ap : approves M i (Pg.base t.2) = true) (n : (F.q.acts false).countP (·.v != 0) ≤ M.countP (·.2 != 0) + 3) : few t.2 = true := by
  obtain ⟨_, _, B, mb, p, _, _, _, sg, _⟩ := pressK_whole on h w
  obtain ⟨_, pp, g, _, e⟩ := DefaultFormat.press_inv p
  have a := (isPerm_iff.1 (Bool.and_eq_true_iff.1 ap).1).countP_eq (·.2 != 0)
  have k := page_count g
  have z : (t.1.1.1.outs.zip t.1.1.2.2.2.2.1).countP (·.1.v != 0) ≤ t.1.1.1.outs.countP (·.v != 0) := by
    generalize t.1.1.1.outs = u; generalize t.1.1.2.2.2.2.1 = s
    induction u generalizing s with | nil => simp | cons _ _ i => cases s with | nil => simp | cons _ s => have := i s; simp only [zip_cons_cons, countP_cons]; omega
  have dp : t.1.1.1 = F.q.display o B.par := by obtain ⟨_, u⟩ := Option.ite_none_right_eq_some.1 sg; exact (Prod.mk.inj (Option.some.inj u)).1.symm
  have b : t.2.countP (fun | .pg (.own v _) => v != 0 | _ => false) = (Pg.base t.2).countP (fun | .own v _ => v != 0 | _ => false) := by
    rw [Pg.base, countP_filterMap]; exact countP_congr fun p _ => by rcases p with (_ | _ | _ | _) | _ <;> simp
  have c1 : (t.1.1.1.chg.toList.map fun n => Page.own (W := W) (n.v - UInt64.ofNat t.1.1.1.cap) (c.own o B.par ln F.q)).countP (fun | .own v _ => v != 0 | _ => false) ≤ 1 :=
    Nat.le_trans countP_le_length (by cases t.1.1.1.chg <;> simp)
  dsimp only at e k
  rw [e, cons_append, filterMap_cons_none rfl, filterMap_append, filterMap_map, (filterMap_eq_nil_iff (l := Option.toList _)).2 (by intro _ _; rfl), append_nil] at a
  rw [few, decide_eq_true_eq]; refine Nat.le_trans (Nat.le_of_eq ((countP_congr fun p _ => by rcases p with (_ | _ | _ | _) | _ <;> exact .rfl).trans b)) ?_
  rw [e, cons_append, countP_cons_of_neg (by simp), countP_append]
  rw [dp] at z k c1 ⊢; have : (F.q.display o B.par).outs = F.q.acts false := rfl; rw [this] at z k
  have k := Nat.le_trans (Nat.le_of_eq (congrArg (_ + ·) a.symm)) (Nat.le_trans k (Nat.le_trans z n)); omega
theorem build_count (hP : P.Ok) (ow : P.own = false) {Au low live au vr x r os p} (b : DefaultFormat.build o P Au V low live au vr x r os = some (p, ys))
    (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o au vr y.1.2).pk o P) : (p.q.acts false).countP (·.v != 0) ≤ r.to.countP (·.2.1 != 0) + os.countP (· != 0) + 1 := by
  obtain ⟨r', ak, b⟩ := Option.bind_eq_some_iff.1 b
  obtain ⟨_, kk, _, rfl⟩ := ask_spec hP.on ak
  simp only [Vs.build, Vs.req, PS.req, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at b
  obtain ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, p, b1, m, _, _, _, rfl, _⟩ := b
  obtain ⟨-, ps, pm⟩ := build_outs (nk := fun j => (pakV o au vr j).nk) hP ow b1 fun y m => ⟨hi y m, rfl, rfl⟩
  have z {α} (l : List α) (f : α → Bool) (n) : (l.zipIdx n).countP (f ·.1) = l.countP f := (countP_map (f := Prod.fst) (p := f)).symm.trans (by rw [zipIdx_map_fst])
  erw [pm.countP_eq, countP_map, z _ (fun y : W × Nat × W => UInt64.ofNat y.2.1 != 0)]
  simp only [map_cons, map_map, cons_append, countP_cons, countP_append, countP_map, Function.comp_def, UInt64.ofNat_toNat]
  rw [z _ (fun y : Adr W × U × List W => y.2.1 != 0), countP_append, countP_map]; erw [z os (· != 0)]
  simp; split <;> omega
theorem row_at {T : Table W} {br b} (h : T.at? br = some b) : T.dev.find? (·.par.branch == br) = some b.row ∧ row T.tab br = b.memo := by
  have h := (Option.filter_eq_some_iff.1 h).1
  refine ⟨by rw [Table.dev, find?_map]; exact congrArg (Option.map _) h, ?_⟩
  simp only [row, Table.tab]; generalize T.rows = l at h
  induction l with
  | nil => cases h
  | cons a l i => rw [find?_cons] at h; rw [map_cons, lookup_cons, BEq.comm]; split at h <;> simp_all
/-- RELEASED: Build, the cc words, the table's press, her test -/
theorem build_release {D} (nc : NC o.H (zero o) D) (hP : P.Ok) (ow : P.own = false) (num : NumInj o) (L : PS.Law o V.s) {T : Table W} {B sd R occ one sole ln own y s Au low live x r os p0 w} {c : Card W} {M : Means W}
    (tb : T.at? P.branch = some B) (eP : B.par = P) (my : (V, true) ∈ B.memo) (u : ∀ Z ∈ B.memo, Z.1.s.par o = V.s.par o → Z = (V, true))
    (b : DefaultFormat.build o P Au V low live (c.avk o B.d sd) (c.view o sd) x r os = some (p0, ys)) (hi : ∀ y ∈ r.ins, y.2.pk = (pakV o (c.avk o B.d sd) (c.view o sd) y.1.2).pk o P)
    (nz : ∀ y ∈ r.to, y.1.pk ≠ zero o ∨ y.2.1 ≠ 0) (lw : w.length = B.cc.toNat * p0.q.hd.As.length) (lm : lim o P T.tab c = true ∧ ln.all (· < T.cap) = true)
    (t1 : c.t.toNat ≤ B.r ∧ c.t.toNat ≤ B.tmax) (n : c.n < 256 ^ 8 ∧ T.cap ≤ 256) (tl : r.ext.till ≠ 0 ∨ P.win ≠ 0) (fw : os.countP (· != 0) ≤ 2) : let q := (p0.withMemo (p0.q.hd.memo ++ w)).q
    meanC o P V ys (c.avk o B.d sd) (c.view o sd) r.chg q ⊆ D → ((B.cc || B.au == .e) = true → occ sd c q = true) →
    R.surplus o P q.hd y = some s ∧ s.natAbs < 256 ^ 16 ∧ s ≤ M.tip → (∀ u ∈ y, R.dig u ≠ zero o) → ((ln.isSome || own) = true → y.all sole = true) →
    M.src = c.avk o B.d sd → M.pay ~ r.to.map (fun y => (V.s.fp o y.1, y.2)) → M.keys = laneKeys ln own →
    M.into = some M.src ∨ r.ins ≠ [] ∧ r.ext.coin = 0 ∨ c.own o P ln q = true → M.parts = [] ∧ M.seat = 0 ∧ 0 ≤ M.rest → q.hd.As.length ≤ M.cells → (r.cap.toNat : Int) ≤ M.cap →
    M.out = r.pub → M.lane = r.lane → r.ext.till ≠ 0 ∧ r.ext.till ≤ M.till ∨ (bX1 P x r.ext.till).toNat ≤ M.last →
    ∃ t, T.press o sd R occ one sole ys [] c (c.tag o B.d sd) ln own ⟨q, [], none, false⟩ y = some t ∧ consents M t.2 = true ∧ t.1.2.1 = if r.ins = [] then [] else [(c.key, q.msg o P)] := by
  intro q k oc e dz so m1 m2 m3 m4 m5 m6 m7 m8 m9 m10
  obtain ⟨f, rw⟩ := row_at tb
  obtain ⟨r', ak, b'⟩ := Option.bind_eq_some_iff.1 b
  obtain ⟨_, _, _, er⟩ := ask_spec hP.on ak
  have hi' : ∀ y ∈ r'.ins, y.2.pk = (pakV o (c.avk o B.d sd) (c.view o sd) y.1.2).pk o P := by rw [er]; exact hi
  obtain ⟨t, pr, sg⟩ := build_pressK (one := one) hP (f.trans (by rw [← eP]; rfl)) (rw ▸ my) (rw ▸ u) lm.1 t1 b' lw rfl (by rw [er]; exact tl) hi' e.1 dz so lm.2
  obtain ⟨c1, c2⟩ := build_consents nc hP ow num L (M := M) b hi nz f eP (rw ▸ my) (rw ▸ u) k pr
  have cs := c1 m1 m2 m3 m4 m5 m6 m7 m8 (fun _ g => by cases e.1.symm.trans g; exact e.2.2) m9 m10
  obtain ⟨sh, _, _, _, _, _, _, Bt, _, ck⟩ := Vs.build_tail (rg := False) hP b' lw hi' nofun
  have br : q.hd.branch = P.branch := Bt.ok.branch
  have wh : FReq.whole ⟨q, [], none, false⟩ = true := by simp [FReq.whole, q, SReq.hi, Bt.ok.lo, Bt.ok.As, Plan.lks]
  obtain ⟨_, ck⟩ := Option.isSome_iff_exists.1 ck
  obtain ⟨_, _, pm, _⟩ := (Vs.chk_iff hP.on).1 ck
  have hd := beq_iff_eq.1 (find?_some (p := fun Z : Vs W × Bool => q.hd.memo.head? == some (Z.1.s.par o)) (BranchPress.pick_of (row := row T.tab) (h := q.hd) (V := (V, true)) (br ▸ rw ▸ my) (br ▸ rw ▸ u) (by rw [pm]; rfl)))
  have fe := few_of Table.dev_on pr wh (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 cs).1).1).1 (by
    have := build_count hP ow b hi; have g := (m2.map fun y => (y.1, y.2.1)).countP_eq (·.2 != 0)
    simp only [countP_map, Function.comp_def] at g ⊢; rw [g]; exact Nat.le_trans this (by omega))
  refine ⟨t, Option.bind_eq_some_iff.2 ⟨B, br ▸ tb, Option.filter_eq_some_iff.2 ⟨pr, ?_⟩⟩, cs, by rw [sg, er]⟩
  simp only [Vs.shapeT, Bool.and_eq_true] at sh
  simp only [wh, fe, Bool.or_true, Bool.true_and, Bool.and_true, Bool.and_eq_true, all_eq_true, Branch.shaped, any_eq_true, eP]
  exact ⟨by cases g : (B.cc || B.au == .e); rfl; exact oc g, c2 n fun _ g => by cases e.1.symm.trans g; exact e.2.1, sh.1, _, my, beq_iff_eq.2 hd, sh.2⟩
end LedgerRules.ChainCircuits.DevicePress
#print axioms LedgerRules.ChainCircuits.DevicePress.build_release
#print axioms LedgerRules.ChainCircuits.DevicePress.build_count
