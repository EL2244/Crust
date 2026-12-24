import LedgerRules.PrivacyReorderProve
import LedgerRules.TwoOrderRuns
import LedgerRules.OrderKeepingRelation
/-! The core on free words meets Blind. -/
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
namespace LedgerRules.Criterion.TwoOrders
open List LedgerRules.ChainCircuits
variable {W : Type} [DecidableEq W] {o : Ops W} {l : W → W → Bool} {Q : W → Prop} {P : Par} {two : Bool} {R : Nat}
def Free (o : Ops W) : Prop := (∀ {t xs u ys}, o.H t xs = o.H u ys → t = u ∧ xs = ys) ∧ Safe.NumInj o
def Opens (o : Ops W) (P : Par) (x : VPub W U Bool) (w : VWit W U Bool) : Prop :=
  x.g.length = w.pos.length ∧ x.A = (w.link (val o) P x).cell (val o) P
theorem opens_of (hP : P.Ok) {Hs x y} (h : (ChainCircuits.R o P Hs box (.v x) y).isSome = true) : ∃ ls w, y = .v ls w ∧ Opens o P x w := by
  cases y with
  | v ls w =>
    obtain ⟨_, h⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.1 h
    have h := (LedgerRules.ite_some h).1
    simp only [VWit.shape, Bool.and_eq_true, beq_iff_eq] at h
    have := all_eq_true.1 h.2 (.cell, .eqW true x.A ((w.link (val o) P x).cell (val o) P)) (mem_append_left _ (mem_append_left _ (.tail _ (.tail _ (.tail _ (.head _))))))
    exact ⟨ls, w, rfl, h.1.1.trans h.1.2.1.1.symm, by simpa [hP.on, Chk.ok] using this⟩
  | _ => cases h
abbrev Use (W : Type) := W × W × Pos W U Bool
def uses (o : Ops W) (P : Par) (g : List (Bool × W × W)) (rho : W) (ps : List (Pos W U Bool)) : List (Use W) :=
  (g.zip ps).filterMap fun q => if q.1.1 && !q.2.isV (val o) P then some (q.1.2.1, rho, q.2) else none
def US (o : Ops W) (P : Par) (a b : Use W) : Prop := b.1 = a.1 ∧ b.2.2.sp = a.2.2.sp ∧ b.2.2.v = a.2.2.v ∧
  (a.2.2.sp = true → b.2.2.y (val o) P b.2.1 = a.2.2.y (val o) P a.2.1 ∧ b.2.2.f = a.2.2.f ∧ b.2.2.t = a.2.2.t)
theorem fm_eq {α β γ} {S : α → β → Prop} {f : α → Option γ} {g : β → Option γ} {a b} (h : F2 S a b) (k : ∀ x y, S x y → g y = f x) :
    b.filterMap g = a.filterMap f := by
  induction h with | nil => rfl | cons r _ ih => rw [filterMap_cons, filterMap_cons, k _ _ r, ih]
theorem fm_f2 {α β γ} {S : β → γ → Prop} {f : α → Option β} {g : α → Option γ} (k : ∀ x, OR S (f x) (g x)) : ∀ a : List α, F2 S (a.filterMap f) (a.filterMap g)
  | [] => .nil
  | x :: a => by
    have := k x; rw [filterMap_cons, filterMap_cons]; generalize f x = u at this; generalize g x = v at this
    cases this with | none => exact fm_f2 k a | some r => exact .cons r (fm_f2 k a)
variable (fr : Free o) (hP : (emp P).Ok)
include fr hP
theorem uses_eq {rho rho'} : ∀ (g : List (Bool × W × W)) (ps ps' : List (Pos W U Bool)), g.length = ps.length → g.length = ps'.length →
    (((g.map (·.1)).zip ps).map fun q => (val o).sel q.1 (q.2.a (val o) (emp P) rho) (val o).z) =
    (((g.map (·.1)).zip ps').map fun q => (val o).sel q.1 (q.2.a (val o) (emp P) rho') (val o).z) → F2 (US o (emp P)) (uses o (emp P) g rho ps) (uses o (emp P) g rho' ps')
  | [], _, _, _, _, _ => .nil
  | (false, _) :: g, _ :: ps, _ :: ps', a, b, e => uses_eq g ps ps' (Nat.succ.inj a) (Nat.succ.inj b) (cons.inj e).2
  | (true, _) :: g, p :: ps, p' :: ps', a, b, e => by
    refine .cons ?_ (uses_eq g ps ps' (Nat.succ.inj a) (Nat.succ.inj b) (cons.inj e).2)
    have e : desc (val o) (emp P) p.sp p.z (p.cm (val o) (emp P) rho) = desc (val o) (emp P) p'.sp p'.z (p'.cm (val o) (emp P) rho') := (cons.inj e).1
    have off : ∀ k, P.off k = false := hP.on
    simp only [desc, u, off, Bool.false_eq_true, ite_false] at e
    obtain ⟨e1, e2⟩ := fr.1 e
    have s : p'.sp = p.sp := by revert e1; cases p.sp <;> cases p'.sp <;> decide
    obtain ⟨k, e3⟩ := cons.inj (fr.1 (cons.inj (cons.inj e2).2).1).2
    refine ⟨rfl, s, (fr.2.n (cons.inj (cons.inj e3).2).1).symm, fun q => ?_⟩
    have f := (cons.inj e3).1
    dsimp only at q; simp only [Pos.k, Pos.psi, s, q, val, ite_true] at k f
    obtain ⟨k1, k2⟩ := cons.inj (fr.1 k).2
    exact ⟨(cons.inj k2).1.symm, f.symm, k1.symm⟩
theorem opens_eq {x w w'} (a : Opens o (emp P) x w) (b : Opens o (emp P) x w') :
    F2 (US o (emp P)) (uses o (emp P) x.g w.rho w.pos) (uses o (emp P) x.g w'.rho w'.pos) ∧ (x.last = true → w'.w = w.w) := by
  obtain ⟨p, q⟩ := append_inj' (fr.1 (cons.inj (fr.1 (cons.inj (cons.inj (fr.1 (a.2.symm.trans b.2)).2).2).1).2).1).2 rfl
  refine ⟨uses_eq fr hP _ _ _ a.1 b.1 p, fun z => ?_⟩
  have off : ∀ k, P.off k = false := hP.on
  rw [z] at q; have := (fr.2.n2 (cons.inj (cons.inj (fr.1 (cons.inj q).1).2).2).1).1
  simp only [uN, off, Bool.false_eq_true, ite_false] at this; exact this.symm
theorem moves_eq (b t) {f g : Fact W → Option (Wit W)} (h : ∀ x, OR (fun y y' => (∃ ls w, y = .v ls w ∧ Opens o (emp P) x w) ∧
    ∃ ls w, y' = .v ls w ∧ Opens o (emp P) x w) (f (.v x)) (g (.v x))) : ChainCircuits.moves o (emp P) b g t = ChainCircuits.moves o (emp P) b f t := by
  unfold ChainCircuits.moves; dsimp only
  generalize hw : filterMap _ (range t.As.length) = ws'; generalize hv : filterMap _ (range t.As.length) = ws
  have r : F2 (fun y y' => y'.1 = y.1 ∧ Opens o (emp P) y.1 y.2 ∧ Opens o (emp P) y.1 y'.2) ws ws' := by
    subst hw hv; refine fm_f2 (fun k => ?_) _
    generalize t.vpub o _ _ k = x; have := h x
    generalize f _ = y at this; generalize g _ = y' at this
    cases this with | none => exact .none | some r => obtain ⟨⟨_, _, rfl, a⟩, _, _, rfl, b⟩ := r; exact .some ⟨rfl, a, b⟩
  have s : F2 (US o (emp P)) (ws.flatMap fun y => uses o (emp P) y.1.g y.2.rho y.2.pos) (ws'.flatMap fun y => uses o (emp P) y.1.g y.2.rho y.2.pos) := by
    clear hw hv; induction r with
    | nil => exact .nil
    | cons a _ ih => rw [flatMap_cons, flatMap_cons, a.1]; exact (opens_eq fr hP a.2.1 a.2.2).1.app ih
  congr 1
  · exact fm_eq s fun x y ⟨_, a, b, d⟩ => by
      rw [a]; split
      · rw [b, (d ‹_›).1, (d ‹_›).2.1, (d ‹_›).2.2]
      · rfl
  · exact fm_eq s fun x y ⟨a, b, d, _⟩ => by rw [a, b, d]
  · exact fm_eq r fun x y ⟨a, b, d⟩ => by
      rw [a]; split
      · rw [(opens_eq fr hP b d).2 ‹_›]
      · rfl
omit fr hP
variable (o l P two R Q)
def altK : Alt (design P two R W o) := let c := design P two R W (reO o l)
  ⟨c.apply, c.R, c.accept, c.part, c.prove, c.job, c.ask, c.store, c.agg, c.mkBlk⟩
theorem alt_eq : design (emp P) two R W (reO o l) = alt (design (emp P) two R W o) (altK o l (emp P) two R) := by krfl
def PRK (k k' : Pack W) : Prop := k ~ k' ∧ (Srt o.lt (kS o P) k ∧ Srt l (kS o P) k' ∨ k' = k ∧ (dPack k).Cl Q)
def parK : ParOrders (design P two R W o) := ⟨Q, PRK o l Q P, fun f => ∃ i ws, f = Fact.d i ws, Chain o P (hGap P two R)⟩
variable {o l P two R Q}
theorem PRK.eq (g : Agree Q o.lt l) (t : StrictTotal l) (z : Closed o Q) {k k'} (h : PRK o l Q P k k') (c : (dPack k).Cl Q) : k' = k :=
  h.2.elim (fun s => s.2.eq t (fun a b e => (Laws.ent a b).1 (Doc.cons.inj e).2) h.1.symm (s.1.congr g fun y m => cl_cons.2 ⟨cl_w.2 (z.m (dq_body.1 (dq_pack.1 c y m).1).1), cl_map.1 c y m⟩)) (·.1)
theorem kS_re : kS (reO o l) P = kS o P := by krfl
theorem kP_re : kP (reO o l) P = kP o P := by krfl
theorem mk_re (g : Agree Q o.lt l) (t0 : StrictTotal o.lt) (t : StrictTotal l) (c : Closed o Q) {ks : Blk W} (q : ∀ k ∈ ks, DQ Q (dPack k)) :
    Doc.sortOn l (kP (reO o l) P) ks = Doc.sortOn o.lt (kP o P) ks := by
  rw [kP_re]
  refine (srt_sortOn t ..).eq t (fun a b e => ?_) ((sortOn_perm ..).trans (sortOn_perm ..).symm) ((srt_sortOn t0 ..).congr g fun k m => cl_map.2 fun y n => ?_)
  · exact (map_inj_right fun x y z => (Laws.ent x y).1 (Doc.cons.inj z).2).1 (dlist_inj (Doc.set.inj e))
  · have d := q k ((sortOn_perm ..).subset m); exact cl_cons.2 ⟨cl_w.2 (c.m (dq_body.1 (dq_pack.1 d y n).1).1), cl_map.1 d y n⟩
theorem PRK.symm {k k'} (h : PRK o l Q P k k') : PRK (reO o l) o.lt Q P k' k := ⟨h.1.symm, h.2.imp (fun a => kS_re (o := o) (l := l) (P := P) ▸ a.symm) fun ⟨a, b⟩ => ⟨a.symm, a ▸ b⟩⟩
theorem PRK.fn (g : Agree Q o.lt l) (t : StrictTotal l) (z : Closed o Q) {k a b} (x : PRK o l Q P k a) (y : PRK o l Q P k b) : a = b := by
  rcases x.2 with s | s
  · rcases y.2 with u | u
    · exact s.2.eq t (fun a b e => (Laws.ent a b).1 (Doc.cons.inj e).2) (x.1.symm.trans y.1) u.2
    · rw [x.eq g t z u.2, u.1]
  · rw [y.eq g t z s.2, s.1]
end LedgerRules.Criterion.TwoOrders
