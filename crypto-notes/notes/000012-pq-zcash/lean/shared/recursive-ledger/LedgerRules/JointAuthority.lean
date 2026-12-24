import LedgerRules.CoFundingSafety
import LedgerRules.GameWinReductions
import LedgerRules.SafeAcct
import LedgerRules.JointAuthorityPlain
/-! The design with shares meets the joint clause of authority (JointAuthority.okJoint). -/
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
deriving instance ReflBEq, LawfulBEq for JointAuthority.Tgt
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List JointAuthority
variable {W : Type} [DecidableEq W] (o : Ops W) (P : Par) {Hs : Hist} {D : List (Call W)}
def txJ (z : WB W) (hon : Note W → Option Nat) (coin : Option Nat) : Tx W :=
  ⟨(z.mv o P).ins.map fun n => (n.cm o, n.v.toNat, hon n), (z.mv o P).outs, (z.mv o P).chg, z.b.fee.toNat, toInt z.b.vbal, coin, true⟩
abbrev ScrF (W : Type) := Display (Note W) W × List (Note W × Int) × (Int × Int) × List (W × W × U × U)
def feeB (b : Body W) (l : List (W × W × U × U)) : Option (Note W) := l.head?.map fun f => ⟨f.1, b.As.getLastD (zero o), f.2.1, f.2.2.1⟩
/-- a screen (display, amounts, part of fee note and vbal, the fee note held or read: own change only if the display has it) as plain data, read against body b -/
def screenJ (b : Body W) (party : Nat) (s : ScrF W) : Disp W := let d := s.1
  { party, head := d.txid == b.m o P && d.memo == b.memo && d.ext.coin == b.coin && d.ext.till == b.till.toNat && d.last.all (b.x.toNat < ·)
    ins := d.ins.map (svn o), outs := d.outs.map (svn o), conds := d.conds.map (svn o), rest := d.rest, pub := d.pub
    net := sumV d.ins - sumV d.outs - sumV (feeB o b s.2.2.2).toList, cap := (s.2.2.2.head?.map (·.2.2.2.toNat)).getD 0, chg := (feeB o b s.2.2.2).map fun n => ((atFee n b.fee.toNat).cm o, n.v.toNat)
    pays := (.fee, s.2.2.1.1.toNat) :: (.withdraw, s.2.2.1.2.toNat) :: s.2.1.map fun y => (.out (y.1.cm o), y.2.toNat) }
def dispJ (b : Body W) (who : W → Nat) (p : W × FReq W) : Disp W := screenJ o P b (who p.1) (p.2.q.display o P, p.2.pays o P, p.2.tail o P, p.2.fees)
/-- m was signed by the solo signer (Dev), under another branch -/
def SoloDev (D : List (Call W)) (br : U) (m : W) : Prop := ∃ au q ks, Dev o P D au q ks ∧ q.tau = none ∧ q.msg o P = m ∧ q.hd.branch ≠ br
variable {o P}
theorem amt_ge {α} [BEq α] [LawfulBEq α] {l : List (α × Nat)} {t v} (m : (t, v) ∈ l) : v ≤ amt l t := by
  induction l with
  | nil => cases m
  | cons a l ih =>
    unfold amt tot at *; rcases mem_cons.1 m with rfl | m
    · simp
    · have := ih m; rw [filter_cons]; split <;> (try simp only [map_cons, sum_cons]) <;> omega
theorem amt_flat {α β} [BEq α] (f : β → List (α × Nat)) (l : List β) (t) : (amt (l.flatMap f) t : Int) = (l.map fun b => (amt (f b) t : Int)).sum := by
  unfold amt tot; induction l <;> simp_all
theorem tot_svn (l : List (Note W)) : (tot (l.map (svn o)) : Int) = sumV l := by simp [tot, sumV_nat, svn, Function.comp_def]
theorem cast_sumF {α} (f : α → Nat) (l : List α) : (((l.map f).sum : Nat) : Int) = (l.map fun a => (f a : Int)).sum := by induction l <;> simp_all
theorem nat_sum {l : List (Note W × Int)} (h : ∀ y ∈ l, 0 ≤ y.2) : (((l.map (·.2.toNat)).sum : Nat) : Int) = (l.map (·.2)).sum := by
  rw [cast_sumF]; exact congrArg _ (map_congr_left fun y m => Int.toNat_of_nonneg (h y m))
variable {b : Body W} {who : W → Nat} {p : W × FReq W} {S : List (W × FReq W)}
theorem amts (r : RanF o P D p) : amt (dispJ o P b who p).pays .fee = (p.2.tail o P).1.toNat ∧ amt (dispJ o P b who p).pays .withdraw = (p.2.tail o P).2.toNat ∧
    (∀ k, (amt (dispJ o P b who p).pays (.out k) : Int) = into o P k p.2) ∧
    (tot (dispJ o P b who p).pays : Int) = (p.2.tail o P).1.toNat + (p.2.tail o P).2.toNat + ((p.2.pays o P).map (·.2)).sum := by
  have n := r.funded.2.1
  have q : ∀ a : W, (Tgt.out a == .fee) = false ∧ (Tgt.out a == .withdraw) = false := fun a => by simp
  refine ⟨by simp [dispJ, screenJ, amt, tot, filter_map, Function.comp_def, q], by simp [dispJ, screenJ, amt, tot, filter_map, Function.comp_def, q], fun k => ?_, ?_⟩
  · rw [into, ← nat_sum fun y m => n y (mem_filter.1 m).1]
    simp only [dispJ, screenJ, amt, tot, filter_cons, filter_map, Function.comp_def, beq_iff_eq, reduceCtorEq, ite_false, map_map]
    congr 3
  · rw [← nat_sum n]; simp [dispJ, screenJ, tot, Function.comp_def]; omega
variable (c : Cx o P D) {Au : Auth} {N : Slot o P Hs} {Sg : W × W → Prop} {z : WB W} (h : BOk Au N Sg D z) {hon coin}
include c h
theorem Cx.chgv : (z.mv o P).chg = [((z.chg o P).cm o, (z.vw (z.c - 1)).w.toNat - z.b.fee.toNat)] ∧ z.b.fee.toNat ≤ (z.vw (z.c - 1)).cap.toNat ∧
    (z.vw (z.c - 1)).cap.toNat ≤ (z.vw (z.c - 1)).w.toNat := by
  obtain ⟨a, _, b1, b2, _⟩ := h.chg c
  exact ⟨by simp only [WB.mv, a, ← UInt64.toNat_sub_of_le _ _ (UInt64.le_trans b1 b2)]; rfl, UInt64.le_iff_toNat_le.1 b1, UInt64.le_iff_toNat_le.1 b2⟩
theorem Cx.feeN (r : RanF o P D p) (hd : p.2.q.hd = z.b.toHd) : (feeB o z.b p.2.fees = none ∧ p.2.q.fee = none ∧ p.2.tail o P = (0, 0)) ∨ ∃ n, feeB o z.b p.2.fees = some n ∧
    n.v = (z.vw (z.c - 1)).w ∧ (dispJ o P z.b who p).cap = (z.vw (z.c - 1)).cap.toNat ∧ (atFee n z.b.fee.toNat).cm o = (z.chg o P).cm o := by
  cases e : p.2.fees with
  | nil => simp only [FReq.fees, append_eq_nil_iff, map_eq_nil_iff, Option.toList_eq_nil_iff] at e; exact .inl ⟨rfl, e.1, by simp only [FReq.tail, e]⟩
  | cons f l =>
    have k := (c.fees h r hd (e ▸ .head _ : f ∈ _)).1
    simp only [WB.fo, Nat.sub_add_cancel (c.cells h).1, ite_true, Option.some.injEq, Prod.mk.injEq] at k
    obtain ⟨_, _, b1, b2, _⟩ := h.chg c
    refine .inr ⟨_, rfl, k.2.1.symm, by simp [dispJ, screenJ, e, k], ?_⟩
    simp only [atFee, Note.cm, ← k.1, ← k.2.1, ← UInt64.toNat_sub_of_le _ _ (UInt64.le_trans b1 b2), UInt64.ofNat_toNat, getLastD_eq_getLast?,
      getLast?_eq_getElem?, ← getD_eq_getElem?_getD]; rfl
theorem Cx.agreesJ (r : RanF o P D p) (hd : p.2.q.hd = z.b.toHd) : JointAuthority.agrees (txJ o P z hon coin) (dispJ o P z.b who p) = true := by
  obtain ⟨_, d⟩ := r.dev; have s := c.shownF h d hd
  obtain ⟨i, ei⟩ := take?_of_subperm (l := (z.mv o P).ins.map (svn o)) (xs := (p.2.q.acts true).map (svn o)) (let ⟨u, a, b⟩ := s.inz; ⟨_, a.map _, b.map _⟩)
  obtain ⟨k, ek⟩ := take?_of_subperm s.conds
  have li := (take?_perm ei).length_eq; have lk := (take?_perm ek).length_eq; have lq : (JointAuthority.pos k).length ≤ k.length := length_filter_le _ _
  have rs := s.rest; have v := c.chgv h
  simp only [length_append, length_map] at li lk
  simp only [JointAuthority.agrees, Bool.and_eq_true, beq_iff_eq]
  refine ⟨⟨⟨⟨?_, by simp [dispJ, screenJ, txJ, SReq.display, hd]⟩, ?_⟩, ?_⟩, ?_⟩
  · simp only [dispJ, screenJ, SReq.display, hd, beq_self_eq_true, Bool.true_and, Option.all_eq_true, decide_eq_true_eq]
    intro e m; obtain ⟨y, my, rfl⟩ := mem_map.1 (min?_mem m); have := UInt64.le_iff_toNat_le.1 (s.win y my); omega
  · simp only [dispJ, screenJ, tot_svn]; cases feeB o z.b p.2.fees <;> simp [tot, sumV] <;> omega
  · rcases c.feeN (who := who) h r hd with ⟨a, e, _⟩ | ⟨n, a, e, f, g⟩
    · simp [dispJ, screenJ, a, SReq.display, SReq.chg, e]
    · rw [f]; simp only [dispJ, screenJ, a, Option.map_some, txJ, v.1, e, g]; simp; omega
  · have e1 : JointAuthority.take? (txJ o P z hon coin).notes (dispJ o P z.b who p).ins = some i := by rw [← ei]; simp only [Tx.notes, txJ, map_map]; rfl
    have e2 : JointAuthority.take? (txJ o P z hon coin).outs ((dispJ o P z.b who p).outs ++ (dispJ o P z.b who p).conds) = some k := by rw [← ek, map_append]; rfl
    rw [e1, e2]; simp only [Option.any_some, decide_eq_true_eq, dispJ, screenJ, SReq.display, hd]; omega
theorem Cx.tail1 (r : RanF o P D p) (hd : p.2.q.hd = z.b.toHd) : let t := p.2.tail o P
    0 ≤ t.1 ∧ t.1 ≤ (z.vw (z.c - 1)).w.toNat ∧ 0 ≤ sgn (toInt z.b.vbal) t.2 ∧ sgn (toInt z.b.vbal) t.2 ≤ (toInt z.b.vbal).natAbs := by
  have t := c.tail_once h (S := [p]) (by simpa using ⟨r, hd⟩) (by simp); have v := c.chgv h
  have k := r.cks; have e := fun f m => (c.fees h r hd (f := f) m).1
  simp only [FReq.cks, forall_mem_cons, all_eq_true, decide_eq_true_eq, hd] at k
  obtain ⟨_, _, _, k2, k3, _⟩ := k
  simp only [WB.fo, Nat.sub_add_cancel (c.cells h).1, ite_true, Option.some.injEq, Prod.mk.injEq] at e
  suffices _ ∧ _ ∧ _ from ⟨this.1, this.2.1, this.2.2, by simpa using t.2.2⟩
  replace t := t.2.1
  have x : ∀ l : Sh, 0 ≤ l.x ∧ 0 ≤ l.y := fun l => ⟨X_nn (·.2.1) l, X_nn (·.2.2) l⟩
  simp only [FReq.tail, FReq.fees, hd] at *
  cases ef : p.2.q.fee with
  | some f => have := k2 f (by simp [ef]); have := k3 f (by simp [ef]); have := x (p.2.sh o P f.2.1); obtain ⟨_, a, b⟩ := e f (by simp [ef]); simp only [a, b, sgn, beq_iff_eq] at *; split <;> omega
  | none => cases et : p.2.tl with
    | none => simp [sgn]
    | some u => have := x ((p.2.sh o P u.2.2.2.1).of p.2.q.lo); simp [ef, et] at t; simp only [sgn]; split <;> omega
/-- Every set of runs on distinct ranges that covers the honest inputs and coin, with a lane run for an honest coin, passes setJoint -/
theorem Cx.setJoint (rs : ∀ p ∈ S, RanF o P D p ∧ p.2.q.hd = z.b.toHd) (ap : S.Pairwise Apart) (cv : covers (txJ o P z hon coin) (S.map (dispJ o P z.b who)) = true)
    (ln : ∀ a, coin = some a → ∃ p ∈ S, who p.1 = a ∧ p.2.ln) : setJoint (txJ o P z hon coin) (S.map (dispJ o P z.b who)) = true := by
  have dc : ∀ p, (dispJ o P z.b who p).declared = true := fun p => by simp [Disp.declared, dispJ, screenJ]
  have cl : ∀ p, (dispJ o P z.b who p).claims = (dispJ o P z.b who p).pays := fun p => by simp [Disp.claims, dc]
  have v := c.chgv h; have t := fun p m => c.tail1 h (rs p m).1 (rs p m).2; have am := fun p m => amts (b := z.b) (who := who) (rs p m).1
  have sh := fun p (m : p ∈ S) => let ⟨_, d⟩ := (rs p m).1.dev; c.shownF h d (rs p m).2
  have dr : ∀ p ∈ S, (tot (dispJ o P z.b who p).pays : Int) = tot (dispJ o P z.b who p).ins + (-(p.2.tail o P).2).toNat := fun p m => by
    have := (rs p m).1.funded.1; have := t p m; have e : (tot (dispJ o P z.b who p).ins : Int) = sumV (p.2.q.acts true) := tot_svn _
    rw [(am p m).2.2.2, e]; unfold FReq.paid at *; omega
  have le : ∀ p ∈ S, tot (dispJ o P z.b who p).ins ≤ tot (dispJ o P z.b who p).pays := fun p m => by have := dr p m; omega
  have bl : ∀ p ∈ S, (dispJ o P z.b who p).blind = 0 := fun p m => by
    rw [Disp.blind, (am p m).1]; rcases c.feeN (who := who) h (rs p m).1 (rs p m).2 with ⟨_, _, e⟩ | ⟨n, a, _⟩
    · simp [e]
    · simp [dispJ, screenJ, a]
  have mo : ∀ p ∈ S, ∀ y ∈ p.2.pays o P, svn o y.1 ∈ (z.mv o P).outs := fun p m y u => (c.pays h (rs p m).1 (rs p m).2).subset (mem_map_of_mem u)
  have rm : ∀ p ∈ S, ∀ y ∈ (dispJ o P z.b who p).pays, amt (S.flatMap fun p => (dispJ o P z.b who p).pays) y.1 ≤ amt (txJ o P z hon coin).room y.1 := fun p m y u => by
    have f := amt_flat (fun p => (dispJ o P z.b who p).pays) S y.1
    have w := c.tail_once h rs ap
    have w1 : (S.map fun p => (p.2.tail o P).1).sum ≤ ((z.vw (z.c - 1)).w.toNat : Int) := by
      by_cases e : ∃ p ∈ S, p.2.q.fee.isSome
      · exact w.1 e
      · have := w.2.1 fun p m => by simpa using fun x => e ⟨p, m, x⟩
        omega
    rcases mem_cons.1 u with rfl | u
    · have : z.b.fee.toNat + tot (z.mv o P).chg ≤ _ := amt_ge (l := (txJ o P z hon coin).room) (.head _)
      rw [map_congr_left fun p m => by rw [(am p m).1, Int.toNat_of_nonneg (t p m).1]] at f
      simp only [v.1, tot, map_cons, map_nil, sum_cons, sum_nil] at this f ⊢; omega
    rcases mem_cons.1 u with rfl | u
    · have g : (toInt z.b.vbal).toNat ≤ _ := amt_ge (l := (txJ o P z hon coin).room) (.tail _ (.head _))
      rw [map_congr_left (g := fun p => if 0 ≤ toInt z.b.vbal then sgn (toInt z.b.vbal) (p.2.tail o P).2 else 0) fun p m => by
        rw [(am p m).2.1]; have := t p m; simp only [sgn] at this ⊢; split <;> split at this <;> (try split) <;> omega] at f
      simp only at g f ⊢; split at f
      · have := w.2.2; omega
      · simp at f; omega
    · obtain ⟨y, u', rfl⟩ := mem_map.1 u
      have := amt_ge (l := (txJ o P z hon coin).room) (.tail _ (.tail _ (mem_map.2 ⟨_, mo p m y u', rfl⟩)))
      have := c.out_once h rs ap (mo p m y u')
      rw [map_congr_left fun p m => (am p m).2.2.1 _] at f; simp only [svn] at *; omega
  have ds : (S.map (dispJ o P z.b who)).filter (·.declared) = S.map (dispJ o P z.b who) := filter_eq_self.2 (forall_mem_map.2 fun p _ => dc p)
  have bs : ((S.map (dispJ o P z.b who)).map (·.blind)).sum = 0 := by rw [map_map, Function.comp_def, map_congr_left (g := fun _ => 0) bl]; simp
  simp only [JointAuthority.setJoint, truthful, ds, bs, cv, Bool.and_eq_true, all_eq_true, decide_eq_true_eq, forall_mem_map, flatMap_map, cl, mem_flatMap, Bool.or_eq_true,
    forall_exists_index, and_imp, true_and]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨fun p m => ⟨le p m, fun y u => ?_⟩, ?_⟩, fun p m => .inl (by simp [bl p m])⟩, fun y p m u => rm p m y u⟩, ?_⟩, le⟩,
    fun y p m u => rm p m y u⟩, ?_⟩, Nat.zero_le _⟩
  · have tp := t p m
    rcases mem_cons.1 u with rfl | u
    · rcases c.feeN (who := who) h (rs p m).1 (rs p m).2 with ⟨a, _⟩ | ⟨n, a, e, _⟩
      · exact .inl (by simp [dispJ, screenJ, a])
      · refine .inr (Nat.le_trans ?_ (amt_ge (v := n.v.toNat) (by simp [Disp.mine, dispJ, screenJ, a])))
        rw [(am p m).1, e]; omega
    rcases mem_cons.1 u with rfl | u
    · refine .inr (Nat.le_trans ?_ (amt_ge (mem_append_right _ (.head _))))
      rw [(am p m).2.1]; simp only [dispJ, screenJ, SReq.display, (rs p m).2]; simp only [sgn] at tp; split at tp <;> omega
    · obtain ⟨y, u', rfl⟩ := mem_map.1 u
      have := c.out_once h (S := [p]) (by simpa using rs p m) (by simp) (mo p m y u'); have := (am p m).2.2.1 (y.1.cm o)
      refine .inr (Nat.le_trans (by simp [svn] at *; omega) (amt_ge (v := y.1.v.toNat) ?_))
      rcases mem_append.1 u' with u | u <;> obtain ⟨a, ma, rfl⟩ := mem_map.1 u
      · exact mem_append_left _ (mem_append_left _ (mem_map_of_mem (a := svn o a.nt) (mem_map_of_mem (mem_map_of_mem ma))))
      · exact mem_append_right _ (.tail _ (mem_map.2 ⟨_, mem_map_of_mem (f := svn o) (mem_map_of_mem ma), rfl⟩))
  · have w := (c.tail_once h rs ap).2.2
    have := cast_sumF (fun p => (dispJ o P z.b who p).draw) S
    rw [map_congr_left (f := fun p => ((dispJ o P z.b who p).draw : Int)) (g := fun p => if toInt z.b.vbal < 0 then sgn (toInt z.b.vbal) (p.2.tail o P).2 else 0) fun p m => by
      have := dr p m; have := t p m; rw [Disp.draw, cl]; simp only [sgn] at this ⊢; split <;> simp only [*, ite_true, ite_false] at this <;> omega] at this
    simp only [map_map, Function.comp_def, txJ]; split at this
    · omega
    · simp only [map_const', sum_replicate_int] at this; omega
  · have u := subperm_flatMap (z.ks o P) (subperm_of_subset (l₁ := S.flatMap (rng ·.2.q)) (nodup_flatMap.2 ⟨fun _ _ => nodup_range', ap.imp fun r _ x y => r _ x y⟩)
      fun j m => let ⟨p, a, b⟩ := mem_flatMap.1 m; mem_range.2 ((sh p a).sub j b))
    rw [flatMap_assoc] at u
    have : S.flatMap (·.2.q.acts true) <+~ (z.mv o P).ins := by
      rw [mv_ins, flatMap_congr fun p m => (sh p m).ins]; exact filterMap_flatMap ▸ subperm_fm _ u
    obtain ⟨l, a, b⟩ := this
    exact take?_isSome.2 ⟨l.map (svn o), by have := a.map (svn o); rwa [map_flatMap] at this, by simp only [Tx.notes, txJ, map_map]; exact b.map (svn o)⟩
  · unfold entry drawn; split
    · next e =>
      obtain ⟨a, ea⟩ := Option.isSome_iff_exists.1 (Bool.and_eq_true_iff.1 e).1
      obtain ⟨p, m, rfl, l⟩ := ln a ea
      have := dr p m; rw [(rs p m).1.funded.2.2 l, (rs p m).2] at this
      refine Nat.le_trans (m := (dispJ o P z.b who p).draw) (by rw [Disp.draw, cl]; simp only [txJ]; omega) ?_
      have ms : ∀ (l : List Nat) x, x ∈ l → x ≤ l.sum := fun l x m => by induction m <;> simp only [sum_cons] <;> omega
      exact ms _ _ (mem_map_of_mem (mem_filter.2 ⟨mem_map_of_mem m, by rw [ea]; simp [dispJ, screenJ]⟩))
    · exact Nat.zero_le _
theorem Cx.insN : ((z.mv o P).ins.map (·.cm o)).Nodup := by
  have n := ((nodup_cons.1 h.nodup).2.sublist (fst_sub _).1)
  rw [← h.aps_pairs c, map_map] at n
  refine pairwise_map.2 (pairwise_map.2 (((pairwise_map.1 n).filter _).imp_of_mem fun {a b} ma mb r e => r ?_))
  obtain ⟨m1, s⟩ := mem_filter.1 ma; obtain ⟨m2, s'⟩ := mem_filter.1 mb
  obtain ⟨_, _, p⟩ := h.ap m1; obtain ⟨_, _, p'⟩ := h.ap m2
  obtain ⟨f1, f2, f3, f4, _⟩ := c.scm (r := a.rho) (r' := b.rho) p.pos p'.pos s s' ((note_cm s).symm.trans (e.trans (note_cm s')))
  exact (p.shows c s).1.trans (Eq.trans (by simp only [AP.mkk, Pos.mkk, f1, f2, f3, f4]) (p'.shows c s').1.symm)
/-- AUTHORITY, joint clause (okJoint). Lg: all runs of honest devices. uf: honest accounts sign by runs (or, on other branches, by their firmware) only; ln: so do lane keys. -/
theorem Cx.okJoint {Lg : List (W × FReq W)} (lg : ∀ p ∈ Lg, RanF o P D p)
    (uf : ∀ n ∈ (z.mv o P).ins, ∀ i, hon n = some i → ∃ K : PK W, keyC o K ⊆ D ∧ n.pk = K.pk o P ∧ who K.au = i ∧
      ∀ m, Sg (K.au, m) → (∃ p ∈ Lg, p.2.q.tau = none ∧ p.2.q.msg o P = m) ∨ SoloDev o P D z.b.branch m)
    (ln : ∀ a, coin = some a → ∃ p ∈ Lg, who p.1 = a ∧ p.2.ln ∧ p.2.q.hd.m o P = z.b.m o P) :
    okJoint (txJ o P z hon coin) (Lg.map (dispJ o P z.b who)) = true := by
  classical
  have hd : ∀ p ∈ Lg, p.2.q.hd.m o P = z.b.m o P → p.2.q.hd = z.b.toHd := fun p m e => let ⟨_, d⟩ := (lg p m).dev; c.dev_hdF h d e
  obtain ⟨j0, ln⟩ : ∃ j, ∀ a, coin = some a → ∃ p ∈ Lg, who p.1 = a ∧ p.2.ln ∧ p.2.q.hd = z.b.toHd ∧ j ∈ rng p.2.q := by
    cases e : coin with
    | none => exact ⟨0, nofun⟩
    | some a =>
      obtain ⟨p, m, w, l, t⟩ := ln a e; obtain ⟨_, d⟩ := (lg p m).dev
      exact ⟨p.2.q.lo, fun _ e => ⟨p, m, Option.some.inj e ▸ w, l, hd p m t, mem_range'_1.2 (by have := length_pos_iff.2 d.raw.1; omega)⟩⟩
  let g := fun p : W × FReq W => p.2.q.hd = z.b.toHd ∧ ∀ a, coin = some a → j0 ∈ rng p.2.q → who p.1 = a ∧ p.2.ln
  have mg : ∀ {p}, p ∈ Lg.filter g ↔ p ∈ Lg ∧ g p := by simp
  obtain ⟨S, s, ap, cv⟩ := c.thin h (S := Lg.filter g) fun p m => ⟨lg p (mg.1 m).1, (mg.1 m).2.1⟩
  have ms := fun p (m : p ∈ S) => mg.1 (s.subset m)
  have l0 : ∀ a, coin = some a → ∃ p ∈ S, j0 ∈ rng p.2.q ∧ who p.1 = a ∧ p.2.ln := fun a e => by
    obtain ⟨p, m, w, l, t, u⟩ := ln a e
    obtain ⟨r, mr, u⟩ := cv p (mg.2 ⟨m, t, fun b eb _ => ⟨w.trans (Option.some.inj (e.symm.trans eb)), l⟩⟩) _ u
    exact ⟨r, mr, u, (ms r mr).2.2 a e u⟩
  have su : ∀ l : List (Disp W), JointAuthority.subs l = LedgerRules.subs l := fun l => by induction l <;> simp_all [JointAuthority.subs, LedgerRules.subs]
  refine any_eq_true.2 ⟨S.map (dispJ o P z.b who), su _ ▸ mem_subs.2 ?_, c.setJoint h (fun p m => ⟨lg p (ms p m).1, (ms p m).2.1⟩) ap ?_
    fun a e => let ⟨p, m, _, u⟩ := l0 a e; ⟨p, m, u⟩⟩
  · have := ((s.trans filter_sublist).map (dispJ o P z.b who)).filter (JointAuthority.agrees (txJ o P z hon coin))
    rwa [filter_eq_self.2 (forall_mem_map.2 fun p m => c.agreesJ h (lg p (ms p m).1) (ms p m).2.1)] at this
  refine Bool.and_eq_true_iff.2 ⟨take?_isSome.2 (subperm_of_subset (.of_map (·.2.1) (.sublist ?_ (c.insN h))) fun y m => ?_), ?_⟩
  · simp only [txJ]; generalize (z.mv o P).ins = l
    induction l with
    | nil => exact .slnil
    | cons n l ih => cases e : hon n <;> simp only [map_cons, filterMap_cons, e, Option.map_none, Option.map_some]; exact ih.cons _; exact ih.cons_cons _
  · obtain ⟨_, m, e⟩ := mem_filterMap.1 m; obtain ⟨n, mn, rfl⟩ := mem_map.1 m
    obtain ⟨i, ei, rfl⟩ := Option.map_eq_some_iff.1 e
    obtain ⟨K, kc, pk, rfl, sg⟩ := uf n mn i ei
    obtain ⟨a, ma, rfl⟩ := mem_map.1 mn
    obtain ⟨m1, sp⟩ := mem_filter.1 ma; obtain ⟨k, mk, y⟩ := h.ap m1
    obtain ⟨p, mp, t, e⟩ := (sg _ (c.owner h y.lt mk sp kc pk ▸ (h.s k y.lt).2.2)).resolve_right
      fun ⟨_, _, _, d, t, e, n⟩ => n (congrArg Hd.branch (c.press_range h d y.lt t e).1)
    obtain ⟨_, d⟩ := (lg p mp).dev
    obtain ⟨hp, r⟩ := c.press_rangeF h d y.lt t e
    obtain ⟨q, mq, u⟩ : ∃ q ∈ S, k ∈ rng q.2.q := by
      by_cases x : ∃ a, coin = some a ∧ j0 ∈ rng p.2.q
      · obtain ⟨a, ea, f⟩ := x; obtain ⟨q, mq, u, _⟩ := l0 a ea; obtain ⟨_, d'⟩ := (lg q (ms q mq).1).dev
        exact ⟨q, mq, c.rangesF h d d' hp (ms q mq).2.1 f u ▸ r⟩
      · exact cv p (mg.2 ⟨mp, hp, fun a ea f => (x ⟨a, ea, f⟩).elim⟩) k r
    obtain ⟨_, d'⟩ := (lg q (ms q mq).1).dev
    have w := (c.shownF h d' (ms q mq).2.1).spend u mk sp
    have := c.press_ownerF h d' (ms q mq).2.1 u mk sp kc pk
    rw [d'.tmp (ne_nil_of_mem w)] at this
    exact mem_flatMap.2 ⟨_, mem_map_of_mem mq, mem_map.2 ⟨_, mem_map_of_mem (f := svn o) w, by rw [← show q.1 = K.au from this]; rfl⟩⟩
  · cases e : coin with
    | none => rfl
    | some a => obtain ⟨p, m, _, u, _⟩ := l0 a e; exact any_eq_true.2 ⟨_, mem_map_of_mem m, beq_iff_eq.2 u⟩
omit c h in
/-- Whole chain: every accepted body has a witness for which the clause holds (z.t = the block that shows its pairs; runs read under that height's rules) -/
theorem WitS.okJoint {F : Fam o P Hs} {ch : List (Blk W × List (Mt W))} (w : WitS F Sg D ch) : ∀ b ∈ bodies (ch.map (·.1)), ∃ z : WB W, z.b = b ∧ F.B Sg D z ∧ (∀ g ∈ b.pairs, (z.t, b.x.toNat, g) ∈ actsT (viewsM o P (ch.map (Fam.mb o)))) ∧
    ∀ (Lg : List (W × FReq W)) who hon coin, (∀ p ∈ Lg, RanF o (F.at' z.t) D p) →
    (∀ n ∈ (F.mv z).ins, ∀ i, hon n = some i → ∃ K : PK W, keyC o K ⊆ D ∧ n.pk = K.pk o (F.at' z.t) ∧ who K.au = i ∧
      ∀ m, Sg (K.au, m) → (∃ p ∈ Lg, p.2.q.tau = none ∧ p.2.q.msg o (F.at' z.t) = m) ∨ SoloDev o (F.at' z.t) D z.b.branch m) →
    (∀ a, coin = some a → ∃ p ∈ Lg, who p.1 = a ∧ p.2.ln ∧ p.2.q.hd.m o (F.at' z.t) = z.b.m o (F.at' z.t)) →
    JointAuthority.okJoint (txJ o (F.at' z.t) z hon coin) (Lg.map (dispJ o (F.at' z.t) z.b who)) = true := fun b m => by
  obtain ⟨c, Z, eb, H, _⟩ := w
  obtain ⟨z, mz, rfl⟩ := mem_map.1 (eb ▸ m)
  exact ⟨z, rfl, (H.body z mz).1, fun _ u => H.actsT ▸ mem_flatMap.2 ⟨z, mz, mem_map_of_mem u⟩, fun _ _ _ _ => (Fam.cx c _).okJoint (H.body z mz).1⟩
omit h in
theorem Cx.ranP {P'} (c' : Cx o P' D) (r : RanF o P' D p) : RanF o P D p := by
  obtain ⟨_, d⟩ := r.dev; replace d := c.devF c' d
  obtain ⟨v, rfl⟩ := c.par c'; exact ⟨⟨_, d⟩, r.2, r.3⟩
omit c h
/-- a press: account and request, screen, signatures, lane message -/
structure Prs (W : Type) where
  p : W × FReq W
  s : ScrF W
  ss : List (W × W)
  lm : Option W
variable (o D) (tab : List (Par × Bool))
def Listed (au : W) (F : FReq W) : Prop := ∀ Q ∈ tab, Q.1.Ok ∧ ∃ (H : Hist) (M : Slot o Q.1 H), devC M.sc au F.q ++ fundC o Q.1 F ⊆ D
-- y is a press that pressFB makes, with its calls listed in D
def Prs.IsNew (y : Prs W) : Prop := Listed o D tab y.p.1 y.p.2 ∧ ∃ d sd R one sole chk cd en ln own F x r, pressFB o d sd R one sole tab chk cd en ln own F x = some r ∧
  y = ⟨(cd.avk o d sd, { F with ln := ln.isSome || own }), (r.1.1, r.1.2.1, r.1.2.2.1, r.1.2.2.2.1), r.2.1, r.2.2⟩
def SoloSig (y : W × W) : Prop := ∃ d sd R chk cd en ln own q x r, pressOB o d sd R tab chk cd en ln own q x = some r ∧ y ∈ r.1.1.2.2 ∧
  Listed o D tab (cd.avk o d sd) ⟨q, [], none, false⟩
variable {o D tab}
theorem Prs.IsNew.ran (c : Cx o P D) {y : Prs W} (n : y.IsNew o D tab) : RanF o P D y.p ∧ y.s = (y.p.2.q.display o P, y.p.2.pays o P, y.p.2.tail o P, y.p.2.fees) ∧
    (∀ s ∈ y.ss, y.p.2.q.tau = none ∧ s.2 = y.p.2.q.msg o P) ∧ ∀ m, y.lm = some m → y.p.2.ln ∧ m = y.p.2.q.hd.m o P := by
  obtain ⟨l, d, sd, R, _, _, _, cd, _, _, _, F, x, r, e, rfl⟩ := n
  obtain ⟨Q, f, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨ok, H, M, k⟩ := l Q (mem_of_find?_eq_some (Option.filter_eq_some_iff.1 f).1)
  have c' : Cx o Q.1 D := ⟨c.nc, c.num, ok⟩
  obtain ⟨_, ⟨_, ss, g, e1⟩, e2, e3, e4, e5, _, _, _, _, lm, _⟩ := pressF_inv ok.on e
  obtain ⟨a, _, b⟩ := c'.ranF g k
  replace a := c.ranP c' a
  obtain ⟨v, ev⟩ := c.par c'
  rw [ev] at e2 e3 e4 lm b
  refine ⟨a, by rw [e2, e3, e4, e5]; rfl, fun s m => ?_, fun m u => ⟨(lm m u).1, (lm m u).2.2.2⟩⟩
  obtain ⟨t, mt, rfl⟩ := mem_map.1 (e1 ▸ m :); exact ⟨(b t mt).1, congrArg Prod.snd (b t mt).2⟩
theorem SoloSig.solo (c : Cx o P D) {y br} (n : SoloSig o D tab y) (row : (tab.find? (·.1.branch == br)).any (·.2)) : SoloDev o P D br y.2 := by
  obtain ⟨d, sd, R, _, cd, _, _, _, q, x, r, e, m, l⟩ := n
  obtain ⟨Q, f, e⟩ := Option.bind_eq_some_iff.1 e
  have f := Option.filter_eq_some_iff.1 f
  obtain ⟨ok, H, M, k⟩ := l Q (mem_of_find?_eq_some f.1)
  have c' : Cx o Q.1 D := ⟨c.nc, c.num, ok⟩
  have e := (pressN_inv _ _ _ _ _ ok.on (pressL_inv _ _ _ _ _ (ok.on _) e).1).1
  simp only [press, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at e
  obtain ⟨_, _, _, _, _, _, ⟨_, s0⟩, e, u⟩ := e
  obtain ⟨_, b, dv⟩ := c'.sign e (append_subset.1 k).1
  replace dv := c.dev c' dv
  obtain ⟨t, mt, rfl⟩ := mem_map.1 (u ▸ m :)
  obtain ⟨v, ev⟩ := c.par c'
  exact ⟨_, q, _, dv, (b t mt).1, by rw [(b t mt).2, ev]; rfl, fun w => by rw [← w, f.1] at row; simp_all⟩
/-- One table; the body's branch has shares. Keys sign by pressFB or pressOB, or are bad; honest policies have no bad quorum;
    an honest coin has a lane message on the txid. Then the SCREENS pass the joint clause (okJoint). -/
theorem Cx.pressZ (c : Cx o P D) {d} {Lg : List (Prs W)} {bad : W → Prop} (lg : ∀ y ∈ Lg, y.IsNew o D tab)
    (h : BOk Au N (SgQ o d 1 (fun s => bad s.1 ∨ (∃ y ∈ Lg, s ∈ y.ss) ∨ SoloSig o D tab s) D) D z) (row : (tab.find? (·.1.branch == z.b.branch)).any (·.2))
    (ac : ∀ n ∈ (z.mv o P).ins, ∀ i, hon n = some i → ∃ (K : PK W) (q : Quo W), keyC o K ⊆ D ∧ n.pk = K.pk o P ∧ who K.au = i ∧ polQ o d 1 q ⊆ D ∧ q.au o d = K.au ∧ ¬Met q bad)
    (ln : ∀ a, coin = some a → ∃ y ∈ Lg, who y.p.1 = a ∧ y.lm = some (z.b.m o P)) :
    JointAuthority.okJoint (txJ o P z hon coin) (Lg.map fun y => screenJ o P z.b (who y.p.1) y.s) = true := by
  have := c.okJoint h (Lg := Lg.map (·.p)) (who := who) (hon := hon) (coin := coin) (forall_mem_map.2 fun y m => ((lg y m).ran c).1) (fun n m i e => ?_) fun a e => ?_
  · rwa [map_map, map_congr_left (g := fun y => screenJ o P z.b (who y.p.1) y.s) fun y m => by rw [((lg y m).ran c).2.1]; rfl] at this
  · obtain ⟨K, q, kc, pk, w, pc, au, nb⟩ := ac n m i e
    refine ⟨K, kc, pk, w, fun g s => Classical.byContradiction fun u => nb ((s q pc au).imp fun k t => t.resolve_right fun t => u (t.imp ?_ (·.solo c row)))⟩
    exact fun ⟨y, my, ms⟩ => ⟨_, mem_map_of_mem my, (((lg y my).ran c).2.2.1 _ ms).imp_right Eq.symm⟩
  · obtain ⟨y, m, w, l⟩ := ln a e
    exact ⟨_, mem_map_of_mem m, w, (((lg y m).ran c).2.2.2 _ l).imp_right Eq.symm⟩
end LedgerRules.Safe
#print axioms LedgerRules.Safe.Cx.pressZ
#print axioms LedgerRules.Safe.Cx.setJoint
#print axioms LedgerRules.Safe.WitS.okJoint
#print axioms LedgerRules.Safe.Cx.ranP
