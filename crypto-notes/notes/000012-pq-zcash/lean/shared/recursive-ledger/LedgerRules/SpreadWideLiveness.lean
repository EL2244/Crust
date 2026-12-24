import LedgerRules.SpreadNodePlans
import LedgerRules.SpreadHostsDevices
/-! Wide accounts are live: what buildW returns is a plan that the memo check passes, and on every cell of the spread plan, with any memo, V holds and S holds on signatures of the signers s alone. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.ChainCircuits
open List LedgerRules.Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {Au : Auth} {p : Plan W} {nk all f x1} {bs : Nat → U} {r d : Nat} {alg : U}
theorem PS.buildW_inv {X : PS W} {full low live au vr x t a p0 ys} (h : X.buildW o P Au r full low live au vr x t bs a = some (p0, p, ys)) :
    (∃ q z lane, ChainCircuits.build o P Au low live (fun a => pakV o au vr a.2) x q z [] lane = some p0) ∧ t ≤ p0.q.cells.length * r ∧ p0.q.tau = none ∧
    (∃ m, m.length < 65536 ∧ p = (p0.spread o P r bs).withMemo m) ∧ (X.chk o P ys au vr p.q).isSome := by
  simp only [PS.buildW, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨ck, j, ys', q⟩, -, h⟩ := h
  obtain ⟨p1, e, m, -, _, g, h⟩ := h
  cases h
  replace g := (show ∀ {b : Bool} {u}, (guard (b = true) : Option Unit) = some u → b = true from fun {b _} h => by cases b; cases h; rfl) g
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.isNone_iff_eq_none] at g
  exact ⟨⟨_, _, _, e⟩, g.1.1.2, g.1.2, ⟨m, by omega, rfl⟩, g.2⟩
theorem tight_ok (r0 : 0 < r) {t} {s : Nat → Nat} (a : ∀ i, s i < 2 ^ 64) (up : ∀ i, i + 1 < t → s i < s (i + 1)) (k) (h : k * r + r < t) :
    s (k * r + (r - 1)) ≤ (tight r s k).toNat ∧ (tight r s k).toNat < s (k * r + r) := by
  have := up (k * r + (r - 1)) (by omega); rw [show k * r + (r - 1) + 1 = k * r + r by omega] at this
  rw [tight, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (a _)]; exact ⟨Nat.le_refl _, this⟩
/-- LIVE. Cell k of any variant (anchor, epoch, fee) of the spread plan with any memo: V holds, and S holds on signatures of the signers s alone. -/
theorem wide_live (h : PlanOk o P p nk all f x1) (hP : P.Ok) (rl : r < 2 ^ 32) (r0 : 0 < r) (dl : d ≤ 64) {Q : Quo W} (n : Q.ks.length ≤ 2 ^ d) {s : Nat → Nat}
    (a : ∀ i, s i < Q.ks.length) (up : ∀ i, i + 1 < Q.t.toNat → s i < s (i + 1)) (au : p.au = Q.au o d alg) (wide : r < Q.t.toNat) (cap : Q.t.toNat ≤ p.q.cells.length * r)
    (bd : ∀ k, k * r + r < Q.t.toNat → s (k * r + (r - 1)) ≤ (bs k).toNat ∧ (bs k).toNat < s (k * r + r)) {m} (ml : m.length < 65536) {p1} (e1 : p1 = (p.spread o P r bs).withMemo m)
    {an find hist ws fee} (e : p1.wits o P nk an find hist [] = some ws) (hf : ∀ y q, find y = some q → q.length = P.dI + P.dH ∧ (val o).climb DomainTagNumber.nd y q = an.rt)
    (hh : ∀ k ex rows, k < p1.q.cells.length → ex.length = P.C - (chunk P all k).length → hist (psOf o P p1.au find (chunk P all k) ex) = some rows →
      rows.map Row.shape = Hs.shape ∧ P.ok (Hs.chk (val o) an.hr (.ofNat (P.x an.n)) (psOf o P p1.au find (chunk P all k) ex) rows) = true)
    (hx : .ofNat (P.x an.n) ≤ x1) (hfee : fee ≤ f.2.2.2.toNat) {k : Nat} {w} (g : ws[k]? = some w) : let b := p1.body o P Hs (P.x an.n) fee ws
    PlanOk o P p1 nk all f x1 ∧ RS o P Hs r d alg (.v (b.vpub o P (an.word o P) k)) (.v [] w.1) = some [] ∧
    ∃ l, RS o P Hs r d alg (.s (b.spub o P k)) (.s { w.2 with auth := p.rowsAt o P r d Q s bs k }) = some l ∧
      ∀ y ∈ l, ∃ i, y = ((Q.ks.getD (s i) (zero o, zero o)).1, p1.q.msg o P) := by
  have h1 : PlanOk o P p1 nk all f x1 := e1 ▸ (h.spread (bs := bs) (r := r)).withMemo m _ ml
  obtain ⟨v, u⟩ := h1.wits_R (Au := box) (Hs := Hs) hP e rfl hf hh hx hfee ⟨rfl, rfl⟩ g
  obtain ⟨c, pv, ex, rows, hc, -, -, -, -, -, rfl⟩ := (h1.wits_inv e).2 k w g
  subst e1
  obtain ⟨c0, a0, rfl⟩ := Option.map_eq_some_iff.1 ((spread_cell (P := P)).symm.trans hc)
  intro b
  obtain ⟨t1, t2, t3⟩ := h.rows hP rl r0 dl n a up au wide cap bd a0 (hd := b.toHd) rfl
    (w := { (witOf o P ((p.spread o P r bs).withMemo m) an find [] rows k (c0.at o r bs k) pv (chunk P all k) ex).2 with auth := p.rowsAt o P r d Q s bs k })
    rfl rfl rfl (congrArg UInt64.ofNat (spread_hi (o := o) (P := P) (p := p) (bs := bs) (r := r))) rfl
  rw [R_s] at u; split at u; swap; cases u
  rename_i z; simp only [SIn.shape, Bool.and_eq_true] at z
  refine ⟨h1, v, _, RS_s.2 ⟨(R_s P _).trans (if_pos ?_), t2⟩, ?_⟩
  · simp only [SIn.shape, Bool.and_eq_true]; exact ⟨⟨z.1.1, beq_iff_eq.2 t1⟩, z.2⟩
  · rw [hP.on]; exact t3 _
theorem pressW_inv {sd R chk c en ln own q x y} (h : pressW o P r d sd R chk c en ln own q x = some y) : pressL o P d sd R chk c en ln own q x = some y :=
  (Option.filter_eq_some_iff.1 h).1
end LedgerRules.ChainCircuits
#print axioms LedgerRules.ChainCircuits.PS.buildW_inv
#print axioms LedgerRules.ChainCircuits.wide_live
