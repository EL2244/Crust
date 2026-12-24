import LedgerRules.SpreadEvidence
import LedgerRules.ProfileBytesNode
import LedgerRules.LiveBuild
/-! The spread quorum on the node (two lists, any schedule) and on the host's plans. -/
set_option linter.unusedSectionVars false
set_option linter.deprecated false
namespace LedgerRules.Safe
open LedgerRules.ChainCircuits List Fam
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {D D2 : List (Call W)} {d : Nat} {alg : U} {Ver : W × W → Prop}
variable (Ver D D2 d alg) in
/-- every fact has evidence; a bundle's S facts are all under the spread rule with rr t rows, or each has its quorum (plain rule: true_quorum) -/
def CoverS (F : Fam o P Hs) (rr : Nat → Nat) (ch : List (Blk W × List (Mt W))) : Prop := ∀ l r, l :: r <:+ ch → ∀ y ∈ l.1.flatten, let t := r.length
  ((∀ k < y.1.As.length, ∃ w, SpOk o (F.at' t) (upH Hs (F.h t)) D (rr t) d alg Ver (y.1.spub o (F.at' t) k) w) ∨ ∀ k < y.1.As.length, ∃ w, let x := y.1.spub o (F.at' t) k
    True1 o (F.at' t) (upH Hs (F.h t)) (F.Au t) (SgQ o d alg Ver D) (.s x, .s w) ∧ callsS o (F.at' t) x w ⊆ D) ∧ ∀ x, .v x ∈ y.1.facts o (F.at' t) y.2.2 →
    ∃ w, (R o (F.at' t) (upH Hs (F.h t)) box (.v x) w).isSome ∧ InSlot (F.N t).sc D D2 (.v x, w)
theorem node_endS {F : Fam o P Hs} {rr Ln ch s} {Ux : Type} (rl : ∀ t, rr t < 2 ^ 32) (hP : P.Ok) (num : NumInj o) (B : List (Call W)) {X : List Ux}
    (cl cl2 : Ux → List (Call W)) (h : NodeO o P Hs F.sch Ln ch s) :
    let D := clear1 F ch ++ B ++ X.flatMap cl; let D2 := clear2 F ch ++ X.flatMap cl2
    (NC o.H (zero o) D → Fresh ch ∧ CoverS D D2 d alg Ver F rr ch) →
    OrBad o.H (zero o) (clear2 F ch) X cl2 (OrBad o.H (zero o) (clear1 F ch ++ B) X cl (WitClean F.boxed (SgQ o d alg Ver D) ch D D2)) := fun k =>
  node_end_two_lists (F := F.boxed) hP num B cl cl2 h fun nc => (k nc).imp_right fun cv l r e y my f mf => by
    have c := cx (F := F) ⟨nc, num, hP⟩ r.length
    obtain ⟨a, b⟩ := cv l r e y my
    have sh := h.short l (e.subset (.head _)) y my
    have : Nonempty (SWit W U Bool) := ⟨⟨zero o, zero o, zero o, [], 0, 0, []⟩⟩
    obtain ⟨j, mk, m⟩ := mem_flatMap.1 mf
    simp only [show ∀ x, (F.boxed.at' r.length).off x = false from c.ok.on, Bool.false_eq_true, ite_false, cons_append, nil_append, mem_cons, not_mem_nil, or_false] at m
    rcases m with rfl | rfl
    · exact (b _ mf).imp fun _ g => ⟨⟨g.1, nofun⟩, g.2⟩
    rcases a with a | a; swap
    · obtain ⟨w, ⟨u, sg⟩, cs⟩ := a j (mem_range.1 mk)
      simp only [R, Option.isSome_iff_exists, Option.ite_none_right_eq_some, Bool.and_eq_true, beq_iff_eq] at u
      obtain ⟨_, ⟨⟨l, _⟩, u⟩, _⟩ := u
      have u := S_ok c.ok.on u
      exact ⟨.s { w with auth := [] }, ⟨R_box l rfl ⟨u.opn, u.rng, rfl⟩, by rintro _ _ ⟨⟩ ⟨⟩; exact sg _ w rfl rfl⟩, cs, nil_subset _⟩
    · choose! sw hs using a
      have g := hs j (mem_range.1 mk); have i := g.inv c
      exact ⟨.s { sw j with auth := [] }, ⟨R_box i.1 rfl ⟨i.2.1.opn, i.2.1.rng, rfl⟩, by
        rintro _ _ ⟨⟩ ⟨⟩; exact spread_sound c (rl _) (by simp [Hd.short] at sh; omega) hs (mem_range.1 mk)⟩, g.2.1, nil_subset _⟩
end LedgerRules.Safe
namespace LedgerRules.ChainCircuits
open List LedgerRules.Safe
variable {W : Type} [DecidableEq W] {o : Ops W} {P : Par} {Hs : Hist} {p : Plan W} {nk all f x1 rg} {bs : Nat → U} {r d : Nat} {alg : U}
def Cell.at (o : Ops W) (r : Nat) (bs : Nat → U) (k : Nat) (c : Cell W) : Cell W := { c with z := o.H DomainTagNumber.sq [c.z, (val o).pk (.ofNat k) (bs k) (.ofNat r) 0] }
theorem spread_cell {k : Nat} : (p.spread o P r bs).q.cells[k]? = (p.q.cells[k]?).map (Cell.at o r bs k) := getElem?_mapIdx
theorem spread_len : (p.spread o P r bs).q.cells.length = p.q.cells.length := length_mapIdx
theorem spread_hi : (p.spread o P r bs).q.hi = p.q.hi := congrArg (p.q.lo + ·) spread_len
theorem spread_lk {k : Nat} : ((p.spread o P r bs).lks o P)[k]? = (p.q.cells[k]?).map fun c => (c.at o r bs k).link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi) := by
  rw [Plan.lks, getElem?_map, spread_cell, spread_hi, Option.map_map]; rfl
/-- a spread plan is a plan: the same device signs it, V is proved, bumped and mined as for the plan -/
theorem PlanOk.spread (h : PlanOk o P p nk all f x1 rg) : PlanOk o P (p.spread o P r bs) nk all f x1 rg := by
  have e : (p.spread o P r bs).lks o P = (p.spread o P r bs).q.cells.map (·.link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi)) := by rw [Plan.lks, spread_hi]; rfl
  have pv := h.prev
  rw [Plan.lks, getLast?_eq_getElem?, getElem?_map, length_map] at pv
  obtain ⟨cl, ec, el⟩ := Option.map_eq_some_iff.1 pv
  have l2 : ((p.spread o P r bs).lks o P).getLast? = some ((cl.at o r bs (p.q.cells.length - 1)).link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi)) := by
    rw [getLast?_eq_getElem?, spread_lk, Plan.lks, length_map, spread_len, ec]; rfl
  have l3 : (p.spread o P r bs).prev = (cl.at o r bs (p.q.cells.length - 1)).link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi) := by
    show getLastD _ _ = _; rw [getLastD_eq_getLast?]; rw [e] at l2; exact (congrArg (·.getD p.prev) l2)
  refine { h with len := spread_len.trans h.len, hx := by rw [spread_len]; exact h.hx, As := e ▸ rfl, prev := l3 ▸ l2, paid := by rw [l3, ← h.paid, ← el]; rfl, win := fun c m => ?_, cell := fun k c v a b => ?_ }
  · rw [spread_cell] at a; obtain ⟨c, a', rfl⟩ := Option.map_eq_some_iff.1 a
    obtain ⟨u, eu, q⟩ : ∃ u, (p.prev :: p.lks o P)[k]? = some u ∧ v.rho = u.rho ∧ v.s = u.s ∧ v.owed = u.owed := by
      cases k with
      | zero => cases b; exact ⟨_, rfl, by rw [l3, ← el]; exact ⟨rfl, rfl, rfl⟩⟩
      | succ k =>
        rw [getElem?_cons_succ, spread_lk] at b; obtain ⟨y, ey, rfl⟩ := Option.map_eq_some_iff.1 b
        exact ⟨y.link o P p.au (.ofNat p.q.lo) (.ofNat p.q.hi), by rw [getElem?_cons_succ, Plan.lks, getElem?_map, ey]; rfl, rfl, rfl, rfl⟩
    have t := h.cell k c u a' eu
    exact ⟨t.acts, t.blinds, ⟨t.rho.1, q.1.trans t.rho.2⟩, by rw [spread_len]; exact t.fee, by rw [spread_len, q.2.1]; exact t.s, by rw [q.2.2]; exact t.owed⟩
  · obtain ⟨k, a⟩ := getElem?_of_mem m
    rw [spread_cell] at a; obtain ⟨c, a', rfl⟩ := Option.map_eq_some_iff.1 a
    exact h.win c (mem_of_getElem? a')
/-- FULL, a wide plan: t <= r c signers at rising places that the bounds part; w = the plain witness of cell k -/
theorem PlanOk.rows (h : PlanOk o P p nk all f x1 rg) (hP : P.Ok) (rl : r < 2 ^ 32) (r0 : 0 < r) (dl : d ≤ 64) {Q : Quo W} (n : Q.ks.length ≤ 2 ^ d) {s : Nat → Nat}
    (a : ∀ i, s i < Q.ks.length) (up : ∀ i, i + 1 < Q.t.toNat → s i < s (i + 1)) (au : p.au = Q.au o d alg) (wide : r < Q.t.toNat) (cap : Q.t.toNat ≤ p.q.cells.length * r)
    (bd : ∀ k, k * r + r < Q.t.toNat → s (k * r + (r - 1)) ≤ (bs k).toNat ∧ (bs k).toNat < s (k * r + r)) {k c} (e : p.q.cells[k]? = some c) {hd : Hd W}
    (eh : hd.As = (p.spread o P r bs).q.hd.As) {w : SWit W U Bool} (w1 : w.au = p.au) (w2 : w.al = alOf o P (c.at o r bs k).z w.lo w.hi) (w3 : w.lo = .ofNat p.q.lo) (w4 : w.hi = .ofNat p.q.hi)
    (w5 : w.auth = p.rowsAt o P r d Q s bs k) : w.auth.map Row.shape = (spreadBare P.C r d alg).shape ∧ P.ok (spreadMet (val o) P r d alg (hd.spub o P k) w) = true ∧
      ∀ m, ∀ y ∈ ports (val o) m w.auth, ∃ i, y = ((Q.ks.getD (s i) (zero o, zero o)).1, m) := by
  have kl := (List.getElem?_eq_some_iff.1 e).1
  have cl : p.q.cells.length < 2 ^ 16 := by have := h.len; have := (cells_le hP.C.1 all.length).1; have := h.n; have := hP.sum.2; omega
  have hi : p.q.hi = p.q.cells.length := by rw [SReq.hi, h.lo, Nat.zero_add]
  obtain ⟨j, ej⟩ : ∃ j, j = (if k = 0 then p.q.cells.length else k) - 1 := ⟨_, rfl⟩
  have jl : j < p.q.cells.length := by split at ej <;> omega
  obtain ⟨y, pv, ey, hp⟩ := h.has jl
  obtain ⟨ex, hb, hl⟩ := (h.cell j y pv ey hp).blinds
  have yl : y.blinds.length = P.C := by have := chunk_le P all j; simp [hb, hl]; omega
  obtain ⟨b0, bt, eb⟩ := exists_cons_of_ne_nil (l := y.blinds) (by have := hP.C.1; intro z; simp [z] at yl; omega)
  have m : p.q.cells.length * r < 2 ^ 48 := Nat.lt_of_lt_of_eq (Nat.mul_lt_mul'' cl rl) (by decide)
  have pj : pre (.ofNat k) w.hi = .ofNat j := by
    rw [← UInt64.toNat_inj]; simp only [pre, w4, hi, UInt64.lt_iff_toNat_lt]
    split <;> split at ej <;> simp only [UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_one, UInt64.toNat_zero] at * <;> omega
  simp only [Plan.rowsAt, ← ej, e, ey] at w5
  refine spread_full hP.on rl r0 dl Q n a up rfl (by omega) (by rw [← yl, eb]; exact congrArg (· + 1) (length_map (owOf (val o) p.au))) (w1.trans au)
    (by rw [if_pos wide, w5, eb]; rfl) fun _ => ⟨by rw [w2, alOf, LedgerRules.Safe.u_on hP.on]; rfl, ?_, ?_, fun u v => ?_, fun v => (bd k v).1⟩
  · have A := (h.spread (bs := bs) (r := r)).As
    show hd.prev o k = cellOf _ (rkOf _ _ (gam _ _ _ (pre (.ofNat k) w.hi) _ _ _) _) _
    rw [Hd.prev, eh, A, length_map, Plan.lks, length_map, spread_len, ← ej, ← Plan.lks, getD_eq_getElem?_getD, getElem?_map, spread_lk, ey, pj, w1, w3, w4]
    simp only [Option.map_some, Option.getD_some, Link.cell, Cell.link, alOf, LedgerRules.Safe.u_on hP.on, Cell.at, Link.rest, Cell.as, eb, map_cons, headD_cons]; rfl
  · rw [UInt64.le_iff_toNat_le, w4, hi]; simp only [UInt64.toNat_ofNat']; rw [Nat.mod_eq_of_lt (show p.q.cells.length < _ by omega)]; omega
  · obtain ⟨k, rfl⟩ : ∃ i, k = i + 1 := ⟨k - 1, by omega⟩
    rw [Nat.succ_mul] at v ⊢; rw [ej]; exact (bd k v).2
end LedgerRules.ChainCircuits
#print axioms LedgerRules.Safe.node_endS
#print axioms LedgerRules.ChainCircuits.PlanOk.spread
#print axioms LedgerRules.ChainCircuits.PlanOk.rows
